"""Compile and audit the Le Cam package against prepared mathlib artifacts.

Never writes into the dependency checkout. The default uses the Lake mathlib checkout. Override --dependency-root
for a prepared checkout of the same pinned mathlib revision.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
MODULES = [
    "FiniteLeCam", "LeCamCoupling", "LeCamMixture", "LeCamSufficiency",
    "LeCamExclusion", "ConservedLeCamExperiment", "LeCamDistance",
    "LeCamExponentialStability", "LeCamExamples", "LeCamDecision",
    "LeCamLikelihood", "LeCamUniformLikelihood", "LeCamBridgeScore", "ConservedLeCamBridgeScore",
    "OperatorCore", "FiniteDiscriminantHessian",
    "LeCamReferenceReconstruction", "LeCamDiscriminantDefect", "LeCamLogVandermonde",
    "LeCamGaussianLikelihood", "LeCamStirlingBound", "LeCamBlockLocalLimit",
    "LeCamConditionedLocalLimit", "LeCamJitterKernel", "LeCamBlockCounting",
    "LeCamBlockReconstruction", "LeCamConservedBlockKernel", "LeCamJitterDensity",
    "LeCamGaussianBridgeAlgebra", "LeCamGaussianBridgeCoordinates", "LeCamGaussianProductDensity",
    "LeCamGaussianBridgeDensity", "LeCamGaussianBridgeLaw", "LeCamGaussianBlockProfile",
    "LeCamGaussianBridgeTails", "LeCamGaussianTailTransfer", "LeCamJitterGaussianGlobal",
    "LeCamEnergyWindowRounding",
    "LeCamCountLocalBound",
    "LeCamEnergyWindowEstimate",
    "LeCamConservedExponentialMoments",
    "LeCamUniformCountTilts",
    "LeCamNormalizedCountTilts",
    "LeCamConditioningPenalty",
    "LeCamGaussianExponentialTilts",
    "LeCamTiltedEnergyWindow",
    "LeCamJitterTailTransfer",
    "LeCamTiltedDensityAssembly",
    "LeCamUniformTiltedGlobal",
    "LeCamTiltWindowRate",
    "LeCamGrowingTiltWindow",
    "LeCamScoreCorrection", "LeCamLipschitzDiscretization", "LeCamPathReconstruction",
    "LeCamBarrierObstruction", "LeCamMeasureEventError", "LeCamPathRandomization",
    "LeCamGaussianPathDiscretization", "LeCamGaussianGridRandomization",
    "LeCamCosecantCorrection", "LeCamDirichletEnergy", "LeCamSpectralEnergy",
    "LeCamGaussianEnergyAffinity", "LeCamCylinderExtension", "LeCamGaussianRealization",
    "LeCamFiniteGaussianShift", "LeCamGaussianSequenceEnergy", "LeCamEventProduct",
    "LeCamGaussianSequenceKernel", "LeCamCosecantRemainder", "LeCamDiscreteGaussianAssembly",
    "LeCamCosecantSpectralSchedule",
    "LeCamTiltedConditioning", "LeCamBernoulliChord", "LeCamFourierCoefficient", "LeCamBinomialFourier", "LeCamTiltVariance", "LeCamUniformConservedMoments", "LeCamFractionalRenormalization", "LeCamBernoulliLogJet",
    "LeCamFiniteScoreStability", "LeCamConservedScoreDiscretization", "LeCamBridgeWhitening", "LeCamWhitenedScoreEnergy", "LeCamWhitenedBlockAssembly", "LeCamFiniteMeasureStability", "LeCamScoreGaussianAssembly", "LeCamWhitenedSequenceAssembly",
    "LeCamBalancedBlockSchedule",
    "LeCamDyadicCoordinates",
    "LeCamCompatibleCoordinates",
    "LeCamContinuumCells",
    "LeCamLipschitzContinuumCoordinates",
    "LeCamDyadicGaussian",
    "LeCamEqualBlockMeans",
    "LeCamVerifiedDiagonalSchedule",
    "LeCamContinuumAssembly",
    "LeCamFiniteEventContraction",
    "LeCamTiltedSufficiency",
    "LeCamContinuumEnergy",
    "LeCamIntegralEnergyIdentification",
    "LeCamBinaryContinuum",
    "LeCamSiteRefinement",
    "LeCamSiteScoreDiscretization",
    "LeCamFullContinuum",
    "LeCamArbitrarySampleDesign", "LeCamThresholdObstruction",
    "LeCamPracticalLikelihood", "LeCamPracticalAssembly",
    "LeCamSharpContinuumEnergy", "LeCamSharpGaussianTV", "LeCamSharpGaussianProfile",
    "LeCamSharpZigzag", "LeCamSharpContinuumMinimax",
    "CertifiedContinuumLeCam",
    "CertifiedBlockLocalLimit", "CertifiedLeCam",
]
LIKELIHOOD_MODULES = {
    "LeCamSharpGaussianTV", "LeCamSharpGaussianProfile",
    "LeCamLikelihood", "LeCamUniformLikelihood", "LeCamBridgeScore", "ConservedLeCamBridgeScore",
    "LeCamGaussianLikelihood",
    "LeCamScoreCorrection", "LeCamLipschitzDiscretization", "LeCamPathReconstruction",
    "LeCamMeasureEventError", "LeCamPathRandomization",
    "LeCamGaussianPathDiscretization", "LeCamGaussianGridRandomization",
    "LeCamDirichletEnergy", "LeCamSpectralEnergy", "LeCamGaussianEnergyAffinity",
    "LeCamCylinderExtension", "LeCamGaussianRealization", "LeCamFiniteGaussianShift",
    "LeCamGaussianSequenceEnergy", "LeCamEventProduct", "LeCamGaussianSequenceKernel",
    "LeCamCosecantRemainder", "LeCamDiscreteGaussianAssembly", "LeCamCosecantSpectralSchedule",
}
BLOCK_MODULES = {
    "LeCamSharpContinuumEnergy", "LeCamSharpZigzag", "LeCamSharpContinuumMinimax",
    "LeCamBalancedBlockSchedule",
    "LeCamDyadicCoordinates",
    "LeCamCompatibleCoordinates",
    "LeCamContinuumCells",
    "LeCamLipschitzContinuumCoordinates",
    "LeCamDyadicGaussian",
    "LeCamEqualBlockMeans",
    "LeCamVerifiedDiagonalSchedule",
    "LeCamContinuumAssembly",
    "LeCamFiniteEventContraction",
    "LeCamTiltedSufficiency",
    "LeCamContinuumEnergy",
    "LeCamIntegralEnergyIdentification",
    "LeCamBinaryContinuum",
    "LeCamSiteRefinement",
    "LeCamSiteScoreDiscretization",
    "LeCamFullContinuum",
    "LeCamArbitrarySampleDesign", "LeCamThresholdObstruction",
    "LeCamPracticalLikelihood", "LeCamPracticalAssembly",

    "LeCamFiniteScoreStability", "LeCamConservedScoreDiscretization", "LeCamBridgeWhitening", "LeCamWhitenedScoreEnergy", "LeCamWhitenedBlockAssembly", "LeCamFiniteMeasureStability", "LeCamScoreGaussianAssembly", "LeCamWhitenedSequenceAssembly",
    "LeCamTiltedConditioning", "LeCamBernoulliChord", "LeCamFourierCoefficient", "LeCamBinomialFourier", "LeCamTiltVariance", "LeCamUniformConservedMoments",
    "LeCamStirlingBound", "LeCamBlockLocalLimit", "LeCamConditionedLocalLimit",
    "LeCamJitterKernel", "LeCamBlockCounting", "LeCamBlockReconstruction",
    "LeCamConservedBlockKernel", "LeCamJitterDensity", "CertifiedBlockLocalLimit",
    "LeCamGaussianBridgeAlgebra", "LeCamGaussianBridgeCoordinates", "LeCamGaussianProductDensity",
    "LeCamGaussianBridgeDensity", "LeCamGaussianBridgeLaw", "LeCamGaussianBlockProfile",
    "LeCamGaussianBridgeTails", "LeCamGaussianTailTransfer", "LeCamJitterGaussianGlobal",
    "LeCamEnergyWindowRounding",
    "LeCamCountLocalBound",
    "LeCamEnergyWindowEstimate",
    "LeCamConservedExponentialMoments",
    "LeCamUniformCountTilts",
    "LeCamNormalizedCountTilts",
    "LeCamConditioningPenalty",
    "LeCamGaussianExponentialTilts",
    "LeCamTiltedEnergyWindow",
    "LeCamJitterTailTransfer",
    "LeCamTiltedDensityAssembly",
    "LeCamUniformTiltedGlobal",
    "LeCamTiltWindowRate",
    "LeCamGrowingTiltWindow",
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main() -> None:
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    revision = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
    default_dep = ROOT / ".lake/packages/mathlib"
    parser = argparse.ArgumentParser(__doc__)
    parser.add_argument("--dependency-root", type=Path, default=default_dep)
    parser.add_argument("--lean", type=Path)
    parser.add_argument("--reuse-verified", action="store_true",
                        help="Reuse previously audited modules only when source and all local import hashes match; always rerun the public axiom audit.")
    args = parser.parse_args()
    dependency = args.dependency_root.resolve()
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    if (dependency / "lean-toolchain").read_text().strip() != toolchain:
        parser.error("The dependency's Lean toolchain differs from this project.")
    lean = args.lean or Path.home() / ".elan/toolchains" / toolchain.replace("/", "--").replace(":", "---") / "bin/lean"
    if not lean.is_file():
        parser.error("Lean executable not found; supply --lean.")
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    if toolchain.split(":v")[-1] not in version:
        parser.error("The supplied Lean executable does not match lean-toolchain.")
    # A source archive has no .git. Record that distinction instead of asserting
    # that a directory name independently authenticates the mathlib revision.
    actual_revision = None
    if (dependency / ".git").exists():
        actual_revision = subprocess.check_output(
            ["git", "-C", str(dependency), "rev-parse", "HEAD"], text=True).strip()
        if actual_revision != revision:
            parser.error("The dependency's Git revision differs from lake-manifest.json.")
    subprocess.run([sys.executable, str(ROOT / "scripts/prepare_lecam_dependencies.py"),
                    "--dependency-root", str(dependency),
                    "Mathlib.Probability.Distributions.Gaussian.Real",
                    "Mathlib.Probability.Independence.InfinitePi",
                    "Mathlib.MeasureTheory.Measure.MeasuredSets",
                    "Mathlib.Probability.Distributions.Gaussian.Multivariate",
                    "Mathlib.Analysis.SpecialFunctions.Stirling",
                    "Mathlib.Analysis.Complex.ExponentialBounds",
                    "Mathlib.Analysis.Real.Pi.Bounds",
                    "Mathlib.Analysis.SpecialFunctions.Complex.LogBounds",
                    "Mathlib.Analysis.SpecialFunctions.Integrals.Basic",
                    "Mathlib.MeasureTheory.Function.Floor",
                    "Mathlib.Probability.Distributions.Uniform",
                    "Mathlib.Probability.ProbabilityMassFunction.Integrals",
                    "Mathlib.Probability.Kernel.Composition.MapComap",
                    "Mathlib.MeasureTheory.Constructions.Pi",
                    "Mathlib.MeasureTheory.Group.Prod",
                    "Mathlib.Probability.Kernel.Disintegration.Integral",
                    "Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds",
                    "Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence"], check=True)
    overlay = ROOT / "tmp/lean-lecam/mathlib"
    build = ROOT / "tmp/lean-lecam/verified"
    (build / "OptimalQuadrature").mkdir(parents=True, exist_ok=True)
    paths = [build, overlay, dependency / ".lake/build/lib/lean"]
    paths += sorted(p / ".lake/build/lib/lean" for p in (dependency / ".lake/packages").iterdir())
    env = dict(os.environ, LEAN_PATH=":".join(map(str, paths)))
    declarations = []
    for name in MODULES:
        source = (ROOT / "OptimalQuadrature" / f"{name}.lean").read_text()
        # Check all named public definitions and theorems, not just a handpicked
        # headline list. Transitive axioms cover their proof dependencies.
        names = re.findall(
            r"^(?:@\[[^\n]*\]\s+)?(?:noncomputable\s+)?(?:def|theorem|lemma|structure|abbrev)\s+([^\s({:]+)",
            source, flags=re.MULTILINE)
        names += re.findall(
            r"^(?:noncomputable\s+)?instance\s+([A-Za-z_][A-Za-z0-9_'.]*)", source,
            flags=re.MULTILINE)
        namespace = ("LeCamBlock" if name in BLOCK_MODULES else
                     "LeCamLikelihood" if name in LIKELIHOOD_MODULES else "FiniteLeCam")
        prefix = "OptimalQuadrature."
        if name == "FiniteDiscriminantHessian":
            prefix += "FiniteDiscriminantHessian."
        elif name in {"LeCamFractionalRenormalization", "LeCamBernoulliLogJet"}:
            prefix += "LeCamRenormalization."
        elif name != "OperatorCore":
            prefix += namespace + "."
        declarations += [prefix + d for d in names]
    audit = ROOT / "OptimalQuadrature/CertifiedLeCamAudit.lean"
    audit.write_text("import OptimalQuadrature.CertifiedLeCam\n\n"
                     "-- Generated by scripts/check_certified_lecam.py.\n"
                     + "".join(f"#print axioms {d}\n" for d in declarations))
    reusable = set()
    if args.reuse_verified:
        previous_path = ROOT / "OptimalQuadrature/CertifiedLeCamVerification.json"
        previous = json.loads(previous_path.read_text()) if previous_path.exists() else {}
        if (previous.get("lean_version") == version
                and previous.get("project_mathlib_revision") == revision
                and previous.get("dependency_root") == str(dependency)
                and previous.get("warnings") == 0
                and set(previous.get("axioms", [])) <= ALLOWED_AXIOMS):
            old_hashes = previous.get("source_sha256", {})
            for name in MODULES:
                source_path = ROOT / "OptimalQuadrature" / f"{name}.lean"
                source = source_path.read_text()
                same_hash = old_hashes.get(str(source_path.relative_to(ROOT))) == hashlib.sha256(source_path.read_bytes()).hexdigest()
                local_imports = re.findall(r"^import OptimalQuadrature\.([A-Za-z0-9_]+)\s*$", source, re.MULTILINE)
                if (same_hash and all(dep in reusable for dep in local_imports)
                        and (build / "OptimalQuadrature" / f"{name}.olean").is_file()):
                    reusable.add(name)
    logs = []
    for name in MODULES + ["CertifiedLeCamAudit"]:
        if name in reusable:
            print(f"Reusing hash-verified {name}", flush=True)
            logs.append(f"# {name}\nReused prior audited source and unchanged local dependency graph.\n")
            continue
        print(f"Checking {name}", flush=True)
        result = subprocess.run(
            [str(lean), "-o", str(build / "OptimalQuadrature" / f"{name}.olean"),
             str(ROOT / "OptimalQuadrature" / f"{name}.lean")],
            cwd=ROOT, env=env, capture_output=True, text=True, timeout=180)
        output = result.stdout + result.stderr
        logs.append(f"# {name}\n{output}")
        (ROOT / "OptimalQuadrature/CertifiedLeCamBuild.txt").write_text("\n".join(logs))
        if result.returncode:
            print(output)
            raise SystemExit(result.returncode)
        if "warning:" in output:
            print(output)
            raise SystemExit("Unexpected compiler warning; inspect the build log.")
        if name == "CertifiedLeCamAudit":
            (ROOT / "OptimalQuadrature/CertifiedLeCamAudit.txt").write_text(output)
            found = {}
            for decl, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output):
                found[decl] = {a.strip() for a in axioms.split(",") if a.strip()}
            for decl in re.findall(r"'([^']+)' does not depend on any axioms", output):
                found[decl] = set()
            if set(found) != set(declarations):
                raise SystemExit("The axiom audit did not cover every requested declaration.")
            unexpected = set().union(*found.values()) - ALLOWED_AXIOMS
            if unexpected:
                raise SystemExit(f"Unexpected axioms: {sorted(unexpected)}")
    files = [ROOT / "OptimalQuadrature" / f"{name}.lean" for name in MODULES + ["CertifiedLeCamAudit"]]
    report = {
        "status": "checked_uniform_fine_site_conserved_binary_to_fixed_continuum_Gaussian_equivalence_on_certified_balanced_diagonal_schedule",
        "checked_at_utc": datetime.now(timezone.utc).isoformat(),
        "lean_version": version,
        "project_mathlib_revision": revision,
        "dependency_root": str(dependency),
        "dependency_git_revision_independently_checked": actual_revision,
        "dependency_note": "Prepared source-archive cache when Git revision is null; matching toolchain checked.",
        "source_modules": len(MODULES),
        "reused_audited_modules": len(reusable),
        "audited_public_declarations": len(declarations),
        "axioms": sorted(set().union(*found.values())),
        "warnings": 0,
        "mathlib_overlay": str(overlay),
        "locally_built_mathlib_source_sha256": {
            str(p.relative_to(overlay).with_suffix(".lean")): hashlib.sha256(
                (dependency / p.relative_to(overlay).with_suffix(".lean")).read_bytes()).hexdigest()
            for p in sorted((overlay / "Mathlib").rglob("*.olean")) if not p.is_symlink()
        },
        "source_sha256": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in files},
        "open_obligations": [
            "Requested extension: all-N continuum comparison for nearly equal blocks and K=floor(N/2), including Gaussian mean transport and all-N local-limit schedule",
            "Requested extension: uniform full continuum radius-1, 5-percent sample-size threshold. The old bound requires more than 10^21 blocks; new pointwise partition certificates and central-normalizer cancellation do not yet supply a uniform full-continuum threshold"
        ],
        "threshold_audit": {
            "radius": 1,
            "event_error": "1/20",
            "lean_obstruction": "five_percent_budget_requires_sextillion_blocks",
            "exact_rational_report": "OptimalQuadrature/LeCamThresholdAudit.json",
            "practical_threshold_certified": False,
            "pointwise_likelihood_report": "OptimalQuadrature/LeCamPracticalLikelihoodAudit.json",
            "pointwise_interval_evaluator_lean_verified": False,
            "all_sample_sizes_continuum_equivalence_proved": False
        },
        "scope": [
            "One fixed bounded Lipschitz score ball on [0,1]",
            "Actual fine-grid conserved binary exponential experiment, occupied fraction 1/2",
            "Verified existential diagonal design: 2^j equal blocks of 2(k_j+1)^8 sites",
            "One fixed infinite Gaussian sequence with integral dyadic coordinates and deleted constant mode",
            "Exact centered L2 energy identification and sharp uniform 1/12 tail-energy bound",
            "Exact all-event Gaussian TV formula and sharp worst-case noise-fill reconstruction error",
            "Minimax over all Markov reconstruction kernels: M*error tends to R/sqrt(24*pi) for M=2^j",
            "Two explicit parameter-independent Markov kernels with a proved uniform error tending to zero"
        ],
        "not_claimed": [
            "All sample sizes or arbitrary conserved fractions",
            "A practical computable sample-size threshold or sharp convergence rate",
            "Uniformity on an unrestricted L2 ball",
            "A random continuous-path observation model"
        ],
    }
    (ROOT / "OptimalQuadrature/CertifiedLeCamVerification.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"PASS: {len(MODULES)} source modules; {len(declarations)} public declarations audited; no extra axioms.")


if __name__ == "__main__":
    main()

import OptimalQuadrature.LeCamUniformLikelihood
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The Gaussian side of the likelihood estimate: moment assumptions are
derived from the actual Gaussian law and a variance bound, not postulated. -/
namespace OptimalQuadrature.LeCamLikelihood
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem centeredExpScore_of_gaussianLaw (T : Ω → ℝ) (v : ℝ≥0) (V : ℝ)
    (hLaw : μ.map T=gaussianReal 0 v) (hv : (v : ℝ) ≤ V) :
    CenteredExpScore μ T (Real.exp (2*V)) := by
  have hTm : AEMeasurable T μ := aemeasurable_of_map_neZero (by rw [hLaw]; infer_instance)
  have hId : Integrable (fun x : ℝ => x) (μ.map T) := by
    rw [hLaw]
    exact (memLp_one_iff_integrable.mp (by simpa using memLp_id_gaussianReal (μ := (0 : ℝ)) (v := v) 1))
  have hExp : Integrable (fun x : ℝ => Real.exp (2*x)) (μ.map T) := by
    rw [hLaw]
    exact integrable_exp_mul_gaussianReal 2
  refine ⟨?_,?_,?_,?_⟩
  · simpa using hId.comp_aemeasurable hTm
  · have hi := integral_map hTm (show AEStronglyMeasurable (fun x : ℝ => x) (μ.map T) from by fun_prop)
    rw [hLaw,integral_id_gaussianReal] at hi
    exact hi.symm
  · simpa using hExp.comp_aemeasurable hTm
  · have hm := mgf_gaussianReal hLaw 2
    simp only [mgf] at hm
    rw [hm]
    apply Real.exp_le_exp.mpr
    nlinarith

theorem gaussian_normalizer (T : Ω → ℝ) (v : ℝ≥0)
    (hLaw : μ.map T=gaussianReal 0 v) : normalizer μ T=Real.exp ((v : ℝ)/2) := by
  have hm := mgf_gaussianReal hLaw 1
  simpa [normalizer,mgf] using hm

theorem gaussian_likelihood (T : Ω → ℝ) (v : ℝ≥0)
    (hLaw : μ.map T=gaussianReal 0 v) (ω : Ω) :
    likelihood μ T ω = Real.exp (T ω-(v : ℝ)/2) := by
  rw [likelihood,gaussian_normalizer T v hLaw,Real.exp_sub]

/-- The Gaussian moment budget is now discharged: only the non-Gaussian
score moment bound and the actual score coupling error remain as inputs. -/
theorem likelihoodError_le_against_gaussian [IsProbabilityMeasure μ]
    (S T : Ω → ℝ) (v : ℝ≥0) (V r : ℝ)
    (hLaw : μ.map T=gaussianReal 0 v) (hv : (v : ℝ) ≤ V)
    (hS : CenteredExpScore μ S (Real.exp (2*V))) (hr : 0 < r)
    (hInt : Integrable (fun ω => (S ω-T ω)^2) μ)
    (hL2 : (∫ ω, (S ω-T ω)^2 ∂μ) ≤ r^2) :
    likelihoodError μ S T ≤ 2*Real.exp V*r := by
  have h := likelihoodError_le_of_score_l2 hS (centeredExpScore_of_gaussianLaw T v V hLaw hv)
    hr hInt hL2
  simpa only [← exp_sq,Real.sqrt_sq_eq_abs,Real.abs_exp] using h

/-- A concrete Gaussian experiment, not a formal moment-assumption interface. -/
theorem centeredExpScore_gaussian_id (v : ℝ≥0) :
    CenteredExpScore (gaussianReal 0 v) (fun x : ℝ => x) (Real.exp (2*(v : ℝ))) :=
  centeredExpScore_of_gaussianLaw (fun x : ℝ => x) v (v : ℝ) (by simp) le_rfl

/-- Uniform Gaussian score laws discharge the entire Gaussian-side moment
hypothesis in the existing uniform convergence engine. -/
theorem uniform_likelihood_tendsto_zero_against_gaussian
    {Θ : Type*} {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    (μn : ∀ n, Measure (Ωn n)) [∀ n, IsProbabilityMeasure (μn n)]
    (S T : ∀ n, Θ → Ωn n → ℝ) (v : ℕ → Θ → ℝ≥0) (V : ℝ) (r : ℕ → ℝ)
    (hLaw : ∀ n θ, (μn n).map (T n θ)=gaussianReal 0 (v n θ))
    (hv : ∀ n θ, (v n θ : ℝ) ≤ V)
    (hS : ∀ n θ, CenteredExpScore (μn n) (S n θ) (Real.exp (2*V)))
    (hr : ∀ n, 0 < r n)
    (hInt : ∀ n θ, Integrable (fun ω => (S n θ ω-T n θ ω)^2) (μn n))
    (hL2 : ∀ n θ, (∫ ω, (S n θ ω-T n θ ω)^2 ∂μn n) ≤ (r n)^2)
    (hlim : Filter.Tendsto r Filter.atTop (nhds 0)) :
    (∀ n θ, likelihoodError (μn n) (S n θ) (T n θ) ≤ 2*Real.exp V*r n) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ θ : Θ,
      likelihoodError (μn n) (S n θ) (T n θ) < ε) := by
  have h : UniformScoreCoupling μn S T (Real.exp (2*V)) r :=
    ⟨hS,fun n θ => centeredExpScore_of_gaussianLaw _ _ V (hLaw n θ) (hv n θ),hr,hInt,hL2⟩
  exact ⟨fun n θ => likelihoodError_le_against_gaussian _ _ _ V _
    (hLaw n θ) (hv n θ) (hS n θ) (hr n) (hInt n θ) (hL2 n θ),
    h.uniform_likelihood_tendsto_zero hlim⟩

end
end OptimalQuadrature.LeCamLikelihood

import OptimalQuadrature.LeCamJitterKernel
import OptimalQuadrature.ConservedLeCamExperiment
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! Explicit uniform-fiber reconstruction as a genuine measure-theoretic
Markov kernel, connected to the existing finite exact sufficiency theorem. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Convert a checked finite probability table to an actual PMF. -/
def lawPMF (P : FiniteLeCam.Law X) : PMF X :=
  PMF.ofFintype (fun x => ENNReal.ofReal (P.mass x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => P.nonneg x), P.total]
    simp)

variable [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

def lawMeasure (P : FiniteLeCam.Law X) : Measure X := (lawPMF P).toMeasure

instance lawMeasure_probability (P : FiniteLeCam.Law X) : IsProbabilityMeasure (lawMeasure P) :=
  inferInstanceAs (IsProbabilityMeasure (lawPMF P).toMeasure)

lemma lawMeasure_singleton (P : FiniteLeCam.Law X) (x : X) :
    lawMeasure P {x} = ENNReal.ofReal (P.mass x) :=
  PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)

def tableKernel (K : FiniteLeCam.Kernel X Y) : Kernel X Y where
  toFun x := lawMeasure (K.row x)
  measurable' := measurable_of_countable _

instance tableKernel_markov (K : FiniteLeCam.Kernel X Y) : IsMarkovKernel (tableKernel K) :=
  ⟨fun _ => lawMeasure_probability _⟩

/-- The same uniform reconstruction kernel is used for every parameter. -/
def fiberReconstruction (f : X → Y) (hf : Function.Surjective f) : Kernel Y X :=
  tableKernel (FiniteLeCam.Kernel.uniformFiber f hf)

instance fiberReconstruction_markov (f : X → Y) (hf : Function.Surjective f) :
    IsMarkovKernel (fiberReconstruction f hf) := tableKernel_markov _

/-- Explicit row probabilities: zero off the fiber, uniform on the fiber. -/
theorem fiberReconstruction_singleton [DecidableEq Y] (f : X → Y) (hf : Function.Surjective f)
    (y : Y) (x : X) :
    fiberReconstruction f hf y {x} = ENNReal.ofReal
      (if f x=y then 1/(FiniteLeCam.fiberCount f y:ℝ) else 0) := by
  classical
  simp only [fiberReconstruction, tableKernel, Kernel.coe_mk, lawMeasure_singleton,
    FiniteLeCam.Kernel.uniformFiber]
  by_cases h : f x=y <;> simp [h]

/-- Finite-table and measure-theoretic randomization agree. -/
theorem tableKernel_apply (K : FiniteLeCam.Kernel X Y) (P : FiniteLeCam.Law X) :
    (lawMeasure P).bind (tableKernel K) = lawMeasure (K.apply P) := by
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.bind_apply (measurableSet_singleton y) (Kernel.measurable _).aemeasurable]
  simp only [tableKernel, Kernel.coe_mk, lawMeasure_singleton]
  rw [lintegral_fintype]
  simp only [lawMeasure_singleton]
  simp_rw [mul_comm]
  change (∑ x, ENNReal.ofReal (P.mass x) * ENNReal.ofReal ((K.row x).mass y)) = _
  simp_rw [← ENNReal.ofReal_mul (P.nonneg _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (P.nonneg x) ((K.row x).nonneg y))]
  rfl

/-- Reconstruction is exact for every law constant on the count fibers. -/
theorem fiberReconstruction_exact (f : X → Y) (hf : Function.Surjective f)
    (P : FiniteLeCam.Law X)
    (hP : ∀ x x', f x=f x' → P.mass x=P.mass x') :
    (lawMeasure ((FiniteLeCam.Kernel.deterministic f).apply P)).bind
      (fiberReconstruction f hf) = lawMeasure P := by
  rw [fiberReconstruction, tableKernel_apply, FiniteLeCam.uniformFiber_reconstruct f hf P hP]

/-- In particular every block-score exponential tilt is reconstructed exactly. -/
theorem blockScore_reconstruction [Nonempty X]
    (f : X → Y) (hf : Function.Surjective f) (score : Y → ℝ) :
    (lawMeasure ((FiniteLeCam.Kernel.deterministic f).apply
      (FiniteLeCam.exponentialLaw (score ∘ f)))).bind (fiberReconstruction f hf) =
      lawMeasure (FiniteLeCam.exponentialLaw (score ∘ f)) :=
  fiberReconstruction_exact f hf _ (FiniteLeCam.exponentialLaw_constant_on_fibers f score)

/-- Explicit reverse continuous-to-configuration kernel: round, check
feasibility, then choose uniformly among configurations with those counts. -/
def blockReconstruction {ι : Type*} [Fintype ι]
    (e : Y → (ι → ℤ)) (y₀ : Y) (f : X → Y) (hf : Function.Surjective f) :
    Kernel (ι → ℝ) X := fiberReconstruction f hf ∘ₖ decodedRounding e y₀

instance blockReconstruction_markov {ι : Type*} [Fintype ι]
    (e : Y → (ι → ℤ)) (y₀ : Y) (f : X → Y) (hf : Function.Surjective f) :
    IsMarkovKernel (blockReconstruction e y₀ f hf) :=
  inferInstanceAs (IsMarkovKernel (_ ∘ₖ _))

omit [MeasurableSingletonClass X] in
theorem blockReconstruction_jitter {ι : Type*} [Fintype ι]
    (e : Y → (ι → ℤ)) (he : Function.Injective e) (y₀ : Y)
    (f : X → Y) (hf : Function.Surjective f) :
    blockReconstruction e y₀ f hf ∘ₖ encodedJitter e = fiberReconstruction f hf :=
  reconstruction_roundtrip e he y₀ (fiberReconstruction f hf)

end
end OptimalQuadrature.LeCamBlock

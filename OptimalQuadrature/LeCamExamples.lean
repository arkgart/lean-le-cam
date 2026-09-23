import OptimalQuadrature.ConservedLeCamExperiment
import OptimalQuadrature.LeCamExclusion

/-! An actual heterogeneous exponential family whose arbitrary mixtures cannot
explain a biased ancillary coordinate. This is an algebraic population-law
exclusion; sampling confidence bounds are a separate statistical input. -/
namespace OptimalQuadrature.FiniteLeCam
open scoped BigOperators
open MeasureTheory
noncomputable section

def ancillaryTest (x : Fin 2 × Fin 2) : ℝ := (x.2 : ℝ)

theorem ancillaryTest_nonneg (x : Fin 2 × Fin 2) : 0 ≤ ancillaryTest x := by
  unfold ancillaryTest
  positivity

theorem ancillaryTest_le_one (x : Fin 2 × Fin 2) : ancillaryTest x ≤ 1 := by
  unfold ancillaryTest
  exact_mod_cast (show (x.2 : ℕ) ≤ 1 by omega)

theorem fourState_ancillary_mean (θ : ℝ) :
    mean (fourStateExperiment θ) ancillaryTest = 1/2 := by
  simp [mean, fourStateExperiment, exponentialLaw, partition, ancillaryTest,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  have he := Real.exp_pos θ
  field_simp

/-- Even a continuous mixing distribution over the signal parameter cannot
alter the fair ancillary coordinate. -/
theorem fourState_mixture_ancillary_mean (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hP : ∀ x, Integrable (fun θ => (fourStateExperiment θ).mass x) μ) :
    mean (mixture μ fourStateExperiment hP) ancillaryTest = 1/2 := by
  rw [mean_mixture]
  simp_rw [fourState_ancillary_mean]
  simp

/-- A concrete strict margin, including a 1/8 observational-error allowance:
a reported mean 3/4 cannot belong to any mixture in this model. -/
theorem fourState_exclusion_with_error (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hP : ∀ x, Integrable (fun θ => (fourStateExperiment θ).mass x) μ)
    (observed : Law (Fin 2 × Fin 2))
    (hobs : |mean observed ancillaryTest-3/4| ≤ 1/8) :
    observed ≠ mixture μ fourStateExperiment hP := by
  intro heq
  rw [heq, fourState_mixture_ancillary_mean μ hP] at hobs
  norm_num at hobs

end
end OptimalQuadrature.FiniteLeCam

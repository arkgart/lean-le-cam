import OptimalQuadrature.LeCamMixture

/-! Transfer a uniformly certified separating test through one randomization,
then exclude every admissible latent mixing probability measure. -/
namespace OptimalQuadrature.FiniteLeCam
open scoped BigOperators
open MeasureTheory
noncomputable section
variable {X Y Θ : Type*} [Fintype X] [Fintype Y] [MeasurableSpace Θ]

theorem mean_mixture (μ : Measure Θ) [IsProbabilityMeasure μ]
    (P : Experiment Θ X) (hP : ∀ x, Integrable (fun θ => (P θ).mass x) μ)
    (f : X → ℝ) : mean (mixture μ P hP) f = ∫ θ, mean (P θ) f ∂μ := by
  unfold mean mixture
  rw [integral_finset_sum _ (fun x _ => (hP x).mul_const _)]
  simp_rw [integral_mul_const]

theorem mean_mixture_le (μ : Measure Θ) [IsProbabilityMeasure μ]
    (P : Experiment Θ X) (hP : ∀ x, Integrable (fun θ => (P θ).mass x) μ)
    (f : X → ℝ) (B : ℝ) (hB : ∀ θ, mean (P θ) f ≤ B) :
    mean (mixture μ P hP) f ≤ B := by
  rw [mean_mixture]
  calc
    _ ≤ ∫ _θ, B ∂μ := integral_mono
      (integrable_finset_sum _ (fun x _ => (hP x).mul_const _)) (integrable_const _) hB
    _ = B := by simp

theorem Randomization.mixture_test_upper (μ : Measure Θ) [IsProbabilityMeasure μ]
    {P : Experiment Θ X} {Q : Experiment Θ Y} {ε : ℝ} (A : Randomization P Q ε)
    (hP : ∀ x, Integrable (fun θ => (P θ).mass x) μ)
    (hQ : ∀ y, Integrable (fun θ => (Q θ).mass y) μ)
    (f : Y → ℝ) (hf0 : ∀ y, 0 ≤ f y) (hf1 : ∀ y, f y ≤ 1)
    (B : ℝ) (hB : ∀ θ, mean (Q θ) f ≤ B) :
    mean (mixture μ P hP) (fun x => mean (A.kernel.row x) f) ≤ B+ε := by
  rw [← mean_kernel]
  have ht := (mean_sub_le_tv (A.kernel.apply (mixture μ P hP)) (mixture μ Q hQ)
    f hf0 hf1).trans (A.mixture_bound μ hP hQ)
  have hm := mean_mixture_le μ Q hQ f B hB
  have := (abs_le.mp ht).2
  linarith

/-- Numerical component error, randomization error, and observational error
appear separately in a strict, auditable exclusion margin. -/
theorem Randomization.excludes_mixture (μ : Measure Θ) [IsProbabilityMeasure μ]
    {P : Experiment Θ X} {Q : Experiment Θ Y} {ε : ℝ} (A : Randomization P Q ε)
    (hP : ∀ x, Integrable (fun θ => (P θ).mass x) μ)
    (hQ : ∀ y, Integrable (fun θ => (Q θ).mass y) μ)
    (f : Y → ℝ) (hf0 : ∀ y, 0 ≤ f y) (hf1 : ∀ y, f y ≤ 1)
    (componentApprox : Θ → ℝ) (B η : ℝ)
    (hnum : ∀ θ, |mean (Q θ) f-componentApprox θ| ≤ η)
    (hB : ∀ θ, componentApprox θ ≤ B)
    (observed : Law X) (value obsError : ℝ)
    (hobs : |mean observed (fun x => mean (A.kernel.row x) f)-value| ≤ obsError)
    (gap : B+η+ε < value-obsError) : observed ≠ mixture μ P hP := by
  intro heq
  have hcomp (θ : Θ) : mean (Q θ) f ≤ B+η := by
    have hn := (abs_le.mp (hnum θ)).2
    linarith [hB θ]
  have hu := A.mixture_test_upper μ hP hQ f hf0 hf1 (B+η) hcomp
  have hl := (abs_le.mp hobs).1
  rw [heq] at hl
  linarith

end
end OptimalQuadrature.FiniteLeCam

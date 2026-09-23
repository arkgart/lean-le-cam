import OptimalQuadrature.FiniteLeCam

/-! Uniform comparison survives arbitrary probability mixing over the parameters. -/
namespace OptimalQuadrature.FiniteLeCam
open scoped BigOperators
open MeasureTheory
noncomputable section
variable {X Y Θ : Type*} [Fintype X] [Fintype Y] [MeasurableSpace Θ]

/-- Coordinate integrability is explicit; the mixing space need not be finite. -/
def mixture (μ : Measure Θ) [IsProbabilityMeasure μ] (P : Experiment Θ X)
    (hP : ∀ x, Integrable (fun θ => (P θ).mass x) μ) : Law X where
  mass x := ∫ θ, (P θ).mass x ∂μ
  nonneg x := integral_nonneg fun θ => (P θ).nonneg x
  total := by
    rw [← integral_finset_sum _ (fun x _ => hP x)]
    simp_rw [Law.total]
    simp

theorem kernel_integrable (μ : Measure Θ) (P : Experiment Θ X)
    (hP : ∀ x, Integrable (fun θ => (P θ).mass x) μ) (K : Kernel X Y) (y : Y) :
    Integrable (fun θ => (K.apply (P θ)).mass y) μ := by
  exact integrable_finset_sum _ fun x _ => (hP x).mul_const _

theorem kernel_mixture (μ : Measure Θ) [IsProbabilityMeasure μ]
    (P : Experiment Θ X) (hP : ∀ x, Integrable (fun θ => (P θ).mass x) μ)
    (K : Kernel X Y) :
    K.apply (mixture μ P hP) =
      mixture μ (fun θ => K.apply (P θ)) (kernel_integrable μ P hP K) := by
  ext y
  simp only [Kernel.apply, mixture]
  rw [integral_finset_sum _ (fun x _ => (hP x).mul_const _)]
  simp_rw [integral_mul_const]

theorem mixture_tv_bound (μ : Measure Θ) [IsProbabilityMeasure μ]
    (P Q : Experiment Θ X)
    (hP : ∀ x, Integrable (fun θ => (P θ).mass x) μ)
    (hQ : ∀ x, Integrable (fun θ => (Q θ).mass x) μ)
    (ε : ℝ) (h : ∀ θ, tv (P θ) (Q θ) ≤ ε) :
    tv (mixture μ P hP) (mixture μ Q hQ) ≤ ε := by
  have hi (x : X) := ((hP x).sub (hQ x)).abs
  have hb : ∑ x, |(mixture μ P hP).mass x-(mixture μ Q hQ).mass x| ≤ 2*ε := calc
    _ = ∑ x, |∫ θ, ((P θ).mass x-(Q θ).mass x) ∂μ| := by
      simp only [mixture, integral_sub (hP _) (hQ _)]
    _ ≤ ∑ x, ∫ θ, |(P θ).mass x-(Q θ).mass x| ∂μ :=
      Finset.sum_le_sum fun x _ => abs_integral_le_integral_abs
    _ = ∫ θ, ∑ x, |(P θ).mass x-(Q θ).mass x| ∂μ :=
      (integral_finset_sum _ (fun x _ => hi x)).symm
    _ ≤ ∫ _θ, 2*ε ∂μ := by
      apply integral_mono (integrable_finset_sum _ (fun x _ => hi x)) (integrable_const _)
      intro θ
      have hθ := h θ
      unfold tv at hθ
      change (∑ x, |(P θ).mass x-(Q θ).mass x|) ≤ 2*ε
      linarith
    _ = 2*ε := by simp
  unfold tv
  linarith

theorem Randomization.mixture_bound (μ : Measure Θ) [IsProbabilityMeasure μ]
    {P : Experiment Θ X} {Q : Experiment Θ Y} {ε : ℝ}
    (A : Randomization P Q ε)
    (hP : ∀ x, Integrable (fun θ => (P θ).mass x) μ)
    (hQ : ∀ y, Integrable (fun θ => (Q θ).mass y) μ) :
    tv (A.kernel.apply (mixture μ P hP)) (mixture μ Q hQ) ≤ ε := by
  rw [kernel_mixture]
  exact mixture_tv_bound μ _ Q (kernel_integrable μ P hP A.kernel) hQ ε A.bound

/-- The same parameter-independent kernels work for every mixing measure. -/
theorem Equivalence.mixture_bounds (μ : Measure Θ) [IsProbabilityMeasure μ]
    {P : Experiment Θ X} {Q : Experiment Θ Y} {ε : ℝ}
    (E : Equivalence P Q ε)
    (hP : ∀ x, Integrable (fun θ => (P θ).mass x) μ)
    (hQ : ∀ y, Integrable (fun θ => (Q θ).mass y) μ) :
    tv (E.forward.kernel.apply (mixture μ P hP)) (mixture μ Q hQ) ≤ ε ∧
    tv (E.backward.kernel.apply (mixture μ Q hQ)) (mixture μ P hP) ≤ ε :=
  ⟨E.forward.mixture_bound μ hP hQ, E.backward.mixture_bound μ hQ hP⟩

end
end OptimalQuadrature.FiniteLeCam

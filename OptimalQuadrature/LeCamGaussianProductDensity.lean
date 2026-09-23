import OptimalQuadrature.LeCamGaussianBridgeCoordinates
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Finite Gaussian products as explicit Lebesgue densities. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

set_option backward.isDefEq.respectTransparency false in
theorem lintegral_fin_prod {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ∫⁻ x : ℝ × (Fin n → ℝ), f 0 x.1 * ∏ i, f i.succ (x.2 i)
          ∂(μ 0).prod (Measure.pi (fun i => μ i.succ)) := by
        rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm.measurableEmbedding]
        simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
          Fin.zero_succAbove, cast_eq, Fin.cons_zero]
      _ = (∫⁻ x, f 0 x ∂μ 0) * ∏ i : Fin n, ∫⁻ x, f i.succ x ∂μ i.succ := by
        rw [lintegral_prod_mul (hf 0).aemeasurable
          (by fun_prop : Measurable (fun x : Fin n → ℝ => ∏ i, f i.succ (x i))).aemeasurable,
          ih _ _ (fun i => hf i.succ)]
      _ = _ := by rw [Fin.prod_univ_succ]

/-- Finite products of normalized one-dimensional densities have the expected density. -/
theorem pi_withDensity_fin {n : ℕ} (f : Fin n → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) [∀ i, SigmaFinite (volume.withDensity (f i))] :
    Measure.pi (fun i => volume.withDensity (f i)) =
      (volume : Measure (Fin n → ℝ)).withDensity (fun x => ∏ i, f i (x i)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ x in Set.pi univ s, ∏ i, f i (x i) ∂Measure.pi (fun _ => volume)) = _
  rw [Measure.restrict_pi_pi]
  rw [lintegral_fin_prod _ f hf]
  congr 1
  funext i
  exact (withDensity_apply (f i) (hs i)).symm

end
end OptimalQuadrature.LeCamBlock

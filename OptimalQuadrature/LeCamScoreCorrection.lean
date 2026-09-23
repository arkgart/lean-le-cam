import OptimalQuadrature.LeCamUniformLikelihood

/-! Normalized likelihoods ignore deterministic score corrections. A correction
must reduce the random residual to improve an experiment comparison. -/
namespace OptimalQuadrature.LeCamLikelihood
open MeasureTheory Real
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

theorem normalizer_add_const (S : Ω → ℝ) (c : ℝ) :
    normalizer μ (fun ω => S ω+c)=normalizer μ S*exp c := by
  unfold normalizer
  simp_rw [exp_add]
  exact integral_mul_const _ _

/-- A parameter-dependent scalar shift cancels exactly upon normalization. -/
theorem likelihood_add_const (S : Ω → ℝ) (c : ℝ) :
    likelihood μ (fun ω => S ω+c)=likelihood μ S := by
  funext ω
  simp only [likelihood,normalizer_add_const,exp_add]
  exact mul_div_mul_right _ _ (exp_ne_zero c)

theorem likelihoodError_add_constants (S T : Ω → ℝ) (c d : ℝ) :
    likelihoodError μ (fun ω => S ω+c) (fun ω => T ω+d)=likelihoodError μ S T := by
  unfold likelihoodError
  rw [likelihood_add_const,likelihood_add_const]

/-- Borrow a score `T`, compute a random correction `C`, and repay the exact
remaining score defect. The identity does not assume this defect is small. -/
def scoreDebt (S T C : Ω → ℝ) (ω : Ω) : ℝ := S ω-(T ω+C ω)

omit [MeasurableSpace Ω] in
theorem score_repayment (S T C : Ω → ℝ) (ω : Ω) :
    S ω=T ω+C ω+scoreDebt S T C ω := by unfold scoreDebt; ring

/-- A score correction is useful when its remaining random debt is small in
mean square. A deterministic offset may be retained without affecting error. -/
theorem corrected_likelihood_bound [IsProbabilityMeasure μ]
    (S T C : Ω → ℝ) (c M r : ℝ)
    (hS : CenteredExpScore μ S M)
    (hTC : CenteredExpScore μ (fun ω => T ω+C ω) M) (hr : 0<r)
    (hInt : Integrable (fun ω => (scoreDebt S T C ω)^2) μ)
    (hdebt : (∫ ω,(scoreDebt S T C ω)^2 ∂μ)≤r^2) :
    likelihoodError μ S (fun ω => T ω+C ω+c)≤2*sqrt M*r := by
  rw [show likelihoodError μ S (fun ω => T ω+C ω+c)=
      likelihoodError μ S (fun ω => T ω+C ω) by
    unfold likelihoodError
    rw [likelihood_add_const]]
  exact likelihoodError_le_of_score_l2 hS hTC hr hInt hdebt

end
end OptimalQuadrature.LeCamLikelihood

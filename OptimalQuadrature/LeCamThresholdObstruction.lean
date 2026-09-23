import OptimalQuadrature.LeCamFullContinuum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! The current proved budget cannot yield a practical 5% threshold at radius 1.
This is an obstruction to this upper bound, not a statistical lower bound. -/
namespace OptimalQuadrature.LeCamBlock
open Real
noncomputable section

theorem unitRadiusMomentBudget :
    normalizedScoreBudget 1 (1/4)=(π/2)*exp (89/4) := by
  unfold normalizedScoreBudget
  rw [conservedMomentBudget_eq]
  have hs : sqrt (1/4:ℝ)=1/2 := by
    exact (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [hs]
  norm_num

theorem unitRadiusMomentBudget_gt_three_billion :
    (3000000000:ℝ)<normalizedScoreBudget 1 (1/4) := by
  rw [unitRadiusMomentBudget]
  have hpi : (3/2:ℝ)<π/2 := by linarith [pi_gt_three]
  have he : (27/10:ℝ)<exp 1 := by linarith [exp_one_gt_d9]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10) he.le 22
  have hx : exp (22:ℝ)=(exp 1)^22 := by simpa only [Nat.cast_ofNat,mul_one] using exp_nat_mul 1 22
  have hm : exp (22:ℝ)≤exp (89/4:ℝ) := exp_le_exp.mpr (by norm_num)
  have hlo : (27/10:ℝ)^22≤exp (89/4:ℝ) := hp.trans (hx ▸ hm)
  have hmul := mul_le_mul (show (3/2:ℝ)≤π/2 from hpi.le) hlo (by positivity) (by positivity)
  have hnum : (3000000000:ℝ)<(3/2)*(27/10)^22 := by norm_num
  exact hnum.trans_le hmul

/-- Exact coefficient of the score-replacement term at the requested radius. -/
theorem continuumScoreError_one (j : ℕ) :
    continuumScoreError 1 j=6*(normalizedScoreBudget 1 (1/4))^2/(dyadicDim j:ℝ) := by
  unfold continuumScoreError continuumTailRadius
  ring

/-- Even before paying the local-limit and Gaussian-tail errors, this bound
needs over 10^21 blocks to certify radius 1 and total variation at most 0.05. -/
theorem five_percent_budget_requires_sextillion_blocks (j : ℕ)
    (h : fullContinuumBudget 1 j≤1/20) : (10:ℝ)^21<(dyadicDim j:ℝ) := by
  have hn : (0:ℝ)<dyadicDim j := by exact_mod_cast dyadicDim_pos j
  have hc := unitRadiusMomentBudget_gt_three_billion
  have hrest : 0≤continuumAssemblyBudget 1 j := by
    unfold continuumAssemblyBudget
    exact add_nonneg (by positivity) ((continuumTailRadius_pos (by norm_num : (0:ℝ)≤1) j).le |> fun h => div_nonneg h (by norm_num))
  have hs : continuumScoreError 1 j≤1/20 := by unfold fullContinuumBudget at h; linarith
  rw [continuumScoreError_one] at hs
  have hb := (div_le_iff₀ hn).mp hs
  nlinarith [sq_nonneg (normalizedScoreBudget 1 (1/4)-3000000000)]

end
end OptimalQuadrature.LeCamBlock

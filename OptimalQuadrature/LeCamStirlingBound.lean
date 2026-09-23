import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Explicit factorial remainder used by the conditioned block local limit. -/
namespace OptimalQuadrature.LeCamBlock
open Real Filter
open scoped Topology
noncomputable section

/-- The logarithmic Stirling main term, including its Gaussian normalization. -/
def factorialMain (x : ℝ) : ℝ :=
  x * log x - x + log x / 2 + log (2 * π) / 2

def factorialError (n : ℕ) : ℝ := log (n.factorial : ℝ) - factorialMain n

lemma factorialError_eq (n : ℕ) (hn : 0 < n) :
    factorialError n = log (Stirling.stirlingSeq n) - log (sqrt π) := by
  have h : (n : ℝ) ≠ 0 := by positivity
  rw [factorialError, factorialMain, Stirling.log_stirlingSeq_formula,
    log_mul (by norm_num : (2 : ℝ) ≠ 0) h,
    log_div h (exp_ne_zero 1), log_exp,
    log_mul (by norm_num : (2 : ℝ) ≠ 0) pi_ne_zero, log_sqrt pi_pos.le]
  ring

/-- Robbins' global upper bound, obtained by telescoping mathlib's successive
log-Stirling bounds and taking the Wallis/Stirling limit. -/
theorem factorialError_bounds (n : ℕ) (hn : 0 < n) :
    0 ≤ factorialError n ∧ factorialError n ≤ 1 / (12 * (n : ℝ)) := by
  have hlim : Tendsto (fun k : ℕ => log (Stirling.stirlingSeq (k+1))) atTop
      (𝓝 (log (sqrt π))) :=
    (Real.continuousAt_log (by positivity)).tendsto.comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1))
  have hinv : Tendsto (fun k : ℕ => 1 / (12 * ((k+1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop (by norm_num))
  have hmono : Monotone (fun k : ℕ =>
      log (Stirling.stirlingSeq (k+1)) - 1 / (12 * ((k+1 : ℕ) : ℝ))) := by
    apply monotone_nat_of_le_succ
    intro k
    have h := Stirling.log_stirlingSeq_diff_le (k+1)
    have hd : 1 / (12 * ((k+1 : ℕ) : ℝ)) - 1 / (12 * ((k+1+1 : ℕ) : ℝ)) =
        1 / (12 * ((k+1 : ℕ) : ℝ) * (((k+1 : ℕ) : ℝ)+1)) := by
      push_cast
      field_simp
      ring
    push_cast at h hd ⊢
    linarith
  have hupper := hmono.ge_of_tendsto (hlim.sub hinv)
  constructor
  · exact sub_nonneg.mpr (Stirling.le_log_factorial_stirling (Nat.ne_of_gt hn))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [factorialError_eq _ (Nat.succ_pos _)]
    have := hupper k
    simp only [sub_zero] at this
    linarith

end
end OptimalQuadrature.LeCamBlock

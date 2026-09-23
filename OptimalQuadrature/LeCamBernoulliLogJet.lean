import OptimalQuadrature.LeCamFractionalRenormalization
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A concrete, branch-safe Bernoulli logarithm with an explicit fourth-order
remainder. No analytic remainder is supplied as an assumption. -/
namespace OptimalQuadrature.LeCamRenormalization
open scoped BigOperators
noncomputable section

def bernoulliLog (p : ℝ) (z : ℂ) : ℂ := Complex.log (1+(p:ℂ)*(Complex.exp z-1))-(p:ℂ)*z

def bernoulliJet (p : ℝ) (z : ℂ) : ℂ :=
  ((p:ℂ)*(1-p)/2)*z^2+((p:ℂ)*(1-p)*(1-2*p)/6)*z^3

theorem exp_jet_tail (n : ℕ) (z : ℂ) (hz : ‖z‖≤1) :
    ‖Complex.exp z-∑ k∈Finset.range n,z^k/(k.factorial:ℂ)‖ ≤ 3*‖z‖^n := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp z n
  have he : Real.exp ‖z‖≤3 := (Real.exp_le_exp.mpr hz).trans Real.exp_one_lt_three.le
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left he (pow_nonneg (norm_nonneg z) n)])

theorem bernoulli_log_branch (p : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (z : ℂ) (hz : ‖z‖≤1/8) : 1+(p:ℂ)*(Complex.exp z-1)∈Complex.slitPlane := by
  apply Complex.mem_slitPlane_of_norm_lt_one
  have hn : ‖(p:ℂ)‖≤1 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp] using hp1
  calc
    _ ≤ 1*(2*‖z‖) := by rw [norm_mul]; exact mul_le_mul hn (Complex.norm_exp_sub_one_le (by linarith)) (norm_nonneg _) (by norm_num)
    _ < 1 := by linarith

/-- Uniform in p, including the degenerate endpoints. -/
theorem bernoulli_log_three_jet (p : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (z : ℂ) (hz : ‖z‖≤1/8) : ‖bernoulliLog p z-bernoulliJet p z‖≤32*‖z‖^4 := by
  let r := ‖z‖
  let w : ℂ := (p:ℂ)*(Complex.exp z-1)
  let v : ℂ := (p:ℂ)*z
  have hr : 0≤r := norm_nonneg z
  have hz1 : ‖z‖≤1 := by linarith
  have hpN : ‖(p:ℂ)‖≤1 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp] using hp1
  have hv : ‖v‖≤r := by
    dsimp [v,r]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg z) hpN
  have hw : ‖w‖≤2*r := by
    dsimp [w]
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hz1) (norm_nonneg _)).trans
      (mul_le_of_le_one_left (by positivity) hpN)
  have hw1 : ‖w‖<1 := by dsimp [r] at hw; linarith
  have hwHalf : ‖w‖≤1/2 := by dsimp [r] at hw; linarith
  have hd1 : ‖w-v‖≤r^2 := by
    have he : w-v=(p:ℂ)*(Complex.exp z-1-z) := by dsimp [w,v]; ring
    rw [he,norm_mul]
    exact (mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_sub_id_le hz1) (norm_nonneg _)).trans
      (mul_le_of_le_one_left (by positivity) hpN)
  have hd2 : ‖w-v-(p:ℂ)*z^2/2‖≤3*r^3 := by
    have h := exp_jet_tail 3 z hz1
    norm_num [Finset.sum_range_succ] at h
    have he : w-v-(p:ℂ)*z^2/2=(p:ℂ)*(Complex.exp z-(1+z+z^2/2)) := by dsimp [w,v]; ring
    rw [he,norm_mul]
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
      (mul_le_of_le_one_left (by positivity) hpN)
  have hd3 : ‖w-v-(p:ℂ)*z^2/2-(p:ℂ)*z^3/6‖≤3*r^4 := by
    have h := exp_jet_tail 4 z hz1
    norm_num [Finset.sum_range_succ] at h
    have he : w-v-(p:ℂ)*z^2/2-(p:ℂ)*z^3/6=
        (p:ℂ)*(Complex.exp z-(1+z+z^2/2+z^3/6)) := by dsimp [w,v]; ring
    rw [he,norm_mul]
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
      (mul_le_of_le_one_left (by positivity) hpN)
  have hq : ‖w^2-v^2-(p:ℂ)^2*z^3‖≤10*r^4 := by
    have he : w^2-v^2-(p:ℂ)^2*z^3=
        (w-v-(p:ℂ)*z^2/2)*(w+v)+((p:ℂ)*z^2/2)*(w-v) := by dsimp [v]; ring
    have hvw : ‖w+v‖≤3*r := (norm_add_le _ _).trans (by linarith)
    have hz2 : ‖(p:ℂ)*z^2/2‖≤r^2/2 := by
      rw [norm_div,norm_mul,norm_pow]
      norm_num
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (show |p|≤1 by simpa [abs_of_nonneg hp] using hp1)) (by norm_num)
    rw [he]
    calc
      _ ≤ ‖w-v-(p:ℂ)*z^2/2‖*‖w+v‖+‖(p:ℂ)*z^2/2‖*‖w-v‖ := by
        exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ (3*r^3)*(3*r)+(r^2/2)*r^2 := add_le_add
        (mul_le_mul hd2 hvw (norm_nonneg _) (by positivity))
        (mul_le_mul hz2 hd1 (norm_nonneg _) (by positivity))
      _ ≤ _ := by nlinarith [sq_nonneg (r^2)]
  have hc : ‖w^3-v^3‖≤7*r^4 := by
    have he : w^3-v^3=(w-v)*(w^2+w*v+v^2) := by ring
    have hsum : ‖w^2+w*v+v^2‖≤7*r^2 := by
      calc
        _ ≤ (‖w‖^2+‖w‖*‖v‖)+‖v‖^2 := by
          have h1 := norm_add_le (w^2+w*v) (v^2)
          have h2 := norm_add_le (w^2) (w*v)
          simp only [Complex.norm_pow,Complex.norm_mul] at h1 h2
          linarith
        _ ≤ ((2*r)^2+(2*r)*r)+r^2 := add_le_add
          (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hw 2) (mul_le_mul hw hv (norm_nonneg _) (by positivity)))
          (pow_le_pow_left₀ (norm_nonneg _) hv 2)
        _ = _ := by ring
    rw [he,norm_mul]
    calc
      _ ≤ r^2*(7*r^2) := mul_le_mul hd1 hsum (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hl : ‖Complex.log (1+w)-(w-w^2/2+w^3/3)‖≤16*r^4 := by
    have h := Complex.norm_log_sub_logTaylor_le 3 hw1
    norm_num [Complex.logTaylor,Finset.sum_range_succ] at h
    have hpow : ‖w‖^4≤16*r^4 := by
      calc
        _ ≤ (2*r)^4 := pow_le_pow_left₀ (norm_nonneg _) hw 4
        _ = _ := by ring
    have hden : 0<1-‖w‖ := by linarith
    have hinv : (1-‖w‖)⁻¹≤2 := by
      rw [inv_eq_one_div]
      exact (div_le_iff₀ hden).mpr (by linarith)
    have hnon : 0≤(1-‖w‖)⁻¹ := inv_nonneg.mpr hden.le
    have hnum := mul_le_mul hpow hinv hnon (by positivity : 0≤16*r^4)
    convert h.trans (show ‖w‖^4*(1-‖w‖)⁻¹/4≤16*r^4 by nlinarith [pow_nonneg hr 4]) using 1
    congr 1
    ring
  have he : bernoulliLog p z-bernoulliJet p z =
      (Complex.log (1+w)-(w-w^2/2+w^3/3))+
      (w-v-(p:ℂ)*z^2/2-(p:ℂ)*z^3/6)-
      (w^2-v^2-(p:ℂ)^2*z^3)/2+(w^3-v^3)/3 := by
    dsimp [bernoulliLog,bernoulliJet,w,v]
    ring
  rw [he]
  calc
    _ ≤ (‖Complex.log (1+w)-(w-w^2/2+w^3/3)‖+
      ‖w-v-(p:ℂ)*z^2/2-(p:ℂ)*z^3/6‖)+
      ‖(w^2-v^2-(p:ℂ)^2*z^3)/2‖+‖(w^3-v^3)/3‖ := by
      have h1 := norm_add_le
        ((Complex.log (1+w)-(w-w^2/2+w^3/3))+(w-v-(p:ℂ)*z^2/2-(p:ℂ)*z^3/6)-(w^2-v^2-(p:ℂ)^2*z^3)/2)
        ((w^3-v^3)/3)
      have h2 := norm_sub_le
        ((Complex.log (1+w)-(w-w^2/2+w^3/3))+(w-v-(p:ℂ)*z^2/2-(p:ℂ)*z^3/6))
        ((w^2-v^2-(p:ℂ)^2*z^3)/2)
      have h3 := norm_add_le (Complex.log (1+w)-(w-w^2/2+w^3/3)) (w-v-(p:ℂ)*z^2/2-(p:ℂ)*z^3/6)
      linarith
    _ ≤ (16*r^4+3*r^4)+10*r^4/2+7*r^4/3 := by
      simp only [Complex.norm_div,Complex.norm_ofNat]
      gcongr
    _ ≤ 32*‖z‖^4 := by change _≤32*r^4; nlinarith [pow_nonneg hr 4]

/-- The selected logarithm exponentiates to the exact Bernoulli factor. -/
theorem bernoulli_log_exponentiates (p : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (z : ℂ) (hz : ‖z‖≤1/8) :
    Complex.exp (bernoulliLog p z+(p:ℂ)*z)=1-p+(p:ℂ)*Complex.exp z := by
  unfold bernoulliLog
  rw [sub_add_cancel,Complex.exp_log (Complex.slitPlane_ne_zero (bernoulli_log_branch p hp hp1 z hz))]
  ring

/-- The actual Bernoulli exponent has a contracting fourth-order error.
The permitted z-window grows like exp(s/2); no remainder hypothesis is needed. -/
theorem bernoulli_renormalized_three_jet (p s : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (z : ℂ) (hz : ‖(Real.exp (-s/2):ℂ)*z‖≤1/8) :
    ‖renormalize s (bernoulliLog p) z -
      (((p:ℂ)*(1-p)/2)*z^2+(Real.exp (-s/2):ℂ)*(((p:ℂ)*(1-p)*(1-2*p)/6)*z^3))‖ ≤
      32*Real.exp (-s)*‖z‖^4 := by
  have hj : renormalize s (bernoulliJet p) z =
      ((p:ℂ)*(1-p)/2)*z^2+(Real.exp (-s/2):ℂ)*(((p:ℂ)*(1-p)*(1-2*p)/6)*z^3) := by
    unfold bernoulliJet
    rw [renormalize_sum]
    dsimp only
    rw [renormalize_quadratic,renormalize_cubic]
  rw [← hj]
  change ‖(Real.exp s:ℂ)*bernoulliLog p ((Real.exp (-s/2):ℂ)*z) -
    (Real.exp s:ℂ)*bernoulliJet p ((Real.exp (-s/2):ℂ)*z)‖≤_
  rw [← mul_sub,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp]
  have h := mul_le_mul_of_nonneg_left (bernoulli_log_three_jet p hp hp1 _ hz) (Real.exp_pos s).le
  have hn : ‖(Real.exp (-s/2):ℂ)*z‖=Real.exp (-s/2)*‖z‖ := by
    rw [Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp]
  have he : Real.exp s*(Real.exp (-s/2))^4=Real.exp (-s) := by
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    norm_num
    ring
  rw [hn,mul_pow] at h
  calc
    _ ≤ Real.exp s*(32*((Real.exp (-s/2))^4*‖z‖^4)) := h
    _ = 32*(Real.exp s*(Real.exp (-s/2))^4)*‖z‖^4 := by ring
    _ = _ := by rw [he]

/-- Balance removes the cubic channel of the actual logarithm. -/
theorem balanced_renormalized_bound (s : ℝ) (z : ℂ)
    (hz : ‖(Real.exp (-s/2):ℂ)*z‖≤1/8) :
    ‖renormalize s (bernoulliLog (1/2)) z-z^2/8‖≤32*Real.exp (-s)*‖z‖^4 := by
  convert bernoulli_renormalized_three_jet (1/2) s (by norm_num) (by norm_num) z hz using 1
  norm_num
  congr 1
  ring

end
end OptimalQuadrature.LeCamRenormalization

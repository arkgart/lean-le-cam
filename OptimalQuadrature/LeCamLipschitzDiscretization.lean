import OptimalQuadrature.LeCamBridgeScore
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Deterministic uniform discretization for a fixed bounded Lipschitz ball.
These coefficient estimates require no coupling or Gaussian approximation. -/
namespace OptimalQuadrature.LeCamLikelihood
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section

/-- A fixed radius controls both amplitude and variation on the unit interval. -/
structure LipschitzScoreBall (R : ℝ) where
  score : ℝ → ℝ
  bound : ∀ t∈Icc (0:ℝ) 1,|score t|≤R
  regularity : ∀ s∈Icc (0:ℝ) 1,∀ t∈Icc (0:ℝ) 1,
    |score s-score t|≤R*|s-t|

/-- Left grid projection, including the endpoint 1. -/
def gridPoint (m : ℕ) (t : ℝ) : ℝ := (Int.floor ((m:ℝ)*t):ℝ)/(m:ℝ)

theorem gridPoint_error (m : ℕ) (hm : 0<m) (t : ℝ) :
    0≤t-gridPoint m t ∧ t-gridPoint m t<1/(m:ℝ) := by
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have hl := Int.floor_le ((m:ℝ)*t)
  have hu := Int.lt_floor_add_one ((m:ℝ)*t)
  unfold gridPoint
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hm').mpr (by nlinarith))
  · apply (lt_div_iff₀ hm').mpr
    have he : (t-(Int.floor ((m:ℝ)*t):ℝ)/(m:ℝ))*(m:ℝ)=
        (m:ℝ)*t-(Int.floor ((m:ℝ)*t):ℝ) := by field_simp
    rw [he]
    linarith

theorem gridPoint_mem (m : ℕ) (hm : 0<m) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    gridPoint m t∈Icc (0:ℝ) 1 := by
  have h := gridPoint_error m hm t
  constructor
  · unfold gridPoint
    have hi : (0:ℤ)≤Int.floor ((m:ℝ)*t) := Int.floor_nonneg.mpr (mul_nonneg (by positivity) ht.1)
    positivity
  · linarith [ht.2]

/-- The same bound holds for every score in the ball, at every time. -/
theorem LipschitzScoreBall.grid_error {R : ℝ} (g : LipschitzScoreBall R)
    (hR : 0≤R) (m : ℕ) (hm : 0<m) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    |g.score t-g.score (gridPoint m t)|≤R/(m:ℝ) := by
  have he := gridPoint_error m hm t
  calc _ ≤ R*|t-gridPoint m t| := g.regularity t ht _ (gridPoint_mem m hm t ht)
       _ ≤ R*(1/(m:ℝ)) := by rw [abs_of_nonneg he.1]; exact mul_le_mul_of_nonneg_left he.2.le hR
       _ = _ := by ring

/-- Continuum L2 coefficient discretization for Lebesgue measure on [0,1]. -/
theorem LipschitzScoreBall.grid_square_integral_le {R : ℝ} (g : LipschitzScoreBall R)
    (hR : 0≤R) (m : ℕ) (hm : 0<m) :
    (∫ t in Icc (0:ℝ) 1,(g.score t-g.score (gridPoint m t))^2)≤(R/(m:ℝ))^2 := by
  have hp : ∀ t∈Icc (0:ℝ) 1,(g.score t-g.score (gridPoint m t))^2≤(R/(m:ℝ))^2 := by
    intro t ht
    have hb := g.grid_error hR m hm t ht
    nlinarith [sq_abs (g.score t-g.score (gridPoint m t)),abs_nonneg (g.score t-g.score (gridPoint m t)),show 0≤R/(m:ℝ) by positivity]
  calc _ ≤ ∫ _t in Icc (0:ℝ) 1,(R/(m:ℝ))^2 :=
         integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
           (integrable_const _) (ae_restrict_of_forall_mem measurableSet_Icc hp)
       _ = _ := by simp

/-- A Lipschitz score sampled on the uniform grid has uniformly bounded
variation, so the already proved bridge-score estimate applies. -/
theorem LipschitzScoreBall.grid_variation_le {R : ℝ} (g : LipschitzScoreBall R)
    (n : ℕ) (hn : 0<n) : discreteVariation n (fun i => g.score ((i:ℝ)/(n:ℝ)))≤R := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  apply discreteVariation_le_of_increments n _ R hn
  intro i hi
  have hi0 : (0:ℝ)≤(i:ℝ)/(n:ℝ) := by positivity
  have hi1 : (i:ℝ)/(n:ℝ)≤1 := (div_le_one hn').mpr (by exact_mod_cast hi.le)
  have hj0 : (0:ℝ)≤((i+1:ℕ):ℝ)/(n:ℝ) := by positivity
  have hj1 : ((i+1:ℕ):ℝ)/(n:ℝ)≤1 := (div_le_one hn').mpr (by exact_mod_cast (show i+1≤n by omega))
  have h := g.regularity _ ⟨hj0,hj1⟩ _ ⟨hi0,hi1⟩
  have he : ((i+1:ℕ):ℝ)/(n:ℝ)-(i:ℝ)/(n:ℝ)=1/(n:ℝ) := by push_cast; ring
  simpa only [he,abs_of_pos (one_div_pos.mpr hn'),mul_one_div] using h

/-- A concrete smooth score in the fixed Lipschitz ball. -/
def quadraticScoreBall (a R : ℝ) (hR : 2*|a|≤R) : LipschitzScoreBall R where
  score t := a*t^2
  bound t ht := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg t)]
    have ht2 : t^2≤1 := by nlinarith [ht.1,ht.2]
    have h := mul_le_mul_of_nonneg_left ht2 (abs_nonneg a)
    nlinarith [abs_nonneg a]
  regularity s hs t ht := by
    rw [← mul_sub,show s^2-t^2=(s-t)*(s+t) by ring,abs_mul,abs_mul,
      abs_of_nonneg (add_nonneg hs.1 ht.1)]
    have h := mul_le_mul_of_nonneg_left (add_le_add hs.2 ht.2)
      (mul_nonneg (abs_nonneg a) (abs_nonneg (s-t)))
    have h' := mul_le_mul_of_nonneg_right hR (abs_nonneg (s-t))
    nlinarith

end
end OptimalQuadrature.LeCamLikelihood

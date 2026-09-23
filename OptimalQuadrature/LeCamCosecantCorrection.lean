import OptimalQuadrature.LeCamBarrierObstruction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Exact dyadic sine/cosine correction and its positivity limitation.
An analytic inverse multiplier is not automatically a statistical kernel. -/
namespace OptimalQuadrature.FiniteLeCam
open Real
open scoped BigOperators
noncomputable section

/-- The exact finite de Moivre telescope underlying the dyadic uniform-grid
correction. Written without division, it is valid even at sine zeros. -/
theorem dyadic_sine_telescope (r : ℕ) (x : ℝ) :
    (2:ℝ)^r*sin (x/(2:ℝ)^r)*(∏ j∈Finset.range r,cos (x/(2:ℝ)^(j+1)))=sin x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ,pow_succ]
    have hs : 2*sin (x/(2^r*2))*cos (x/(2^r*2))=sin (x/2^r) := by
      rw [← sin_two_mul]
      congr 1
      field_simp
    calc _ = 2^r*(2*sin (x/(2^r*2))*cos (x/(2^r*2)))*
            (∏ j∈Finset.range r,cos (x/(2:ℝ)^(j+1))) := by ring
         _ = _ := by rw [hs]; exact ih

/-- The finite correction is a sine ratio only away from its denominator's
zeros. This is an algebraic identity, not a Gaussian coupling theorem. -/
theorem dyadic_cosine_product (r : ℕ) (x : ℝ) (hx : sin (x/(2:ℝ)^r)≠0) :
    (∏ j∈Finset.range r,cos (x/(2:ℝ)^(j+1)))=sin x/((2:ℝ)^r*sin (x/(2:ℝ)^r)) := by
  apply (eq_div_iff (mul_ne_zero (by positivity) hx)).mpr
  simpa only [mul_comm] using dyadic_sine_telescope r x

/-- Undoing a sinc attenuation amplifies a nonzero low-frequency mode. -/
theorem cosecant_correction_gt_one (x : ℝ) (hx : 0<x) (hpi : x<π) :
    1<x/sin x := by
  have hs : 0<sin x := sin_pos_of_pos_of_lt_pi hx hpi
  exact (one_lt_div hs).mpr (sin_lt hx)

/-- A probability average cannot realize the amplifying inverse multiplier on
a test bounded above by one. Positivity of a randomization must be proved
separately from an exact spectral correction formula. -/
theorem cosecant_inverse_not_probability_average {X : Type*} [Fintype X]
    (P : Law X) (f : X → ℝ) (hf : ∀ a,f a≤1)
    (x : ℝ) (hx : 0<x) (hpi : x<π) : mean P f≠x/sin x := by
  have hm := mean_le_one P hf
  have hc := cosecant_correction_gt_one x hx hpi
  intro he
  rw [he] at hm
  linarith

end
end OptimalQuadrature.FiniteLeCam

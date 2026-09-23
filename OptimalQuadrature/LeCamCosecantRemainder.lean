import OptimalQuadrature.LeCamCosecantCorrection
import OptimalQuadrature.LeCamGaussianSequenceKernel
import OptimalQuadrature.LeCamEventProduct

/-! A quantitative repayment for the cosecant inverse on a controlled band.
The multiplier acts on deterministic means, not on probability masses. -/
namespace OptimalQuadrature.LeCamLikelihood
open Real MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section

/-- The removable singularity at zero is filled with its limiting value. -/
def inverseSinc (x : ℝ) : ℝ := if x=0 then 1 else x/sin x

theorem inverseSinc_neg (x : ℝ) : inverseSinc (-x)=inverseSinc x := by
  by_cases hx : x=0 <;> simp [inverseSinc,hx,sin_neg]

theorem inverseSinc_abs (x : ℝ) : inverseSinc |x|=inverseSinc x := by
  by_cases hx : 0≤x
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg (lt_of_not_ge hx),inverseSinc_neg]

/-- Uniform quadratic control, including zero; poles are excluded by the band. -/
theorem inverseSinc_remainder (x : ℝ) (hx : |x|≤1) : |inverseSinc x-1|≤x^2 := by
  have hpos (y : ℝ) (hy : 0≤y) (hy1 : y≤1) : |inverseSinc y-1|≤y^2 := by
    by_cases hy0 : y=0
    · simp [hy0,inverseSinc]
    have hy' : 0<y := lt_of_le_of_ne hy (Ne.symm hy0)
    have hs := sin_gt_sub_cube hy' hy1
    have hy3 : y^3≤y := by nlinarith [mul_nonneg hy (show 0≤1-y^2 by nlinarith)]
    have hsin : 0<sin y := by linarith
    have hlow : 0≤y/sin y-1 := by
      have : (1:ℝ)≤y/sin y := (le_div_iff₀ hsin).mpr (by simpa using sin_le hy)
      linarith
    rw [inverseSinc,if_neg hy0,abs_of_nonneg hlow]
    have hupper : y/sin y≤y^2+1 := by
      apply (div_le_iff₀ hsin).mpr
      have hb : 0≤sin y-y/4 := by linarith
      nlinarith [mul_nonneg hb (sq_nonneg y)]
    linarith
  have h := hpos |x| (abs_nonneg _) hx
  simpa only [inverseSinc_abs,sq_abs] using h

/-- Squaring the residual makes the fourth-order energy debt explicit. -/
theorem inverseSinc_energy_remainder (x a : ℝ) (hx : |x|≤1) :
    (a*inverseSinc x-a)^2≤x^4*a^2 := by
  have h := inverseSinc_remainder x hx
  have hs : (inverseSinc x-1)^2≤x^4 := by
    nlinarith [sq_abs (inverseSinc x-1),abs_nonneg (inverseSinc x-1),sq_nonneg x]
  calc
    _ = a^2*(inverseSinc x-1)^2 := by ring
    _ ≤ a^2*x^4 := mul_le_mul_of_nonneg_left hs (sq_nonneg a)
    _ = _ := by ring

def correctedMean (I : Finset ℕ) (h : ℝ) (ω u : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i∈I then u i*inverseSinc (h*ω i) else 0

/-- Analytic correction is repaid as statistical error on actual infinite
Gaussian laws. The extra fourth-order energy is an explicit hypothesis. -/
theorem cosecant_gaussian_repayment (I : Finset ℕ) (u ω : ℕ → ℝ)
    (h C : ℝ) (hh : 0<h) (hC : 0<C)
    (hband : ∀ i∈I,|h*ω i|≤1)
    (henergy : ∑ i∈I,(ω i)^4*(u i)^2≤C^2) :
    EventError (gaussianSequence (correctedMean I h ω u))
      (gaussianSequence (truncateMean I u)) (h^2*C/2) := by
  apply gaussianSequence_eventError _ _ (h^2*C) (by positivity)
  intro S
  have hb : ∀ i∈S,(correctedMean I h ω u i-truncateMean I u i)^2≤
      if i∈I then h^4*((ω i)^4*(u i)^2) else 0 := by
    intro i _
    by_cases hi : i∈I
    · simp only [correctedMean,truncateMean,if_pos hi]
      convert inverseSinc_energy_remainder (h*ω i) (u i) (hband i hi) using 1
      ring
    · simp [correctedMean,truncateMean,hi]
  calc
    _ ≤ ∑ i∈S,if i∈I then h^4*((ω i)^4*(u i)^2) else 0 := Finset.sum_le_sum hb
    _ = h^4*(∑ i∈S∩I,(ω i)^4*(u i)^2) := by rw [Finset.sum_ite_mem,Finset.mul_sum]
    _ ≤ h^4*(∑ i∈I,(ω i)^4*(u i)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun i _ _ => by positivity)
    _ ≤ h^4*C^2 := mul_le_mul_of_nonneg_left henergy (by positivity)
    _ = _ := by ring

end
end OptimalQuadrature.LeCamLikelihood

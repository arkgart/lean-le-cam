import OptimalQuadrature.LeCamSharpGaussianTV

/-! Explicit Gaussian profile bounds and the sharp small-error constant. -/
namespace OptimalQuadrature.LeCamLikelihood
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology NNReal ENNReal
noncomputable section

def gaussianTVSlope : ℝ := gaussianPDFReal 0 1 0

theorem gaussianTVSlope_eq : gaussianTVSlope = 1/sqrt (2*Real.pi) := by
  simp [gaussianTVSlope,gaussianPDFReal]

theorem gaussianTVSlope_pos : 0 < gaussianTVSlope :=
  gaussianPDFReal_pos 0 1 0 (by norm_num)

theorem gaussianTVProfile_integral (r : ℝ) (hr : 0 ≤ r) :
    gaussianTVProfile r = ∫ x in (-r/2)..(r/2), gaussianPDFReal 0 1 x := by
  unfold gaussianTVProfile
  rw [measureReal_def,gaussianReal_apply_eq_integral _ (by norm_num : (1:ℝ≥0) ≠ 0),
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => gaussianPDFReal_nonneg _ _ _)),
    intervalIntegral.integral_of_le (show -r/2 ≤ r/2 by linarith)]

/-- Explicit envelopes give both the optimal slope and an exponential bound
on the finite-radius remainder; no unquantified differentiation is needed. -/
theorem gaussianTVProfile_bounds (r : ℝ) (hr : 0 ≤ r) :
    r*gaussianTVSlope*exp (-r^2/8) ≤ gaussianTVProfile r ∧
    gaussianTVProfile r ≤ r*gaussianTVSlope := by
  have hd (x : ℝ) : gaussianPDFReal 0 1 x = gaussianTVSlope*exp (-x^2/2) := by
    simp [gaussianTVSlope,gaussianPDFReal]
  have hle : -r/2 ≤ r/2 := by linarith
  have hi := (integrable_gaussianPDFReal 0 1).intervalIntegrable (a := -r/2) (b := r/2)
  rw [gaussianTVProfile_integral r hr]
  constructor
  · have h := intervalIntegral.integral_mono_on hle (intervalIntegrable_const (c := gaussianTVSlope*exp (-r^2/8))) hi (fun x hx => by
      rw [hd]
      apply mul_le_mul_of_nonneg_left _ gaussianTVSlope_pos.le
      apply exp_le_exp.mpr
      have hxabs : |x| ≤ r/2 := abs_le.mpr ⟨by linarith [hx.1],hx.2⟩
      have hs := (sq_le_sq₀ (abs_nonneg x) (by positivity : 0 ≤ r/2)).mpr hxabs
      rw [sq_abs] at hs
      nlinarith)
    rw [intervalIntegral.integral_const] at h
    simpa only [smul_eq_mul,show r/2-(-r/2)=r by ring,mul_assoc] using h
  · have h := intervalIntegral.integral_mono_on hle hi (intervalIntegrable_const (c := gaussianTVSlope)) (fun x _ => by
      rw [hd]
      exact mul_le_of_le_one_right gaussianTVSlope_pos.le
        (exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])))
    rw [intervalIntegral.integral_const] at h
    simpa only [smul_eq_mul,show r/2-(-r/2)=r by ring] using h

/-- Any error between the two-point lower bound and the explicit reconstruction
upper bound has the same sharp asymptotic coefficient. -/
theorem gaussian_sandwich_asymptotic (r e : ℕ → ℝ)
    (hr : ∀ n, 0 < r n) (hlim : Tendsto r atTop (𝓝 0))
    (hl : ∀ n, gaussianTVProfile (2*r n)/2 ≤ e n)
    (hu : ∀ n, e n ≤ gaussianTVProfile (r n)) :
    Tendsto (fun n => e n/r n) atTop (𝓝 gaussianTVSlope) := by
  have hlo (n : ℕ) : gaussianTVSlope*exp (-(r n)^2/2) ≤ e n/r n := by
    have h := (gaussianTVProfile_bounds (2*r n) (by have := hr n; positivity)).1
    have hexp : -(2*r n)^2/8 = -(r n)^2/2 := by ring
    rw [hexp] at h
    apply (le_div_iff₀ (hr n)).mpr
    nlinarith [hl n]
  have hup (n : ℕ) : e n/r n ≤ gaussianTVSlope := by
    apply (div_le_iff₀ (hr n)).mpr
    nlinarith [(gaussianTVProfile_bounds (r n) (hr n).le).2,hu n]
  have ht : Tendsto (fun n => gaussianTVSlope*exp (-(r n)^2/2)) atTop (𝓝 gaussianTVSlope) := by
    have h := (Real.continuous_exp.tendsto _ |>.comp ((hlim.pow 2).neg.div_const 2)).const_mul gaussianTVSlope
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds hlo hup

end
end OptimalQuadrature.LeCamLikelihood

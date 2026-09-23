import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Normalized likelihood error on a general coupling space

The score functions may be unbounded, and the probability space need not be
finite. Centering and second exponential moments control normalization. A
mean-square score coupling bound then gives a uniform likelihood error bound.
The existence of a suitable conserved-binary/Gaussian coupling is not assumed
to have been proved by this module.
-/
namespace OptimalQuadrature.LeCamLikelihood
open MeasureTheory Filter
open scoped Topology
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def normalizer (μ : Measure Ω) (S : Ω → ℝ) : ℝ := ∫ ω, Real.exp (S ω) ∂μ

def likelihood (μ : Measure Ω) (S : Ω → ℝ) (ω : Ω) : ℝ :=
  Real.exp (S ω) / normalizer μ S

def likelihoodError (μ : Measure Ω) (S T : Ω → ℝ) : ℝ :=
  (∫ ω, |likelihood μ S ω-likelihood μ T ω| ∂μ)/2

theorem likelihoodError_nonneg (S T : Ω → ℝ) : 0 ≤ likelihoodError μ S T :=
  div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num)

/-- A centered score with an explicit second exponential-moment bound.
This permits Gaussian scores, which are not bounded random variables. -/
structure CenteredExpScore (μ : Measure Ω) (S : Ω → ℝ) (M : ℝ) : Prop where
  integrable_score : Integrable S μ
  mean_zero : ∫ ω, S ω ∂μ = 0
  integrable_exp_two : Integrable (fun ω => Real.exp (2*S ω)) μ
  exp_two_le : (∫ ω, Real.exp (2*S ω) ∂μ) ≤ M

theorem exp_sq (s : ℝ) : (Real.exp s)^2 = Real.exp (2*s) := by
  rw [two_mul, Real.exp_add, sq]

theorem exp_difference_le (s t : ℝ) :
    |Real.exp s-Real.exp t| ≤ |s-t| * (Real.exp s+Real.exp t) := by
  have hd (a b : ℝ) : Real.exp a-Real.exp b ≤ (a-b)*Real.exp a := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
    rw [← Real.exp_add] at h
    have he : b-a+a=b := by ring
    rw [he] at h
    nlinarith
  rcases le_total t s with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    have hp := mul_nonneg (sub_nonneg.mpr h) (Real.exp_pos t).le
    nlinarith [hd s t]
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h)),
      abs_of_nonpos (sub_nonpos.mpr h)]
    have hp := mul_nonneg (sub_nonneg.mpr h) (Real.exp_pos s).le
    nlinarith [hd t s]

theorem CenteredExpScore.integrable_exp [IsFiniteMeasure μ]
    {S : Ω → ℝ} {M : ℝ} (h : CenteredExpScore μ S M) :
    Integrable (fun ω => Real.exp (S ω)) μ := by
  apply ((integrable_const (1 : ℝ)).add h.integrable_exp_two).mono'
    (Real.continuous_exp.comp_aestronglyMeasurable h.integrable_score.aestronglyMeasurable)
  filter_upwards [] with ω
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, Real.abs_exp, ← exp_sq]
  nlinarith [sq_nonneg (Real.exp (S ω)-1)]

theorem CenteredExpScore.normalizer_ge_one [IsProbabilityMeasure μ]
    {S : Ω → ℝ} {M : ℝ} (h : CenteredExpScore μ S M) :
    1 ≤ normalizer μ S := by
  have hi := integral_mono (h.integrable_score.add (integrable_const 1)) h.integrable_exp
    (fun ω => Real.add_one_le_exp (S ω))
  dsimp only [Pi.add_apply] at hi
  rw [integral_add h.integrable_score (integrable_const 1), h.mean_zero] at hi
  simpa [normalizer] using hi

/-- Normalizing two positive weights costs at most twice their L1 error when
their normalizers are at least one. No normalizer-error hypothesis is needed. -/
theorem normalized_l1_le {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hg0 : ∀ ω, 0 ≤ g ω) (hZ : 1 ≤ ∫ ω, f ω ∂μ) (hW : 1 ≤ ∫ ω, g ω ∂μ) :
    (∫ ω, |f ω/(∫ a, f a ∂μ)-g ω/(∫ a, g a ∂μ)| ∂μ) ≤
      2*(∫ ω, |f ω-g ω| ∂μ) := by
  let Z := ∫ ω, f ω ∂μ
  let W := ∫ ω, g ω ∂μ
  let d := ∫ ω, |f ω-g ω| ∂μ
  have hZp : 0 < Z := by dsimp [Z]; linarith
  have hWp : 0 < W := by dsimp [W]; linarith
  have hd : 0 ≤ d := integral_nonneg fun _ => abs_nonneg _
  have hz : |W-Z| ≤ d := by
    rw [abs_sub_comm]
    dsimp [Z,W,d]
    rw [← integral_sub hf hg]
    exact abs_integral_le_integral_abs
  have he : |1/Z-1/W| = |W-Z|/(Z*W) := by
    rw [show 1/Z-1/W=(W-Z)/(Z*W) by field_simp]
    rw [abs_div, abs_of_pos (mul_pos hZp hWp)]
  have hb (ω : Ω) : |f ω/Z-g ω/W| ≤ |f ω-g ω|/Z+g ω*|1/Z-1/W| := by
    calc
      _ = |(f ω-g ω)/Z+g ω*(1/Z-1/W)| := by congr 1; ring
      _ ≤ |(f ω-g ω)/Z|+|g ω*(1/Z-1/W)| := abs_add_le _ _
      _ = _ := by rw [abs_div, abs_of_pos hZp, abs_mul, abs_of_nonneg (hg0 ω)]
  have hi := integral_mono ((hf.div_const Z).sub (hg.div_const W)).abs
    (((hf.sub hg).abs.div_const Z).add (hg.mul_const _)) hb
  dsimp only [Pi.add_apply, Pi.sub_apply] at hi
  have hi1 : Integrable (fun ω => |f ω-g ω|/Z) μ := (hf.sub hg).abs.div_const Z
  have hi2 : Integrable (fun ω => g ω*|1/Z-1/W|) μ := hg.mul_const _
  rw [integral_add hi1 hi2,
    integral_div, integral_mul_const] at hi
  change (∫ ω, |f ω/Z-g ω/W| ∂μ) ≤ 2*d
  calc
    _ ≤ d/Z+W*|1/Z-1/W| := hi
    _ = (d+|W-Z|)/Z := by rw [he]; field_simp
    _ ≤ (2*d)/Z := div_le_div_of_nonneg_right (by linarith) hZp.le
    _ ≤ 2*d := div_le_self (by positivity) hZ

theorem CenteredExpScore.likelihood_integrable [IsProbabilityMeasure μ]
    {S : Ω → ℝ} {M : ℝ} (h : CenteredExpScore μ S M) :
    Integrable (likelihood μ S) μ := h.integrable_exp.div_const _

theorem CenteredExpScore.likelihood_total [IsProbabilityMeasure μ]
    {S : Ω → ℝ} {M : ℝ} (h : CenteredExpScore μ S M) :
    (∫ ω, likelihood μ S ω ∂μ) = 1 := by
  unfold likelihood
  rw [integral_div]
  exact div_self (ne_of_gt (lt_of_lt_of_le (by norm_num) h.normalizer_ge_one))

theorem CenteredExpScore.one_le_M [IsProbabilityMeasure μ]
    {S : Ω → ℝ} {M : ℝ} (h : CenteredExpScore μ S M) : 1 ≤ M := by
  have hi := integral_mono ((h.integrable_score.const_mul 2).add (integrable_const 1))
    h.integrable_exp_two (fun ω => Real.add_one_le_exp (2*S ω))
  dsimp only [Pi.add_apply] at hi
  rw [integral_add (h.integrable_score.const_mul 2) (integrable_const 1),
    integral_const_mul, h.mean_zero] at hi
  have hlow : 1 ≤ ∫ ω, Real.exp (2*S ω) ∂μ := by simpa using hi
  exact hlow.trans h.exp_two_le

/-- Young's inequality applied before integration handles unbounded scores. -/
theorem exp_difference_young (s t a : ℝ) (ha : 0 < a) :
    |Real.exp s-Real.exp t| ≤ (s-t)^2/(2*a)+a*(Real.exp (2*s)+Real.exp (2*t)) := by
  have h := mul_le_mul_of_nonneg_left (exp_difference_le s t) (show 0 ≤ 2*a by positivity)
  have hsq := sq_nonneg (|s-t|-a*(Real.exp s+Real.exp t))
  have hesq := mul_nonneg (sq_nonneg a) (sq_nonneg (Real.exp s-Real.exp t))
  have habs := sq_abs (s-t)
  rw [← exp_sq s, ← exp_sq t]
  have hdiv : (s-t)^2/(2*a)*(2*a) = (s-t)^2 :=
    div_mul_cancel₀ _ (ne_of_gt (show 0 < 2*a by positivity))
  nlinarith

/-- The error in the normalizing constants is controlled by the same score
estimate as the unnormalized likelihoods; it is not supplied separately. -/
theorem exp_l1_le_of_score_l2 [IsProbabilityMeasure μ]
    {S T : Ω → ℝ} {M r : ℝ} (hS : CenteredExpScore μ S M)
    (hT : CenteredExpScore μ T M) (hr : 0 < r)
    (hInt : Integrable (fun ω => (S ω-T ω)^2) μ)
    (hL2 : (∫ ω, (S ω-T ω)^2 ∂μ) ≤ r^2) :
    (∫ ω, |Real.exp (S ω)-Real.exp (T ω)| ∂μ) ≤ 2*Real.sqrt M*r := by
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) hS.one_le_M
  have hsq : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  let a := r/(2*Real.sqrt M)
  have ha : 0 < a := div_pos hr (by positivity)
  have hbound := integral_mono (hS.integrable_exp.sub hT.integrable_exp).abs
    ((hInt.div_const (2*a)).add ((hS.integrable_exp_two.add hT.integrable_exp_two).const_mul a))
    (fun ω => exp_difference_young (S ω) (T ω) a ha)
  dsimp only [Pi.add_apply, Pi.sub_apply] at hbound
  have hi1 : Integrable (fun ω => (S ω-T ω)^2/(2*a)) μ := hInt.div_const _
  have hi2 : Integrable (fun ω => a*(Real.exp (2*S ω)+Real.exp (2*T ω))) μ :=
    (hS.integrable_exp_two.add hT.integrable_exp_two).const_mul a
  rw [integral_add hi1 hi2,
    integral_div, integral_const_mul,
    integral_add hS.integrable_exp_two hT.integrable_exp_two] at hbound
  calc
    _ ≤ (∫ ω, (S ω-T ω)^2 ∂μ)/(2*a)+a*((∫ ω, Real.exp (2*S ω) ∂μ)+
        (∫ ω, Real.exp (2*T ω) ∂μ)) := hbound
    _ ≤ r^2/(2*a)+a*(M+M) := add_le_add
      (div_le_div_of_nonneg_right hL2 (by positivity))
      (mul_le_mul_of_nonneg_left (add_le_add hS.exp_two_le hT.exp_two_le) ha.le)
    _ = 2*Real.sqrt M*r := by
      dsimp [a]
      have hroot := Real.sq_sqrt hM.le
      field_simp
      nlinarith

theorem normalizer_error_le [IsProbabilityMeasure μ]
    {S T : Ω → ℝ} {M r : ℝ} (hS : CenteredExpScore μ S M)
    (hT : CenteredExpScore μ T M) (hr : 0 < r)
    (hInt : Integrable (fun ω => (S ω-T ω)^2) μ)
    (hL2 : (∫ ω, (S ω-T ω)^2 ∂μ) ≤ r^2) :
    |normalizer μ S-normalizer μ T| ≤ 2*Real.sqrt M*r := by
  unfold normalizer
  rw [← integral_sub hS.integrable_exp hT.integrable_exp]
  exact abs_integral_le_integral_abs.trans (exp_l1_le_of_score_l2 hS hT hr hInt hL2)

/-- Quantitative normalized likelihood bound on a general probability coupling.
The right side involves score coupling and exponential moments, not likelihood
error or a normalizer approximation as hypotheses. -/
theorem likelihoodError_le_of_score_l2 [IsProbabilityMeasure μ]
    {S T : Ω → ℝ} {M r : ℝ} (hS : CenteredExpScore μ S M)
    (hT : CenteredExpScore μ T M) (hr : 0 < r)
    (hInt : Integrable (fun ω => (S ω-T ω)^2) μ)
    (hL2 : (∫ ω, (S ω-T ω)^2 ∂μ) ≤ r^2) :
    likelihoodError μ S T ≤ 2*Real.sqrt M*r := by
  have hn := normalized_l1_le hS.integrable_exp hT.integrable_exp
    (fun ω => (Real.exp_pos (T ω)).le) hS.normalizer_ge_one hT.normalizer_ge_one
  have he := exp_l1_le_of_score_l2 hS hT hr hInt hL2
  unfold likelihoodError likelihood normalizer
  linarith

end
end OptimalQuadrature.LeCamLikelihood

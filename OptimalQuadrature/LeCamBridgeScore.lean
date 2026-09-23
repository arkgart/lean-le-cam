import OptimalQuadrature.LeCamUniformLikelihood

/-! Summation by parts converts a single parameter-independent path coupling
into uniform score control on a class with bounded discrete variation. -/
namespace OptimalQuadrature.LeCamLikelihood
open MeasureTheory Filter
open scoped BigOperators Topology
noncomputable section

def bridgeScore (n : ℕ) (g z : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, g i*(z (i+1)-z i)

def discreteVariation (n : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, |g (i+1)-g i|

theorem bridgeScore_by_parts (n : ℕ) (g z : ℕ → ℝ) :
    bridgeScore n g z = g n*z n-g 0*z 0-
      ∑ i ∈ Finset.range n, (g (i+1)-g i)*z (i+1) := by
  induction n with
  | zero => simp [bridgeScore]
  | succ n ih =>
    unfold bridgeScore at *
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

theorem bridgeScore_sub (n : ℕ) (g z w : ℕ → ℝ) :
    bridgeScore n g z-bridgeScore n g w = bridgeScore n g (fun i => z i-w i) := by
  unfold bridgeScore
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem bridgeScore_residual_le (n : ℕ) (g z w : ℕ → ℝ) (R D : ℝ)
    (hD : 0 ≤ D) (hz0 : z 0=w 0) (hzn : z n=w n)
    (hpath : ∀ i ≤ n, |z i-w i| ≤ D) (hvar : discreteVariation n g ≤ R) :
    |bridgeScore n g z-bridgeScore n g w| ≤ R*D := by
  rw [bridgeScore_sub, bridgeScore_by_parts]
  simp only [hz0,hzn,sub_self,mul_zero,zero_sub,abs_neg]
  calc
    _ ≤ ∑ i ∈ Finset.range n, |(g (i+1)-g i)*(z (i+1)-w (i+1))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range n, |g (i+1)-g i| * D := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hpath (i+1) (by simpa using Finset.mem_range.mp hi))
        (abs_nonneg _)
    _ = discreteVariation n g*D := by rw [← Finset.sum_mul]; rfl
    _ ≤ R*D := mul_le_mul_of_nonneg_right hvar hD

/-- A Lipschitz-type mesh bound is a concrete sufficient condition for a
uniform variation bound. A common coefficient shift does not enter the bound. -/
theorem discreteVariation_le_of_increments (n : ℕ) (g : ℕ → ℝ) (R : ℝ)
    (hn : 0 < n) (h : ∀ i < n, |g (i+1)-g i| ≤ R/(n : ℝ)) :
    discreteVariation n g ≤ R := by
  calc
    _ ≤ ∑ _i ∈ Finset.range n, R/(n : ℝ) :=
      Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi)
    _ = R := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp

variable {Θ : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)}

/-- The coupling paths and their residual do not depend on θ. Uniformity over
the parameter class follows from a variation bound, not from a θ-specific map.
The remaining model inputs are path coupling and exponential-moment estimates. -/
theorem uniformScoreCoupling_of_bridge
    (z w : ∀ n, Ω n → ℕ → ℝ) (g : ℕ → Θ → ℕ → ℝ) (D : ∀ n, Ω n → ℝ)
    (M R : ℝ) (r : ℕ → ℝ) (hR : 0 < R) (hr : ∀ n, 0 < r n)
    (hleft : ∀ n θ, CenteredExpScore (μ n) (fun ω => bridgeScore n (g n θ) (z n ω)) M)
    (hright : ∀ n θ, CenteredExpScore (μ n) (fun ω => bridgeScore n (g n θ) (w n ω)) M)
    (hD0 : ∀ n ω, 0 ≤ D n ω)
    (hends : ∀ n ω, z n ω 0=w n ω 0 ∧ z n ω n=w n ω n)
    (hpath : ∀ n ω i, i ≤ n → |z n ω i-w n ω i| ≤ D n ω)
    (hvar : ∀ n θ, discreteVariation n (g n θ) ≤ R)
    (hDint : ∀ n, Integrable (fun ω => (D n ω)^2) (μ n))
    (hDerr : ∀ n, (∫ ω, (D n ω)^2 ∂μ n) ≤ (r n)^2) :
    UniformScoreCoupling μ
      (fun n θ ω => bridgeScore n (g n θ) (z n ω))
      (fun n θ ω => bridgeScore n (g n θ) (w n ω)) M (fun n => R*r n) := by
  have hsq (n : ℕ) (θ : Θ) (ω : Ω n) :
      (bridgeScore n (g n θ) (z n ω)-bridgeScore n (g n θ) (w n ω))^2 ≤
        R^2*(D n ω)^2 := by
    have hb := bridgeScore_residual_le n (g n θ) (z n ω) (w n ω) R (D n ω)
      (hD0 n ω) (hends n ω).1 (hends n ω).2 (hpath n ω) (hvar n θ)
    have hh := sq_le_sq₀ (abs_nonneg _) (mul_nonneg hR.le (hD0 n ω)) |>.mpr hb
    simpa [sq_abs, mul_pow] using hh
  have hint (n : ℕ) (θ : Θ) : Integrable
      (fun ω => (bridgeScore n (g n θ) (z n ω)-bridgeScore n (g n θ) (w n ω))^2) (μ n) := by
    apply ((hDint n).const_mul (R^2)).mono'
      (((hleft n θ).integrable_score.aestronglyMeasurable.sub
        (hright n θ).integrable_score.aestronglyMeasurable).pow 2)
    filter_upwards [] with ω
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hsq n θ ω
  refine ⟨hleft,hright,fun n => mul_pos hR (hr n),hint,?_⟩
  intro n θ
  calc
    _ ≤ ∫ ω, R^2*(D n ω)^2 ∂μ n := integral_mono (hint n θ)
      ((hDint n).const_mul (R^2)) (hsq n θ)
    _ = R^2*(∫ ω, (D n ω)^2 ∂μ n) := integral_const_mul _ _
    _ ≤ R^2*(r n)^2 := mul_le_mul_of_nonneg_left (hDerr n) (sq_nonneg _)
    _ = (R*r n)^2 := (mul_pow _ _ _).symm

end
end OptimalQuadrature.LeCamLikelihood

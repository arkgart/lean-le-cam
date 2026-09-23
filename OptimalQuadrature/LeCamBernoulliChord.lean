import OptimalQuadrature.LeCamCosecantRemainder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Exact Bernoulli chord geometry and a global Fourier Gaussian majorant. -/
namespace OptimalQuadrature.LeCamBlock
open scoped BigOperators
noncomputable section

/-- Characteristic function of one Bernoulli variable. -/
def bernoulliChar (p θ : ℝ) : ℂ := (1-p)+p*Complex.exp (θ*Complex.I)

theorem bernoulliChar_norm_sq (p θ : ℝ) :
    ‖bernoulliChar p θ‖^2 = 1-2*p*(1-p)*(1-Real.cos θ) := by
  rw [Complex.sq_norm]
  simp [bernoulliChar, Complex.exp_mul_I, Complex.normSq_apply, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  linear_combination p^2 * Real.cos_sq_add_sin_sq θ

theorem bernoulli_chord_identity (p θ : ℝ) :
    ‖bernoulliChar p θ‖^2 = 1-4*p*(1-p)*(Real.sin (θ/2))^2 := by
  rw [bernoulliChar_norm_sq]
  have h := Real.cos_two_mul (θ/2)
  have hs := Real.cos_sq_add_sin_sq (θ/2)
  rw [show 2*(θ/2)=θ by ring] at h
  linear_combination 2*p*(1-p)*h + 4*p*(1-p)*hs

/-- The estimate holds on the entire fundamental Fourier interval. -/
theorem bernoulliChar_gaussian_bound (p θ : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (hθ : |θ|≤Real.pi) :
    ‖bernoulliChar p θ‖ ≤ Real.exp (-(2*p*(1-p)/Real.pi^2)*θ^2) := by
  have hcos := Real.cos_le_one_sub_mul_cos_sq hθ
  have hpq : 0≤p*(1-p) := mul_nonneg hp (sub_nonneg.mpr hp1)
  have he := Real.add_one_le_exp (-(4*p*(1-p)/Real.pi^2)*θ^2)
  have hs : ‖bernoulliChar p θ‖^2 ≤ Real.exp (-(4*p*(1-p)/Real.pi^2)*θ^2) := by
    rw [bernoulliChar_norm_sq]
    calc
      _ ≤ 1-(4*p*(1-p)/Real.pi^2)*θ^2 := by
        have := mul_le_mul_of_nonneg_left hcos (show 0≤2*p*(1-p) by nlinarith)
        linear_combination this
      _ ≤ _ := by linarith
  have hex : Real.exp (-(4*p*(1-p)/Real.pi^2)*θ^2) =
      (Real.exp (-(2*p*(1-p)/Real.pi^2)*θ^2))^2 := by
    rw [pow_two (Real.exp _), ← Real.exp_add]
    congr 1
    ring
  rw [hex] at hs
  nlinarith [norm_nonneg (bernoulliChar p θ), Real.exp_pos (-(2*p*(1-p)/Real.pi^2)*θ^2)]

theorem bernoulli_product_gaussian_bound {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (p : ι → ℝ) (hp : ∀ i,0≤p i) (hp1 : ∀ i,p i≤1)
    (θ : ℝ) (hθ : |θ|≤Real.pi) :
    ‖∏ i,(bernoulliChar (p i) θ)^(n i)‖ ≤
      Real.exp (-(2*(∑ i,(n i:ℝ)*p i*(1-p i))/Real.pi^2)*θ^2) := by
  rw [norm_prod]
  simp_rw [norm_pow]
  calc
    _ ≤ ∏ i,(Real.exp (-(2*p i*(1-p i)/Real.pi^2)*θ^2))^(n i) :=
      Finset.prod_le_prod (fun i _ => by positivity)
        (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (bernoulliChar_gaussian_bound _ _ (hp i) (hp1 i) hθ) _)
    _ = _ := by
      simp_rw [← Real.exp_nat_mul, ← Real.exp_sum]
      congr 1
      simp only [neg_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring

end
end OptimalQuadrature.LeCamBlock

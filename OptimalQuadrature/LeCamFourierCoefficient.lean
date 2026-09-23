import OptimalQuadrature.LeCamBernoulliChord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Fourier extraction of finite lattice masses and Gaussian coefficient bounds. -/
namespace OptimalQuadrature.LeCamBlock
open Real MeasureTheory
open scoped BigOperators
noncomputable section

def latticeCharacter (k : ℤ) (θ : ℝ) : ℂ := Complex.exp ((k:ℂ)*θ*Complex.I)

theorem latticeCharacter_integral (k : ℤ) :
    (∫ θ in -π..π,latticeCharacter k θ) = if k=0 then (2*π:ℂ) else 0 := by
  by_cases hk : k=0
  · subst k
    simp only [latticeCharacter,Int.cast_zero,zero_mul,Complex.exp_zero,intervalIntegral.integral_const]
    change (((π-(-π):ℝ):ℂ)*1) = _
    push_cast
    ring
  rw [if_neg hk]
  have hc : (k:ℂ)*Complex.I≠0 := mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
  have he : (fun θ : ℝ => latticeCharacter k θ) =
      (fun θ : ℝ => Complex.exp (((k:ℂ)*Complex.I)*θ)) := by funext θ; unfold latticeCharacter; congr 1; ring
  rw [he,integral_exp_mul_complex hc]
  have hplus : ((k:ℂ)*Complex.I)*(π:ℝ) = (((k:ℝ)*π:ℝ):ℂ)*Complex.I := by push_cast; ring
  have hminus : ((k:ℂ)*Complex.I)*(-π:ℝ) = (-(((k:ℝ)*π:ℝ):ℂ))*Complex.I := by push_cast; ring
  rw [hplus,hminus,Complex.exp_mul_I,Complex.exp_mul_I]
  rw [Complex.cos_neg,Complex.sin_neg,← Complex.ofReal_sin,Real.sin_int_mul_pi]
  simp

theorem latticeCharacter_sub (j k : ℤ) (θ : ℝ) :
    latticeCharacter (j-k) θ = latticeCharacter (-k) θ*latticeCharacter j θ := by
  unfold latticeCharacter
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem latticeCharacter_norm (k : ℤ) (θ : ℝ) : ‖latticeCharacter k θ‖=1 := by
  unfold latticeCharacter
  rw [show (k:ℂ)*θ*Complex.I=(((k:ℝ)*θ:ℝ):ℂ)*Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Exact Fourier extraction for any finite real weighted lattice row. -/
theorem finite_lattice_coefficient {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (v : Ω → ℤ) (K : ℤ) :
    (∫ θ in -π..π, latticeCharacter (-K) θ *
      ∑ x,(w x:ℂ)*latticeCharacter (v x) θ) =
      (2*π:ℂ)*(∑ x,if v x=K then w x else 0 : ℝ) := by
  classical
  simp_rw [Finset.mul_sum,show ∀ x θ,latticeCharacter (-K) θ*((w x:ℂ)*latticeCharacter (v x) θ)=
    (w x:ℂ)*latticeCharacter (v x-K) θ by intros; rw [latticeCharacter_sub]; ring]
  rw [intervalIntegral.integral_finset_sum (fun x _ => by unfold latticeCharacter; apply Continuous.intervalIntegrable; fun_prop)]
  rw [Complex.ofReal_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  calc
    _ = (w x:ℂ)*(∫ θ in -π..π,latticeCharacter (v x-K) θ) := by
      exact intervalIntegral.integral_const_mul (a := -π) (b := π) (μ := volume) (w x:ℂ) (latticeCharacter (v x-K))
    _ = _ := by
      rw [latticeCharacter_integral]
      by_cases hx : v x=K
      · simp [hx]
        ring
      · simp [hx,sub_eq_zero]

/-- A global characteristic-function Gaussian majorant gives an explicit
coefficient bound, including the complete Fourier tail. -/
theorem finite_lattice_mass_le_gaussian {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (v : Ω → ℤ) (K : ℤ) (hw : ∀ x,0≤w x)
    (a : ℝ) (ha : 0<a)
    (hbound : ∀ θ,|θ|≤π → ‖∑ x,(w x:ℂ)*latticeCharacter (v x) θ‖≤exp (-a*θ^2)) :
    (∑ x,if v x=K then w x else 0) ≤ sqrt (π/a)/(2*π) := by
  classical
  let F := fun θ => latticeCharacter (-K) θ * ∑ x,(w x:ℂ)*latticeCharacter (v x) θ
  have hF : Continuous F := by unfold F latticeCharacter; fun_prop
  have hmass : 0≤∑ x,if v x=K then w x else 0 := Finset.sum_nonneg (fun x _ => by split_ifs; exact hw x; exact le_rfl)
  have he := finite_lattice_coefficient w v K
  have hn : ‖∫ θ in -π..π,F θ‖ = 2*π*(∑ x,if v x=K then w x else 0) := by
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hmass]
    rw [show (2*π:ℂ)=((2*π:ℝ):ℂ) by push_cast; rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have hi := intervalIntegral.norm_integral_le_integral_norm (f := F) (μ := volume) (by linarith [pi_pos] : -π≤π)
  rw [hn] at hi
  have hmono : (∫ θ in -π..π,‖F θ‖) ≤ ∫ θ in -π..π,exp (-a*θ^2) := by
    apply intervalIntegral.integral_mono_on (by linarith [pi_pos]) (hF.norm.intervalIntegrable _ _) (by apply Continuous.intervalIntegrable; fun_prop)
    intro θ hθ
    simpa [F,norm_mul,latticeCharacter_norm] using hbound θ (abs_le.mpr ⟨hθ.1,hθ.2⟩)
  have hfull : (∫ θ in -π..π,exp (-a*θ^2)) ≤ sqrt (π/a) := by
    rw [intervalIntegral.integral_of_le (by linarith [pi_pos])]
    exact (setIntegral_le_integral (integrable_exp_neg_mul_sq ha) (Filter.Eventually.of_forall (fun _ => (exp_pos _).le))).trans_eq (integral_gaussian a)
  exact (le_div_iff₀ (by positivity : 0<2*π)).mpr (by linarith)

end
end OptimalQuadrature.LeCamBlock

import OptimalQuadrature.LeCamBernoulliChord

/-! Explicit fractional Gaussian renormalization and contraction of jet remainders.
These are analytic function operators, not probability kernels. -/
namespace OptimalQuadrature.LeCamRenormalization
open Real
noncomputable section

def renormalize (s : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (exp s:ℂ)*f ((exp (-s/2):ℂ)*z)

theorem renormalize_zero (f : ℂ → ℂ) : renormalize 0 f=f := by
  funext z
  simp [renormalize]

theorem renormalize_add (s t : ℝ) (f : ℂ → ℂ) :
    renormalize (s+t) f=renormalize s (renormalize t f) := by
  funext z
  unfold renormalize
  rw [show -(s+t)/2=-t/2+-s/2 by ring,exp_add,exp_add]
  push_cast
  ring

theorem renormalize_sum (s : ℝ) (f g : ℂ → ℂ) :
    renormalize s (fun z => f z+g z)=fun z => renormalize s f z+renormalize s g z := by
  funext z
  simp [renormalize,mul_add]

theorem renormalize_monomial (s : ℝ) (c : ℂ) (k : ℕ) (z : ℂ) :
    renormalize s (fun w => c*w^k) z = (exp (s-(k:ℝ)*s/2):ℂ)*(c*z^k) := by
  have he : exp s*(exp (-s/2))^k=exp (s-(k:ℝ)*s/2) := by
    rw [← exp_nat_mul,← exp_add]
    congr 1
    ring
  change (exp s:ℂ)*(c*((exp (-s/2):ℂ)*z)^k) = _
  rw [mul_pow]
  have hc := congrArg (fun x : ℝ => (x:ℂ)) he
  simp only [Complex.ofReal_mul,Complex.ofReal_pow] at hc
  calc
    _ = ((exp s:ℂ)*(exp (-s/2):ℂ)^k)*(c*z^k) := by ring
    _ = _ := by rw [hc]

theorem renormalize_quadratic (s : ℝ) (c z : ℂ) :
    renormalize s (fun w => c*w^2) z=c*z^2 := by
  rw [renormalize_monomial]
  norm_num [show s-2*s/2=0 by ring]

theorem renormalize_cubic (s : ℝ) (c z : ℂ) :
    renormalize s (fun w => c*w^3) z=(exp (-s/2):ℂ)*(c*z^3) := by
  rw [renormalize_monomial]
  simp only [Nat.cast_ofNat,show s-3*s/2=-s/2 by ring]

/-- A quantified analytic remainder bound is transported, not assumed zero. -/
theorem renormalize_remainder_bound (s ρ C : ℝ) (k : ℕ) (R : ℂ → ℂ)
    (hs : 0≤s) (hR : ∀ z,‖z‖≤ρ → ‖R z‖≤C*‖z‖^k)
    (z : ℂ) (hz : ‖z‖≤ρ) :
    ‖renormalize s R z‖ ≤ C*exp (s-(k:ℝ)*s/2)*‖z‖^k := by
  have hscale : exp (-s/2)≤1 := exp_le_one_iff.mpr (by linarith)
  have hn : ‖(exp (-s/2):ℂ)*z‖=exp (-s/2)*‖z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_exp]
  have hmem : ‖(exp (-s/2):ℂ)*z‖≤ρ := by
    rw [hn]
    exact (mul_le_of_le_one_left (norm_nonneg z) hscale).trans hz
  have h := mul_le_mul_of_nonneg_left (hR _ hmem) (exp_pos s).le
  have he : exp s*(exp (-s/2))^k=exp (s-(k:ℝ)*s/2) := by
    rw [← exp_nat_mul,← exp_add]
    congr 1
    ring
  unfold renormalize
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_exp]
  rw [hn,mul_pow] at h
  calc
    _ ≤ exp s*(C*((exp (-s/2))^k*‖z‖^k)) := h
    _ = C*(exp s*(exp (-s/2))^k)*‖z‖^k := by ring
    _ = _ := by rw [he]

/-- The fourth-order ideal contracts by exp(-s). -/
theorem fourth_remainder_contraction (s ρ C : ℝ) (R : ℂ → ℂ)
    (hs : 0≤s) (hR : ∀ z,‖z‖≤ρ → ‖R z‖≤C*‖z‖^4)
    (z : ℂ) (hz : ‖z‖≤ρ) :
    ‖renormalize s R z‖ ≤ C*exp (-s)*‖z‖^4 := by
  simpa only [Nat.cast_ofNat,show s-4*s/2=-s by ring] using
    renormalize_remainder_bound s ρ C 4 R hs hR z hz

/-- A three-jet and a controlled residual give a controlled renormalized jet. -/
theorem renormalize_three_jet (s ρ C : ℝ) (a b : ℂ) (R : ℂ → ℂ)
    (hs : 0≤s) (hR : ∀ z,‖z‖≤ρ → ‖R z‖≤C*‖z‖^4)
    (z : ℂ) (hz : ‖z‖≤ρ) :
    ‖renormalize s (fun w => a*w^2+b*w^3+R w) z -
      (a*z^2+(exp (-s/2):ℂ)*(b*z^3))‖ ≤ C*exp (-s)*‖z‖^4 := by
  rw [renormalize_sum,renormalize_sum]
  dsimp only
  rw [renormalize_quadratic,renormalize_cubic]
  simpa only [add_sub_cancel_left] using fourth_remainder_contraction s ρ C R hs hR z hz

end
end OptimalQuadrature.LeCamRenormalization

import OptimalQuadrature.OperatorCore
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# Finite angular discriminant Hessian

This file proves the analytic step which was previously only represented by a
Hessian-convention package.  For two distinct points on the unit circle, the
negative logarithm of their squared chord distance has second angular
derivative twice the inverse-square chord weight.  Consequently one half of
the many-body Hessian has exactly the normalization used by `chordLaplacian`.

Using the *squared* Vandermonde discriminant and then taking its absolute
square doubles this potential.  Thus the normalization here corresponds to
`-log |Vandermonde|²`, or equivalently one half of
`-log |discriminant|²` when `discriminant = Vandermonde²`.
-/

namespace OptimalQuadrature
namespace FiniteDiscriminantHessian

/-- Squared distance from `1` to the unit-circle point of angle `x`. -/
noncomputable def unitChordSq (x : ℝ) : ℝ := 2 - 2 * Real.cos x

/-- The pair collision potential with the normalization whose half-Hessian is
the inverse-square chord Laplacian. -/
noncomputable def pairCollisionPotential (x : ℝ) : ℝ :=
  -Real.log (unitChordSq x)

noncomputable def pairCollisionScore (x : ℝ) : ℝ :=
  -(2 * Real.sin x / unitChordSq x)

noncomputable def pairCollisionCurvature (x : ℝ) : ℝ :=
  2 / unitChordSq x

theorem unitChordSq_eq_normSq_one_sub_exp (x : ℝ) :
    unitChordSq x = Complex.normSq (1 - Complex.exp (x * Complex.I)) := by
  rw [Complex.normSq_apply]
  rw [show (1 - Complex.exp (x * Complex.I)).re = 1 - Real.cos x by
        simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re],
      show (1 - Complex.exp (x * Complex.I)).im = -Real.sin x by
        simp only [Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]]
  unfold unitChordSq
  nlinarith [Real.sin_sq_add_cos_sq x]

theorem unitChordSq_pos_of_exp_ne_one {x : ℝ}
    (hx : Complex.exp (x * Complex.I) ≠ 1) :
    0 < unitChordSq x := by
  rw [unitChordSq_eq_normSq_one_sub_exp]
  exact Complex.normSq_pos.mpr (sub_ne_zero.mpr hx.symm)

theorem unitChordSq_hasDerivAt (x : ℝ) :
    HasDerivAt unitChordSq (2 * Real.sin x) x := by
  simpa [unitChordSq] using
    (hasDerivAt_const x (2 : ℝ)).sub
      ((hasDerivAt_const x (2 : ℝ)).mul (Real.hasDerivAt_cos x))

theorem pairCollisionPotential_hasDerivAt {x : ℝ}
    (hx : unitChordSq x ≠ 0) :
    HasDerivAt pairCollisionPotential (pairCollisionScore x) x := by
  simpa [pairCollisionPotential, pairCollisionScore, div_eq_mul_inv, mul_comm] using
    ((Real.hasDerivAt_log hx).comp x (unitChordSq_hasDerivAt x)).neg

theorem pairCollisionScore_hasDerivAt {x : ℝ}
    (hx : unitChordSq x ≠ 0) :
    HasDerivAt pairCollisionScore (pairCollisionCurvature x) x := by
  have hnum : HasDerivAt (fun y : ℝ => 2 * Real.sin y) (2 * Real.cos x) x := by
    simpa using (hasDerivAt_const x (2 : ℝ)).mul (Real.hasDerivAt_sin x)
  have hquot := hnum.div (unitChordSq_hasDerivAt x) hx
  convert hquot.neg using 1
  · unfold pairCollisionCurvature unitChordSq
    have hden : 1 - Real.cos x ≠ 0 := by
      intro h
      apply hx
      unfold unitChordSq
      nlinarith
    field_simp [hden]
    nlinarith [Real.sin_sq_add_cos_sq x]

/-- The actual second-derivative statement for the pair potential. -/
theorem pairCollisionPotential_hasSecondDerivAt {x : ℝ}
    (hx : unitChordSq x ≠ 0) :
    HasDerivAt pairCollisionPotential (pairCollisionScore x) x ∧
      HasDerivAt pairCollisionScore (pairCollisionCurvature x) x :=
  ⟨pairCollisionPotential_hasDerivAt hx,
    pairCollisionScore_hasDerivAt hx⟩

/-- On the unit circle, half the pair curvature is precisely the existing
inverse-square chord weight. -/
theorem half_pairCollisionCurvature_eq_inverseSquareChordWeight
    {x : ℝ} (hx : Complex.exp (x * Complex.I) ≠ 1) :
    (1 / 2 : ℝ) * pairCollisionCurvature x =
      inverseSquareChordWeight (fun b : Bool => if b then Complex.exp (x * Complex.I) else 1)
        false true := by
  rw [inverseSquareChordWeight]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Complex.sq_norm, ← unitChordSq_eq_normSq_one_sub_exp]
  unfold pairCollisionCurvature
  field_simp [ne_of_gt (unitChordSq_pos_of_exp_ne_one hx)]

/-- Squared chord distance between two arbitrary unit-circle phases. -/
theorem unitChordSq_sub_eq_normSq_exp_sub_exp (a b : ℝ) :
    unitChordSq (a - b) =
      Complex.normSq (Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)) := by
  rw [Complex.normSq_apply]
  rw [show (Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)).re =
          Real.cos a - Real.cos b by
        simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re],
      show (Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)).im =
          Real.sin a - Real.sin b by
        simp only [Complex.sub_im, Complex.exp_ofReal_mul_I_im]]
  unfold unitChordSq
  rw [Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]

theorem half_pairCollisionCurvature_eq_inv_unitChordSq (x : ℝ) :
    (1 / 2 : ℝ) * pairCollisionCurvature x = (unitChordSq x)⁻¹ := by
  unfold pairCollisionCurvature
  ring

/-- Entrywise half-Hessian of the finite many-body collision potential.  The
diagonal is fixed by the scalar/rotation zero mode. -/
noncomputable def angularDiscriminantHalfHessian
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (theta : ι → ℝ) : Matrix ι ι ℂ :=
  fun i j =>
    if i = j then
      ((∑ k ∈ Finset.univ.erase i,
        (1 / 2 : ℝ) * pairCollisionCurvature (theta i - theta k)) : ℂ)
    else
      -(((1 / 2 : ℝ) * pairCollisionCurvature (theta i - theta j)) : ℂ)

/-- Finite discriminant-curvature theorem: one half of the angular Hessian of
`-log |Vandermonde|²` is exactly the inverse-square chord Laplacian already
used throughout the repository. -/
theorem angularDiscriminantHalfHessian_eq_chordLaplacian
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (theta : ι → ℝ) :
    angularDiscriminantHalfHessian theta =
      chordLaplacian (fun i => Complex.exp (theta i * Complex.I)) := by
  ext i j
  unfold angularDiscriminantHalfHessian chordLaplacian inverseSquareChordWeight
  by_cases hij : i = j
  · subst j
    simp only [↓reduceIte]
    congr 1
    funext k
    have hw : (1 / 2 : ℝ) * pairCollisionCurvature (theta i - theta k) =
        (‖Complex.exp (theta i * Complex.I) -
          Complex.exp (theta k * Complex.I)‖ ^ 2)⁻¹ := by
      rw [half_pairCollisionCurvature_eq_inv_unitChordSq,
        unitChordSq_sub_eq_normSq_exp_sub_exp, ← Complex.sq_norm]
    exact_mod_cast hw
  · simp only [hij, ↓reduceIte]
    congr 1
    have hw : (1 / 2 : ℝ) * pairCollisionCurvature (theta i - theta j) =
        (‖Complex.exp (theta i * Complex.I) -
          Complex.exp (theta j * Complex.I)‖ ^ 2)⁻¹ := by
      rw [half_pairCollisionCurvature_eq_inv_unitChordSq,
        unitChordSq_sub_eq_normSq_exp_sub_exp, ← Complex.sq_norm]
    exact_mod_cast hw

end FiniteDiscriminantHessian
end OptimalQuadrature

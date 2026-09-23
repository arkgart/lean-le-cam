import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OptimalQuadrature

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/--
Complex-native Hermitian condition. This keeps conjugation explicit instead of
silently treating complex matrices as real matrices.
-/
def IsHermitian (A : Matrix ι ι ℂ) : Prop :=
  ∀ i j, A j i = star (A i j)

/--
Exact finite-dimensional complex eigenpair equation. The matrix is complex, the
vector is complex, and the eigenvalue is complex unless a separate realness
certificate is supplied.
-/
structure ExactEigenpair (A : Matrix ι ι ℂ) (x : ι → ℂ) (lam : ℂ) : Prop where
  equation : ∀ i, (∑ j, A i j * x j) = lam * x i

/--
An exact eigenpair with the normalization used by residual certificates:
`sum_i normSq x_i = 1`, stated over `ℝ`.
-/
structure NormalizedExactEigenpair (A : Matrix ι ι ℂ) (x : ι → ℂ) (lam : ℂ) :
    Prop extends ExactEigenpair A x lam where
  normSq_sum_eq_one : (∑ i, Complex.normSq (x i)) = (1 : ℝ)

/--
Normalized exact eigenpair whose eigenvalue has been separately proved real.
This keeps the real spectral assumption explicit instead of inferring it from a
Hermitian convention.
-/
structure RealNormalizedExactEigenpair (A : Matrix ι ι ℂ) (x : ι → ℂ) (lam : ℂ) :
    Prop extends NormalizedExactEigenpair A x lam where
  eigenvalue_isReal : ∃ r : ℝ, lam = (r : ℂ)

/--
The full exact-center spectral package emitted when a residual certificate
declares Hermitian structure, real eigenvalue, unit vector, and zero residual.
-/
structure HermitianRealNormalizedExactEigenpair
    (A : Matrix ι ι ℂ) (x : ι → ℂ) (lam : ℂ) : Prop
    extends RealNormalizedExactEigenpair A x lam where
  hermitian : IsHermitian A

omit [DecidableEq ι] in
theorem exactEigenpair_of_residual_eq_zero
    {A : Matrix ι ι ℂ} {x : ι → ℂ} {lam : ℂ}
    (hres : ∀ i, (∑ j, A i j * x j) - lam * x i = 0) :
    ExactEigenpair A x lam := by
  refine ⟨?_⟩
  intro i
  exact sub_eq_zero.mp (hres i)

omit [DecidableEq ι] in
theorem exactEigenpair_residual_eq_zero
    {A : Matrix ι ι ℂ} {x : ι → ℂ} {lam : ℂ}
    (h : ExactEigenpair A x lam) :
    ∀ i, (∑ j, A i j * x j) - lam * x i = 0 := by
  intro i
  rw [h.equation i]
  ring

/-
Coordinatewise complex residual bounds imply a finite vector residual-energy
bound. The conclusion is explicitly real-valued via `Complex.normSq`; no order
on complex residual vectors is being used.
-/
omit [DecidableEq ι] in
theorem complex_residual_normSq_sum_le_card_mul
    (r : ι → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hr : ∀ i, ‖r i‖ ≤ ε) :
    (∑ i, Complex.normSq (r i)) ≤ (Fintype.card ι : ℝ) * ε ^ 2 := by
  classical
  calc
    (∑ i, Complex.normSq (r i))
        = ∑ i, ‖r i‖ ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          exact (Complex.sq_norm (r i)).symm
    _ ≤ ∑ _i : ι, ε ^ 2 := by
          apply Finset.sum_le_sum
          intro i _hi
          exact (sq_le_sq₀ (norm_nonneg (r i)) hε).2 (hr i)
    _ = (Fintype.card ι : ℝ) * ε ^ 2 := by
          simp

/--
The sesquilinear quadratic form `x^* A x`. Positivity statements about complex
operators should be expressed through this form, not through an order on `ℂ`.
-/
noncomputable def quadraticForm (A : Matrix ι ι ℂ) (x : ι → ℂ) : ℂ :=
  ∑ i, star (x i) * (∑ j, A i j * x j)

/-
Rayleigh quotient identity for a normalized exact complex eigenpair. The
normalization is real-valued via `Complex.normSq`, while the quadratic form and
eigenvalue equality are complex-valued.
-/
omit [DecidableEq ι] in
theorem quadraticForm_eq_eigenvalue_of_normalized_exactEigenpair
    {A : Matrix ι ι ℂ} {x : ι → ℂ} {lam : ℂ}
    (h : NormalizedExactEigenpair A x lam) :
    quadraticForm A x = lam := by
  unfold quadraticForm
  calc
    (∑ i, star (x i) * (∑ j, A i j * x j))
        = ∑ i, star (x i) * (lam * x i) := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          rw [h.equation i]
    _ = lam * (∑ i, (Complex.normSq (x i) : ℂ)) := by
          calc
            (∑ i, star (x i) * (lam * x i))
                = ∑ i, lam * (star (x i) * x i) := by
                  refine Finset.sum_congr rfl ?_
                  intro i _hi
                  ring
            _ = ∑ i, lam * (Complex.normSq (x i) : ℂ) := by
                  refine Finset.sum_congr rfl ?_
                  intro i _hi
                  have hnorm :
                      star (x i) * x i = (Complex.normSq (x i) : ℂ) := by
                    simpa [Complex.star_def] using
                      (Complex.normSq_eq_conj_mul_self (z := x i)).symm
                  rw [hnorm]
            _ = lam * (∑ i, (Complex.normSq (x i) : ℂ)) := by
                  rw [Finset.mul_sum]
    _ = lam := by
          have hsum_one :
              (∑ i, (Complex.normSq (x i) : ℂ)) = (1 : ℂ) := by
            simpa using congrArg (fun t : ℝ => (t : ℂ)) h.normSq_sum_eq_one
          rw [hsum_one]
          simp

omit [DecidableEq ι] in
theorem star_quadraticForm_eq_self_of_isHermitian
    {A : Matrix ι ι ℂ} {x : ι → ℂ}
    (hA : IsHermitian A) :
    star (quadraticForm A x) = quadraticForm A x := by
  classical
  unfold quadraticForm
  calc
    star (∑ i, star (x i) * ∑ j, A i j * x j)
        = ∑ i, star (∑ j, A i j * x j) * x i := by
          simp [star_sum, mul_comm]
    _ = ∑ i, (∑ j, star (x j) * A j i) * x i := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          congr 1
          calc
            star (∑ j, A i j * x j)
                = ∑ j, star (A i j * x j) := by simp [star_sum]
            _ = ∑ j, star (x j) * A j i := by
                  refine Finset.sum_congr rfl ?_
                  intro j _hj
                  rw [star_mul, ← hA i j]
    _ = ∑ i, ∑ j, (star (x j) * A j i) * x i := by
          simp [Finset.sum_mul]
    _ = ∑ j, ∑ i, (star (x j) * A j i) * x i := by
          rw [Finset.sum_comm]
    _ = ∑ j, star (x j) * ∑ i, A j i * x i := by
          refine Finset.sum_congr rfl ?_
          intro j _hj
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i _hi
          ring
    _ = ∑ i, star (x i) * ∑ j, A i j * x j := by
          rfl

theorem complex_eq_real_of_star_eq_self {z : ℂ} (hz : star z = z) :
    ∃ r : ℝ, z = (r : ℂ) := by
  refine ⟨z.re, ?_⟩
  apply Complex.ext
  · simp
  · have him := congrArg Complex.im hz
    simp [Complex.conj_im] at him
    have hz_im : z.im = 0 := by linarith
    simpa using hz_im

omit [DecidableEq ι] in
theorem quadraticForm_isReal_of_isHermitian
    {A : Matrix ι ι ℂ} {x : ι → ℂ}
    (hA : IsHermitian A) :
    ∃ r : ℝ, quadraticForm A x = (r : ℂ) :=
  complex_eq_real_of_star_eq_self (star_quadraticForm_eq_self_of_isHermitian hA)

omit [DecidableEq ι] in
theorem eigenvalue_isReal_of_isHermitian_normalizedExactEigenpair
    {A : Matrix ι ι ℂ} {x : ι → ℂ} {lam : ℂ}
    (hA : IsHermitian A) (hx : NormalizedExactEigenpair A x lam) :
    ∃ r : ℝ, lam = (r : ℂ) := by
  obtain ⟨r, hquad⟩ := quadraticForm_isReal_of_isHermitian (A := A) (x := x) hA
  refine ⟨r, ?_⟩
  exact (quadraticForm_eq_eigenvalue_of_normalized_exactEigenpair hx).symm.trans hquad

/--
A positive semidefinite Hermitian matrix over `ℂ`: Hermitian, and every
quadratic form value is a nonnegative real embedded into `ℂ`.
-/
structure IsHermitianPSD (A : Matrix ι ι ℂ) : Prop where
  hermitian : IsHermitian A
  quadratic_nonneg_real :
    ∀ x : ι → ℂ, ∃ r : ℝ, 0 ≤ r ∧ quadraticForm A x = (r : ℂ)

omit [DecidableEq ι] in
theorem eigenvalue_nonnegative_real_of_psd_normalized_exactEigenpair
    {A : Matrix ι ι ℂ} {x : ι → ℂ} {lam : ℂ}
    (hA : IsHermitianPSD A) (hx : NormalizedExactEigenpair A x lam) :
    ∃ r : ℝ, 0 ≤ r ∧ lam = (r : ℂ) := by
  obtain ⟨r, hr_nonneg, hquad⟩ := hA.quadratic_nonneg_real x
  refine ⟨r, hr_nonneg, ?_⟩
  exact (quadraticForm_eq_eigenvalue_of_normalized_exactEigenpair hx).symm.trans hquad

omit [Fintype ι] [DecidableEq ι] in
theorem zero_isHermitian : IsHermitian (0 : Matrix ι ι ℂ) := by
  intro i j
  simp

/--
The real inverse-square chord weight between two complex sample points. It is
real and nonnegative by construction; the corresponding matrix entries are
embedded into `ℂ` only after the real weight has been formed.
-/
noncomputable def inverseSquareChordWeight (z : ι → ℂ) (i j : ι) : ℝ :=
  (‖z i - z j‖ ^ 2)⁻¹

omit [Fintype ι] [DecidableEq ι] in
theorem inverseSquareChordWeight_nonneg (z : ι → ℂ) (i j : ι) :
    0 ≤ inverseSquareChordWeight z i j := by
  unfold inverseSquareChordWeight
  positivity

omit [Fintype ι] [DecidableEq ι] in
theorem inverseSquareChordWeight_comm (z : ι → ℂ) (i j : ι) :
    inverseSquareChordWeight z i j = inverseSquareChordWeight z j i := by
  unfold inverseSquareChordWeight
  rw [norm_sub_rev]

omit [Fintype ι] [DecidableEq ι] in
theorem inverseSquareChordWeight_translate (z : ι → ℂ) (a : ℂ) (i j : ι) :
    inverseSquareChordWeight (fun k => a + z k) i j =
      inverseSquareChordWeight z i j := by
  unfold inverseSquareChordWeight
  have hsub : (a + z i) - (a + z j) = z i - z j := by
    ring
  rw [hsub]

omit [Fintype ι] [DecidableEq ι] in
theorem inverseSquareChordWeight_unit_complex_mul (z : ι → ℂ) {u : ℂ}
    (hu : ‖u‖ = 1) (i j : ι) :
    inverseSquareChordWeight (fun k => u * z k) i j =
      inverseSquareChordWeight z i j := by
  unfold inverseSquareChordWeight
  have hsub : u * z i - u * z j = u * (z i - z j) := by
    ring
  rw [hsub, Complex.norm_mul, hu, one_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem inverseSquareChordWeight_euclidean_isometry (z : ι → ℂ) (a : ℂ) {u : ℂ}
    (hu : ‖u‖ = 1) (i j : ι) :
    inverseSquareChordWeight (fun k => a + u * z k) i j =
      inverseSquareChordWeight z i j := by
  unfold inverseSquareChordWeight
  have hsub : (a + u * z i) - (a + u * z j) = u * (z i - z j) := by
    ring
  rw [hsub, Complex.norm_mul, hu, one_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem inverseSquareChordWeight_real_scale (z : ι → ℂ) {scaleFactor : ℝ}
    (hscale : 0 < scaleFactor) (i j : ι) :
    inverseSquareChordWeight (fun k => (scaleFactor : ℂ) * z k) i j =
      (scaleFactor ^ 2)⁻¹ * inverseSquareChordWeight z i j := by
  unfold inverseSquareChordWeight
  have hsub :
      (scaleFactor : ℂ) * z i - (scaleFactor : ℂ) * z j =
        (scaleFactor : ℂ) * (z i - z j) := by
    ring
  rw [hsub, Complex.norm_mul]
  have hnorm : ‖(scaleFactor : ℂ)‖ = scaleFactor := by
    simpa [Complex.norm_real] using abs_of_pos hscale
  rw [hnorm, mul_pow, mul_inv_rev]
  ring

/--
The off-diagonal real graph weight used by the chord Laplacian. It is zero on
the diagonal and equals the inverse-square chord weight off the diagonal.
-/
noncomputable def chordOffdiagWeight (z : ι → ℂ) (i j : ι) : ℝ :=
  if i = j then 0 else inverseSquareChordWeight z i j

omit [Fintype ι] in
theorem chordOffdiagWeight_nonneg (z : ι → ℂ) (i j : ι) :
    0 ≤ chordOffdiagWeight z i j := by
  unfold chordOffdiagWeight
  split_ifs
  · norm_num
  · exact inverseSquareChordWeight_nonneg z i j

omit [Fintype ι] in
theorem chordOffdiagWeight_comm (z : ι → ℂ) (i j : ι) :
    chordOffdiagWeight z i j = chordOffdiagWeight z j i := by
  unfold chordOffdiagWeight
  by_cases hij : i = j
  · subst j
    simp
  · have hji : j ≠ i := fun h => hij h.symm
    simp [hij, hji, inverseSquareChordWeight_comm z i j]

omit [Fintype ι] in
theorem chordOffdiagWeight_translate (z : ι → ℂ) (a : ℂ) (i j : ι) :
    chordOffdiagWeight (fun k => a + z k) i j =
      chordOffdiagWeight z i j := by
  unfold chordOffdiagWeight
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, inverseSquareChordWeight_translate z a i j]

omit [Fintype ι] in
theorem chordOffdiagWeight_unit_complex_mul (z : ι → ℂ) {u : ℂ}
    (hu : ‖u‖ = 1) (i j : ι) :
    chordOffdiagWeight (fun k => u * z k) i j =
      chordOffdiagWeight z i j := by
  unfold chordOffdiagWeight
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, inverseSquareChordWeight_unit_complex_mul z hu i j]

omit [Fintype ι] in
theorem chordOffdiagWeight_euclidean_isometry (z : ι → ℂ) (a : ℂ) {u : ℂ}
    (hu : ‖u‖ = 1) (i j : ι) :
    chordOffdiagWeight (fun k => a + u * z k) i j =
      chordOffdiagWeight z i j := by
  unfold chordOffdiagWeight
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, inverseSquareChordWeight_euclidean_isometry z a hu i j]

omit [Fintype ι] in
theorem chordOffdiagWeight_real_scale (z : ι → ℂ) {scaleFactor : ℝ}
    (hscale : 0 < scaleFactor) (i j : ι) :
    chordOffdiagWeight (fun k => (scaleFactor : ℂ) * z k) i j =
      (scaleFactor ^ 2)⁻¹ * chordOffdiagWeight z i j := by
  unfold chordOffdiagWeight
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, inverseSquareChordWeight_real_scale z hscale i j]

/--
The finite complex boundary Laplacian associated to a complex point
configuration. Diagonal entries are real row sums; off-diagonal entries are the
negative real inverse-square chord weights embedded in `ℂ`.
-/
noncomputable def chordLaplacian (z : ι → ℂ) : Matrix ι ι ℂ :=
  fun i j =>
    if i = j then
      ((∑ k ∈ Finset.univ.erase i, inverseSquareChordWeight z i k) : ℂ)
    else
      -((inverseSquareChordWeight z i j) : ℂ)

theorem chordLaplacian_translate (z : ι → ℂ) (a : ℂ) :
    chordLaplacian (fun k => a + z k) = chordLaplacian z := by
  classical
  ext i j
  unfold chordLaplacian
  by_cases hij : i = j
  · subst j
    simp [inverseSquareChordWeight_translate z a]
  · simp [hij, inverseSquareChordWeight_translate z a i j]

theorem chordLaplacian_unit_complex_mul (z : ι → ℂ) {u : ℂ}
    (hu : ‖u‖ = 1) :
    chordLaplacian (fun k => u * z k) = chordLaplacian z := by
  classical
  ext i j
  unfold chordLaplacian
  by_cases hij : i = j
  · subst j
    simp [inverseSquareChordWeight_unit_complex_mul z hu]
  · simp [hij, inverseSquareChordWeight_unit_complex_mul z hu i j]

theorem chordLaplacian_euclidean_isometry (z : ι → ℂ) (a : ℂ) {u : ℂ}
    (hu : ‖u‖ = 1) :
    chordLaplacian (fun k => a + u * z k) = chordLaplacian z := by
  classical
  ext i j
  unfold chordLaplacian
  by_cases hij : i = j
  · subst j
    simp [inverseSquareChordWeight_euclidean_isometry z a hu]
  · simp [hij, inverseSquareChordWeight_euclidean_isometry z a hu i j]

theorem chordLaplacian_real_scale (z : ι → ℂ) {scaleFactor : ℝ}
    (hscale : 0 < scaleFactor) :
    chordLaplacian (fun k => (scaleFactor : ℂ) * z k) =
      fun i j => ((scaleFactor ^ 2)⁻¹ : ℂ) * chordLaplacian z i j := by
  classical
  ext i j
  unfold chordLaplacian
  by_cases hij : i = j
  · subst j
    simp only [↓reduceIte]
    have hsum :
        (∑ k ∈ Finset.univ.erase i,
          inverseSquareChordWeight (fun k => (scaleFactor : ℂ) * z k) i k) =
          (scaleFactor ^ 2)⁻¹ *
            (∑ k ∈ Finset.univ.erase i, inverseSquareChordWeight z i k) := by
      calc
        (∑ k ∈ Finset.univ.erase i,
          inverseSquareChordWeight (fun k => (scaleFactor : ℂ) * z k) i k)
            = ∑ k ∈ Finset.univ.erase i,
                (scaleFactor ^ 2)⁻¹ * inverseSquareChordWeight z i k := by
                refine Finset.sum_congr rfl ?_
                intro k _hk
                exact inverseSquareChordWeight_real_scale z hscale i k
        _ = (scaleFactor ^ 2)⁻¹ *
              (∑ k ∈ Finset.univ.erase i, inverseSquareChordWeight z i k) := by
              rw [Finset.mul_sum]
    exact_mod_cast hsum
  · simp [hij, inverseSquareChordWeight_real_scale z hscale i j]

/--
The ordered real Dirichlet energy of the finite chord graph. The factor `1/2`
compensates for summing both orientations of each unordered edge.
-/
noncomputable def chordDirichletEnergy (z : ι → ℂ) (x : ι → ℂ) : ℝ :=
  (∑ i, ∑ j, chordOffdiagWeight z i j * Complex.normSq (x i - x j)) / 2

theorem chordDirichletEnergy_translate (z : ι → ℂ) (a : ℂ) (x : ι → ℂ) :
    chordDirichletEnergy (fun k => a + z k) x =
      chordDirichletEnergy z x := by
  unfold chordDirichletEnergy
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _hi
  refine Finset.sum_congr rfl ?_
  intro j _hj
  rw [chordOffdiagWeight_translate z a i j]

theorem chordDirichletEnergy_unit_complex_mul (z : ι → ℂ) {u : ℂ}
    (hu : ‖u‖ = 1) (x : ι → ℂ) :
    chordDirichletEnergy (fun k => u * z k) x =
      chordDirichletEnergy z x := by
  unfold chordDirichletEnergy
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _hi
  refine Finset.sum_congr rfl ?_
  intro j _hj
  rw [chordOffdiagWeight_unit_complex_mul z hu i j]

theorem chordDirichletEnergy_euclidean_isometry (z : ι → ℂ) (a : ℂ) {u : ℂ}
    (hu : ‖u‖ = 1) (x : ι → ℂ) :
    chordDirichletEnergy (fun k => a + u * z k) x =
      chordDirichletEnergy z x := by
  unfold chordDirichletEnergy
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _hi
  refine Finset.sum_congr rfl ?_
  intro j _hj
  rw [chordOffdiagWeight_euclidean_isometry z a hu i j]

theorem chordDirichletEnergy_real_scale (z : ι → ℂ) {scaleFactor : ℝ}
    (hscale : 0 < scaleFactor) (x : ι → ℂ) :
    chordDirichletEnergy (fun k => (scaleFactor : ℂ) * z k) x =
      (scaleFactor ^ 2)⁻¹ * chordDirichletEnergy z x := by
  unfold chordDirichletEnergy
  have hsum :
      (∑ i, ∑ j,
        chordOffdiagWeight (fun k => (scaleFactor : ℂ) * z k) i j *
          Complex.normSq (x i - x j)) =
        (scaleFactor ^ 2)⁻¹ *
          (∑ i, ∑ j, chordOffdiagWeight z i j *
            Complex.normSq (x i - x j)) := by
    calc
      (∑ i, ∑ j,
        chordOffdiagWeight (fun k => (scaleFactor : ℂ) * z k) i j *
          Complex.normSq (x i - x j))
          = ∑ i, ∑ j,
              ((scaleFactor ^ 2)⁻¹ * chordOffdiagWeight z i j) *
                Complex.normSq (x i - x j) := by
              refine Finset.sum_congr rfl ?_
              intro i _hi
              refine Finset.sum_congr rfl ?_
              intro j _hj
              rw [chordOffdiagWeight_real_scale z hscale i j]
      _ = ∑ i, ∑ j,
            (scaleFactor ^ 2)⁻¹ *
              (chordOffdiagWeight z i j * Complex.normSq (x i - x j)) := by
            refine Finset.sum_congr rfl ?_
            intro i _hi
            refine Finset.sum_congr rfl ?_
            intro j _hj
            ring
      _ = ∑ i,
            (scaleFactor ^ 2)⁻¹ *
              (∑ j, chordOffdiagWeight z i j * Complex.normSq (x i - x j)) := by
            refine Finset.sum_congr rfl ?_
            intro i _hi
            rw [Finset.mul_sum]
      _ = (scaleFactor ^ 2)⁻¹ *
          (∑ i, ∑ j, chordOffdiagWeight z i j *
            Complex.normSq (x i - x j)) := by
            rw [Finset.mul_sum]
  rw [hsum]
  ring

theorem chordDirichletEnergy_nonneg (z : ι → ℂ) (x : ι → ℂ) :
    0 ≤ chordDirichletEnergy z x := by
  unfold chordDirichletEnergy
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro i _hi
    apply Finset.sum_nonneg
    intro j _hj
    exact mul_nonneg
      (chordOffdiagWeight_nonneg z i j)
      (Complex.normSq_nonneg (x i - x j))
  · norm_num

/--
The chord Laplacian is Hermitian because its weights are real and symmetric.
This is the formal complex/Hermitian counterpart of the paper's statement that
the inverse-square chord construction is a graph Laplacian with complex
geometry but real symmetric weights.
-/
theorem chordLaplacian_isHermitian (z : ι → ℂ) :
    IsHermitian (chordLaplacian z) := by
  intro i j
  unfold chordLaplacian
  by_cases hij : i = j
  · subst j
    simp
  · have hji : j ≠ i := fun h => hij h.symm
    simp [hij, hji, inverseSquareChordWeight_comm z i j]

/--
Each row of the chord Laplacian sums to zero. This is the finite graph-Laplacian
part of the construction: diagonal row sums cancel the negative off-diagonal
weights, over `ℂ`, after the real weights have been embedded.
-/
theorem chordLaplacian_row_sum_zero (z : ι → ℂ) (i : ι) :
    (∑ j, chordLaplacian z i j) = 0 := by
  classical
  rw [← Finset.sum_erase_add (Finset.univ : Finset ι)
    (fun j => chordLaplacian z i j) (Finset.mem_univ i)]
  have hoff : (∑ x ∈ (Finset.univ.erase i), chordLaplacian z i x) =
      -((∑ x ∈ (Finset.univ.erase i), inverseSquareChordWeight z i x) : ℂ) := by
    calc
      (∑ x ∈ (Finset.univ.erase i), chordLaplacian z i x)
          = ∑ x ∈ (Finset.univ.erase i), -((inverseSquareChordWeight z i x) : ℂ) := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              unfold chordLaplacian
              have hne : i ≠ x := by
                exact fun h => (Finset.mem_erase.mp hx).1 h.symm
              simp [hne]
      _ = -((∑ x ∈ (Finset.univ.erase i), inverseSquareChordWeight z i x) : ℂ) := by
              simp
  have hdiag : chordLaplacian z i i =
      ((∑ x ∈ (Finset.univ.erase i), inverseSquareChordWeight z i x) : ℂ) := by
    unfold chordLaplacian
    simp
  rw [hoff, hdiag]
  abel

/--
Constants lie in the kernel of the chord Laplacian, stated directly as the
row action on a constant complex vector.
-/
theorem chordLaplacian_apply_const_zero (z : ι → ℂ) (c : ℂ) (i : ι) :
    (∑ j, chordLaplacian z i j * c) = 0 := by
  rw [← Finset.sum_mul]
  simp [chordLaplacian_row_sum_zero z i]

/--
Row action of the chord Laplacian on an arbitrary complex vector. This is the
finite weighted-difference form of the graph Laplacian:
`(Q x)_i = sum_{j ≠ i} w_{ij} (x_i - x_j)`.
-/
theorem chordLaplacian_row_action_eq (z : ι → ℂ) (x : ι → ℂ) (i : ι) :
    (∑ j, chordLaplacian z i j * x j) =
      ∑ j ∈ Finset.univ.erase i,
        ((inverseSquareChordWeight z i j : ℂ) * (x i - x j)) := by
  classical
  rw [← Finset.sum_erase_add (Finset.univ : Finset ι)
    (fun j => chordLaplacian z i j * x j) (Finset.mem_univ i)]
  have hoff : (∑ j ∈ (Finset.univ.erase i), chordLaplacian z i j * x j) =
      ∑ j ∈ (Finset.univ.erase i), -((inverseSquareChordWeight z i j : ℂ) * x j) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    unfold chordLaplacian
    have hne : i ≠ j := by
      exact fun h => (Finset.mem_erase.mp hj).1 h.symm
    simp [hne]
  have hdiag : chordLaplacian z i i * x i =
      ((∑ j ∈ (Finset.univ.erase i), inverseSquareChordWeight z i j) : ℂ) * x i := by
    unfold chordLaplacian
    simp
  rw [hoff, hdiag, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _hj
  ring

/--
The same row action written over all indices using the zero diagonal
off-diagonal weight. This form is convenient for double-sum symmetrization.
-/
theorem chordLaplacian_row_action_full (z : ι → ℂ) (x : ι → ℂ) (i : ι) :
    (∑ j, chordLaplacian z i j * x j) =
      ∑ j, ((chordOffdiagWeight z i j : ℂ) * (x i - x j)) := by
  classical
  rw [chordLaplacian_row_action_eq]
  rw [← Finset.sum_erase_add (Finset.univ : Finset ι)
    (fun j => ((chordOffdiagWeight z i j : ℂ) * (x i - x j)))
    (Finset.mem_univ i)]
  have hzero : ((chordOffdiagWeight z i i : ℂ) * (x i - x i)) = 0 := by
    simp [chordOffdiagWeight]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hne : i ≠ j := by
    exact fun h => (Finset.mem_erase.mp hj).1 h.symm
  simp [chordOffdiagWeight, hne]

/--
Pairwise complex algebra behind the graph-energy identity.
-/
theorem chordLaplacian_pair_contribution_eq_normSq (a b : ℂ) :
    star a * (a - b) + star b * (b - a) =
      (Complex.normSq (a - b) : ℂ) := by
  calc
    star a * (a - b) + star b * (b - a) =
        star (a - b) * (a - b) := by
          rw [star_sub]
          ring
    _ = (Complex.normSq (a - b) : ℂ) := by
          rw [mul_comm]
          exact Complex.mul_conj (a - b)

/--
Reusable assumptions for graph-Laplacian weights. The weights are explicitly
real, symmetric, and nonnegative before being embedded into `ℂ`.
-/
structure RealSymmetricNonnegativeWeight (w : ι → ι → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ w i j
  symmetric : ∀ i j, w i j = w j i

/--
Complex graph Laplacian induced by real symmetric off-diagonal weights.
Diagonal entries are real row sums; off-diagonal entries are negative real
weights embedded into `ℂ`.
-/
noncomputable def weightedGraphLaplacian (w : ι → ι → ℝ) : Matrix ι ι ℂ :=
  fun i j =>
    if i = j then
      ((∑ k ∈ Finset.univ.erase i, w i k) : ℂ)
    else
      -((w i j) : ℂ)

/--
Real Dirichlet energy for a weighted graph acting on complex vectors.
-/
noncomputable def weightedGraphDirichletEnergy
    (w : ι → ι → ℝ) (x : ι → ℂ) : ℝ :=
  (∑ i, ∑ j, w i j * Complex.normSq (x i - x j)) / 2

omit [DecidableEq ι] in
theorem weightedGraphDirichletEnergy_nonneg {w : ι → ι → ℝ}
    (hw : RealSymmetricNonnegativeWeight w) (x : ι → ℂ) :
    0 ≤ weightedGraphDirichletEnergy w x := by
  unfold weightedGraphDirichletEnergy
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro i _hi
    apply Finset.sum_nonneg
    intro j _hj
    exact mul_nonneg (hw.nonneg i j) (Complex.normSq_nonneg (x i - x j))
  · norm_num

theorem weightedGraphLaplacian_isHermitian {w : ι → ι → ℝ}
    (hw : RealSymmetricNonnegativeWeight w) :
    IsHermitian (weightedGraphLaplacian w) := by
  intro i j
  unfold weightedGraphLaplacian
  by_cases hij : i = j
  · subst j
    simp
  · have hji : j ≠ i := fun h => hij h.symm
    simp [hij, hji, hw.symmetric j i]

theorem weightedGraphLaplacian_row_sum_zero (w : ι → ι → ℝ) (i : ι) :
    (∑ j, weightedGraphLaplacian w i j) = 0 := by
  classical
  rw [← Finset.sum_erase_add (Finset.univ : Finset ι)
    (fun j => weightedGraphLaplacian w i j) (Finset.mem_univ i)]
  have hoff : (∑ x ∈ (Finset.univ.erase i), weightedGraphLaplacian w i x) =
      -((∑ x ∈ (Finset.univ.erase i), w i x) : ℂ) := by
    calc
      (∑ x ∈ (Finset.univ.erase i), weightedGraphLaplacian w i x)
          = ∑ x ∈ (Finset.univ.erase i), -((w i x) : ℂ) := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              unfold weightedGraphLaplacian
              have hne : i ≠ x := by
                exact fun h => (Finset.mem_erase.mp hx).1 h.symm
              simp [hne]
      _ = -((∑ x ∈ (Finset.univ.erase i), w i x) : ℂ) := by
              simp
  have hdiag : weightedGraphLaplacian w i i =
      ((∑ x ∈ (Finset.univ.erase i), w i x) : ℂ) := by
    unfold weightedGraphLaplacian
    simp
  rw [hoff, hdiag]
  abel

theorem weightedGraphLaplacian_apply_const_zero (w : ι → ι → ℝ) (c : ℂ) (i : ι) :
    (∑ j, weightedGraphLaplacian w i j * c) = 0 := by
  rw [← Finset.sum_mul]
  simp [weightedGraphLaplacian_row_sum_zero w i]

theorem weightedGraphLaplacian_row_action_eq (w : ι → ι → ℝ)
    (x : ι → ℂ) (i : ι) :
    (∑ j, weightedGraphLaplacian w i j * x j) =
      ∑ j ∈ Finset.univ.erase i,
        ((w i j : ℂ) * (x i - x j)) := by
  classical
  rw [← Finset.sum_erase_add (Finset.univ : Finset ι)
    (fun j => weightedGraphLaplacian w i j * x j) (Finset.mem_univ i)]
  have hoff : (∑ j ∈ (Finset.univ.erase i), weightedGraphLaplacian w i j * x j) =
      ∑ j ∈ (Finset.univ.erase i), -((w i j : ℂ) * x j) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    unfold weightedGraphLaplacian
    have hne : i ≠ j := by
      exact fun h => (Finset.mem_erase.mp hj).1 h.symm
    simp [hne]
  have hdiag : weightedGraphLaplacian w i i * x i =
      ((∑ j ∈ (Finset.univ.erase i), w i j) : ℂ) * x i := by
    unfold weightedGraphLaplacian
    simp
  rw [hoff, hdiag, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _hj
  ring

theorem weightedGraphLaplacian_row_action_full (w : ι → ι → ℝ)
    (x : ι → ℂ) (i : ι) :
    (∑ j, weightedGraphLaplacian w i j * x j) =
      ∑ j, ((w i j : ℂ) * (x i - x j)) := by
  classical
  rw [weightedGraphLaplacian_row_action_eq]
  rw [← Finset.sum_erase_add (Finset.univ : Finset ι)
    (fun j => ((w i j : ℂ) * (x i - x j))) (Finset.mem_univ i)]
  have hzero : ((w i i : ℂ) * (x i - x i)) = 0 := by
    simp
  rw [hzero, add_zero]

omit [DecidableEq ι] in
theorem weightedGraphLaplacian_weightedDifference_two_mul {w : ι → ι → ℝ}
    (hw : RealSymmetricNonnegativeWeight w) (x : ι → ℂ) :
    2 * (∑ i, ∑ j, ((w i j : ℂ) * (star (x i) * (x i - x j)))) =
      ∑ i, ∑ j, ((w i j : ℂ) * ((Complex.normSq (x i - x j) : ℂ))) := by
  let S : ℂ := ∑ i, ∑ j, ((w i j : ℂ) * (star (x i) * (x i - x j)))
  let T : ℂ := ∑ i, ∑ j, ((w i j : ℂ) * (star (x j) * (x j - x i)))
  have hswap : S = T := by
    dsimp [S, T]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i _hi
    refine Finset.sum_congr rfl ?_
    intro j _hj
    rw [hw.symmetric j i]
  calc
    2 * S = S + S := by ring
    _ = S + T := by exact congrArg (fun y => S + y) hswap
    _ = (∑ i, ∑ j,
          ((w i j : ℂ) * (star (x i) * (x i - x j)))) +
        (∑ i, ∑ j,
          ((w i j : ℂ) * (star (x j) * (x j - x i)))) := by
          rfl
    _ = ∑ i, ∑ j,
          ((w i j : ℂ) * (star (x i) * (x i - x j)) +
            (w i j : ℂ) * (star (x j) * (x j - x i))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro i _hi
          rw [← Finset.sum_add_distrib]
    _ = ∑ i, ∑ j,
          ((w i j : ℂ) * ((Complex.normSq (x i - x j) : ℂ))) := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          refine Finset.sum_congr rfl ?_
          intro j _hj
          rw [← mul_add]
          congr 1
          exact chordLaplacian_pair_contribution_eq_normSq (x i) (x j)

omit [DecidableEq ι] in
theorem weightedGraphLaplacian_weightedDifference_eq_energy
    {w : ι → ι → ℝ} (hw : RealSymmetricNonnegativeWeight w) (x : ι → ℂ) :
    (∑ i, ∑ j, ((w i j : ℂ) * (star (x i) * (x i - x j)))) =
      (weightedGraphDirichletEnergy w x : ℂ) := by
  let S : ℂ := ∑ i, ∑ j, ((w i j : ℂ) * (star (x i) * (x i - x j)))
  let E : ℝ := ∑ i, ∑ j, w i j * Complex.normSq (x i - x j)
  have htwo : 2 * S = (E : ℂ) := by
    dsimp [S, E]
    simpa using weightedGraphLaplacian_weightedDifference_two_mul hw x
  have henergy : weightedGraphDirichletEnergy w x = E / 2 := by
    rfl
  have htarget : 2 * S = 2 * (weightedGraphDirichletEnergy w x : ℂ) := by
    rw [htwo, henergy]
    rw [show (E / 2 : ℝ) = E * (1 / 2) by ring]
    norm_num
    ring
  exact mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) htarget

theorem weightedGraphLaplacian_quadraticForm_eq_energy
    {w : ι → ι → ℝ} (hw : RealSymmetricNonnegativeWeight w) (x : ι → ℂ) :
    quadraticForm (weightedGraphLaplacian w) x =
      (weightedGraphDirichletEnergy w x : ℂ) := by
  unfold quadraticForm
  trans ∑ i, ∑ j, ((w i j : ℂ) * (star (x i) * (x i - x j)))
  · refine Finset.sum_congr rfl ?_
    intro i _hi
    rw [weightedGraphLaplacian_row_action_full]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _hj
    ring
  · exact weightedGraphLaplacian_weightedDifference_eq_energy hw x

theorem weightedGraphLaplacian_quadraticForm_const_zero
    (w : ι → ι → ℝ) (c : ℂ) :
    quadraticForm (weightedGraphLaplacian w) (fun _ : ι => c) = 0 := by
  unfold quadraticForm
  simp [weightedGraphLaplacian_apply_const_zero]

/--
Any real symmetric nonnegative weighted graph Laplacian is Hermitian positive
semidefinite over complex vectors.
-/
theorem weightedGraphLaplacian_isHermitianPSD {w : ι → ι → ℝ}
    (hw : RealSymmetricNonnegativeWeight w) :
    IsHermitianPSD (weightedGraphLaplacian w) := by
  refine
    { hermitian := weightedGraphLaplacian_isHermitian hw,
      quadratic_nonneg_real := ?_ }
  intro x
  exact ⟨weightedGraphDirichletEnergy w x,
    weightedGraphDirichletEnergy_nonneg hw x,
    weightedGraphLaplacian_quadraticForm_eq_energy hw x⟩

omit [Fintype ι] in
theorem chordOffdiagWeight_realSymmetricNonnegative (z : ι → ℂ) :
    RealSymmetricNonnegativeWeight (chordOffdiagWeight z) := by
  exact
    { nonneg := chordOffdiagWeight_nonneg z,
      symmetric := chordOffdiagWeight_comm z }

theorem chordLaplacian_eq_weightedGraphLaplacian (z : ι → ℂ) :
    chordLaplacian z = weightedGraphLaplacian (chordOffdiagWeight z) := by
  classical
  ext i j
  unfold chordLaplacian weightedGraphLaplacian
  by_cases hij : i = j
  · subst j
    have hsum :
        (∑ x ∈ Finset.univ.erase i, chordOffdiagWeight z i x) =
          ∑ x ∈ Finset.univ.erase i, inverseSquareChordWeight z i x := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      have hne : i ≠ x := fun h => (Finset.mem_erase.mp hx).1 h.symm
      simp [chordOffdiagWeight, hne]
    simp only [ite_true]
    exact_mod_cast hsum.symm
  · simp [hij, chordOffdiagWeight]

theorem chordLaplacian_isHermitianPSD_via_weightedGraph (z : ι → ℂ) :
    IsHermitianPSD (chordLaplacian z) := by
  rw [chordLaplacian_eq_weightedGraphLaplacian z]
  exact weightedGraphLaplacian_isHermitianPSD
    (chordOffdiagWeight_realSymmetricNonnegative z)

/--
Twice the ordered complex weighted-difference form is the ordered real
norm-square energy embedded into `ℂ`.
-/
theorem chordLaplacian_weightedDifference_two_mul (z : ι → ℂ) (x : ι → ℂ) :
    2 * (∑ i, ∑ j,
      ((chordOffdiagWeight z i j : ℂ) * (star (x i) * (x i - x j)))) =
      ∑ i, ∑ j,
        ((chordOffdiagWeight z i j : ℂ) *
          ((Complex.normSq (x i - x j) : ℂ))) := by
  let S : ℂ := ∑ i, ∑ j,
    ((chordOffdiagWeight z i j : ℂ) * (star (x i) * (x i - x j)))
  let T : ℂ := ∑ i, ∑ j,
    ((chordOffdiagWeight z i j : ℂ) * (star (x j) * (x j - x i)))
  have hswap : S = T := by
    dsimp [S, T]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i _hi
    refine Finset.sum_congr rfl ?_
    intro j _hj
    rw [chordOffdiagWeight_comm z j i]
  calc
    2 * S = S + S := by ring
    _ = S + T := by exact congrArg (fun y => S + y) hswap
    _ = (∑ i, ∑ j,
          ((chordOffdiagWeight z i j : ℂ) * (star (x i) * (x i - x j)))) +
        (∑ i, ∑ j,
          ((chordOffdiagWeight z i j : ℂ) * (star (x j) * (x j - x i)))) := by
          rfl
    _ = ∑ i, ∑ j,
          ((chordOffdiagWeight z i j : ℂ) * (star (x i) * (x i - x j)) +
            (chordOffdiagWeight z i j : ℂ) * (star (x j) * (x j - x i))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro i _hi
          rw [← Finset.sum_add_distrib]
    _ = ∑ i, ∑ j,
          ((chordOffdiagWeight z i j : ℂ) *
            ((Complex.normSq (x i - x j) : ℂ))) := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          refine Finset.sum_congr rfl ?_
          intro j _hj
          rw [← mul_add]
          congr 1
          exact chordLaplacian_pair_contribution_eq_normSq (x i) (x j)

/--
The ordered complex weighted-difference form is exactly the real Dirichlet
energy embedded into `ℂ`.
-/
theorem chordLaplacian_weightedDifference_eq_energy (z : ι → ℂ) (x : ι → ℂ) :
    (∑ i, ∑ j,
      ((chordOffdiagWeight z i j : ℂ) * (star (x i) * (x i - x j)))) =
      (chordDirichletEnergy z x : ℂ) := by
  let S : ℂ := ∑ i, ∑ j,
    ((chordOffdiagWeight z i j : ℂ) * (star (x i) * (x i - x j)))
  let E : ℝ := ∑ i, ∑ j,
    chordOffdiagWeight z i j * Complex.normSq (x i - x j)
  have htwo : 2 * S = (E : ℂ) := by
    dsimp [S, E]
    simpa using chordLaplacian_weightedDifference_two_mul z x
  have henergy : chordDirichletEnergy z x = E / 2 := by
    rfl
  have htarget : 2 * S = 2 * (chordDirichletEnergy z x : ℂ) := by
    rw [htwo, henergy]
    rw [show (E / 2 : ℝ) = E * (1 / 2) by ring]
    norm_num
    ring
  exact mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) htarget

/--
Energy identity for the complex chord Laplacian. The Hermitian quadratic form
is not merely real by convention: Lean identifies it with the explicitly real,
nonnegative Dirichlet energy of the weighted chord graph.
-/
theorem chordLaplacian_quadraticForm_eq_energy (z : ι → ℂ) (x : ι → ℂ) :
    quadraticForm (chordLaplacian z) x = (chordDirichletEnergy z x : ℂ) := by
  unfold quadraticForm
  trans ∑ i, ∑ j,
    ((chordOffdiagWeight z i j : ℂ) * (star (x i) * (x i - x j)))
  · refine Finset.sum_congr rfl ?_
    intro i _hi
    rw [chordLaplacian_row_action_full]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _hj
    ring
  · exact chordLaplacian_weightedDifference_eq_energy z x

/--
The complex sesquilinear quadratic form of the chord Laplacian vanishes on
constant vectors. This records the constant-mode kernel in the same complex
form used for positivity statements.
-/
theorem chordLaplacian_quadraticForm_const_zero (z : ι → ℂ) (c : ℂ) :
    quadraticForm (chordLaplacian z) (fun _ : ι => c) = 0 := by
  unfold quadraticForm
  simp [chordLaplacian_apply_const_zero]

/--
The finite chord Laplacian is Hermitian positive semidefinite over `ℂ`.
-/
theorem chordLaplacian_isHermitianPSD (z : ι → ℂ) :
    IsHermitianPSD (chordLaplacian z) := by
  refine
    { hermitian := chordLaplacian_isHermitian z,
      quadratic_nonneg_real := ?_ }
  intro x
  exact ⟨chordDirichletEnergy z x, chordDirichletEnergy_nonneg z x,
    chordLaplacian_quadraticForm_eq_energy z x⟩

end OptimalQuadrature

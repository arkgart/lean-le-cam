import OptimalQuadrature.LeCamConservedBlockKernel
import OptimalQuadrature.LeCamConditionedLocalLimit

/-! The actual jitter density and local error transfer inside each cell. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal BigOperators
noncomputable section
variable {ι X : Type*} [Fintype ι] [Fintype X]

/-- Half-open unit-volume cell. -/
def latticeCell (h : ι → ℤ) : Set (ι → ℝ) :=
  Set.pi Set.univ (fun i => Ico ((h i:ℝ)-1/2) ((h i:ℝ)+1/2))

lemma measurableSet_latticeCell (h : ι → ℤ) : MeasurableSet (latticeCell h) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

omit [Fintype ι] in
lemma mem_latticeCell_iff (h : ι → ℤ) (y : ι → ℝ) :
    y ∈ latticeCell h ↔ roundCell y=h := by
  simp only [latticeCell, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ico,
    funext_iff, roundCell]
  apply forall_congr'
  intro i
  rw [Int.floor_eq_iff]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

lemma jitterKernel_eq_restrict (h : ι → ℤ) :
    jitterKernel h = volume.restrict (latticeCell h) := by
  rw [volume_pi, latticeCell, Measure.restrict_pi_pi]
  rfl

/-- Piecewise constant density of the encoded jitter experiment. -/
def jitterDensity (e : X → (ι → ℤ)) (P : FiniteLeCam.Law X) (y : ι → ℝ) : ℝ≥0∞ :=
  ∑ x, (latticeCell (e x)).indicator (fun _ => ENNReal.ofReal (P.mass x)) y

omit [Fintype ι] in
lemma jitterDensity_on_cell (e : X → (ι → ℤ)) (he : Function.Injective e)
    (P : FiniteLeCam.Law X) (x : X) (y : ι → ℝ) (hy : y ∈ latticeCell (e x)) :
    jitterDensity e P y = ENNReal.ofReal (P.mass x) := by
  classical
  unfold jitterDensity
  rw [Finset.sum_eq_single x]
  · exact Set.indicator_of_mem hy _
  · intro z _ hz
    apply Set.indicator_of_notMem
    intro hzy
    exact hz (he ((mem_latticeCell_iff _ _).mp hzy |>.symm.trans ((mem_latticeCell_iff _ _).mp hy)))
  · simp

variable [MeasurableSpace X] [MeasurableSingletonClass X]

/-- This is the Radon--Nikodym density of the constructed kernel, not just a
piecewise constant proxy for it. -/
theorem jitter_law_withDensity (e : X → (ι → ℤ)) (P : FiniteLeCam.Law X) :
    (lawMeasure P).bind (encodedJitter e) = volume.withDensity (jitterDensity e P) := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable, lintegral_fintype,
    withDensity_apply _ hs]
  unfold jitterDensity
  rw [lintegral_finset_sum _ (fun x _ => (measurable_const.indicator
    (measurableSet_latticeCell (e x))))]
  apply Finset.sum_congr rfl
  intro x _
  rw [lintegral_indicator (measurableSet_latticeCell (e x)), lintegral_const]
  simp only [lawMeasure_singleton, encodedJitter, Kernel.comp_apply,
    Kernel.deterministic_apply, Measure.dirac_bind (Kernel.measurable _) _,
    jitterKernel_eq_restrict, Measure.restrict_apply hs,
    Measure.restrict_apply MeasurableSet.univ, Set.inter_univ,
    Measure.restrict_apply (measurableSet_latticeCell (e x)), Set.inter_comm, mul_comm]

omit [Fintype ι] [MeasurableSpace X] [MeasurableSingletonClass X] in
/-- Any log local-limit estimate transfers to the genuine jitter density on a
cell. δ accounts for variation of the continuous target log-density there. -/
theorem jitter_density_relative_bound (e : X → (ι → ℤ)) (he : Function.Injective e)
    (P : FiniteLeCam.Law X) (x : X) (y : ι → ℝ) (hy : y ∈ latticeCell (e x))
    (Gcenter Gy ε δ : ℝ) (hp : 0<P.mass x)
    (hlocal : |log (P.mass x)-Gcenter|≤ε) (hcell : |Gcenter-Gy|≤δ) :
    |(jitterDensity e P y).toReal/exp Gy-1| ≤ exp (ε+δ)-1 := by
  rw [jitterDensity_on_cell e he P x y hy, ENNReal.toReal_ofReal hp.le]
  apply relative_error_of_log_bound _ _ _ hp
  exact (abs_sub_le _ Gcenter _).trans (add_le_add hlocal hcell)

/-- Explicit variation budget for a diagonal Gaussian log profile. -/
def quadraticCellError (w x d : ι → ℝ) : ℝ :=
  ∑ i, |w i| *(2*|x i| *|d i|+(d i)^2)

/-- The cell variation is computed from coefficients and offsets; it need not
be supplied as an unproved smoothness assumption. -/
theorem quadratic_cell_variation (A : ℝ) (w x d : ι → ℝ) :
    |(A-∑ i,w i*(x i)^2)-(A-∑ i,w i*(x i+d i)^2)| ≤ quadraticCellError w x d := by
  have he : (A-∑ i,w i*(x i)^2)-(A-∑ i,w i*(x i+d i)^2) =
      ∑ i, w i*(2*x i*d i+(d i)^2) := by
    calc
      _ = (∑ i,w i*(x i+d i)^2)-(∑ i,w i*(x i)^2) := by ring
      _ = ∑ i, (w i*(x i+d i)^2-w i*(x i)^2) := (Finset.sum_sub_distrib _ _).symm
      _ = _ := by apply Finset.sum_congr rfl; intro i _; ring
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ |2*x i*d i|+|(d i)^2| := abs_add_le _ _
    _ = _ := by rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg (d i)) ]

omit [Fintype ι] [MeasurableSpace X] [MeasurableSingletonClass X] in
/-- Explicit interpolation from a lattice local limit to the continuous
Gaussian profile inside its jitter cell. -/
theorem jitter_quadratic_relative_bound {κ : Type*} [Fintype κ]
    (e : X → (ι → ℤ)) (he : Function.Injective e)
    (P : FiniteLeCam.Law X) (state : X) (y : ι → ℝ) (hy : y ∈ latticeCell (e state))
    (A : ℝ) (w x d : κ → ℝ) (ε : ℝ) (hp : 0<P.mass state)
    (hlocal : |log (P.mass state)-(A-∑ i,w i*(x i)^2)|≤ε) :
    |(jitterDensity e P y).toReal/exp (A-∑ i,w i*(x i+d i)^2)-1| ≤
      exp (ε+quadraticCellError w x d)-1 :=
  jitter_density_relative_bound e he P state y hy _ _ _ _ hp hlocal
    (quadratic_cell_variation A w x d)

/-- The actual continuous density equals the exact conserved count mass
throughout each feasible cell. -/
theorem conserved_jitter_density_on_cell {m : ℕ} (a b : Fin (m+1) → ℕ)
    [Nonempty (BlockSample (fun i => a i+b i) (∑ i,a i))]
    (k : FeasibleCounts (fun i => a i+b i) (∑ i,a i)) (hk : k.val=a)
    (y : Fin m → ℝ) (hy : y ∈ latticeCell (freeCountEmbedding k)) :
    (jitterDensity freeCountEmbedding (conservedCountLaw (fun i => a i+b i) (∑ i,a i)) y).toReal =
      conditionedMass a b := by
  rw [jitterDensity_on_cell freeCountEmbedding freeCountEmbedding_injective _ k y hy,
    conservedCountLaw_mass a b k hk, ENNReal.toReal_ofReal (conditionedMass_pos a b).le]

/-- End-to-end local estimate for the density of the constructed jitter kernel
applied to the actual conserved block-count law. -/
theorem conserved_jitter_log_local_limit {m : ℕ} (a b : Fin (m+1) → ℕ)
    [Nonempty (BlockSample (fun i => a i+b i) (∑ i,a i))]
    (k : FeasibleCounts (fun i => a i+b i) (∑ i,a i)) (hk : k.val=a)
    (y : Fin m → ℝ) (hy : y ∈ latticeCell (freeCountEmbedding k))
    (ha : ∀ i, 0<a i) (hb : ∀ i, 0<b i)
    (s t u v : Fin (m+1) → ℝ) (hs : ∀ i, 0<s i) (ht : ∀ i, 0<t i)
    (hu : ∀ i, |u i|≤1/2) (hv : ∀ i, |v i|≤1/2)
    (ha' : ∀ i, (a i:ℝ)=s i*(1+u i)) (hb' : ∀ i, (b i:ℝ)=t i*(1+v i)) :
    |log ((jitterDensity freeCountEmbedding
      (conservedCountLaw (fun i => a i+b i) (∑ i,a i)) y).toReal)-
        conditionedGaussianLog a b s t u v| ≤ conditionedErrorBound a b s t u v := by
  rw [conserved_jitter_density_on_cell a b k hk y hy]
  exact conditioned_log_local_limit a b ha hb s t u v hs ht hu hv ha' hb'

/-- Uniform vanishing rate for the actual jitter density against the conserved
Gaussian profile at its cell center. -/
theorem conserved_jitter_relative_local_rate {m : ℕ}
    (a b : Fin (m+1) → ℕ)
    [Nonempty (BlockSample (fun i => a i+b i) (∑ i,a i))]
    (k : FeasibleCounts (fun i => a i+b i) (∑ i,a i)) (hk : k.val=a)
    (y : Fin m → ℝ) (hy : y ∈ latticeCell (freeCountEmbedding k)) (ha0 : ∀ i, 0<a i) (hb0 : ∀ i, 0<b i)
    (p q : ℝ) (hp : 0<p) (hq : 0<q) (hpq : p+q=1) (u v : Fin (m+1) → ℝ)
    (hu0 : ∀ i, |u i|≤1/2) (hv0 : ∀ i, |v i|≤1/2)
    (ha' : ∀ i, (a i:ℝ)=(a i+b i:ℕ)*p*(1+u i))
    (hb' : ∀ i, (b i:ℝ)=(a i+b i:ℕ)*q*(1+v i))
    (hA : ((∑ i,a i):ℕ) = (((∑ i,a i)+(∑ i,b i):ℕ):ℝ)*p)
    (hB : ((∑ i,b i):ℕ) = (((∑ i,a i)+(∑ i,b i):ℕ):ℝ)*q)
    (c C R r : ℝ) (hc : 0<c) (hr : 0<r)
    (ha : ∀ i, c*r^2≤a i) (hb : ∀ i, c*r^2≤b i)
    (hsS : ∀ i, ((a i+b i:ℕ):ℝ)*p≤C*r^2)
    (htS : ∀ i, ((a i+b i:ℕ):ℝ)*q≤C*r^2)
    (hu : ∀ i, |u i|≤R/r) (hv : ∀ i, |v i|≤R/r) :
    |(jitterDensity freeCountEmbedding
      (conservedCountLaw (fun i => a i+b i) (∑ i,a i)) y).toReal / exp (bridgeGaussianLog (fun i => a i+b i) p q u v)-1| ≤
      exp (localRate (Fintype.card (Fin (m+1))) c C R r)-1 := by
  rw [conserved_jitter_density_on_cell a b k hk y hy]
  exact conditioned_relative_local_rate a b ha0 hb0 p q hp hq hpq u v hu0 hv0 ha' hb'
    hA hB c C R r hc hr ha hb hsS htS hu hv

end
end OptimalQuadrature.LeCamBlock

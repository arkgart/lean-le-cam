import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic

/-! Explicit continuous jitter and rounding Markov kernels. The count lattice is
embedded in Euclidean space by independent uniform half-open unit cells. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
variable {ι X : Type*} [Fintype ι]

/-- Uniform probability measure on the unit cell centred at an integer. -/
def cellMeasure (k : ℤ) : Measure ℝ :=
  volume.restrict (Ico ((k:ℝ)-1/2) ((k:ℝ)+1/2))

instance cellMeasure_probability (k : ℤ) : IsProbabilityMeasure (cellMeasure k) := by
  constructor
  norm_num [cellMeasure, Real.volume_Ico]

/-- Rounding convention matches the half-open jitter cells, including ties. -/
def roundCell (y : ι → ℝ) : ι → ℤ := fun i => ⌊y i+1/2⌋

omit [Fintype ι] in
lemma measurable_roundCell : Measurable (roundCell : (ι → ℝ) → (ι → ℤ)) := by
  apply measurable_pi_lambda
  intro i
  exact Int.measurable_floor.comp ((measurable_pi_apply i).add_const (1/2))

lemma round_cell (k : ℤ) (y : ℝ) (hy : y ∈ Ico ((k:ℝ)-1/2) ((k:ℝ)+1/2)) :
    ⌊y+1/2⌋ = k := by
  apply Int.floor_eq_iff.mpr
  constructor <;> linarith [hy.1, hy.2]

/-- Independent, continuous uniform jitter. This is an actual measure kernel. -/
def jitterKernel : Kernel (ι → ℤ) (ι → ℝ) where
  toFun h := Measure.pi (fun i => cellMeasure (h i))
  measurable' := measurable_of_countable _

instance jitterKernel_markov : IsMarkovKernel (jitterKernel (ι := ι)) :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (Measure.pi _))⟩

/-- The reverse kernel uses deterministic cell rounding. -/
def roundingKernel : Kernel (ι → ℝ) (ι → ℤ) :=
  Kernel.deterministic roundCell measurable_roundCell

instance roundingKernel_markov : IsMarkovKernel (roundingKernel (ι := ι)) :=
  inferInstanceAs (IsMarkovKernel (Kernel.deterministic _ _))

lemma jitter_round_ae (h : ι → ℤ) :
    roundCell =ᵐ[jitterKernel h] fun _ => h := by
  change (fun y i => ⌊y i+1/2⌋) =ᵐ[Measure.pi (fun i => cellMeasure (h i))] (fun _ i => h i)
  apply Measure.ae_eq_pi (f := fun _ y => ⌊y+1/2⌋) (f' := fun i _ => h i)
  intro i
  filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
  exact round_cell (h i) y hy

/-- Rounding recovers the lattice point with probability one, not approximately. -/
theorem rounding_jitter_row (h : ι → ℤ) :
    (jitterKernel h).map roundCell = Measure.dirac h := by
  rw [Measure.map_congr (jitter_round_ae h), Measure.map_const, measure_univ, one_smul]

/-- Forward and reverse maps are independent of every statistical parameter. -/
theorem rounding_comp_jitter :
    roundingKernel (ι := ι) ∘ₖ jitterKernel = Kernel.id := by
  rw [roundingKernel, Kernel.deterministic_comp_eq_map]
  ext h : 1
  simpa only [Kernel.map_apply _ measurable_roundCell, Kernel.id_apply] using rounding_jitter_row h

variable [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]

/-- Total decoder: infeasible rounded counts return a fixed feasible default. -/
def decode (e : X → (ι → ℤ)) (x₀ : X) (z : ι → ℤ) : X := by
  classical
  exact if h : ∃ x, e x=z then Classical.choose h else x₀

omit [Fintype ι] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] in
lemma decode_encode (e : X → (ι → ℤ)) (he : Function.Injective e) (x₀ x : X) :
    decode e x₀ (e x) = x := by
  classical
  unfold decode
  split_ifs with h
  · exact he (Classical.choose_spec h)
  · exact False.elim (h ⟨x,rfl⟩)

def encodedJitter (e : X → (ι → ℤ)) : Kernel X (ι → ℝ) :=
  jitterKernel ∘ₖ Kernel.deterministic e (measurable_of_countable e)

instance encodedJitter_markov (e : X → (ι → ℤ)) : IsMarkovKernel (encodedJitter e) :=
  inferInstanceAs (IsMarkovKernel (_ ∘ₖ _))

def decodedRounding (e : X → (ι → ℤ)) (x₀ : X) : Kernel (ι → ℝ) X :=
  Kernel.deterministic (decode e x₀) (measurable_of_countable _) ∘ₖ roundingKernel

instance decodedRounding_markov (e : X → (ι → ℤ)) (x₀ : X) :
    IsMarkovKernel (decodedRounding e x₀) := inferInstanceAs (IsMarkovKernel (_ ∘ₖ _))

/-- Exact recovery on any feasible count set, despite the fallback outside it. -/
theorem decoded_roundtrip (e : X → (ι → ℤ)) (he : Function.Injective e) (x₀ : X) :
    decodedRounding e x₀ ∘ₖ encodedJitter e = Kernel.id := by
  unfold decodedRounding encodedJitter
  rw [Kernel.comp_assoc, ← Kernel.comp_assoc roundingKernel, rounding_comp_jitter,
    Kernel.id_comp, Kernel.deterministic_comp_deterministic]
  apply Kernel.deterministic_congr
  funext x
  exact decode_encode e he x₀ x

/-- Attach any reconstruction kernel after rounding. Jittering counts and then
reconstructing has exactly the same law as reconstructing the original counts. -/
theorem reconstruction_roundtrip {Ω : Type*} [MeasurableSpace Ω]
    (e : X → (ι → ℤ)) (he : Function.Injective e) (x₀ : X) (R : Kernel X Ω) :
    (R ∘ₖ decodedRounding e x₀) ∘ₖ encodedJitter e = R := by
  rw [Kernel.comp_assoc, decoded_roundtrip e he x₀, Kernel.comp_id]

/-- Affine normalization of the free counts; c and r are known design data. -/
def standardize (c : ι → ℝ) (r : ℝ) (y : ι → ℝ) : ι → ℝ :=
  fun i => (y i-c i)/r

def unstandardize (c : ι → ℝ) (r : ℝ) (z : ι → ℝ) : ι → ℝ :=
  fun i => r*z i+c i

omit [Fintype ι] in
lemma unstandardize_standardize (c : ι → ℝ) (r : ℝ) (hr : r≠0) (y : ι → ℝ) :
    unstandardize c r (standardize c r y)=y := by
  funext i
  dsimp [unstandardize, standardize]
  field_simp
  ring

omit [Fintype ι] in
lemma measurable_standardize (c : ι → ℝ) (r : ℝ) : Measurable (standardize c r) := by
  unfold standardize
  fun_prop

omit [Fintype ι] in
lemma measurable_unstandardize (c : ι → ℝ) (r : ℝ) : Measurable (unstandardize c r) := by
  unfold unstandardize
  fun_prop

def standardizedJitter (e : X → (ι → ℤ)) (c : ι → ℝ) (r : ℝ) : Kernel X (ι → ℝ) :=
  Kernel.deterministic (standardize c r) (measurable_standardize c r) ∘ₖ encodedJitter e

def standardizedRounding (e : X → (ι → ℤ)) (x₀ : X) (c : ι → ℝ) (r : ℝ) :
    Kernel (ι → ℝ) X :=
  decodedRounding e x₀ ∘ₖ Kernel.deterministic (unstandardize c r) (measurable_unstandardize c r)

instance standardizedJitter_markov (e : X → (ι → ℤ)) (c : ι → ℝ) (r : ℝ) :
    IsMarkovKernel (standardizedJitter e c r) := inferInstanceAs (IsMarkovKernel (_ ∘ₖ _))

instance standardizedRounding_markov (e : X → (ι → ℤ)) (x₀ : X) (c : ι → ℝ) (r : ℝ) :
    IsMarkovKernel (standardizedRounding e x₀ c r) := inferInstanceAs (IsMarkovKernel (_ ∘ₖ _))

/-- Normalization to CLT coordinates preserves the exact round trip. -/
theorem standardized_roundtrip (e : X → (ι → ℤ)) (he : Function.Injective e)
    (x₀ : X) (c : ι → ℝ) (r : ℝ) (hr : r≠0) :
    standardizedRounding e x₀ c r ∘ₖ standardizedJitter e c r = Kernel.id := by
  have hc : Kernel.deterministic (unstandardize c r) (measurable_unstandardize c r) ∘ₖ
      Kernel.deterministic (standardize c r) (measurable_standardize c r) = Kernel.id := by
    rw [Kernel.deterministic_comp_deterministic]
    apply Kernel.deterministic_congr
    funext y
    exact unstandardize_standardize c r hr y
  unfold standardizedRounding standardizedJitter
  rw [Kernel.comp_assoc, ← Kernel.comp_assoc _ _ (encodedJitter e), hc, Kernel.id_comp,
    decoded_roundtrip e he x₀]

end
end OptimalQuadrature.LeCamBlock

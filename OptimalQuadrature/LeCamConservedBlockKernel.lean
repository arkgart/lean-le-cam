import OptimalQuadrature.LeCamBlockCounting
import OptimalQuadrature.LeCamBlockReconstruction

/-! Instantiation on conserved binary blocks, using only m-1 free coordinates. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section

/-- Feasibility is defined from the actual binary configurations. -/
def FeasibleCounts {ι : Type*} [Fintype ι] (n : ι → ℕ) (K : ℕ) :=
  Set.range (blockCount (n := n) (K := K))

instance {ι : Type*} [Fintype ι] (n : ι → ℕ) (K : ℕ) : Fintype (FeasibleCounts n K) :=
  (Set.finite_range (blockCount (n := n) (K := K))).fintype

instance {ι : Type*} [Fintype ι] (n : ι → ℕ) (K : ℕ) : MeasurableSpace (BlockSample n K) := ⊤
instance {ι : Type*} [Fintype ι] (n : ι → ℕ) (K : ℕ) :
    MeasurableSingletonClass (BlockSample n K) := ⟨fun _ => trivial⟩
instance {ι : Type*} [Fintype ι] (n : ι → ℕ) (K : ℕ) : MeasurableSpace (FeasibleCounts n K) := ⊤
instance {ι : Type*} [Fintype ι] (n : ι → ℕ) (K : ℕ) :
    MeasurableSingletonClass (FeasibleCounts n K) := ⟨fun _ => trivial⟩

def countStatistic {ι : Type*} [Fintype ι] {n : ι → ℕ} {K : ℕ}
    (x : BlockSample n K) : FeasibleCounts n K := ⟨blockCount x, x, rfl⟩

lemma countStatistic_surjective {ι : Type*} [Fintype ι] (n : ι → ℕ) (K : ℕ) :
    Function.Surjective (countStatistic (n := n) (K := K)) := by
  rintro ⟨k, x, hx⟩
  exact ⟨x, Subtype.ext hx⟩

lemma feasibleCounts_total {ι : Type*} [Fintype ι] {n : ι → ℕ} {K : ℕ}
    (k : FeasibleCounts n K) : ∑ i, k.val i = K := by
  obtain ⟨x, hx⟩ := k.property
  rw [← hx]
  exact x.property

/-- Drop the last count: conservation recovers it exactly. -/
def freeCountEmbedding {m K : ℕ} {n : Fin (m+1) → ℕ}
    (k : FeasibleCounts n K) : Fin m → ℤ := fun i => k.val i.castSucc

theorem freeCountEmbedding_injective {m K : ℕ} {n : Fin (m+1) → ℕ} :
    Function.Injective (freeCountEmbedding (n := n) (K := K)) := by
  intro x y h
  have hf : ∀ i : Fin m, x.val i.castSucc = y.val i.castSucc := by
    intro i
    have hi := congrFun h i
    change (x.val i.castSucc:ℤ)=(y.val i.castSucc:ℤ) at hi
    exact_mod_cast hi
  have hx := feasibleCounts_total x
  have hy := feasibleCounts_total y
  rw [Fin.sum_univ_castSucc] at hx hy
  have hl : x.val (Fin.last m)=y.val (Fin.last m) := by
    have hh : ∑ i : Fin m, x.val i.castSucc = ∑ i : Fin m, y.val i.castSucc :=
      Finset.sum_congr rfl (fun i _ => hf i)
    omega
  apply Subtype.ext
  funext i
  exact Fin.lastCases hl hf i

def conservedBlockJitter {m K : ℕ} (n : Fin (m+1) → ℕ) :
    Kernel (FeasibleCounts n K) (Fin m → ℝ) := encodedJitter freeCountEmbedding

def conservedBlockReconstruction {m K : ℕ} (n : Fin (m+1) → ℕ)
    (k₀ : FeasibleCounts n K) : Kernel (Fin m → ℝ) (BlockSample n K) :=
  blockReconstruction freeCountEmbedding k₀ countStatistic (countStatistic_surjective n K)

instance conservedBlockJitter_markov {m K : ℕ} (n : Fin (m+1) → ℕ) :
    IsMarkovKernel (conservedBlockJitter (K := K) n) := encodedJitter_markov _

instance conservedBlockReconstruction_markov {m K : ℕ} (n : Fin (m+1) → ℕ)
    (k₀ : FeasibleCounts n K) : IsMarkovKernel (conservedBlockReconstruction n k₀) :=
  blockReconstruction_markov _ _ _ _

/-- Only the free coordinates are jittered. The omitted count is recovered
from conservation, then a uniform binary configuration is reconstructed. -/
theorem conservedBlock_roundtrip {m K : ℕ} (n : Fin (m+1) → ℕ)
    (k₀ : FeasibleCounts n K) :
    conservedBlockReconstruction n k₀ ∘ₖ conservedBlockJitter n =
      fiberReconstruction countStatistic (countStatistic_surjective n K) :=
  blockReconstruction_jitter _ freeCountEmbedding_injective _ _ _

/-- Every block-score tilt has exact uniform-fiber reconstruction. -/
theorem conservedBlockScore_exact {m K : ℕ} (n : Fin (m+1) → ℕ)
    [Nonempty (BlockSample n K)] (score : FeasibleCounts n K → ℝ) :
    (lawMeasure ((FiniteLeCam.Kernel.deterministic countStatistic).apply
      (FiniteLeCam.exponentialLaw (score ∘ countStatistic)))).bind
        (fiberReconstruction countStatistic (countStatistic_surjective n K)) =
      lawMeasure (FiniteLeCam.exponentialLaw (score ∘ countStatistic)) :=
  blockScore_reconstruction _ (countStatistic_surjective n K) score

/-- The actual push-forward of uniform conserved binary sampling. -/
def conservedCountLaw {ι : Type*} [Fintype ι] (n : ι → ℕ) (K : ℕ)
    [Nonempty (BlockSample n K)] : FiniteLeCam.Law (FeasibleCounts n K) :=
  (FiniteLeCam.Kernel.deterministic countStatistic).apply (uniformBlockLaw n K)

/-- Connect the combinatorial local-limit mass to the law used by the kernels. -/
theorem conservedCountLaw_mass {ι : Type*} [Fintype ι] (a b : ι → ℕ)
    [Nonempty (BlockSample (fun i => a i+b i) (∑ i,a i))]
    (y : FeasibleCounts (fun i => a i+b i) (∑ i,a i)) (hy : y.val=a) :
    (conservedCountLaw (fun i => a i+b i) (∑ i,a i)).mass y = conditionedMass a b := by
  classical
  unfold conservedCountLaw FiniteLeCam.Kernel.apply FiniteLeCam.Kernel.deterministic FiniteLeCam.Law.point
  simp only [mul_ite, mul_one, mul_zero]
  have he : ∀ x : BlockSample (fun i => a i+b i) (∑ i,a i), y=countStatistic x ↔ blockCount x=a := by
    intro x
    rw [eq_comm, Subtype.ext_iff]
    change blockCount x=y.val ↔ _
    rw [hy]
  simp_rw [he]
  exact uniformBlockLaw_count_probability a b

/-- The entire count -> continuous jitter -> binary reconstruction pipeline
recovers every block-score experiment exactly under its own forward law. -/
theorem conservedBlockScore_jitter_exact {m K : ℕ} (n : Fin (m+1) → ℕ)
    [Nonempty (BlockSample n K)] (k₀ : FeasibleCounts n K)
    (score : FeasibleCounts n K → ℝ) :
    ((lawMeasure ((FiniteLeCam.Kernel.deterministic countStatistic).apply
      (FiniteLeCam.exponentialLaw (score ∘ countStatistic)))).bind
        (conservedBlockJitter n)).bind (conservedBlockReconstruction n k₀) =
      lawMeasure (FiniteLeCam.exponentialLaw (score ∘ countStatistic)) := by
  rw [Measure.bind_bind (Kernel.measurable _).aemeasurable (Kernel.measurable _).aemeasurable]
  change (lawMeasure _).bind (⇑(conservedBlockReconstruction n k₀ ∘ₖ conservedBlockJitter n)) = _
  rw [conservedBlock_roundtrip n k₀]
  exact conservedBlockScore_exact n score

end
end OptimalQuadrature.LeCamBlock

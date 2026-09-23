import OptimalQuadrature.LeCamBlockLocalLimit
import OptimalQuadrature.ConservedLeCamExperiment
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators

/-! Exact counting model for conserved binary block configurations. -/
namespace OptimalQuadrature.LeCamBlock
open scoped BigOperators
open FiniteLeCam
noncomputable section
variable {ι : Type*} [Fintype ι]

/-- A binary sample is the set of occupied positions in each block. -/
def BlockSample (n : ι → ℕ) (K : ℕ) :=
  {x : ∀ i, Finset (Fin (n i)) // ∑ i, (x i).card = K}

instance (n : ι → ℕ) (K : ℕ) : Fintype (BlockSample n K) := by
  classical
  unfold BlockSample
  infer_instance

def blockCount {n : ι → ℕ} {K : ℕ} (x : BlockSample n K) : ι → ℕ :=
  fun i => (x.val i).card

/-- Flatten the blocks; this preserves the number of occupied positions. -/
def flattenBlocks (n : ι → ℕ) :
    (∀ i, Finset (Fin (n i))) ≃ Finset (Σ i, Fin (n i)) := by
  classical
  exact {
    toFun := fun x => Finset.univ.sigma x
    invFun := fun x i => Finset.univ.filter (fun j => Sigma.mk i j ∈ x)
    left_inv := fun x => by funext i; ext j; simp
    right_inv := fun x => by ext ⟨i,j⟩; simp }

lemma flattenBlocks_card (n : ι → ℕ) (x : ∀ i, Finset (Fin (n i))) :
    (flattenBlocks n x).card = ∑ i, (x i).card := by
  classical
  exact Finset.card_sigma _ _

lemma fixedSize_card (α : Type*) [Fintype α] (K : ℕ) :
    Fintype.card {s : Finset α // s.card=K} = (Fintype.card α).choose K := by
  classical
  rw [Fintype.card_subtype]
  have he : (Finset.univ.filter (fun s : Finset α => s.card=K)) = Finset.univ.powersetCard K := by
    ext s; simp
  rw [he, Finset.card_powersetCard, Finset.card_univ]

def blockSampleEquiv (n : ι → ℕ) (K : ℕ) :
    BlockSample n K ≃ {s : Finset (Σ i, Fin (n i)) // s.card=K} where
  toFun x := ⟨flattenBlocks n x.val, (flattenBlocks_card n x.val).trans x.property⟩
  invFun x := ⟨(flattenBlocks n).symm x.val, by
    rw [← flattenBlocks_card, Equiv.apply_symm_apply]; exact x.property⟩
  left_inv x := Subtype.ext ((flattenBlocks n).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((flattenBlocks n).apply_symm_apply x.val)

/-- The exact conditioning normalizer is choose(N,K). -/
theorem blockSample_card (n : ι → ℕ) (K : ℕ) :
    Fintype.card (BlockSample n K) = (∑ i,n i).choose K := by
  rw [Fintype.card_congr (blockSampleEquiv n K), fixedSize_card]
  simp only [Fintype.card_sigma, Fintype.card_fin]

/-- Given block counts, the fiber is a product of independent subset choices. -/
def blockFiberEquiv (n : ι → ℕ) (k : ι → ℕ) :
    {x : BlockSample n (∑ i,k i) // blockCount x=k} ≃
      (∀ i, {s : Finset (Fin (n i)) // s.card=k i}) where
  toFun x i := ⟨x.val.val i, congrFun x.property i⟩
  invFun x := ⟨⟨fun i => (x i).val, by exact Finset.sum_congr rfl (fun i _ => (x i).property)⟩, by
    funext i; exact (x i).property⟩
  left_inv x := by rfl
  right_inv x := by rfl

/-- The numerator of the conditioned mass is the product of choose factors. -/
theorem blockFiber_card (n k : ι → ℕ) :
    Fintype.card {x : BlockSample n (∑ i,k i) // blockCount x=k} =
      ∏ i, (n i).choose (k i) := by
  classical
  rw [Fintype.card_congr (blockFiberEquiv n k), Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [fixedSize_card, Fintype.card_fin]

/-- The combinatorial probability is the previously estimated exact mass. -/
theorem conditionedMass_eq_card_ratio (a b : ι → ℕ) :
    conditionedMass a b =
      (Fintype.card {x : BlockSample (fun i => a i+b i) (∑ i,a i) // blockCount x=a}:ℝ) /
      (Fintype.card (BlockSample (fun i => a i+b i) (∑ i,a i)):ℝ) := by
  rw [blockFiber_card, blockSample_card, Finset.sum_add_distrib]
  simp only [Nat.cast_prod, conditionedMass]

/-- Uniform conserved binary sampling, with its normalization proved by counting. -/
def uniformBlockLaw (n : ι → ℕ) (K : ℕ) [Nonempty (BlockSample n K)] :
    Law (BlockSample n K) := exponentialLaw (fun _ => 0)

theorem uniformBlockLaw_mass (n : ι → ℕ) (K : ℕ) [Nonempty (BlockSample n K)]
    (x : BlockSample n K) :
    (uniformBlockLaw n K).mass x = 1/(Fintype.card (BlockSample n K):ℝ) := by
  simp [uniformBlockLaw, exponentialLaw, partition]

/-- Exact probability of specified block counts under the conserved law. -/
theorem uniformBlockLaw_count_probability (a b : ι → ℕ)
    [Nonempty (BlockSample (fun i => a i+b i) (∑ i,a i))] :
    (∑ x : BlockSample (fun i => a i+b i) (∑ i,a i),
      if blockCount x=a then (uniformBlockLaw _ _).mass x else 0) = conditionedMass a b := by
  classical
  simp_rw [uniformBlockLaw_mass]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, conditionedMass_eq_card_ratio]
  rw [Fintype.card_subtype]
  ring

end
end OptimalQuadrature.LeCamBlock

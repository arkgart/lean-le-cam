import OptimalQuadrature.LeCamFourierCoefficient
import OptimalQuadrature.LeCamTiltedConditioning

/-! Actual independent binomial blocks: Fourier factorization and fiber bounds. -/
namespace OptimalQuadrature.LeCamBlock
open Real MeasureTheory
open scoped BigOperators
noncomputable section

def binomialRow (n : ℕ) (r : ℝ) (k : Fin (n+1)) : ℝ :=
  (n.choose k.val:ℝ)*r^k.val*(1-r)^(n-k.val)

theorem binomialRow_char (n : ℕ) (r θ : ℝ) :
    (∑ k : Fin (n+1),(binomialRow n r k:ℂ)*latticeCharacter k.val θ) =
      (bernoulliChar r θ)^n := by
  have hc (k : ℕ) : latticeCharacter k θ=(Complex.exp ((θ:ℂ)*Complex.I))^k := by
    unfold latticeCharacter
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  simp_rw [hc]
  simp only [binomialRow,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_sub,Complex.ofReal_one]
  rw [Fin.sum_univ_eq_sum_range (fun k => (n.choose k:ℂ)*(r:ℂ)^k*(1-(r:ℂ))^(n-k)*(Complex.exp ((θ:ℂ)*Complex.I))^k)]
  unfold bernoulliChar
  rw [add_comm (1-(r:ℂ)),add_pow]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_pow]
  ring

def independentCountRow {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (r : ι → ℝ)
    (k : ∀ i,Fin (n i+1)) : ℝ := ∏ i,binomialRow (n i) (r i) (k i)

theorem independentCountRow_char {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (r : ι → ℝ) (θ : ℝ) :
    (∑ k : (∀ i,Fin (n i+1)),(independentCountRow n r k:ℂ)*
      latticeCharacter (∑ i,(k i).val) θ) = ∏ i,(bernoulliChar (r i) θ)^(n i) := by
  classical
  have he (k : ∀ i,Fin (n i+1)) : latticeCharacter (∑ i,(k i).val) θ=
      ∏ i,latticeCharacter (k i).val θ := by
    unfold latticeCharacter
    simp only [Int.cast_sum,Int.cast_natCast,Finset.sum_mul,Complex.exp_sum]
  simp_rw [he,independentCountRow,Complex.ofReal_prod,← Finset.prod_mul_distrib]
  calc
    _ = ∏ i,∑ k : Fin (n i+1),(binomialRow (n i) (r i) k:ℂ)*latticeCharacter k.val θ :=
      (Fintype.prod_sum (fun i (k : Fin (n i+1)) => (binomialRow (n i) (r i) k:ℂ)*latticeCharacter k.val θ)).symm
    _ = _ := by simp_rw [binomialRow_char]

/-- Feasible count vectors are exactly the fixed-total subset of the full box. -/
theorem independentFiberMass_eq_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (K : ℕ) (r : ι → ℝ) :
    independentFiberMass n K r (fun i => 1-r i) =
      ∑ k : (∀ i,Fin (n i+1)),if (∑ i,(k i).val)=K then independentCountRow n r k else 0 := by
  classical
  let e : FeasibleCounts n K → (∀ i,Fin (n i+1)) :=
    fun k i => ⟨k.val i,Nat.lt_succ_of_le (feasibleCounts_le k i)⟩
  have he : Function.Injective e := by
    intro a b h
    apply Subtype.ext
    funext i
    exact congrArg Fin.val (congrFun h i)
  have him : Finset.univ.image e = Finset.univ.filter (fun k : ∀ i,Fin (n i+1) => (∑ i,(k i).val)=K) := by
    ext k
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_filter]
    constructor
    · rintro ⟨a,rfl⟩
      exact feasibleCounts_total a
    · intro h
      refine ⟨⟨fun i => (k i).val,counts_feasible n _ K (fun i => Nat.le_of_lt_succ (k i).isLt) h⟩,?_⟩
      funext i
      exact Fin.ext rfl
  unfold independentFiberMass
  change (∑ k : FeasibleCounts n K,independentCountRow n r (e k)) = _
  rw [← Finset.sum_image (f := independentCountRow n r) (fun a _ b _ h => he h),him,Finset.sum_filter]

/-- Variance-sensitive anti-concentration on the actual independent fiber. -/
theorem independentFiberMass_le_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (K : ℕ) (r : ι → ℝ)
    (hr : ∀ i,0≤r i) (hr1 : ∀ i,r i≤1)
    (hV : 0<∑ i,(n i:ℝ)*r i*(1-r i)) :
    independentFiberMass n K r (fun i => 1-r i) ≤
      sqrt (π/(2*(∑ i,(n i:ℝ)*r i*(1-r i))/π^2))/(2*π) := by
  rw [independentFiberMass_eq_row_sum]
  have h := finite_lattice_mass_le_gaussian (independentCountRow n r)
    (fun k => ((∑ i,(k i).val : ℕ):ℤ)) (K:ℤ)
    (fun k => Finset.prod_nonneg (fun i _ => by
      have hri := hr i
      have hqi : 0≤1-r i := sub_nonneg.mpr (hr1 i)
      unfold binomialRow
      positivity))
    (2*(∑ i,(n i:ℝ)*r i*(1-r i))/π^2) (by positivity)
    (fun θ hθ => by
      dsimp only
      simp only [Nat.cast_sum]
      rw [independentCountRow_char]
      exact bernoulli_product_gaussian_bound n r hr hr1 θ hθ)
  simpa only [Nat.cast_inj] using h

end
end OptimalQuadrature.LeCamBlock

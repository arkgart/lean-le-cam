import OptimalQuadrature.LeCamConditionedLocalLimit

/-! Conservation projection and the Gaussian precision decomposition. -/
namespace OptimalQuadrature.LeCamBlock
open scoped BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι]

def varianceTotal (v : ι → ℝ) : ℝ := ∑ i,v i

def conservationProjection (v z : ι → ℝ) : ι → ℝ :=
  fun i => z i-v i/varianceTotal v*(∑ j,z j)

theorem conservationProjection_sum (v z : ι → ℝ) (hv : varianceTotal v≠0) :
    ∑ i, conservationProjection v z i=0 := by
  simp only [conservationProjection, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.sum_div, show (∑ i,v i)=varianceTotal v from rfl, div_self hv, one_mul, sub_self]

/-- Orthogonal splitting into the conserved hyperplane and the total coordinate. -/
theorem conservation_energy_split (v z : ι → ℝ) (hv : ∀ i, v i≠0)
    (hV : varianceTotal v≠0) :
    ∑ i, (z i)^2/v i = (∑ i, (conservationProjection v z i)^2/v i) +
      (∑ i,z i)^2/varianceTotal v := by
  have hi : ∀ i, (conservationProjection v z i)^2/v i =
      (z i)^2/v i-2*z i*(∑ j,z j)/varianceTotal v+
        v i*(∑ j,z j)^2/(varianceTotal v)^2 := by
    intro i
    unfold conservationProjection
    field_simp [hv i, hV]
    ring
  simp_rw [hi]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum, show (∑ i,v i)=varianceTotal v from rfl]
  field_simp
  ring

/-- The inverse coordinates are a zero-sum displacement and an arbitrary total. -/
theorem conservationProjection_inverse (v d : ι → ℝ) (t : ℝ)
    (hV : varianceTotal v≠0) (hd : ∑ i,d i=0) :
    conservationProjection v (fun i => d i+v i/varianceTotal v*t)=d := by
  have hs : (∑ i, (d i+v i/varianceTotal v*t))=t := by
    rw [Finset.sum_add_distrib, hd, zero_add, ← Finset.sum_mul, ← Finset.sum_div]
    rw [show ∑ i,v i=varianceTotal v from rfl, div_self hV, one_mul]
  funext i
  simp only [conservationProjection, hs, add_sub_cancel_right]

/-- Precision of the free coordinates, retaining the last constrained coordinate. -/
def zeroSumLift {m : ℕ} (x : Fin m → ℝ) : Fin (m+1) → ℝ :=
  Fin.lastCases (-(∑ i,x i)) x

@[simp] theorem zeroSumLift_castSucc {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    zeroSumLift x i.castSucc=x i := by simp [zeroSumLift]

@[simp] theorem zeroSumLift_last {m : ℕ} (x : Fin m → ℝ) :
    zeroSumLift x (Fin.last m)= -(∑ i,x i) := by simp [zeroSumLift]

theorem zeroSumLift_sum {m : ℕ} (x : Fin m → ℝ) : ∑ i,zeroSumLift x i=0 := by
  rw [Fin.sum_univ_castSucc]
  simp

theorem zeroSumLift_eq {m : ℕ} (d : Fin (m+1) → ℝ) (hd : ∑ i,d i=0) :
    zeroSumLift (fun i => d i.castSucc)=d := by
  funext i
  refine Fin.lastCases ?_ (fun j => zeroSumLift_castSucc _ j) i
  rw [zeroSumLift_last]
  rw [Fin.sum_univ_castSucc] at hd
  linarith

end
end OptimalQuadrature.LeCamBlock

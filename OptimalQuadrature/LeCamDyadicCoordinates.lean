import OptimalQuadrature.LeCamWhitenedSequenceAssembly

/-! Compatible dyadic coordinates: orthogonal averaging and detail recursion.
The zero-th coordinate is the constant mode; refinement appends detail modes. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators
noncomputable section

def dyadicDim : ℕ → ℕ
  | 0 => 1
  | j+1 => dyadicDim j+dyadicDim j

theorem dyadicDim_eq (j : ℕ) : dyadicDim j=2^j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [dyadicDim,ih,pow_succ]; omega

theorem dyadicDim_pos (j : ℕ) : 0<dyadicDim j := by rw [dyadicDim_eq]; positivity

/-- Adjacent pairs of fine cells, in their physical left-to-right order. -/
def adjacentPairIndex (n : ℕ) : Fin n × Fin 2 ≃ Fin (n+n) where
  toFun x := ⟨2*x.1.val+x.2.val,by have := x.1.isLt; have := x.2.isLt; omega⟩
  invFun x := (⟨x.val/2,by have := x.isLt; omega⟩,⟨x.val%2,Nat.mod_lt _ (by decide)⟩)
  left_inv x := by ext <;> dsimp <;> have := x.2.isLt <;> omega
  right_inv x := by ext; dsimp; omega

def pairAverage {n : ℕ} (z : Fin (n+n) → ℝ) (i : Fin n) : ℝ :=
  (z (adjacentPairIndex n (i,0))+z (adjacentPairIndex n (i,1)))/sqrt 2

def pairDetail {n : ℕ} (z : Fin (n+n) → ℝ) (i : Fin n) : ℝ :=
  (z (adjacentPairIndex n (i,0))-z (adjacentPairIndex n (i,1)))/sqrt 2

theorem pair_average_detail_energy {n : ℕ} (z : Fin (n+n) → ℝ) :
    (∑ i,(pairAverage z i)^2)+(∑ i,(pairDetail z i)^2)=∑ i,(z i)^2 := by
  have he : (∑ i : Fin n × Fin 2,(z (adjacentPairIndex n i))^2)=∑ i,(z i)^2 :=
    Fintype.sum_equiv (adjacentPairIndex n) _ _ (fun _ => rfl)
  rw [← he,Fintype.sum_prod_type,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two]
  simp only [pairAverage,pairDetail,div_pow,sq_sqrt (by norm_num : (0:ℝ)≤2)]
  ring

/-- Each refinement keeps all earlier coordinates and appends new details. -/
def dyadicTransform : (j : ℕ) → (Fin (dyadicDim j) → ℝ) → (Fin (dyadicDim j) → ℝ)
  | 0,z => z
  | j+1,z => Fin.addCases (dyadicTransform j (pairAverage z)) (pairDetail z)

theorem dyadicTransform_energy (j : ℕ) (z : Fin (dyadicDim j) → ℝ) :
    (∑ i,(dyadicTransform j z i)^2)=∑ i,(z i)^2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [dyadicTransform]
    change (∑ i : Fin (dyadicDim j+dyadicDim j),
      (Fin.addCases (motive := fun _ => ℝ) (dyadicTransform j (pairAverage z)) (pairDetail z) i)^2)=_
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left,Fin.addCases_right]
    rw [ih]
    exact pair_average_detail_energy z

theorem dyadicTransform_add (j : ℕ) (x y : Fin (dyadicDim j) → ℝ) :
    dyadicTransform j (x+y)=dyadicTransform j x+dyadicTransform j y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have ha : pairAverage (x+y)=pairAverage x+pairAverage y := by
      ext i; simp only [pairAverage,Pi.add_apply]; ring
    have hd : pairDetail (x+y)=pairDetail x+pairDetail y := by
      ext i; simp only [pairDetail,Pi.add_apply]; ring
    ext i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [Pi.add_apply]
      simp only [dyadicTransform,Fin.addCases_left,ha,ih,Pi.add_apply]
    · simp only [Pi.add_apply]
      simp only [dyadicTransform,Fin.addCases_right,hd,Pi.add_apply]

theorem dyadicTransform_smul (j : ℕ) (a : ℝ) (x : Fin (dyadicDim j) → ℝ) :
    dyadicTransform j (a • x)=a • dyadicTransform j x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have ha : pairAverage (a • x)=a • pairAverage x := by
      ext i; simp only [pairAverage,Pi.smul_apply,smul_eq_mul]; ring
    have hd : pairDetail (a • x)=a • pairDetail x := by
      ext i; simp only [pairDetail,Pi.smul_apply,smul_eq_mul]; ring
    ext i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [Pi.smul_apply]
      simp only [dyadicTransform,Fin.addCases_left,ha,ih,Pi.smul_apply]
    · simp only [Pi.smul_apply]
      simp only [dyadicTransform,Fin.addCases_right,hd,Pi.smul_apply]

/-- The dyadic recursion is an actual Euclidean isometry. -/
def dyadicIsometry (j : ℕ) : EuclideanSpace ℝ (Fin (dyadicDim j)) →ₗᵢ[ℝ]
    EuclideanSpace ℝ (Fin (dyadicDim j)) where
  toFun x := WithLp.toLp 2 (dyadicTransform j x)
  map_add' x y := by ext i; exact congrFun (dyadicTransform_add j x y) i
  map_smul' a x := by ext i; exact congrFun (dyadicTransform_smul j a x) i
  norm_map' x := by
    change ‖WithLp.toLp 2 (dyadicTransform j x)‖=‖x‖
    have h := dyadicTransform_energy j x
    have he : ‖WithLp.toLp 2 (dyadicTransform j x)‖^2=‖x‖^2 := by
      simpa only [EuclideanSpace.real_norm_sq_eq] using h
    nlinarith [norm_nonneg x,norm_nonneg (WithLp.toLp 2 (dyadicTransform j x))]

/-- Equal finite dimensions make the energy-preserving transform invertible. -/
def dyadicIsometryEquiv (j : ℕ) : EuclideanSpace ℝ (Fin (dyadicDim j)) ≃ₗᵢ[ℝ]
    EuclideanSpace ℝ (Fin (dyadicDim j)) :=
  LinearIsometryEquiv.ofSurjective (dyadicIsometry j)
    ((LinearMap.injective_iff_surjective).mp (dyadicIsometry j).injective)

/-- Coarse coordinates agree exactly when the cell averages agree. -/
theorem dyadicTransform_refinement (j : ℕ) (x : Fin (dyadicDim j) → ℝ)
    (y : Fin (dyadicDim (j+1)) → ℝ) (h : pairAverage y=x) (i : Fin (dyadicDim j)) :
    dyadicTransform (j+1) y (i.castAdd (dyadicDim j))=dyadicTransform j x i := by
  simp only [dyadicTransform,Fin.addCases_left,h]

end
end OptimalQuadrature.LeCamBlock

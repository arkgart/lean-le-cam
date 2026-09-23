import OptimalQuadrature.LeCamLipschitzContinuumCoordinates

/-! Exact rotation of finite Gaussian observations into compatible dyadic modes. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators
noncomputable section

def dyadicCoordinateEquiv (j : ℕ) : (Fin (dyadicDim j) → ℝ) ≃ᵐ (Fin (dyadicDim j) → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (dyadicDim j) => ℝ)).symm.toHomeomorph.toMeasurableEquiv.trans
    ((dyadicIsometryEquiv j).toHomeomorph.toMeasurableEquiv.trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (dyadicDim j) => ℝ)).toHomeomorph.toMeasurableEquiv)

theorem dyadicCoordinateEquiv_apply (j : ℕ) (x : Fin (dyadicDim j) → ℝ) :
    dyadicCoordinateEquiv j x=dyadicTransform j x := rfl

theorem dyadic_gaussian_zero (j : ℕ) :
    (Measure.pi (fun _ : Fin (dyadicDim j) => gaussianReal 0 1)).map (dyadicCoordinateEquiv j)=
      Measure.pi (fun _ => gaussianReal 0 1) := by
  have h := stdGaussian_map (dyadicIsometryEquiv j)
  rw [← map_pi_eq_stdGaussian,Measure.map_map (by fun_prop) (by fun_prop)] at h
  have hh := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin (dyadicDim j))) =>
    μ.map WithLp.ofLp) h
  dsimp only at hh
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at hh
  change (Measure.pi (fun _ : Fin (dyadicDim j) => gaussianReal 0 1)).map
    (dyadicCoordinateEquiv j) = (Measure.pi (fun _ : Fin (dyadicDim j) => gaussianReal 0 1)).map id at hh
  simpa only [Measure.map_id] using hh

theorem gaussianProduct_translation {n : ℕ} (u : Fin n → ℝ) :
    (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map (fun x i => x i+u i)=
      Measure.pi (fun i => gaussianReal (u i) 1) := by
  rw [Measure.pi_map_pi (fun _ => (by fun_prop : Measurable (fun x : ℝ => x+_)).aemeasurable)]
  congr 1
  funext i
  simpa using (gaussianReal_map_add_const (μ := 0) (v := 1) (u i))

/-- The finite transform preserves standard noise and rotates the mean exactly. -/
theorem dyadic_gaussian_shift (j : ℕ) (u : Fin (dyadicDim j) → ℝ) :
    (Measure.pi (fun i => gaussianReal (u i) 1)).map (dyadicCoordinateEquiv j)=
      Measure.pi (fun i => gaussianReal (dyadicTransform j u i) 1) := by
  rw [← gaussianProduct_translation u,
    Measure.map_map (dyadicCoordinateEquiv j).measurable (by fun_prop)]
  have he : (dyadicCoordinateEquiv j ∘ (fun x i => x i+u i))=
      (fun x i => x i+dyadicTransform j u i) ∘ dyadicCoordinateEquiv j := by
    funext x
    exact dyadicTransform_add j x u
  rw [he,← Measure.map_map (by fun_prop) (dyadicCoordinateEquiv j).measurable,
    dyadic_gaussian_zero,gaussianProduct_translation]

theorem dyadicTransform_zero (j : ℕ) (x : Fin (dyadicDim j) → ℝ) :
    dyadicTransform j x ⟨0,dyadicDim_pos j⟩=(∑ i,x i)/sqrt (dyadicDim j) := by
  induction j with
  | zero => simp [dyadicTransform,dyadicDim]
  | succ j ih =>
    have hn : (0:ℝ)<dyadicDim j := by exact_mod_cast dyadicDim_pos j
    have hs : sqrt ((dyadicDim (j+1):ℕ):ℝ)=sqrt 2*sqrt (dyadicDim j) := by
      simp only [dyadicDim,Nat.cast_add]
      rw [← two_mul,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    have hz : (⟨0,dyadicDim_pos (j+1)⟩ : Fin (dyadicDim (j+1)))=
      (⟨0,dyadicDim_pos j⟩ : Fin (dyadicDim j)).castAdd (dyadicDim j) := rfl
    rw [hz]
    simp only [dyadicTransform,Fin.addCases_left]
    rw [ih,hs]
    have he : (∑ i : Fin (dyadicDim j) × Fin 2,x (adjacentPairIndex _ i))=∑ i,x i :=
      Fintype.sum_equiv (adjacentPairIndex _) _ _ (fun _ => rfl)
    rw [← he,Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two,pairAverage,← Finset.sum_div]
    ring

theorem dyadicTransform_const (j : ℕ) (c : ℝ) (i : Fin (dyadicDim j)) :
    dyadicTransform j (fun _ => c) i=if i.val=0 then sqrt (dyadicDim j)*c else 0 := by
  induction j generalizing c with
  | zero =>
    have hi : i=⟨0,dyadicDim_pos 0⟩ := Fin.ext (by have := i.isLt; simp [dyadicDim] at *)
    subst i
    simp [dyadicTransform,dyadicDim]
  | succ j ih =>
    have hs : sqrt ((dyadicDim (j+1):ℕ):ℝ)=sqrt 2*sqrt (dyadicDim j) := by
      simp only [dyadicDim,Nat.cast_add]
      rw [← two_mul,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [dyadicTransform,Fin.addCases_left,Fin.val_castAdd]
      change dyadicTransform j (fun _ => (c+c)/sqrt 2) k=
        if k.val=0 then sqrt (dyadicDim (j+1))*c else 0
      rw [ih,hs]
      split_ifs
      · have h2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
        have h20 := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
        field_simp
        nlinarith only [congrArg (fun t : ℝ => t*(sqrt (dyadicDim j)*c)) h2]
      · rfl
    · have hk : (k.natAdd (dyadicDim j)).val≠0 := by
        simp only [Fin.val_natAdd]; have := dyadicDim_pos j; omega
      simp only [dyadicTransform,Fin.addCases_right,pairDetail,hk,↓reduceIte,sub_self,zero_div]

/-- Removing the empirical mean deletes precisely the first orthogonal mode. -/
theorem dyadicTransform_center (j : ℕ) (x : Fin (dyadicDim j) → ℝ) (i : Fin (dyadicDim j)) :
    dyadicTransform j (fun k => x k-(∑ l,x l)/(dyadicDim j:ℝ)) i=
      if i.val=0 then 0 else dyadicTransform j x i := by
  have hn : (0:ℝ)<dyadicDim j := by exact_mod_cast dyadicDim_pos j
  have he : (fun k => x k-(∑ l,x l)/(dyadicDim j:ℝ))=
    x+(fun _ => -(∑ l,x l)/(dyadicDim j:ℝ)) := by ext; simp [sub_eq_add_neg,neg_div]
  rw [he,dyadicTransform_add]
  simp only [Pi.add_apply,dyadicTransform_const]
  split_ifs with hi
  · have hie : i=⟨0,dyadicDim_pos j⟩ := Fin.ext hi
    rw [hie,dyadicTransform_zero]
    have hs := Real.sq_sqrt hn.le
    have hn0 := (Real.sqrt_pos.mpr hn).ne'
    field_simp
    rw [hs]
    ring
  · ring

end
end OptimalQuadrature.LeCamBlock

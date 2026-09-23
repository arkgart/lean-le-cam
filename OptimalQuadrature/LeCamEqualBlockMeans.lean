import OptimalQuadrature.LeCamBalancedBlockSchedule
import OptimalQuadrature.LeCamDyadicGaussian

namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section

theorem normalizedBridgeMean_constant {m : ℕ} (v : ℝ≥0) (hv : v≠0)
    (a : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    normalizedBridgeMean (fun _ => v) a i=
      (a i-(∑ l,a l)/((m+1:ℕ):ℝ))/sqrt ((m+1:ℕ):ℝ) := by
  have hM : (0:ℝ)<((m+1:ℕ):ℝ) := by positivity
  have hvp : (0:ℝ)<v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hV : varianceTotal (fun _ : Fin (m+1) => (v:ℝ))=((m+1:ℕ):ℝ)*v := by
    simp [varianceTotal]
  have hw : weightedScoreMean (fun _ : Fin (m+1) => (v:ℝ)) a=(∑ l,a l)/((m+1:ℕ):ℝ) := by
    unfold weightedScoreMean
    rw [hV,← Finset.mul_sum]
    field_simp
  rw [normalizedBridgeMean_eq,hw,hV,Real.sqrt_mul hM.le]
  have hvs := (sqrt_pos.mpr hvp).ne'
  have hms := (sqrt_pos.mpr hM).ne'
  field_simp

def dyadicBlockDim (j : ℕ) : ℕ := dyadicDim j-1

theorem dyadicBlockDim_succ (j : ℕ) : dyadicBlockDim j+1=dyadicDim j :=
  Nat.sub_add_cancel (dyadicDim_pos j)

def dyadicBlockIndex (j : ℕ) : Fin (dyadicBlockDim j+1) ≃ Fin (dyadicDim j) :=
  finCongr (dyadicBlockDim_succ j)

def dyadicBlockCoordinates (j : ℕ) : (Fin (dyadicBlockDim j+1) → ℝ) ≃ᵐ (Fin (dyadicDim j) → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin (dyadicDim j) => ℝ) (dyadicBlockIndex j)

def continuumBlockScore {R : ℝ} (g : LeCamLikelihood.LipschitzScoreBall R) (j : ℕ)
    (i : Fin (dyadicBlockDim j+1)) : ℝ := cellScoreMean g.score (dyadicDim j) (dyadicBlockIndex j i)

theorem continuumBlockScore_bound {R : ℝ} (g : LeCamLikelihood.LipschitzScoreBall R)
    (j : ℕ) (i : Fin (dyadicBlockDim j+1)) : |continuumBlockScore g j i|≤R :=
  cellScoreMean_bound g _ _

/-- Exact identification of the whitened finite mean with the integral modes. -/
theorem continuumBlockMean_identification {R : ℝ} (hR : 0≤R)
    (g : LeCamLikelihood.LipschitzScoreBall R) (j k : ℕ) :
    dyadicTransform j (dyadicBlockCoordinates j
      (normalizedBridgeMean (blockVariances (balancedBlocks (dyadicBlockDim j) k) (1/2) (1/2))
        (continuumBlockScore g j))) =
      fun i : Fin (dyadicDim j) => continuumScoreCoordinates hR g i := by
  have hv : blockVariances (balancedBlocks (dyadicBlockDim j) k) (1/2) (1/2)=
      fun _ => (⟨(balancedBlockSize k:ℝ)/4,by positivity⟩ : ℝ≥0) := by
    funext i
    apply NNReal.eq
    have he := congrFun (blockVariances_coe (balancedBlocks (dyadicBlockDim j) k) (1/2) (1/2)
      (by norm_num) (by norm_num)) i
    change _=(balancedBlockSize k:ℝ)/4
    rw [he]
    unfold balancedBlocks
    ring
  have hv0 : (⟨(balancedBlockSize k:ℝ)/4,by positivity⟩ : ℝ≥0)≠0 := by
    apply ne_of_gt
    change (0:ℝ)<(balancedBlockSize k:ℝ)/4
    unfold balancedBlockSize
    positivity
  rw [hv]
  have he : dyadicBlockCoordinates j
      (normalizedBridgeMean (fun _ => (⟨(balancedBlockSize k:ℝ)/4,by positivity⟩ : ℝ≥0))
        (continuumBlockScore g j))=
      fun i => dyadicCellVector g.score j i-
        (∑ l,dyadicCellVector g.score j l)/(dyadicDim j:ℝ) := by
    funext i
    have hpi (z : Fin (dyadicBlockDim j+1) → ℝ) :
        dyadicBlockCoordinates j z i=z ((dyadicBlockIndex j).symm i) := by
      simpa only [Equiv.apply_symm_apply] using
        MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) (dyadicBlockIndex j) z ((dyadicBlockIndex j).symm i)
    rw [hpi]
    rw [normalizedBridgeMean_constant _ hv0]
    have hsum : (∑ l,continuumBlockScore g j l)=∑ l,cellScoreMean g.score (dyadicDim j) l :=
      Fintype.sum_equiv (dyadicBlockIndex j) _ _ (fun _ => rfl)
    rw [hsum]
    simp only [continuumBlockScore,Equiv.apply_symm_apply,dyadicCellVector,← Finset.sum_div,dyadicBlockDim_succ]
    ring
  rw [he]
  funext i
  rw [dyadicTransform_center,continuumScoreCoordinates_prefix]

end
end OptimalQuadrature.LeCamBlock

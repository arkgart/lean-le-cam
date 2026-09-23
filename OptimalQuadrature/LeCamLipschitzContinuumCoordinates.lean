import OptimalQuadrature.LeCamContinuumCells
import OptimalQuadrature.LeCamCompatibleCoordinates

/-! A single infinite sequence of integral coordinates, with the conserved
constant mode deleted and a uniform, proved tail-energy bound. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators Topology
noncomputable section

def integralCoordinateSystem {R : ℝ} (hR : 0≤R) (g : LeCamLikelihood.LipschitzScoreBall R) :
    DyadicCoefficientSystem where
  row j := dyadicTransform j (dyadicCellVector g.score j)
  coherent j i := dyadicTransform_refinement j _ _ (dyadicCellVector_refinement hR g j) i

/-- The conserved total removes exactly coordinate zero. -/
def centeredIntegralSystem {R : ℝ} (hR : 0≤R) (g : LeCamLikelihood.LipschitzScoreBall R) :
    DyadicCoefficientSystem where
  row j i := if i.val=0 then 0 else (integralCoordinateSystem hR g).row j i
  coherent j i := by
    dsimp
    split_ifs
    · rfl
    · exact (integralCoordinateSystem hR g).coherent j i

def continuumScoreCoordinates {R : ℝ} (hR : 0≤R) (g : LeCamLikelihood.LipschitzScoreBall R) :
    ℕ → ℝ := (centeredIntegralSystem hR g).coordinate

def continuumTailEnergy (R : ℝ) (j : ℕ) : ℝ := R^2 / (dyadicDim j : ℝ)^2

theorem dyadicCellVector_detail {R : ℝ} (g : LeCamLikelihood.LipschitzScoreBall R)
    (j : ℕ) (i : Fin (dyadicDim j)) :
    pairDetail (dyadicCellVector g.score (j+1)) i =
      (cellScoreMean g.score (dyadicDim (j+1)) (adjacentPairIndex _ (i,0))-
        cellScoreMean g.score (dyadicDim (j+1)) (adjacentPairIndex _ (i,1))) /
      (2*sqrt (dyadicDim j)) := by
  have hn : (0:ℝ)<dyadicDim j := by exact_mod_cast dyadicDim_pos j
  have hs : sqrt ((dyadicDim (j+1):ℕ):ℝ)=sqrt 2*sqrt (dyadicDim j) := by
    simp only [dyadicDim,Nat.cast_add]
    rw [← two_mul,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  dsimp [pairDetail,dyadicCellVector]
  rw [hs]
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hn0 := (Real.sqrt_pos.mpr hn).ne'
  have h20 := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  field_simp
  rw [h2]
  ring

theorem dyadicCellVector_detail_sq {R : ℝ} (hR : 0≤R) (g : LeCamLikelihood.LipschitzScoreBall R)
    (j : ℕ) (i : Fin (dyadicDim j)) :
    (pairDetail (dyadicCellVector g.score (j+1)) i)^2 ≤
      R^2/(4*(dyadicDim j:ℝ)^3) := by
  rw [dyadicCellVector_detail,div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  have hn : (0:ℝ)<dyadicDim j := by exact_mod_cast dyadicDim_pos j
  have he := cellScoreMean_child_difference hR g i
  have hs : (cellScoreMean g.score (dyadicDim (j+1)) (adjacentPairIndex _ (i,0))-
      cellScoreMean g.score (dyadicDim (j+1)) (adjacentPairIndex _ (i,1)))^2 ≤
      (R/(dyadicDim j:ℝ))^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr he
  calc
    _ ≤ (R/(dyadicDim j:ℝ))^2/(2^2*(dyadicDim j:ℝ)) :=
      div_le_div_of_nonneg_right hs (by positivity)
    _ = _ := by field_simp; ring

theorem centeredIntegralSystem_detail_energy {R : ℝ} (hR : 0≤R)
    (g : LeCamLikelihood.LipschitzScoreBall R) (j : ℕ) :
    (∑ i : Fin (dyadicDim j),((centeredIntegralSystem hR g).row (j+1)
      (i.natAdd (dyadicDim j)))^2) ≤ continuumTailEnergy R j-continuumTailEnergy R (j+1) := by
  have hn : (0:ℝ)<dyadicDim j := by exact_mod_cast dyadicDim_pos j
  have hi (i : Fin (dyadicDim j)) : (i.natAdd (dyadicDim j)).val≠0 := by
    simp only [Fin.val_natAdd]; have := dyadicDim_pos j; omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => dyadicCellVector_detail_sq hR g j i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  simp only [centeredIntegralSystem,hi,↓reduceIte,integralCoordinateSystem,dyadicTransform,Fin.addCases_right]
  refine hsum.trans ?_
  unfold continuumTailEnergy
  simp only [dyadicDim,Nat.cast_add]
  have hR2 := sq_nonneg R
  field_simp
  nlinarith

/-- One coordinate sequence works at all resolutions. -/
theorem continuumScoreCoordinates_prefix {R : ℝ} (hR : 0≤R)
    (g : LeCamLikelihood.LipschitzScoreBall R) (j : ℕ) (i : Fin (dyadicDim j)) :
    continuumScoreCoordinates hR g i =
      if i.val=0 then 0 else dyadicTransform j (dyadicCellVector g.score j) i :=
  (centeredIntegralSystem hR g).prefix j i

/-- Uniform on the whole Lipschitz ball, for every finite set of omitted modes. -/
theorem continuumScoreCoordinates_tail {R : ℝ} (hR : 0≤R)
    (g : LeCamLikelihood.LipschitzScoreBall R) (j : ℕ) (S : Finset ℕ) :
    (∑ i∈S \ Finset.range (dyadicDim j),(continuumScoreCoordinates hR g i)^2) ≤
      (R/(dyadicDim j:ℝ))^2 := by
  simpa only [continuumScoreCoordinates,continuumTailEnergy,div_pow] using
    (centeredIntegralSystem hR g).tail_energy (continuumTailEnergy R)
      (fun _ => by unfold continuumTailEnergy; positivity)
      (centeredIntegralSystem_detail_energy hR g) j S

end
end OptimalQuadrature.LeCamBlock

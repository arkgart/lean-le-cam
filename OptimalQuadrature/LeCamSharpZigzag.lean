import OptimalQuadrature.LeCamSharpContinuumEnergy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Explicit least-favourable scores invisible to dyadic cell averages. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section

/-- Repeated folding constructs a continuous alternating ramp, without floor
functions or boundary discontinuities. -/
def dyadicZigzag : ℕ → ℝ → ℝ
  | 0,t => t-1/2
  | j+1,t => 1/(4*(dyadicDim j:ℝ)) - |dyadicZigzag j t|

theorem dyadicZigzag_lipschitz (j : ℕ) (s t : ℝ) :
    |dyadicZigzag j s-dyadicZigzag j t| ≤ |s-t| := by
  induction j with
  | zero => simp only [dyadicZigzag,sub_sub_sub_cancel_right]; rfl
  | succ j ih =>
    simp only [dyadicZigzag,sub_sub_sub_cancel_left,abs_sub_comm (|dyadicZigzag j t|)]
    exact (abs_abs_sub_abs_le _ _).trans ih

theorem dyadicZigzag_bound (j : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    |dyadicZigzag j t| ≤ 1/(2*(dyadicDim j:ℝ)) := by
  induction j with
  | zero => simp only [dyadicZigzag,dyadicDim,Nat.cast_one,mul_one]; exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  | succ j ih =>
    have hn : (0:ℝ)<dyadicDim j := by exact_mod_cast dyadicDim_pos j
    have hhalf : 1/(2*((dyadicDim (j+1):ℕ):ℝ)) = 1/(4*(dyadicDim j:ℝ)) := by
      simp only [dyadicDim,Nat.cast_add]; ring
    rw [hhalf,dyadicZigzag]
    apply abs_le.mpr
    constructor
    · have he : 1/(2*(dyadicDim j:ℝ)) = 2*(1/(4*(dyadicDim j:ℝ))) := by ring
      rw [he] at ih
      linarith
    · linarith [abs_nonneg (dyadicZigzag j t)]

/-- On each cell the zigzag is an affine ramp of slope either `1` or `-1`,
centered at the cell midpoint. -/
theorem dyadicZigzag_cell (j : ℕ) (i : Fin (dyadicDim j)) :
    ∃ s : ℝ, |s|=1 ∧ ∀ t ∈ Icc (cellLeft (dyadicDim j) i) (cellRight (dyadicDim j) i),
      dyadicZigzag j t = s*(t-(cellLeft (dyadicDim j) i+cellRight (dyadicDim j) i)/2) := by
  induction j with
  | zero =>
    refine ⟨1,by norm_num,?_⟩
    intro t _
    change Fin 1 at i
    have hi : i=0 := Fin.eq_zero i
    subst i
    simp [dyadicZigzag,dyadicDim,cellLeft,cellRight]
  | succ j ih =>
    obtain ⟨⟨k,b⟩,rfl⟩ := (adjacentPairIndex (dyadicDim j)).surjective i
    obtain ⟨s,hs,hcell⟩ := ih k
    have he := child_cell_endpoints k
    have hn : (0:ℝ)<dyadicDim j := by exact_mod_cast dyadicDim_pos j
    have hlen : cellRight (dyadicDim j) k-cellLeft (dyadicDim j) k = 1/(dyadicDim j:ℝ) := by
      unfold cellRight cellLeft; ring
    have hquarter : 1/(4*(dyadicDim j:ℝ)) = (1/(dyadicDim j:ℝ))/4 := by ring
    have hep := cell_endpoints (dyadicDim j) k
    rcases (show b=0 ∨ b=1 from by omega) with rfl | rfl
    · refine ⟨1,by norm_num,?_⟩
      intro t ht
      change t ∈ Icc (cellLeft (dyadicDim j+dyadicDim j) _) (cellRight (dyadicDim j+dyadicDim j) _) at ht
      rw [he.1,he.2.1] at ht
      rw [dyadicZigzag,hcell t ⟨ht.1,by linarith [ht.2,hep.2.1]⟩,abs_mul,hs,one_mul,
        abs_of_nonpos (by linarith [ht.2])]
      change _ = 1*(t-(cellLeft (dyadicDim j+dyadicDim j) _+cellRight (dyadicDim j+dyadicDim j) _)/2)
      rw [he.1,he.2.1,hquarter]
      linarith
    · refine ⟨-1,by norm_num,?_⟩
      intro t ht
      change t ∈ Icc (cellLeft (dyadicDim j+dyadicDim j) _) (cellRight (dyadicDim j+dyadicDim j) _) at ht
      rw [he.2.2.1,he.2.2.2] at ht
      rw [dyadicZigzag,hcell t ⟨by linarith [ht.1,hep.2.1],ht.2⟩,abs_mul,hs,one_mul,
        abs_of_nonneg (by linarith [ht.1])]
      change _ = (-1)*(t-(cellLeft (dyadicDim j+dyadicDim j) _+cellRight (dyadicDim j+dyadicDim j) _)/2)
      rw [he.2.2.1,he.2.2.2,hquarter]
      linarith

/-- Both signs belong to the original bounded Lipschitz parameter class. -/
def zigzagScoreBall (R : ℝ) (hR : 0 ≤ R) (j : ℕ) : LeCamLikelihood.LipschitzScoreBall R where
  score t := R*dyadicZigzag j t
  bound t ht := by
    rw [abs_mul,abs_of_nonneg hR]
    have hn : (1:ℝ) ≤ dyadicDim j := by exact_mod_cast dyadicDim_pos j
    have h := dyadicZigzag_bound j t ht
    have hi : 1/(2*(dyadicDim j:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    simpa using mul_le_mul_of_nonneg_left (h.trans hi) hR
  regularity s hs t ht := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hR]
    exact mul_le_mul_of_nonneg_left (dyadicZigzag_lipschitz j s t) hR

theorem centeredRamp_integral (a b s : ℝ) :
    (∫ t in a..b, s*(t-(a+b)/2)) = 0 := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (show IntervalIntegrable (fun t : ℝ => t) volume a b from continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
    integral_id,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem centeredRamp_square_integral (a b s : ℝ) (hs : |s|=1) :
    (∫ t in a..b, (s*(t-(a+b)/2))^2) = (b-a)^3/12 := by
  have hs2 : s^2=1 := by nlinarith [sq_abs s]
  simp only [mul_pow,hs2,one_mul]
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => t^2),integral_pow]
  norm_num
  ring

theorem zigzag_cell_integral (R : ℝ) (j : ℕ) (i : Fin (dyadicDim j)) :
    (∫ t in cellLeft (dyadicDim j) i..cellRight (dyadicDim j) i, R*dyadicZigzag j t) = 0 := by
  obtain ⟨s,_,hc⟩ := dyadicZigzag_cell j i
  have he := cell_endpoints (dyadicDim j) i
  rw [intervalIntegral.integral_const_mul]
  have h : (∫ t in cellLeft (dyadicDim j) i..cellRight (dyadicDim j) i,dyadicZigzag j t) =
      ∫ t in cellLeft (dyadicDim j) i..cellRight (dyadicDim j) i,
        s*(t-(cellLeft (dyadicDim j) i+cellRight (dyadicDim j) i)/2) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le he.2.1.le] at ht
    exact hc t ht
  rw [h,centeredRamp_integral,mul_zero]

theorem zigzag_cell_square_integral (R : ℝ) (j : ℕ) (i : Fin (dyadicDim j)) :
    (∫ t in cellLeft (dyadicDim j) i..cellRight (dyadicDim j) i,(R*dyadicZigzag j t)^2) =
      R^2/(12*(dyadicDim j:ℝ)^3) := by
  obtain ⟨s,hs,hc⟩ := dyadicZigzag_cell j i
  have he := cell_endpoints (dyadicDim j) i
  simp only [mul_pow]
  rw [intervalIntegral.integral_const_mul]
  have h : (∫ t in cellLeft (dyadicDim j) i..cellRight (dyadicDim j) i,(dyadicZigzag j t)^2) =
      ∫ t in cellLeft (dyadicDim j) i..cellRight (dyadicDim j) i,
        (s*(t-(cellLeft (dyadicDim j) i+cellRight (dyadicDim j) i)/2))^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le he.2.1.le] at ht
    exact congrArg (fun x : ℝ => x^2) (hc t ht)
  rw [h,centeredRamp_square_integral _ _ _ hs]
  unfold cellRight cellLeft
  ring

theorem zigzagScoreBall_cellMean (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (i : Fin (dyadicDim j)) :
    cellScoreMean (zigzagScoreBall R hR j).score (dyadicDim j) i = 0 := by
  unfold cellScoreMean intervalScoreMean
  change (∫ t in cellLeft (dyadicDim j) i..cellRight (dyadicDim j) i, R*dyadicZigzag j t) / _ = 0
  rw [zigzag_cell_integral,zero_div]

theorem zigzagScoreBall_integral (R : ℝ) (hR : 0 ≤ R) (j : ℕ) :
    (∫ t in (0:ℝ)..1,(zigzagScoreBall R hR j).score t) = 0 := by
  rw [← cell_integrals_sum _ (score_continuousOn hR _) (dyadicDim j) (dyadicDim_pos j)]
  change (∑ i, ∫ t in cellLeft (dyadicDim j) i..cellRight (dyadicDim j) i, R*dyadicZigzag j t) = 0
  simp only [zigzag_cell_integral,Finset.sum_const_zero]

theorem zigzagScoreBall_energy (R : ℝ) (hR : 0 ≤ R) (j : ℕ) :
    continuumEnergy hR (zigzagScoreBall R hR j) = R^2/(12*(dyadicDim j:ℝ)^2) := by
  rw [continuumEnergy_eq_integral_variance,zigzagScoreBall_integral,pow_two,zero_mul,sub_zero]
  rw [← cell_integrals_sum _ ((score_continuousOn hR _).pow 2) (dyadicDim j) (dyadicDim_pos j)]
  change (∑ i, ∫ t in cellLeft (dyadicDim j) i..cellRight (dyadicDim j) i, (R*dyadicZigzag j t)^2) = _
  simp only [zigzag_cell_square_integral,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn : (dyadicDim j:ℝ) ≠ 0 := by exact_mod_cast (dyadicDim_pos j).ne'
  field_simp

theorem zigzagScoreBall_prefix_zero (R : ℝ) (hR : 0 ≤ R) (j : ℕ)
    (i : Fin (dyadicDim j)) :
    continuumScoreCoordinates hR (zigzagScoreBall R hR j) i = 0 := by
  rw [continuumScoreCoordinates_prefix]
  have hv : dyadicCellVector (zigzagScoreBall R hR j).score j = 0 := by
    ext k
    simp [dyadicCellVector,zigzagScoreBall_cellMean]
  rw [hv]
  have hz : dyadicTransform j 0 = 0 := by
    have h := dyadicTransform_smul j 0 (0 : Fin (dyadicDim j) → ℝ)
    simpa using h
  rw [hz]
  split_ifs <;> rfl

def negScoreBall {R : ℝ} (g : LeCamLikelihood.LipschitzScoreBall R) :
    LeCamLikelihood.LipschitzScoreBall R where
  score t := -g.score t
  bound t ht := by simpa using g.bound t ht
  regularity s hs t ht := by
    simpa only [neg_sub_neg,abs_sub_comm] using g.regularity s hs t ht

theorem continuumScoreCoordinates_neg {R : ℝ} (hR : 0 ≤ R)
    (g : LeCamLikelihood.LipschitzScoreBall R) (i : ℕ) :
    continuumScoreCoordinates hR (negScoreBall g) i = -continuumScoreCoordinates hR g i := by
  let k : Fin (dyadicDim (i+1)) := ⟨i,by have := dyadicDim_ge (i+1); omega⟩
  have hn := continuumScoreCoordinates_prefix hR (negScoreBall g) (i+1) k
  have hg := continuumScoreCoordinates_prefix hR g (i+1) k
  change continuumScoreCoordinates hR (negScoreBall g) i = _ at hn
  change continuumScoreCoordinates hR g i = _ at hg
  rw [hn,hg]
  have hv : dyadicCellVector (negScoreBall g).score (i+1) = (-1:ℝ) • dyadicCellVector g.score (i+1) := by
    ext l
    simp [dyadicCellVector,cellScoreMean,intervalScoreMean,negScoreBall,intervalIntegral.integral_neg]
    ring
  rw [hv,dyadicTransform_smul]
  simp only [Pi.smul_apply,smul_eq_mul,neg_one_mul]
  split_ifs <;> simp

end
end OptimalQuadrature.LeCamBlock

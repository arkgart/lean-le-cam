import OptimalQuadrature.LeCamIntegralEnergyIdentification
import OptimalQuadrature.LeCamGaussianSequenceKernel

/-! Sharp uniform energy remainder for dyadic cell averages. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section

/-- Pair the two half intervals by translation; their separation is half
the parent length, rather than the full length. -/
theorem intervalScoreMean_half_difference {R : ℝ} (hR : 0 ≤ R)
    (g : LeCamLikelihood.LipschitzScoreBall R) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    |intervalScoreMean g.score a ((a+b)/2) -
      intervalScoreMean g.score ((a+b)/2) b| ≤ R*(b-a)/2 := by
  let d := (b-a)/2
  have hd : 0 < d := by dsimp [d]; linarith
  have hmid : (a+b)/2 = a+d := by dsimp [d]; ring
  have hend : a+d+d = b := by dsimp [d]; ring
  have h1 := score_intervalIntegrable hR g ha (by linarith : a ≤ a+d)
    (by linarith : a+d ≤ 1)
  have h2 : IntervalIntegrable (fun x => g.score (x+d)) volume a (a+d) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith : a ≤ a+d)]
    exact (score_continuousOn hR g).comp (continuous_add_const d).continuousOn
      (fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have he : intervalScoreMean g.score a ((a+b)/2) -
      intervalScoreMean g.score ((a+b)/2) b =
      (∫ x in a..a+d, g.score x - g.score (x+d))/d := by
    rw [intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_comp_add_right, hend]
    unfold intervalScoreMean
    rw [hmid]
    have hlen : b-(a+d)=d := by linarith
    rw [hlen,add_sub_cancel_left]
    ring
  rw [he,abs_div,abs_of_pos hd]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := a+d) (C := R*d) (f := fun x => g.score x-g.score (x+d)) (by
      intro x hx
      rw [uIoc_of_le (by linarith : a ≤ a+d)] at hx
      have h := g.regularity x ⟨by linarith [hx.1],by linarith [hx.2]⟩
        (x+d) ⟨by linarith [hx.1],by linarith [hx.2]⟩
      simpa only [Real.norm_eq_abs,show x-(x+d) = -d by ring,
        abs_neg,abs_of_pos hd] using h)
  rw [Real.norm_eq_abs,add_sub_cancel_left,abs_of_pos hd] at hi
  apply (div_le_iff₀ hd).mpr
  convert hi using 1; dsimp [d]; ring

theorem cellScoreMean_child_difference_sharp {R : ℝ} (hR : 0 ≤ R)
    (g : LeCamLikelihood.LipschitzScoreBall R) {n : ℕ} (i : Fin n) :
    |cellScoreMean g.score (n+n) (adjacentPairIndex n (i,0)) -
      cellScoreMean g.score (n+n) (adjacentPairIndex n (i,1))| ≤ R/(2*n) := by
  have he := child_cell_endpoints i
  have h := cell_endpoints n i
  unfold cellScoreMean
  rw [he.1,he.2.1,he.2.2.1,he.2.2.2]
  convert intervalScoreMean_half_difference hR g h.1 h.2.1 h.2.2 using 1
  unfold cellRight cellLeft
  ring

theorem dyadicCellVector_detail_sq_sharp {R : ℝ} (hR : 0 ≤ R)
    (g : LeCamLikelihood.LipschitzScoreBall R) (j : ℕ) (i : Fin (dyadicDim j)) :
    (pairDetail (dyadicCellVector g.score (j+1)) i)^2 ≤
      R^2/(16*(dyadicDim j:ℝ)^3) := by
  rw [dyadicCellVector_detail,div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  have hn : (0:ℝ)<dyadicDim j := by exact_mod_cast dyadicDim_pos j
  have he := cellScoreMean_child_difference_sharp hR g i
  have hs := (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ R/(2*(dyadicDim j:ℝ)) by positivity)).mpr he
  rw [sq_abs] at hs
  calc
    _ ≤ (R/(2*(dyadicDim j:ℝ)))^2/(2^2*(dyadicDim j:ℝ)) :=
      div_le_div_of_nonneg_right hs (by positivity)
    _ = _ := by field_simp; ring

def sharpContinuumTailEnergy (R : ℝ) (j : ℕ) : ℝ :=
  R^2/(12*(dyadicDim j:ℝ)^2)

theorem centeredIntegralSystem_detail_energy_sharp {R : ℝ} (hR : 0 ≤ R)
    (g : LeCamLikelihood.LipschitzScoreBall R) (j : ℕ) :
    (∑ i : Fin (dyadicDim j), ((centeredIntegralSystem hR g).row (j+1)
      (i.natAdd (dyadicDim j)))^2) ≤
      sharpContinuumTailEnergy R j-sharpContinuumTailEnergy R (j+1) := by
  have hn : (0:ℝ)<dyadicDim j := by exact_mod_cast dyadicDim_pos j
  have hi (i : Fin (dyadicDim j)) : (i.natAdd (dyadicDim j)).val ≠ 0 := by
    simp only [Fin.val_natAdd]; have := dyadicDim_pos j; omega
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => dyadicCellVector_detail_sq_sharp hR g j i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  simp only [centeredIntegralSystem,hi,↓reduceIte,integralCoordinateSystem,
    dyadicTransform,Fin.addCases_right]
  convert hs using 1
  unfold sharpContinuumTailEnergy
  simp only [dyadicDim,Nat.cast_add]
  field_simp
  ring

/-- The sharp `1/12` bound holds for every score and every finite subset of
omitted coordinates of the actual compatible continuum coordinate system. -/
theorem continuumScoreCoordinates_tail_sharp {R : ℝ} (hR : 0 ≤ R)
    (g : LeCamLikelihood.LipschitzScoreBall R) (j : ℕ) (S : Finset ℕ) :
    (∑ i ∈ S \ Finset.range (dyadicDim j), (continuumScoreCoordinates hR g i)^2) ≤
      R^2/(12*(dyadicDim j:ℝ)^2) :=
  (centeredIntegralSystem hR g).tail_energy (sharpContinuumTailEnergy R)
    (fun _ => by unfold sharpContinuumTailEnergy; positivity)
    (centeredIntegralSystem_detail_energy_sharp hR g) j S

end
end OptimalQuadrature.LeCamBlock

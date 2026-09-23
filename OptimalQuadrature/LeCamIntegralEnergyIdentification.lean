import OptimalQuadrature.LeCamContinuumEnergy
import OptimalQuadrature.LeCamDyadicGaussian

/-! Parseval identification with the centered continuum L2 energy. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Topology
noncomputable section

theorem cell_integrals_sum (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) (n : ℕ) (hn : 0<n) :
    (∑ i : Fin n,∫ t in cellLeft n i..cellRight n i,f t)=∫ t in (0:ℝ)..1,f t := by
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hi (k : ℕ) (hk : k<n) : IntervalIntegrable f volume ((k:ℝ)/n) (((k+1:ℕ):ℝ)/n) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by apply div_le_div_of_nonneg_right _ hnr.le; exact_mod_cast Nat.le_succ k)]
    apply hf.mono
    intro x hx
    constructor
    · exact (by positivity : (0:ℝ)≤(k:ℝ)/n).trans hx.1
    · apply hx.2.trans
      apply (div_le_one hnr).mpr
      exact_mod_cast hk
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k:ℝ)/n) hi
  have he := Fin.sum_univ_eq_sum_range
    (fun k : ℕ => ∫ t in (k:ℝ)/n..((k:ℝ)+1)/n,f t) n
  simp only [cellLeft,cellRight] 
  rw [he]
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_div,div_self hnr.ne'] using hs

theorem cellScoreMean_average {R : ℝ} (hR : 0≤R)
    (g : LeCamLikelihood.LipschitzScoreBall R) (n : ℕ) (hn : 0<n) :
    (∑ i,cellScoreMean g.score n i)/(n:ℝ)=∫ t in (0:ℝ)..1,g.score t := by
  have hnr : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  rw [Finset.sum_div]
  have he (i : Fin n) : cellScoreMean g.score n i/(n:ℝ)=∫ t in cellLeft n i..cellRight n i,g.score t := by
    unfold cellScoreMean intervalScoreMean cellLeft cellRight
    field_simp
    ring
  simp_rw [he]
  exact cell_integrals_sum _ (score_continuousOn hR g) n hn

theorem cellScoreMean_energy_error {R : ℝ} (hR : 0≤R)
    (g : LeCamLikelihood.LipschitzScoreBall R) (n : ℕ) (hn : 0<n) :
    |(∑ i : Fin n,(cellScoreMean g.score n i)^2)/(n:ℝ)-
      (∫ t in (0:ℝ)..1,(g.score t)^2)|≤2*R^2/(n:ℝ) := by
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hs := cell_integrals_sum (fun t => (g.score t)^2) ((score_continuousOn hR g).pow 2) n hn
  rw [← hs,Finset.sum_div,← Finset.sum_sub_distrib]
  have hcell (i : Fin n) :
      |(cellScoreMean g.score n i)^2/(n:ℝ)-
        (∫ t in cellLeft n i..cellRight n i,(g.score t)^2)|≤(2*R^2)/(n:ℝ)^2 := by
    have hep := cell_endpoints n i
    have hi : IntervalIntegrable (fun t => (g.score t)^2) volume (cellLeft n i) (cellRight n i) :=
      by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hep.2.1.le]
        exact ((score_continuousOn hR g).pow 2).mono (fun x hx => ⟨hep.1.trans hx.1,hx.2.trans hep.2.2⟩)
    have he : (cellScoreMean g.score n i)^2/(n:ℝ)-
        (∫ t in cellLeft n i..cellRight n i,(g.score t)^2)=
        ∫ t in cellLeft n i..cellRight n i,(cellScoreMean g.score n i)^2-(g.score t)^2 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hi,intervalIntegral.integral_const]
      simp only [smul_eq_mul,cellLeft,cellRight]
      ring
    rw [he]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := cellLeft n i) (b := cellRight n i) (C := 2*R^2/n)
      (f := fun t => (cellScoreMean g.score n i)^2-(g.score t)^2) (by
        intro t ht
        rw [uIoc_of_le hep.2.1.le] at ht
        have ht' : t∈Icc (cellLeft n i) (cellRight n i) := ⟨ht.1.le,ht.2⟩
        have ht01 : t∈Icc (0:ℝ) 1 := ⟨hep.1.trans ht'.1,ht'.2.trans hep.2.2⟩
        have hm := cellScoreMean_bound g n i
        have hg := g.bound t ht01
        have hd := cellScoreMean_error hR g n i t ht'
        dsimp only
        rw [Real.norm_eq_abs,show (cellScoreMean g.score n i)^2-(g.score t)^2=
          (cellScoreMean g.score n i-g.score t)*(cellScoreMean g.score n i+g.score t) by ring,abs_mul]
        calc
          _ ≤ (R/n)*(R+R) := mul_le_mul hd ((abs_add_le _ _).trans (add_le_add hm hg))
            (abs_nonneg _) (by positivity)
          _ = _ := by ring)
    have hlen : cellRight n i-cellLeft n i=1/(n:ℝ) := by unfold cellRight cellLeft; ring
    rw [Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hep.2.1),hlen] at hh
    convert hh using 1
    ring
  calc
    _ ≤ ∑ i : Fin n,|(cellScoreMean g.score n i)^2/(n:ℝ)-
        (∫ t in cellLeft n i..cellRight n i,(g.score t)^2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n,(2*R^2)/(n:ℝ)^2 := Finset.sum_le_sum (fun i _ => hcell i)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp

theorem integralCoordinateSystem_energy {R : ℝ} (hR : 0≤R)
    (g : LeCamLikelihood.LipschitzScoreBall R) (j : ℕ) :
    (integralCoordinateSystem hR g).energy j=
      (∑ i : Fin (dyadicDim j),(cellScoreMean g.score (dyadicDim j) i)^2)/(dyadicDim j:ℝ) := by
  change (∑ i,(dyadicTransform j (dyadicCellVector g.score j) i)^2)=_
  rw [dyadicTransform_energy]
  simp only [dyadicCellVector,div_pow,Real.sq_sqrt (by positivity : (0:ℝ)≤dyadicDim j),Finset.sum_div]

theorem integralCoordinateSystem_constant {R : ℝ} (hR : 0≤R)
    (g : LeCamLikelihood.LipschitzScoreBall R) (j : ℕ) :
    (integralCoordinateSystem hR g).row j ⟨0,dyadicDim_pos j⟩=∫ t in (0:ℝ)..1,g.score t := by
  change dyadicTransform j (dyadicCellVector g.score j) ⟨0,dyadicDim_pos j⟩=_
  rw [dyadicTransform_zero]
  simp only [dyadicCellVector,← Finset.sum_div,div_div,← pow_two,
    Real.sq_sqrt (by positivity : (0:ℝ)≤dyadicDim j)]
  exact cellScoreMean_average hR g _ (dyadicDim_pos j)

theorem centeredIntegralSystem_energy {R : ℝ} (hR : 0≤R)
    (g : LeCamLikelihood.LipschitzScoreBall R) (j : ℕ) :
    (centeredIntegralSystem hR g).energy j=
      (∑ i : Fin (dyadicDim j),(cellScoreMean g.score (dyadicDim j) i)^2)/(dyadicDim j:ℝ)-
        (∫ t in (0:ℝ)..1,g.score t)^2 := by
  classical
  let z : Fin (dyadicDim j) := ⟨0,dyadicDim_pos j⟩
  have he (i : Fin (dyadicDim j)) :
      ((centeredIntegralSystem hR g).row j i)^2=
        ((integralCoordinateSystem hR g).row j i)^2-
          if i=z then ((integralCoordinateSystem hR g).row j z)^2 else 0 := by
    have hiz : i.val=0 ↔ i=z := ⟨fun h => Fin.ext h,fun h => by rw [h]⟩
    dsimp only [centeredIntegralSystem]
    simp only [hiz]
    by_cases h : i=z <;> simp [h]
  unfold DyadicCoefficientSystem.energy
  simp_rw [he,Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ z)]
  change (integralCoordinateSystem hR g).energy j-
    ((integralCoordinateSystem hR g).row j z)^2=_
  rw [integralCoordinateSystem_energy,integralCoordinateSystem_constant]

/-- Exact Parseval identity: the abstract infinite energy is the centered L2
energy of the actual continuum score. -/
theorem continuumEnergy_eq_integral_variance {R : ℝ} (hR : 0≤R)
    (g : LeCamLikelihood.LipschitzScoreBall R) :
    continuumEnergy hR g=(∫ t in (0:ℝ)..1,(g.score t)^2)-(∫ t in (0:ℝ)..1,g.score t)^2 := by
  have he (j : ℕ) : |(centeredIntegralSystem hR g).energy j-
      ((∫ t in (0:ℝ)..1,(g.score t)^2)-(∫ t in (0:ℝ)..1,g.score t)^2)|≤
      2*R^2/(dyadicDim j:ℝ) := by
    rw [centeredIntegralSystem_energy]
    simpa only [sub_sub_sub_cancel_right] using
      cellScoreMean_energy_error hR g (dyadicDim j) (dyadicDim_pos j)
  have ht : Tendsto (fun j : ℕ => 2*R^2/(dyadicDim j:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp dyadicDim_tendsto)
  have hh := squeeze_zero (fun j => abs_nonneg _) he ht
  have hlimit : Tendsto (fun j => (centeredIntegralSystem hR g).energy j) atTop
      (𝓝 ((∫ t in (0:ℝ)..1,(g.score t)^2)-(∫ t in (0:ℝ)..1,g.score t)^2)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.dist_eq] using hh
  exact tendsto_nhds_unique (continuumEnergy_limit hR g) hlimit

theorem continuumEnergy_eq_centeredL2 {R : ℝ} (hR : 0≤R)
    (g : LeCamLikelihood.LipschitzScoreBall R) :
    continuumEnergy hR g=
      ∫ t in (0:ℝ)..1,(g.score t-(∫ s in (0:ℝ)..1,g.score s))^2 := by
  let c := ∫ t in (0:ℝ)..1,g.score t
  have hg := score_intervalIntegrable hR g (a := 0) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  have hg2 : IntervalIntegrable (fun t => (g.score t)^2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using (score_continuousOn hR g).pow 2
  have hid : (fun t => (g.score t-c)^2)=(fun t => (g.score t)^2-2*c*g.score t+c^2) := by
    funext t; ring
  rw [continuumEnergy_eq_integral_variance]
  change (∫ t in (0:ℝ)..1,(g.score t)^2)-c^2=∫ t in (0:ℝ)..1,(g.score t-c)^2
  rw [hid,intervalIntegral.integral_add (hg2.sub (hg.const_mul (2*c))) intervalIntegrable_const,
    intervalIntegral.integral_sub hg2 (hg.const_mul (2*c)),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const]
  simp only [sub_zero,one_smul]
  change _-c^2=_-2*c*c+c^2
  ring

/-- The omitted coordinate energy is exactly the continuum energy deficit,
and its bound is uniform on the entire score ball. -/
theorem continuum_L2_tail_identification {R : ℝ} (hR : 0≤R)
    (g : LeCamLikelihood.LipschitzScoreBall R) (j : ℕ) :
    let E := ∫ t in (0:ℝ)..1,(g.score t-(∫ s in (0:ℝ)..1,g.score s))^2
    0≤E-(centeredIntegralSystem hR g).energy j ∧
    E-(centeredIntegralSystem hR g).energy j≤(R/(dyadicDim j:ℝ))^2 := by
  rw [← continuumEnergy_eq_centeredL2 hR g]
  exact continuumEnergy_tail_bound hR g j

end
end OptimalQuadrature.LeCamBlock

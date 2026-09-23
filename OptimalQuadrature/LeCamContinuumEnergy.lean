import OptimalQuadrature.LeCamVerifiedDiagonalSchedule

/-! Identification of the infinite coefficient energy and its omitted tail. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators Topology
noncomputable section

theorem continuumScoreCoordinates_zero {R : ℝ} (hR : 0≤R)
    (g : LeCamLikelihood.LipschitzScoreBall R) : continuumScoreCoordinates hR g 0=0 := by
  have h := continuumScoreCoordinates_prefix hR g 0 ⟨0,dyadicDim_pos 0⟩
  simpa only [↓reduceIte] using h

theorem continuumScoreCoordinates_finite_energy {R : ℝ} (hR : 0≤R)
    (g : LeCamLikelihood.LipschitzScoreBall R) (S : Finset ℕ) :
    (∑ i∈S,(continuumScoreCoordinates hR g i)^2)≤R^2 := by
  have h := continuumScoreCoordinates_tail hR g 0 S
  simp only [dyadicDim,Nat.cast_one,div_one,Finset.range_one] at h
  have he : (∑ i∈S \ {0},(continuumScoreCoordinates hR g i)^2)=
      ∑ i∈S,(continuumScoreCoordinates hR g i)^2 := by
    apply Finset.sum_subset (Finset.sdiff_subset)
    intro i hi hin
    have hz : i=0 := by
      have := Finset.mem_sdiff.not.mp hin
      simp_all
    simp [hz,continuumScoreCoordinates_zero hR g]
  rwa [he] at h

theorem continuumScoreCoordinates_summable {R : ℝ} (hR : 0≤R)
    (g : LeCamLikelihood.LipschitzScoreBall R) :
    Summable (fun i => (continuumScoreCoordinates hR g i)^2) :=
  summable_of_sum_le (fun _ => sq_nonneg _) (continuumScoreCoordinates_finite_energy hR g)

def continuumEnergy {R : ℝ} (hR : 0≤R) (g : LeCamLikelihood.LipschitzScoreBall R) : ℝ :=
  ∑' i,(continuumScoreCoordinates hR g i)^2

/-- Exact retained-plus-omitted energy, beyond bounds on finite test sets. -/
theorem continuumEnergy_split {R : ℝ} (hR : 0≤R)
    (g : LeCamLikelihood.LipschitzScoreBall R) (j : ℕ) :
    (centeredIntegralSystem hR g).energy j+
      (∑' i : {i : ℕ // i∉Finset.range (dyadicDim j)},(continuumScoreCoordinates hR g i)^2)=
      continuumEnergy hR g := by
  have h := (continuumScoreCoordinates_summable hR g).sum_add_tsum_compl
    (s := Finset.range (dyadicDim j))
  rw [show (∑ i∈Finset.range (dyadicDim j),(continuumScoreCoordinates hR g i)^2)=
    (centeredIntegralSystem hR g).energy j from (centeredIntegralSystem hR g).energy_range j] at h
  exact h

theorem continuumEnergy_tail_bound {R : ℝ} (hR : 0≤R)
    (g : LeCamLikelihood.LipschitzScoreBall R) (j : ℕ) :
    0≤continuumEnergy hR g-(centeredIntegralSystem hR g).energy j ∧
    continuumEnergy hR g-(centeredIntegralSystem hR g).energy j≤(R/(dyadicDim j:ℝ))^2 := by
  have hs := continuumEnergy_split hR g j
  have hnon : 0≤∑' i : {i : ℕ // i∉Finset.range (dyadicDim j)},(continuumScoreCoordinates hR g i)^2 :=
    tsum_nonneg (fun _ => sq_nonneg _)
  have ht : (∑' i : {i : ℕ // i∉Finset.range (dyadicDim j)},(continuumScoreCoordinates hR g i)^2)≤
      (R/(dyadicDim j:ℝ))^2 := by
    apply Real.tsum_le_of_sum_le (fun _ => sq_nonneg _)
    intro S
    let T := S.map (Function.Embedding.subtype (fun i : ℕ => i∉Finset.range (dyadicDim j)))
    have hd : T \ Finset.range (dyadicDim j)=T := by
      apply Finset.sdiff_eq_self_iff_disjoint.mpr
      apply Finset.disjoint_left.mpr
      intro i hi hin
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hi
      exact a.property hin
    have h := continuumScoreCoordinates_tail hR g j T
    rw [hd] at h
    simpa only [T,Finset.sum_map,Function.Embedding.coe_subtype] using h
  constructor <;> linarith

theorem continuumEnergy_limit {R : ℝ} (hR : 0≤R)
    (g : LeCamLikelihood.LipschitzScoreBall R) :
    Tendsto (fun j => (centeredIntegralSystem hR g).energy j) atTop (𝓝 (continuumEnergy hR g)) := by
  have ht : Tendsto (fun j : ℕ => (R/(dyadicDim j:ℝ))^2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp dyadicDim_tendsto) : Tendsto (fun j => R/(dyadicDim j:ℝ)) atTop (𝓝 0)).pow 2
  have he : Tendsto (fun j => continuumEnergy hR g-(centeredIntegralSystem hR g).energy j) atTop (𝓝 0) :=
    squeeze_zero (fun j => (continuumEnergy_tail_bound hR g j).1)
      (fun j => (continuumEnergy_tail_bound hR g j).2) ht
  simpa only [sub_sub_cancel,sub_zero] using
    (tendsto_const_nhds (x := continuumEnergy hR g)).sub he

end
end OptimalQuadrature.LeCamBlock

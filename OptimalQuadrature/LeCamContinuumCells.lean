import OptimalQuadrature.LeCamDyadicCoordinates

/-! Continuum coordinates come from actual integrals over dyadic cells. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section

theorem score_continuousOn {R : ℝ} (hR : 0≤R) (g : LeCamLikelihood.LipschitzScoreBall R) :
    ContinuousOn g.score (Icc (0:ℝ) 1) := by
  have h : LipschitzOnWith ⟨R,hR⟩ g.score (Icc (0:ℝ) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Real.dist_eq,NNReal.coe_mk] using g.regularity x hx y hy
  exact h.continuousOn

theorem score_intervalIntegrable {R : ℝ} (hR : 0≤R) (g : LeCamLikelihood.LipschitzScoreBall R)
    {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1) : IntervalIntegrable g.score volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact (score_continuousOn hR g).mono (fun x hx => ⟨ha.trans hx.1,hx.2.trans hb⟩)

/-- Average score over a nondegenerate interval. -/
def intervalScoreMean (g : ℝ → ℝ) (a b : ℝ) : ℝ := (∫ t in a..b,g t)/(b-a)

/-- Any point in a cell approximates its average uniformly on the score ball. -/
theorem intervalScoreMean_error {R : ℝ} (hR : 0≤R) (g : LeCamLikelihood.LipschitzScoreBall R)
    {a b t : ℝ} (ha : 0≤a) (hab : a<b) (hb : b≤1) (ht : t∈Icc a b) :
    |intervalScoreMean g.score a b-g.score t|≤R*(b-a) := by
  have hi := score_intervalIntegrable hR g ha hab.le hb
  have he : intervalScoreMean g.score a b-g.score t=
      (∫ x in a..b,g.score x-g.score t)/(b-a) := by
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const,intervalIntegral.integral_const]
    unfold intervalScoreMean
    simp only [smul_eq_mul]
    have hba : b-a≠0 := (sub_pos.mpr hab).ne'
    field_simp
  rw [he,abs_div,abs_of_pos (sub_pos.mpr hab)]
  apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (C := R*(b-a)) (f := fun x => g.score x-g.score t) (by
      intro x hx
      rw [uIoc_of_le hab.le] at hx
      rw [Real.norm_eq_abs]
      apply (g.regularity x ⟨by linarith [hx.1],by linarith [hx.2]⟩ t
        ⟨by linarith [ht.1],by linarith [ht.2]⟩).trans
      apply mul_le_mul_of_nonneg_left _ hR
      exact abs_le.mpr ⟨by linarith [hx.1,ht.2],by linarith [hx.2,ht.1]⟩)
  simpa only [Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hab)] using h

/-- Interval averages retain the original uniform amplitude bound. -/
theorem intervalScoreMean_bound {R : ℝ} (g : LeCamLikelihood.LipschitzScoreBall R)
    {a b : ℝ} (ha : 0≤a) (hab : a<b) (hb : b≤1) :
    |intervalScoreMean g.score a b|≤R := by
  unfold intervalScoreMean
  rw [abs_div,abs_of_pos (sub_pos.mpr hab)]
  apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := R)
    (f := g.score) (by
      intro x hx
      rw [uIoc_of_le hab.le] at hx
      simpa only [Real.norm_eq_abs] using g.bound x ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  simpa only [Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hab)] using h

/-- Midpoint subdivision conserves the average exactly. -/
theorem intervalScoreMean_midpoint {R : ℝ} (hR : 0≤R) (g : LeCamLikelihood.LipschitzScoreBall R)
    {a b : ℝ} (ha : 0≤a) (hab : a<b) (hb : b≤1) :
    (intervalScoreMean g.score a ((a+b)/2)+intervalScoreMean g.score ((a+b)/2) b)/2=
      intervalScoreMean g.score a b := by
  have h1 := score_intervalIntegrable hR g ha (by linarith : a≤(a+b)/2) (by linarith : (a+b)/2≤1)
  have h2 := score_intervalIntegrable hR g (by linarith : 0≤(a+b)/2) (by linarith : (a+b)/2≤b) hb
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  unfold intervalScoreMean
  rw [← hadd]
  have hba : b-a≠0 := (sub_pos.mpr hab).ne'
  have hleft : (a+b)/2-a=(b-a)/2 := by ring
  have hright : b-(a+b)/2=(b-a)/2 := by ring
  rw [hleft,hright]
  field_simp

def cellLeft (n : ℕ) (i : Fin n) : ℝ := (i:ℝ)/(n:ℝ)
def cellRight (n : ℕ) (i : Fin n) : ℝ := ((i:ℝ)+1)/(n:ℝ)

theorem cell_endpoints (n : ℕ) (i : Fin n) :
    0≤cellLeft n i ∧ cellLeft n i<cellRight n i ∧ cellRight n i≤1 := by
  have hn : (0:ℝ)<n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hi : (i:ℝ)+1≤n := by exact_mod_cast i.isLt
  dsimp [cellLeft,cellRight]
  refine ⟨by positivity,(div_lt_div_iff_of_pos_right hn).mpr (by linarith),(div_le_one hn).mpr hi⟩

def cellScoreMean (g : ℝ → ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  intervalScoreMean g (cellLeft n i) (cellRight n i)

theorem cellScoreMean_error {R : ℝ} (hR : 0≤R) (g : LeCamLikelihood.LipschitzScoreBall R)
    (n : ℕ) (i : Fin n) (t : ℝ) (ht : t∈Icc (cellLeft n i) (cellRight n i)) :
    |cellScoreMean g.score n i-g.score t|≤R/(n:ℝ) := by
  have h := cell_endpoints n i
  have he : cellRight n i-cellLeft n i=1/(n:ℝ) := by unfold cellRight cellLeft; ring
  simpa only [cellScoreMean,he,mul_one_div] using intervalScoreMean_error hR g h.1 h.2.1 h.2.2 ht

theorem cellScoreMean_bound {R : ℝ} (g : LeCamLikelihood.LipschitzScoreBall R) (n : ℕ) (i : Fin n) :
    |cellScoreMean g.score n i|≤R := by
  have h := cell_endpoints n i
  exact intervalScoreMean_bound g h.1 h.2.1 h.2.2

theorem child_cell_endpoints {n : ℕ} (i : Fin n) :
    cellLeft (n+n) (adjacentPairIndex n (i,0))=cellLeft n i ∧
    cellRight (n+n) (adjacentPairIndex n (i,0))=(cellLeft n i+cellRight n i)/2 ∧
    cellLeft (n+n) (adjacentPairIndex n (i,1))=(cellLeft n i+cellRight n i)/2 ∧
    cellRight (n+n) (adjacentPairIndex n (i,1))=cellRight n i := by
  have hn : (n:ℝ)≠0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  dsimp [cellLeft,cellRight,adjacentPairIndex]
  push_cast
  constructor
  · field_simp; ring
  constructor
  · field_simp; ring
  constructor <;> field_simp <;> ring

theorem cellScoreMean_refinement {R : ℝ} (hR : 0≤R) (g : LeCamLikelihood.LipschitzScoreBall R)
    {n : ℕ} (i : Fin n) :
    (cellScoreMean g.score (n+n) (adjacentPairIndex n (i,0))+
      cellScoreMean g.score (n+n) (adjacentPairIndex n (i,1)))/2=cellScoreMean g.score n i := by
  have he := child_cell_endpoints i
  have h := cell_endpoints n i
  unfold cellScoreMean
  rw [he.1,he.2.1,he.2.2.1,he.2.2.2]
  exact intervalScoreMean_midpoint hR g h.1 h.2.1 h.2.2

theorem cellScoreMean_child_difference {R : ℝ} (hR : 0≤R) (g : LeCamLikelihood.LipschitzScoreBall R)
    {n : ℕ} (i : Fin n) :
    |cellScoreMean g.score (n+n) (adjacentPairIndex n (i,0))-
      cellScoreMean g.score (n+n) (adjacentPairIndex n (i,1))|≤R/(n:ℝ) := by
  have he := child_cell_endpoints i
  have h := cell_endpoints n i
  let t := (cellLeft n i+cellRight n i)/2
  have h0 := cellScoreMean_error hR g (n+n) (adjacentPairIndex n (i,0)) t
    (by rw [he.1,he.2.1]; dsimp [t]; constructor <;> linarith)
  have h1 := cellScoreMean_error hR g (n+n) (adjacentPairIndex n (i,1)) t
    (by rw [he.2.2.1,he.2.2.2]; dsimp [t]; constructor <;> linarith)
  have ht := abs_sub_le
    (cellScoreMean g.score (n+n) (adjacentPairIndex n (i,0))) (g.score t)
    (cellScoreMean g.score (n+n) (adjacentPairIndex n (i,1)))
  rw [abs_sub_comm (g.score t)] at ht
  have hn : (n:ℝ)≠0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  have hadd : R/((n+n:ℕ):ℝ)+R/((n+n:ℕ):ℝ)=R/(n:ℝ) := by
    push_cast; field_simp
  linarith

/-- Normalized integral averages, before removing the conserved constant mode. -/
def dyadicCellVector (g : ℝ → ℝ) (j : ℕ) (i : Fin (dyadicDim j)) : ℝ :=
  cellScoreMean g (dyadicDim j) i / sqrt (dyadicDim j)

theorem dyadicCellVector_refinement {R : ℝ} (hR : 0≤R)
    (g : LeCamLikelihood.LipschitzScoreBall R) (j : ℕ) :
    pairAverage (dyadicCellVector g.score (j+1))=dyadicCellVector g.score j := by
  ext i
  have hn : (0:ℝ)<dyadicDim j := by exact_mod_cast dyadicDim_pos j
  have hs : sqrt ((dyadicDim (j+1):ℕ):ℝ)=sqrt 2*sqrt (dyadicDim j) := by
    simp only [dyadicDim,Nat.cast_add]
    rw [← two_mul,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  have ha := cellScoreMean_refinement hR g i
  dsimp [pairAverage,dyadicCellVector]
  rw [hs]
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hn0 := (Real.sqrt_pos.mpr hn).ne'
  have h20 := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  change (_ / (sqrt 2*sqrt (dyadicDim j)) + _ / (sqrt 2*sqrt (dyadicDim j))) / sqrt 2 = _
  field_simp
  rw [h2]
  change (_ + _) / 2 = _ at ha
  simpa only [mul_comm] using (div_eq_iff (by norm_num : (2:ℝ)≠0)).mp ha

end
end OptimalQuadrature.LeCamBlock

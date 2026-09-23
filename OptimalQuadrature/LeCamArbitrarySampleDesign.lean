import OptimalQuadrature.LeCamFullContinuum

/-! Exact nearly equal block designs for every integer population size.
These arithmetic lemmas do not assert a continuum comparison for the design. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators
noncomputable section

def arbitrarySampleBlocks (m N : ℕ) (i : Fin (m+1)) : ℕ :=
  N/(m+1)+if i.val<N%(m+1) then 1 else 0

theorem arbitrarySampleBlocks_sum (m N : ℕ) : ∑ i,arbitrarySampleBlocks m N i=N := by
  have hr : N%(m+1)≤m+1 := (Nat.mod_lt N (Nat.succ_pos m)).le
  unfold arbitrarySampleBlocks
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_boole,
    Fin.card_filter_val_lt,Nat.cast_id,min_eq_right hr]
  exact Nat.div_add_mod N (m+1)

theorem arbitrarySampleBlocks_bounds (m N : ℕ) (i : Fin (m+1)) :
    N/(m+1)≤arbitrarySampleBlocks m N i ∧ arbitrarySampleBlocks m N i≤N/(m+1)+1 := by
  unfold arbitrarySampleBlocks
  split_ifs <;> omega

theorem arbitrarySampleBlocks_pos (m N : ℕ) (hN : m+1≤N) (i : Fin (m+1)) :
    0<arbitrarySampleBlocks m N i := by
  have hd : 0<N/(m+1) := Nat.div_pos hN (by omega)
  exact hd.trans_le (arbitrarySampleBlocks_bounds m N i).1

/-- Every conserved total K≤N has an actual binary configuration. -/
theorem arbitrarySample_exists (m N K : ℕ) (hK : K≤N) :
    Nonempty (BlockSample (arbitrarySampleBlocks m N) K) := by
  classical
  let α := Σ i,Fin (arbitrarySampleBlocks m N i)
  have hc : Fintype.card α=N := by
    simp only [α,Fintype.card_sigma,Fintype.card_fin,arbitrarySampleBlocks_sum]
  obtain ⟨s,hs⟩ := Finset.powersetCard_nonempty.mpr
    (show K≤(Finset.univ : Finset α).card by simpa only [Finset.card_univ,hc] using hK)
  exact ⟨(blockSampleEquiv (arbitrarySampleBlocks m N) K).symm
    ⟨s,(Finset.mem_powersetCard.mp hs).2⟩⟩

/-- The two adjacent integers are explicitly distinguished. Exact half
occupancy requires even N; floor(N/2) is available at every N. -/
theorem arbitrarySample_half_feasible (m N : ℕ) :
    Nonempty (BlockSample (arbitrarySampleBlocks m N) (N/2)) :=
  arbitrarySample_exists m N (N/2) (Nat.div_le_self _ _)

theorem arbitrarySample_odd_half (N : ℕ) (hodd : Odd N) :
    (2*(N/2):ℕ)≠N := by
  obtain ⟨k,hk⟩ := hodd
  omega

/-- The normalized block weights differ from equal weights by at most 1/N. -/
theorem arbitrarySampleBlocks_weight_error (m N : ℕ) (hN : 0<N) (i : Fin (m+1)) :
    |(arbitrarySampleBlocks m N i:ℝ)/(N:ℝ)-1/((m+1:ℕ):ℝ)|≤1/(N:ℝ) := by
  have hM : (0:ℝ)<((m+1:ℕ):ℝ) := by positivity
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
  have hdiv : ((m+1:ℕ):ℝ)*(N/(m+1):ℕ)+(N%(m+1):ℕ)=N := by
    exact_mod_cast Nat.div_add_mod N (m+1)
  have hrem : (N%(m+1):ℕ)<((m+1:ℕ):ℝ) := by
    exact_mod_cast Nat.mod_lt N (Nat.succ_pos m)
  have hrem0 : (0:ℝ)≤(N%(m+1):ℕ) := by positivity
  have hlo : (N/(m+1):ℕ)≤(arbitrarySampleBlocks m N i:ℝ) := by
    exact_mod_cast (arbitrarySampleBlocks_bounds m N i).1
  have hhi : (arbitrarySampleBlocks m N i:ℝ)≤(N/(m+1):ℕ)+1 := by
    exact_mod_cast (arbitrarySampleBlocks_bounds m N i).2
  have hid : (arbitrarySampleBlocks m N i:ℝ)/(N:ℝ)-1/((m+1:ℕ):ℝ)=
      ((arbitrarySampleBlocks m N i:ℝ)-N/((m+1:ℕ):ℝ))/N := by field_simp
  rw [hid,abs_div,abs_of_pos hNr]
  apply div_le_div_of_nonneg_right _ hNr.le
  apply abs_le.mpr
  constructor
  · have h : (N:ℝ)/((m+1:ℕ):ℝ)≤(arbitrarySampleBlocks m N i:ℝ)+1 :=
      (div_le_iff₀ hM).mpr (by nlinarith)
    linarith
  · have h : (arbitrarySampleBlocks m N i:ℝ)-1≤(N:ℝ)/((m+1:ℕ):ℝ) :=
      (le_div_iff₀ hM).mpr (by nlinarith)
    linarith

def arbitrarySampleSuccess (N : ℕ) : ℝ := (N/2:ℕ)/(N:ℝ)

theorem arbitrarySampleSuccess_bounds (N : ℕ) (hN : 2≤N) :
    (1/3:ℝ)≤arbitrarySampleSuccess N ∧ arbitrarySampleSuccess N≤1/2 := by
  have hNr : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hlow : N≤3*(N/2) := by omega
  have hhigh : 2*(N/2)≤N := by omega
  unfold arbitrarySampleSuccess
  constructor
  · apply (le_div_iff₀ hNr).mpr
    have hr : (N:ℝ)≤3*(N/2:ℕ) := by exact_mod_cast hlow
    linarith
  · apply (div_le_iff₀ hNr).mpr
    have hr : 2*(N/2:ℕ)≤(N:ℝ) := by exact_mod_cast hhigh
    linarith

end
end OptimalQuadrature.LeCamBlock

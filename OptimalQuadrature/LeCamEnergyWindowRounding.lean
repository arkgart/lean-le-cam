import OptimalQuadrature.LeCamJitterGaussianGlobal

/-! Feasible lattice coverage of entire conserved Gaussian energy windows. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators ENNReal NNReal
noncomputable section

/-- Round free coordinates and recover the final count by exact conservation. -/
def conservedRounding {m : ℕ} (K : ℕ) (c : Fin (m+1) → ℝ) (x : Fin m → ℝ) :
    Fin (m+1) → ℤ :=
  Fin.lastCases ((K:ℤ)-∑ i,roundCell (x+fun j => c j.castSucc) i)
    (roundCell (x+fun j => c j.castSucc))

theorem conservedRounding_sum {m : ℕ} (K : ℕ) (c : Fin (m+1) → ℝ) (x : Fin m → ℝ) :
    ∑ i,conservedRounding K c x i=(K:ℤ) := by
  rw [Fin.sum_univ_castSucc]
  simp [conservedRounding]

theorem roundCell_error {m : ℕ} (y : Fin m → ℝ) (i : Fin m) :
    |(roundCell y i:ℝ)-y i|≤1/2 := by
  have hl := Int.floor_le (y i+1/2)
  have hu := Int.lt_floor_add_one (y i+1/2)
  unfold roundCell
  exact abs_le.mpr ⟨by linarith,by linarith⟩

set_option maxHeartbeats 800000 in
/-- The omitted coordinate accumulates at most m half-cell errors. -/
theorem conservedRounding_error {m : ℕ} (K : ℕ) (c : Fin (m+1) → ℝ)
    (hc : ∑ i,c i=(K:ℝ)) (x : Fin m → ℝ) (i : Fin (m+1)) :
    |(conservedRounding K c x i:ℝ)-c i-zeroSumLift x i|≤((m:ℝ)+1)/2 := by
  have hfree : ∀ j : Fin m,
      |(roundCell (x+fun j => c j.castSucc) j:ℝ)-c j.castSucc-x j|≤1/2 := by
    intro j
    have h := roundCell_error (x+fun j => c j.castSucc) j
    change |(roundCell (x+fun j => c j.castSucc) j:ℝ)-(x j+c j.castSucc)|≤1/2 at h
    convert h using 1
    congr 1
    ring
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hsum := Finset.abs_sum_le_sum_abs
      (fun j : Fin m => (roundCell (x+fun j => c j.castSucc) j:ℝ)-c j.castSucc-x j) Finset.univ
    have hb : (∑ j : Fin m,|(roundCell (x+fun j => c j.castSucc) j:ℝ)-c j.castSucc-x j|)≤(m:ℝ)/2 := by
      calc _ ≤ ∑ _j : Fin m,(1:ℝ)/2 := Finset.sum_le_sum (fun j _ => hfree j)
           _ = _ := by simp; ring
    rw [Fin.sum_univ_castSucc] at hc
    simp only [conservedRounding,Fin.lastCases_last,zeroSumLift_last,Int.cast_sub,Int.cast_natCast,Int.cast_sum]
    have he : (K:ℝ)-(∑ j,(roundCell (x+fun j => c j.castSucc) j:ℝ))-c (Fin.last m)-(-(∑ j,x j))=
        -(∑ j,((roundCell (x+fun j => c j.castSucc) j:ℝ)-c j.castSucc-x j)) := by
      simp only [Finset.sum_sub_distrib]
      linarith
    rw [he,abs_neg]
    linarith
  · simpa only [conservedRounding,Fin.lastCases_castSucc,zeroSumLift_castSucc] using
      (hfree j).trans (by
        have : (0:ℝ)≤m := by positivity
        linarith)

/-- Energy controls every coordinate, including the conserved last coordinate. -/
theorem energy_coordinate_bound {m : ℕ} (v : Fin (m+1) → ℝ≥0)
    (hv : ∀ i,v i≠0) (x : Fin m → ℝ) (R U : ℝ) (hR : 0≤R) (hU : 0≤U)
    (hvar : ∀ i,(v i:ℝ)≤U^2) (hx : bridgeEnergy v x≤R^2) (i : Fin (m+1)) :
    |zeroSumLift x i|≤R*U := by
  have hp : 0<(v i:ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv i))
  have hi : (zeroSumLift x i)^2/(v i:ℝ)≤R^2 :=
    (Finset.single_le_sum (f := fun j => (zeroSumLift x j)^2/(v j:ℝ))
      (fun _ _ => by positivity) (Finset.mem_univ i)).trans hx
  have hb := (div_le_iff₀ hp).mp hi
  have hmul := mul_le_mul_of_nonneg_left (hvar i) (sq_nonneg R)
  have hn : 0≤R*U := mul_nonneg hR hU
  nlinarith [sq_abs (zeroSumLift x i)]

/-- Every bounded conserved integer count vector is realized by binary blocks. -/
theorem counts_feasible {ι : Type*} [Fintype ι] (n a : ι → ℕ) (K : ℕ)
    (ha : ∀ i,a i≤n i) (hs : ∑ i,a i=K) : a∈FeasibleCounts n K := by
  classical
  have hex : ∀ i, ∃ s : Finset (Fin (n i)),s.card=a i := by
    intro i
    exact Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (n i)))) (by simpa using ha i) |>.imp (fun s h => h.2)
  choose s hs' using hex
  exact ⟨⟨s,by simpa only [hs'] using hs⟩,funext hs'⟩

/-- Positivity margins imply full feasible-cell coverage, not just coverage of
an already chosen lattice point. -/
theorem energy_window_feasible {m K : ℕ} (n : Fin (m+1) → ℕ)
    (c : Fin (m+1) → ℝ) (hc : ∑ i,c i=(K:ℝ))
    (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0)
    (R U : ℝ) (hR : 0≤R) (hU : 0≤U) (hvar : ∀ i,(v i:ℝ)≤U^2)
    (hlo : ∀ i,R*U+((m:ℝ)+1)/2<c i)
    (hhi : ∀ i,R*U+((m:ℝ)+1)/2<(n i:ℝ)-c i)
    (x : Fin m → ℝ) (hx : bridgeEnergy v x≤R^2) :
    ∃ k : FeasibleCounts n K,
      (x+fun j => c j.castSucc)∈latticeCell (freeCountEmbedding k) ∧
      (∀ i,0<k.val i ∧ k.val i<n i) ∧
      (∀ i,|(k.val i:ℝ)-c i-zeroSumLift x i|≤((m:ℝ)+1)/2) := by
  let z := conservedRounding K c x
  have herr := conservedRounding_error K c hc x
  have hd : ∀ i,|(z i:ℝ)-c i|≤R*U+((m:ℝ)+1)/2 := by
    intro i
    have he := (abs_sub_le (z i:ℝ) (c i+zeroSumLift x i) (c i))
    have he' := energy_coordinate_bound v hv x R U hR hU hvar hx i
    have hh := herr i
    simp only [sub_add_eq_sub_sub,add_sub_cancel_left] at he
    exact he.trans ((add_le_add hh he').trans (by ring_nf; exact le_rfl))
  have hz : ∀ i,0<z i ∧ z i<(n i:ℤ) := by
    intro i
    have hi := abs_le.mp (hd i)
    have hl := hlo i
    have hu := hhi i
    constructor
    · exact_mod_cast (show (0:ℝ)<(z i:ℝ) by linarith)
    · exact_mod_cast (show (z i:ℝ)<(n i:ℝ) by linarith)
  let a : Fin (m+1) → ℕ := fun i => (z i).toNat
  have haz : ∀ i,(a i:ℤ)=z i := fun i => Int.toNat_of_nonneg (hz i).1.le
  have ha : ∀ i,0<a i ∧ a i<n i := by
    intro i
    have hh := hz i
    rw [← haz i] at hh
    exact_mod_cast hh
  have hsum : ∑ i,a i=K := by
    have hzsum := conservedRounding_sum K c x
    have hh : (∑ i,(a i:ℤ))=(K:ℤ) := by simpa only [haz] using hzsum
    exact_mod_cast hh
  let k : FeasibleCounts n K := ⟨a,counts_feasible n a K (fun i => (ha i).2.le) hsum⟩
  refine ⟨k,?_,ha,?_⟩
  · rw [mem_latticeCell_iff]
    funext i
    change roundCell (x+fun j => c j.castSucc) i=(a i.castSucc:ℤ)
    rw [haz]
    simp [z,conservedRounding]
  · intro i
    have hh : (a i:ℝ)=(z i:ℝ) := by exact_mod_cast haz i
    change |(a i:ℝ)-c i-zeroSumLift x i|≤_
    rw [hh]
    exact herr i

end
end OptimalQuadrature.LeCamBlock

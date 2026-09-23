import OptimalQuadrature.LeCamEnergyWindowRounding

/-! A local count bound expressed directly in conserved displacement coordinates. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators ENNReal NNReal
noncomputable section

/-- Every feasible count is bounded by the corresponding block size. -/
theorem feasibleCounts_le {ι : Type*} [Fintype ι] {n : ι → ℕ} {K : ℕ}
    (k : FeasibleCounts n K) (i : ι) : k.val i≤n i := by
  obtain ⟨x,hx⟩ := k.property
  rw [← hx]
  simpa [blockCount] using (x.val i).card_le_univ

theorem conservedCountLaw_mass_ratio {ι : Type*} [Fintype ι] (n : ι → ℕ) (K : ℕ)
    [Nonempty (BlockSample n K)] (k : FeasibleCounts n K) :
    (conservedCountLaw n K).mass k=(∏ i,((n i).choose (k.val i):ℝ))/((∑ i,n i).choose K:ℝ) := by
  classical
  have hK : K=∑ i,k.val i := (feasibleCounts_total k).symm
  have hcard : ∀ a : ι → ℕ, K=∑ i,a i →
      Fintype.card {x : BlockSample n K // blockCount x=a}=∏ i,(n i).choose (a i) := by
    intro a h
    subst K
    exact blockFiber_card n a
  have hc := hcard k.val hK
  unfold conservedCountLaw FiniteLeCam.Kernel.apply FiniteLeCam.Kernel.deterministic FiniteLeCam.Law.point
  simp only [mul_ite,mul_one,mul_zero]
  have he : ∀ x : BlockSample n K,k=countStatistic x ↔ blockCount x=k.val := by
    intro x
    rw [eq_comm,Subtype.ext_iff]
    rfl
  simp_rw [he,uniformBlockLaw_mass]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rw [← Fintype.card_subtype,hc,blockSample_card,Nat.cast_prod]
  ring

theorem conservedCountLaw_mass_conditioned {ι : Type*} [Fintype ι] (n : ι → ℕ) (K : ℕ)
    [Nonempty (BlockSample n K)] (k : FeasibleCounts n K) :
    (conservedCountLaw n K).mass k=conditionedMass k.val (fun i => n i-k.val i) := by
  have hn : ∀ i,k.val i+(n i-k.val i)=n i := fun i => Nat.add_sub_of_le (feasibleCounts_le k i)
  rw [conservedCountLaw_mass_ratio]
  unfold conditionedMass
  simp_rw [hn]
  rw [← Finset.sum_add_distrib]
  simp_rw [hn]
  rw [feasibleCounts_total k]

/-- A common absolute count-displacement bound supplies all Taylor hypotheses. -/
theorem count_log_local_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ι → ℕ) (K : ℕ) [Nonempty (BlockSample n K)] (k : FeasibleCounts n K)
    (p q L S D : ℝ) (hp : 0<p) (hq : 0<q) (hpq : p+q=1)
    (hK : (K:ℝ)=((∑ i,n i:ℕ):ℝ)*p) (hL : 0<L) (hD : 0≤D) (hDL : D≤L)
    (hpl : ∀ i,2*L≤(n i:ℝ)*p) (hql : ∀ i,2*L≤(n i:ℝ)*q)
    (hpu : ∀ i,(n i:ℝ)*p≤S) (hqu : ∀ i,(n i:ℝ)*q≤S)
    (hd : ∀ i,|(k.val i:ℝ)-(n i:ℝ)*p|≤D) :
    |log ((conservedCountLaw n K).mass k)-
      bridgeLogDensity n p q (fun i => (k.val i:ℝ)-(n i:ℝ)*p)|≤
      (Fintype.card ι:ℝ)*(3/(12*L)+8*S*(D/(2*L))^3+2*(D/(2*L)))+3/(12*L) := by
  let a := k.val
  let b := fun i => n i-a i
  let d := fun i => (a i:ℝ)-(n i:ℝ)*p
  let u := fun i => d i/((n i:ℝ)*p)
  let w := fun i => -(d i)/((n i:ℝ)*q)
  have hnab : ∀ i,a i+b i=n i := fun i => Nat.add_sub_of_le (feasibleCounts_le k i)
  have hn : ∀ i,0<n i := by
    intro i
    have hi := hpl i
    have : 0<(n i:ℝ) := (mul_pos_iff.mp (show 0<(n i:ℝ)*p by linarith)).resolve_right (by intros h; linarith [h.2]) |>.1
    exact_mod_cast this
  have hn' : ∀ i,(n i:ℝ)≠0 := fun i => by exact_mod_cast (hn i).ne'
  have hnp : ∀ i,0<(n i:ℝ)*p := fun i => mul_pos (by exact_mod_cast hn i) hp
  have hnq : ∀ i,0<(n i:ℝ)*q := fun i => mul_pos (by exact_mod_cast hn i) hq
  have hb : ∀ i,(b i:ℝ)=(n i:ℝ)*q-d i := by
    intro i
    have hi : (a i:ℝ)+(b i:ℝ)=(n i:ℝ) := by exact_mod_cast hnab i
    dsimp [d]
    nlinarith [mul_eq_mul_left_iff.mpr (Or.inl hpq : p+q=1 ∨ (n i:ℝ)=0)]
  have haL : ∀ i,L≤(a i:ℝ) := by intro i; have := abs_le.mp (hd i); have := hpl i; dsimp [a]; linarith
  have hbL : ∀ i,L≤(b i:ℝ) := by intro i; rw [hb]; have := abs_le.mp (hd i); have := hql i; dsimp [d,a]; linarith
  have ha0 : ∀ i,0<a i := fun i => by exact_mod_cast lt_of_lt_of_le hL (haL i)
  have hb0 : ∀ i,0<b i := fun i => by exact_mod_cast lt_of_lt_of_le hL (hbL i)
  have hu : ∀ i,|u i|≤D/(2*L) := by
    intro i
    dsimp [u]
    rw [abs_div,abs_of_pos (hnp i)]
    exact (div_le_div_of_nonneg_right (hd i) (hnp i).le).trans
      (div_le_div_of_nonneg_left hD (by positivity) (hpl i))
  have hw : ∀ i,|w i|≤D/(2*L) := by
    intro i
    dsimp [w]
    rw [abs_div,abs_neg,abs_of_pos (hnq i)]
    exact (div_le_div_of_nonneg_right (hd i) (hnq i).le).trans
      (div_le_div_of_nonneg_left hD (by positivity) (hql i))
  have hhalf : D/(2*L)≤1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have ha' : ∀ i,(a i:ℝ)=(a i+b i:ℕ)*p*(1+u i) := by
    intro i; rw [hnab]; dsimp [u,d]; field_simp [hn' i]; ring
  have hb' : ∀ i,(b i:ℝ)=(a i+b i:ℕ)*q*(1+w i) := by
    intro i; rw [hnab,hb]; dsimp [w]; field_simp [hn' i]; ring
  have hbal : ∀ i,p*u i+q*w i=0 := by
    intro i; dsimp [u,w]; field_simp [hn' i]; ring
  have hcon : ∑ i,((a i+b i:ℕ):ℝ)*p*u i=0 := by
    simp_rw [hnab]
    have hi : ∀ i,(n i:ℝ)*p*u i=d i := fun i => by dsimp [u]; field_simp [hn' i]
    simp_rw [hi]
    dsimp [d,a]
    rw [Finset.sum_sub_distrib,← Nat.cast_sum,feasibleCounts_total k,← Finset.sum_mul,← Nat.cast_sum,hK,sub_self]
  have hA : ((∑ i,a i):ℕ)=(((∑ i,a i)+(∑ i,b i):ℕ):ℝ)*p := by
    rw [← Finset.sum_add_distrib]; simp_rw [hnab]; exact (by simpa [a,feasibleCounts_total k] using hK)
  have hB : ((∑ i,b i):ℕ)=(((∑ i,a i)+(∑ i,b i):ℕ):ℝ)*q := by
    have hs : ((∑ i,a i:ℕ):ℝ)+((∑ i,b i:ℕ):ℝ)=((∑ i,n i:ℕ):ℝ) := by
      rw [← Nat.cast_add,← Finset.sum_add_distrib]; simp_rw [hnab]
    rw [← Finset.sum_add_distrib]; simp_rw [hnab]
    have hAs : ((∑ i,a i:ℕ):ℝ)=((∑ i,n i:ℕ):ℝ)*p := by simpa [a,feasibleCounts_total k] using hK
    nlinarith [mul_eq_mul_left_iff.mpr (Or.inl hpq : p+q=1 ∨ ((∑ i,n i:ℕ):ℝ)=0)]
  have h := conditioned_log_local_limit a b ha0 hb0
    (fun i => (a i+b i:ℕ)*p) (fun i => (a i+b i:ℕ)*q) u w
    (fun i => by simpa only [hnab] using hnp i) (fun i => by simpa only [hnab] using hnq i)
    (fun i => (hu i).trans hhalf) (fun i => (hw i).trans hhalf) ha' hb'
  rw [conditionedGaussianLog_eq_bridge a b (fun i => by rw [hnab]; exact hn i)
    p q hp hq hpq u w hbal hA hB hcon] at h
  simp_rw [hnab] at h
  rw [bridgeGaussianLog_eq_density n hn p q hp hq hpq u w hbal] at h
  have hi : (fun i => (n i:ℝ)*p*u i)=d := by funext i; dsimp [u]; field_simp [hn' i]
  rw [hi] at h
  rw [conservedCountLaw_mass_conditioned]
  exact h.trans (conditionedErrorBound_le a b _ _ u w L S (D/(2*L)) hL haL hbL
    (fun i => by simpa only [hnab] using (hnp i).le) (fun i => by simpa only [hnab] using (hnq i).le)
    (fun i => by simpa only [hnab] using hpu i) (fun i => by simpa only [hnab] using hqu i) hu hw)

end
end OptimalQuadrature.LeCamBlock

import OptimalQuadrature.LeCamCountLocalBound

/-! Quantitative central estimates on every point of a conserved energy window. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

def windowLogError (m : ℕ) (L S R U W : ℝ) : ℝ :=
  let H := ((m:ℝ)+1)/2
  let D := R*U+H
  ((m:ℝ)+1)*(3/(12*L)+8*S*(D/(2*L))^3+2*(D/(2*L)))+3/(12*L)+
    ((m:ℝ)+1)*(2*(R*U)*H+H^2)/(2*W)

theorem bridgeLogDensity_cell_bound {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (p q W B H : ℝ) (hW : 0<W) (hB : 0≤B) (hH : 0≤H)
    (hv : ∀ i,W≤(n i:ℝ)*p*q) (x d : ι → ℝ)
    (hx : ∀ i,|x i|≤B) (hd : ∀ i,|d i-x i|≤H) :
    |bridgeLogDensity n p q d-bridgeLogDensity n p q x|≤
      (Fintype.card ι:ℝ)*(2*B*H+H^2)/(2*W) := by
  let A := (log ((∑ i,n i):ℕ)-(∑ i,log (n i))-
    ((Fintype.card ι:ℝ)-1)*(log (2*π)+log p+log q))/2
  let w := fun i => 1/(2*(n i:ℝ)*p*q)
  have he := quadratic_cell_variation A w x (fun i => d i-x i)
  have hxid : ∀ i,x i+(d i-x i)=d i := fun _ => by ring
  simp_rw [hxid] at he
  have hrepr : ∀ z, A-∑ i,w i*(z i)^2=bridgeLogDensity n p q z := by
    intro z
    unfold bridgeLogDensity
    dsimp [A,w]
    congr 1
    apply Finset.sum_congr rfl
    intro i _; ring
  rw [hrepr,hrepr,abs_sub_comm] at he
  apply he.trans
  have hi : ∀ i, |w i| *(2*|x i| *|d i-x i|+(d i-x i)^2)≤(2*B*H+H^2)/(2*W) := by
    intro i
    have hvi : 0<(n i:ℝ)*p*q := lt_of_lt_of_le hW (hv i)
    have hw : 0≤w i := by
      dsimp [w]
      rw [show 2*(n i:ℝ)*p*q=2*((n i:ℝ)*p*q) by ring]
      positivity
    rw [abs_of_nonneg hw]
    have hn : 2*|x i| *|d i-x i|+(d i-x i)^2≤2*B*H+H^2 := by
      have hh := mul_le_mul (hx i) (hd i) (abs_nonneg _) hB
      have hs : (d i-x i)^2≤H^2 := by nlinarith [sq_abs (d i-x i),abs_nonneg (d i-x i),hd i]
      nlinarith
    calc
      _ ≤ w i*(2*B*H+H^2) := mul_le_mul_of_nonneg_left hn hw
      _ = (2*B*H+H^2)/(2*((n i:ℝ)*p*q)) := by dsimp [w]; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [hv i])
  unfold quadraticCellError
  calc
    _ ≤ ∑ _i : ι,(2*B*H+H^2)/(2*W) := Finset.sum_le_sum (fun i _ => hi i)
    _ = _ := by simp; ring

/-- Every point of the energy window has a feasible rounded cell and satisfies
an explicit relative error against the normalized Gaussian density. -/
theorem conserved_energy_window_log_estimate {m K : ℕ} (n : Fin (m+1) → ℕ)
    [Nonempty (BlockSample n K)] (p q L S R U W : ℝ)
    (hp : 0<p) (hq : 0<q) (hpq : p+q=1)
    (hK : (K:ℝ)=((∑ i,n i:ℕ):ℝ)*p)
    (hL : 0<L) (hR : 0≤R) (hU : 0≤U) (hW : 0<W)
    (hsize : R*U+((m:ℝ)+1)/2≤L)
    (hpl : ∀ i,2*L≤(n i:ℝ)*p) (hql : ∀ i,2*L≤(n i:ℝ)*q)
    (hpu : ∀ i,(n i:ℝ)*p≤S) (hqu : ∀ i,(n i:ℝ)*q≤S)
    (hvl : ∀ i,W≤(n i:ℝ)*p*q) (hvu : ∀ i,(n i:ℝ)*p*q≤U^2)
    (x : Fin m → ℝ) (hx : bridgeEnergy (blockVariances n p q) x≤R^2) :
    0<centeredJitterDensity freeCountEmbedding (conservedCountLaw n K)
        (fun i => (n i.castSucc:ℝ)*p) x ∧
    |log (centeredJitterDensity freeCountEmbedding (conservedCountLaw n K)
        (fun i => (n i.castSucc:ℝ)*p) x)-
      bridgeVarianceLog (fun i => (blockVariances n p q i:ℝ)) x|≤
      windowLogError m L S R U W := by
  have hn : ∀ i,0<n i := by
    intro i
    have h := hvl i
    by_contra hh
    have hz : n i=0 := by omega
    simp only [hz,Nat.cast_zero,zero_mul] at h
    linarith
  have hv := blockVariances_ne_zero n hn p q hp hq
  have hvc : ∀ i,(blockVariances n p q i:ℝ)=(n i:ℝ)*p*q :=
    congrFun (blockVariances_coe n p q hp.le hq.le)
  have hc : ∑ i,(n i:ℝ)*p=(K:ℝ) := by rw [← Finset.sum_mul,← Nat.cast_sum]; exact hK.symm
  have hlo : ∀ i,R*U+((m:ℝ)+1)/2<(n i:ℝ)*p := by intro i; have := hpl i; linarith
  have hhi : ∀ i,R*U+((m:ℝ)+1)/2<(n i:ℝ)-(n i:ℝ)*p := by
    intro i
    have hi := hql i
    have hn0 : (n i:ℝ)*p+(n i:ℝ)*q=(n i:ℝ) := by nlinarith [mul_eq_mul_left_iff.mpr (Or.inl hpq : p+q=1 ∨ (n i:ℝ)=0)]
    linarith
  obtain ⟨k,hcell,hint,herr⟩ := energy_window_feasible n (fun i => (n i:ℝ)*p) hc
    (blockVariances n p q) hv R U hR hU (fun i => by rw [hvc]; exact hvu i) hlo hhi x hx
  have hxcoord := energy_coordinate_bound (blockVariances n p q) hv x R U hR hU
    (fun i => by rw [hvc]; exact hvu i) hx
  have hd : ∀ i,|(k.val i:ℝ)-(n i:ℝ)*p|≤R*U+((m:ℝ)+1)/2 := by
    intro i
    have ht := abs_sub_le (k.val i:ℝ) ((n i:ℝ)*p+zeroSumLift x i) ((n i:ℝ)*p)
    simp only [sub_add_eq_sub_sub,add_sub_cancel_left] at ht
    exact ht.trans ((add_le_add (herr i) (hxcoord i)).trans (by ring_nf; exact le_rfl))
  have hlocal := count_log_local_bound n K k p q L S (R*U+((m:ℝ)+1)/2)
    hp hq hpq hK hL (by positivity) hsize hpl hql hpu hqu hd
  have hvar := bridgeLogDensity_cell_bound n p q W (R*U) (((m:ℝ)+1)/2) hW
    (mul_nonneg hR hU) (by positivity) hvl (zeroSumLift x)
    (fun i => (k.val i:ℝ)-(n i:ℝ)*p) hxcoord herr
  have hmass : 0<(conservedCountLaw n K).mass k := by
    rw [conservedCountLaw_mass_conditioned]
    exact conditionedMass_pos _ _
  unfold centeredJitterDensity
  rw [jitterDensity_on_cell freeCountEmbedding freeCountEmbedding_injective _ k _ hcell,
    ENNReal.toReal_ofReal hmass.le,blockVariances_coe n p q hp.le hq.le,
    bridgeVarianceLog_eq_bridgeLogDensity n hn p q hp hq]
  refine ⟨hmass,?_⟩
  have h := (abs_sub_le (log ((conservedCountLaw n K).mass k))
    (bridgeLogDensity n p q (fun i => (k.val i:ℝ)-(n i:ℝ)*p))
    (bridgeLogDensity n p q (zeroSumLift x))).trans (add_le_add hlocal hvar)
  simpa [windowLogError,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using h

theorem conserved_energy_window_estimate {m K : ℕ} (n : Fin (m+1) → ℕ)
    [Nonempty (BlockSample n K)] (p q L S R U W : ℝ)
    (hp : 0<p) (hq : 0<q) (hpq : p+q=1)
    (hK : (K:ℝ)=((∑ i,n i:ℕ):ℝ)*p)
    (hL : 0<L) (hR : 0≤R) (hU : 0≤U) (hW : 0<W)
    (hsize : R*U+((m:ℝ)+1)/2≤L)
    (hpl : ∀ i,2*L≤(n i:ℝ)*p) (hql : ∀ i,2*L≤(n i:ℝ)*q)
    (hpu : ∀ i,(n i:ℝ)*p≤S) (hqu : ∀ i,(n i:ℝ)*q≤S)
    (hvl : ∀ i,W≤(n i:ℝ)*p*q) (hvu : ∀ i,(n i:ℝ)*p*q≤U^2)
    (x : Fin m → ℝ) (hx : bridgeEnergy (blockVariances n p q) x≤R^2) :
    |centeredJitterDensity freeCountEmbedding (conservedCountLaw n K)
        (fun i => (n i.castSucc:ℝ)*p) x /
      exp (bridgeVarianceLog (fun i => (blockVariances n p q i:ℝ)) x)-1|≤
      exp (windowLogError m L S R U W)-1 := by
  have h := conserved_energy_window_log_estimate n p q L S R U W hp hq hpq hK hL hR hU hW hsize
    hpl hql hpu hqu hvl hvu x hx
  exact relative_error_of_log_bound _ _ _ h.1 h.2

/-- Global half-L1 and tail bounds with the central hypothesis discharged. -/
theorem conserved_energy_window_global {m K : ℕ} (n : Fin (m+1) → ℕ)
    [Nonempty (BlockSample n K)] (p q L S R U W : ℝ)
    (hp : 0<p) (hq : 0<q) (hpq : p+q=1)
    (hK : (K:ℝ)=((∑ i,n i:ℕ):ℝ)*p)
    (hL : 0<L) (hS : 0≤S) (hR : 0<R) (hU : 0≤U) (hW : 0<W)
    (hsize : R*U+((m:ℝ)+1)/2≤L)
    (hpl : ∀ i,2*L≤(n i:ℝ)*p) (hql : ∀ i,2*L≤(n i:ℝ)*q)
    (hpu : ∀ i,(n i:ℝ)*p≤S) (hqu : ∀ i,(n i:ℝ)*q≤S)
    (hvl : ∀ i,W≤(n i:ℝ)*p*q) (hvu : ∀ i,(n i:ℝ)*p*q≤U^2) :
    let f := centeredJitterDensity freeCountEmbedding (conservedCountLaw n K) (fun i => (n i.castSucc:ℝ)*p)
    let v := blockVariances n p q
    (∫ x in {x | R^2≤bridgeEnergy v x},f x≤exp (windowLogError m L S R U W)-1+(m:ℝ)/R^2) ∧
    (∫ x,|f x-exp (bridgeVarianceLog (fun i => (v i:ℝ)) x)|)/2≤
      exp (windowLogError m L S R U W)-1+(m:ℝ)/R^2 := by
  have hn : ∀ i,0<n i := by
    intro i
    have h := hvl i
    by_contra hh
    have hz : n i=0 := by omega
    simp only [hz,Nat.cast_zero,zero_mul] at h
    linarith
  apply centeredJitter_gaussian_global _ _ _ _ (blockVariances_ne_zero n hn p q hp hq) _ _ hR
  · have he : 0≤windowLogError m L S R U W := by unfold windowLogError; positivity
    exact sub_nonneg.mpr (one_le_exp_iff.mpr he)
  · intro x hx
    exact conserved_energy_window_estimate n p q L S R U W hp hq hpq hK hL hR.le hU hW hsize
      hpl hql hpu hqu hvl hvu x hx.le

/-- At fixed window radius the fully assembled log error vanishes on the
square-root count scale, including the accumulated last-coordinate jitter. -/
theorem windowLogError_scaled_tendsto (m : ℕ) (l s R u w : ℝ) (hl : 0<l) (hw : 0<w) :
    Tendsto (fun r : ℝ => windowLogError m (l*r^2) (s*r^2) R (u*r) (w*r^2)) atTop (𝓝 0) := by
  let b : ℝ := (m:ℝ)+1
  let H := b/2
  let A := b*s*(R*u)^3/l^3+b*(R*u)/l+b*(R*u)*H/w
  let B := (b+1)/(4*l)+3*b*s*(R*u)^2*H/l^3+b*H/l+b*H^2/(2*w)
  let C := 3*b*s*(R*u)*H^2/l^3
  let D := b*s*H^3/l^3
  have he : ∀ r : ℝ,r≠0 → windowLogError m (l*r^2) (s*r^2) R (u*r) (w*r^2)=
      A/r+B/r^2+C/r^3+D/r^4 := by
    intro r hr
    dsimp [windowLogError,A,B,C,D,H,b]
    field_simp
    ring
  have ha : Tendsto (fun r : ℝ => A/r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hb : Tendsto (fun r : ℝ => B/r^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2≠0))
  have hc : Tendsto (fun r : ℝ => C/r^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 3≠0))
  have hd : Tendsto (fun r : ℝ => D/r^4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 4≠0))
  apply (show Tendsto (fun r : ℝ => A/r+B/r^2+C/r^3+D/r^4) atTop (𝓝 0) by
    simpa using ((ha.add hb).add hc).add hd).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact (he r hr.ne').symm

end
end OptimalQuadrature.LeCamBlock

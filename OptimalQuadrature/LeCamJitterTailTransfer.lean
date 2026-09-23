import OptimalQuadrature.LeCamTiltedEnergyWindow

/-! Tail events of the actual jittered law are controlled by finite count events. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators ENNReal NNReal
noncomputable section

variable {m : ℕ} {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

theorem centeredJitter_setIntegral (e : X → (Fin m → ℤ)) (P : FiniteLeCam.Law X)
    (c : Fin m → ℝ) (s : Set (Fin m → ℝ)) (hs : MeasurableSet s) :
    ∫ x in s,centeredJitterDensity e P c x=
      (((lawMeasure P).bind (encodedJitter e)).map (fun y => y-c)).real s := by
  rw [measureReal_def,centeredJitter_law_withDensity,withDensity_apply _ hs]
  exact integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
    (centeredJitterDensity_measurable e P c).aestronglyMeasurable

/-- If an event cannot occur in a good state's jitter cell, its probability is
at most the finite probability of bad states. -/
theorem centeredJitter_event_le (e : X → (Fin m → ℤ)) (P : FiniteLeCam.Law X)
    (c : Fin m → ℝ) (s : Set (Fin m → ℝ)) (hs : MeasurableSet s)
    (bad : X → Prop) [DecidablePred bad]
    (hcover : ∀ k x,x∈s → x+c∈latticeCell (e k) → bad k) :
    ∫ x in s,centeredJitterDensity e P c x≤∑ k,if bad k then P.mass k else 0 := by
  classical
  let s' := (fun y : Fin m → ℝ => y-c) ⁻¹' s
  have hs' : MeasurableSet s' := hs.preimage (by fun_prop)
  have hrow : ∀ k,(encodedJitter e k) s' ≤ (if bad k then 1 else 0) := by
    intro k
    by_cases hk : bad k
    · rw [if_pos hk]
      simpa only [measure_univ] using (measure_mono (μ := encodedJitter e k) (Set.subset_univ s'))
    · rw [if_neg hk]
      have hzero : s'∩latticeCell (e k)=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact hk (hcover k (y-c) hy.1 (by simpa using hy.2))
      have he : encodedJitter e k=jitterKernel (e k) := by
        simp [encodedJitter,Kernel.comp_apply,Kernel.deterministic_apply,Measure.dirac_bind (Kernel.measurable _) _]
      rw [he,jitterKernel_eq_restrict,Measure.restrict_apply hs',hzero,measure_empty]
  have hb : ((lawMeasure P).bind (encodedJitter e)) s'≤
      ENNReal.ofReal (∑ k,if bad k then P.mass k else 0) := by
    rw [Measure.bind_apply hs' (Kernel.measurable _).aemeasurable,lintegral_fintype]
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by split_ifs; exact P.nonneg k; exact le_rfl)]
    apply Finset.sum_le_sum
    intro k _
    rw [lawMeasure_singleton]
    have h : (encodedJitter e k) s' * ENNReal.ofReal (P.mass k)≤
        (if bad k then 1 else 0)*ENNReal.ofReal (P.mass k) := by
      gcongr
      exact hrow k
    simpa only [ite_mul,one_mul,zero_mul,apply_ite,ENNReal.ofReal_zero] using h
  rw [centeredJitter_setIntegral e P c s hs,measureReal_def,
    Measure.map_apply (by fun_prop) hs]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun k _ => by split_ifs; exact P.nonneg k; exact le_rfl))] at h
  exact h

/-- The cell event transfer also applies to unnormalized exponential weights. -/
theorem centeredJitter_weighted_event_le (e : X → (Fin m → ℤ)) (P : FiniteLeCam.Law X)
    (score : X → ℝ) (c : Fin m → ℝ) (s : Set (Fin m → ℝ)) (hs : MeasurableSet s)
    (bad : X → Prop) [DecidablePred bad]
    (hcover : ∀ k x,x∈s → x+c∈latticeCell (e k) → bad k) :
    ∫ x in s,centeredJitterDensity e (tiltedLaw P score) c x*tiltNormalizer P score≤
      ∑ k,if bad k then P.mass k*exp (score k) else 0 := by
  rw [integral_mul_const]
  have h := mul_le_mul_of_nonneg_right
    (centeredJitter_event_le e (tiltedLaw P score) c s hs bad hcover) (tiltNormalizer_pos P score).le
  apply h.trans_eq
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : bad k
  · simp only [if_pos hk,tiltedLaw]
    exact div_mul_cancel₀ _ (tiltNormalizer_pos P score).ne'
  · simp [hk]

/-- Uniform full-coordinate cell error for any feasible cell. -/
theorem feasible_cell_error {K : ℕ} (n : Fin (m+1) → ℕ) (c : Fin (m+1) → ℝ)
    (hc : ∑ i,c i=(K:ℝ)) (k : FeasibleCounts n K) (x : Fin m → ℝ)
    (hx : x+(fun i => c i.castSucc)∈latticeCell (freeCountEmbedding k)) :
    ∀ i,|(k.val i:ℝ)-c i-zeroSumLift x i|≤((m:ℝ)+1)/2 := by
  have hr := (mem_latticeCell_iff _ _).mp hx
  have hf : ∀ i : Fin m,conservedRounding K c x i.castSucc=(k.val i.castSucc:ℤ) := by
    intro i
    simpa only [conservedRounding,Fin.lastCases_castSucc,freeCountEmbedding] using congrFun hr i
  have ht := conservedRounding_sum K c x
  have hk : ∑ i,(k.val i:ℤ)=(K:ℤ) := by exact_mod_cast feasibleCounts_total k
  rw [Fin.sum_univ_castSucc] at ht hk
  simp_rw [hf] at ht
  have hl : conservedRounding K c x (Fin.last m)=(k.val (Fin.last m):ℤ) := by linarith
  have he : ∀ i,conservedRounding K c x i=(k.val i:ℤ) := fun i => Fin.lastCases hl hf i
  intro i
  have h := conservedRounding_error K c hc x i
  rw [he] at h
  simpa only [Int.cast_natCast] using h

/-- An entire jitter cell with moderate count displacements lies in the energy
window; the inequality includes the accumulated omitted-coordinate error. -/
theorem energy_tail_cell_coverage {K : ℕ} (n : Fin (m+1) → ℕ) (c : Fin (m+1) → ℝ)
    (hc : ∑ i,c i=(K:ℝ)) (v : Fin (m+1) → ℝ≥0)
    (W R T : ℝ) (hW : 0<W) (hT : 0≤T) (hvl : ∀ i,W≤(v i:ℝ))
    (hgap : ((m:ℝ)+1)*(T+((m:ℝ)+1)/2)^2<R^2*W)
    (k : FeasibleCounts n K) (x : Fin m → ℝ) (hx : R^2≤bridgeEnergy v x)
    (hcell : x+(fun i => c i.castSucc)∈latticeCell (freeCountEmbedding k)) :
    ∃ i,T≤|(k.val i:ℝ)-c i| := by
  by_contra hh
  push Not at hh
  have he := feasible_cell_error n c hc k x hcell
  have hxcoord : ∀ i,|zeroSumLift x i|≤T+((m:ℝ)+1)/2 := by
    intro i
    have hi := he i
    have hid : zeroSumLift x i-((k.val i:ℝ)-c i)= -((k.val i:ℝ)-c i-zeroSumLift x i) := by ring
    have hi' : |zeroSumLift x i-((k.val i:ℝ)-c i)|≤((m:ℝ)+1)/2 := by rw [hid,abs_neg]; exact hi
    have ht' := abs_add_le (zeroSumLift x i-((k.val i:ℝ)-c i)) ((k.val i:ℝ)-c i)
    rw [sub_add_cancel] at ht'
    linarith [hh i]
  have hterm : ∀ i,(zeroSumLift x i)^2/(v i:ℝ)≤(T+((m:ℝ)+1)/2)^2/W := by
    intro i
    have hp := lt_of_lt_of_le hW (hvl i)
    have hs : (zeroSumLift x i)^2≤(T+((m:ℝ)+1)/2)^2 := by
      nlinarith [sq_abs (zeroSumLift x i),hxcoord i,abs_nonneg (zeroSumLift x i)]
    exact (div_le_div_of_nonneg_right hs hp.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hW (hvl i))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hsum
  have hgap' : ((m:ℝ)+1)*((T+((m:ℝ)+1)/2)^2/W)<R^2 := by
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hW).mpr hgap
  exact (not_lt_of_ge hx) (hsum.trans_lt hgap')

end
end OptimalQuadrature.LeCamBlock

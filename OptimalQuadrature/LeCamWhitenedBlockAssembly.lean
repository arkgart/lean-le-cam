import OptimalQuadrature.LeCamBridgeWhitening
import OptimalQuadrature.LeCamUniformTiltedGlobal
import OptimalQuadrature.LeCamConservedScoreDiscretization
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Concrete assembly of conserved counts, jitter, Gaussian whitening and exact
rounding reconstruction. All Gaussian comparison hypotheses are reduced to the
explicit numerical regime of the proved conserved local-limit estimate. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal ENNReal
noncomputable section

/-- Identify the normalized profile used in the local-limit estimate with the
actual Gaussian likelihood measure used in whitening. -/
theorem bridgeTilt_withDensity {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0)
    (t : Fin (m+1) → ℝ) :
    LeCamLikelihood.likelihoodMeasure (bridgeGaussianMeasure v) (bridgeLinearScore t)=
      volume.withDensity (fun x => ENNReal.ofReal (gaussianTiltWeight v t x/(∫ y,gaussianTiltWeight v t y))) := by
  have hm : Measurable (fun x => ENNReal.ofReal (exp (bridgeVarianceLog (fun i => (v i:ℝ)) x))) :=
    ENNReal.measurable_ofReal.comp (bridgeProfile_measurable v)
  have hS : Measurable (bridgeLinearScore t) := by
    unfold bridgeLinearScore; simp_rw [← liftedCoordinateCLM_apply]; fun_prop
  have hn : LeCamLikelihood.normalizer (bridgeGaussianMeasure v) (bridgeLinearScore t)=
      ∫ x,gaussianTiltWeight v t x := by
    unfold LeCamLikelihood.normalizer
    rw [bridgeGaussianMeasure_withDensity v hv,
      integral_withDensity_eq_integral_toReal_smul hm
        (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [ENNReal.toReal_ofReal (exp_nonneg _),smul_eq_mul,gaussianTiltWeight]
    ring
  unfold LeCamLikelihood.likelihoodMeasure LeCamLikelihood.likelihood
  rw [hn,bridgeGaussianMeasure_withDensity v hv,← withDensity_mul _ hm (by fun_prop)]
  congr 1
  funext x
  rw [Pi.mul_apply,← ENNReal.ofReal_mul (exp_nonneg _)]
  congr 1
  unfold gaussianTiltWeight
  ring

theorem bridgeTilt_probability {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0)
    (t : Fin (m+1) → ℝ) :
    IsProbabilityMeasure (LeCamLikelihood.likelihoodMeasure (bridgeGaussianMeasure v) (bridgeLinearScore t)) := by
  rw [← bridgeUnwhiten_tilt v hv t]
  exact Measure.isProbabilityMeasure_map (by unfold bridgeUnwhiten; fun_prop)

/-- Restore an independent total and whiten, with no parameter dependence. -/
def bridgeWhiteningKernel {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0) :
    Kernel (Fin m → ℝ) (Fin (m+1) → ℝ) :=
  (Kernel.prod Kernel.id (Kernel.const _ (gaussianReal 0 (∑ i,v i)))).map (bridgeWhitening v hv)

instance bridgeWhiteningKernel_markov {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0) :
    IsMarkovKernel (bridgeWhiteningKernel v hv) :=
  Kernel.IsMarkovKernel.map _ (bridgeWhitening v hv).measurable

theorem bridgeWhiteningKernel_bind {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0)
    (P : Measure (Fin m → ℝ)) :
    P.bind (bridgeWhiteningKernel v hv)=
      (P.prod (gaussianReal 0 (∑ i,v i))).map (bridgeWhitening v hv) := by
  ext A hA
  rw [Measure.bind_apply hA (Kernel.measurable _).aemeasurable,
    Measure.map_apply (bridgeWhitening v hv).measurable hA,
    Measure.prod_apply ((bridgeWhitening v hv).measurable hA)]
  apply lintegral_congr
  intro y
  rw [bridgeWhiteningKernel,Kernel.map_apply _ (bridgeWhitening v hv).measurable,
    Measure.map_apply (bridgeWhitening v hv).measurable hA,
    Kernel.id_prod_apply' _ _ ((bridgeWhitening v hv).measurable hA),Kernel.const_apply]

/-- Whitening followed by forgetting the restored total is exact for every law. -/
theorem bridgeWhiteningKernel_roundtrip {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0)
    (P : Measure (Fin m → ℝ)) :
    (P.bind (bridgeWhiteningKernel v hv)).map (bridgeUnwhiten v hv)=P := by
  rw [bridgeWhiteningKernel_bind,Measure.map_map (by unfold bridgeUnwhiten; fun_prop)
    (bridgeWhitening v hv).measurable]
  have he : bridgeUnwhiten v hv ∘ bridgeWhitening v hv=Prod.fst := by
    funext z; exact bridgeUnwhiten_whitening v hv z.1 z.2
  rw [he,Measure.map_fst_prod]
  simp

/-- Forward comparison after explicit whitening, with no extra error. -/
theorem bridgeWhiteningKernel_error {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0)
    (P : Measure (Fin m → ℝ)) [IsProbabilityMeasure P] (t : Fin (m+1) → ℝ) (ε : ℝ)
    (h : LeCamLikelihood.EventError P
      (LeCamLikelihood.likelihoodMeasure (bridgeGaussianMeasure v) (bridgeLinearScore t)) ε) :
    LeCamLikelihood.EventError (P.bind (bridgeWhiteningKernel v hv))
      (Measure.pi (fun i => gaussianReal (whitenedBridgeMean v t i) 1)) ε := by
  haveI := bridgeTilt_probability v hv t
  have hh := (h.prod_right (gaussianReal 0 (∑ i,v i))).map (bridgeWhitening v hv)
    (bridgeWhitening v hv).measurable
  rw [bridgeWhitening_tilt v hv t,← bridgeWhiteningKernel_bind] at hh
  exact hh

/-- Centered jitter and the explicit Gaussian whitening kernel. -/
def whitenedCountKernel {m K : ℕ} (n : Fin (m+1) → ℕ)
    (c : Fin m → ℝ) (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0) :
    Kernel (FeasibleCounts n K) (Fin (m+1) → ℝ) :=
  bridgeWhiteningKernel v hv ∘ₖ (conservedBlockJitter n).map (fun y => y-c)

instance whitenedCountKernel_markov {m K : ℕ} (n : Fin (m+1) → ℕ)
    (c : Fin m → ℝ) (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0) :
    IsMarkovKernel (whitenedCountKernel (K := K) n c v hv) := by
  haveI : IsMarkovKernel ((conservedBlockJitter (K := K) n).map (fun y => y-c)) :=
    Kernel.IsMarkovKernel.map _ (by fun_prop)
  unfold whitenedCountKernel
  infer_instance

theorem whitenedCountKernel_bind {m K : ℕ} (n : Fin (m+1) → ℕ)
    (c : Fin m → ℝ) (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0)
    (P : FiniteLeCam.Law (FeasibleCounts n K)) :
    (lawMeasure P).bind (whitenedCountKernel n c v hv)=
      (((lawMeasure P).bind (conservedBlockJitter n)).map (fun y => y-c)).bind (bridgeWhiteningKernel v hv) := by
  change (bridgeWhiteningKernel v hv ∘ₖ (conservedBlockJitter n).map (fun y => y-c)) ∘ₘ lawMeasure P=_
  rw [← Measure.comp_assoc,← Measure.map_comp _ _ (by fun_prop)]

/-- The centered local-limit density estimate controls all measurable events
of the actual experiment and the actual tilted bridge. -/
theorem centeredJitter_bridge_error {m K : ℕ} (n : Fin (m+1) → ℕ)
    (P : FiniteLeCam.Law (FeasibleCounts n K)) (c : Fin m → ℝ)
    (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0) (t : Fin (m+1) → ℝ) (ε : ℝ)
    (herr : (∫ x,|centeredJitterDensity freeCountEmbedding P c x-
      gaussianTiltWeight v t x/(∫ y,gaussianTiltWeight v t y)|)/2≤ε) :
    LeCamLikelihood.EventError (((lawMeasure P).bind (conservedBlockJitter n)).map (fun y => y-c))
      (LeCamLikelihood.likelihoodMeasure (bridgeGaussianMeasure v) (bridgeLinearScore t)) ε := by
  have hg := gaussianTiltWeight_integrable v hv t
  have hZ : 0<∫ x,gaussianTiltWeight v t x := lt_of_lt_of_le (by norm_num) (gaussianTiltWeight_integral_ge_one v hv t)
  have he := LeCamLikelihood.density_event_error volume
    (centeredJitterDensity freeCountEmbedding P c) (fun x => gaussianTiltWeight v t x/(∫ y,gaussianTiltWeight v t y))
    (centeredJitterDensity_integrable _ _ _) (hg.div_const _)
    (fun _ => ENNReal.toReal_nonneg) (fun x => div_nonneg (by unfold gaussianTiltWeight; positivity) hZ.le)
    (by rw [centeredJitterDensity_integral,integral_div,div_self hZ.ne'])
  change LeCamLikelihood.EventError (((lawMeasure P).bind (encodedJitter freeCountEmbedding)).map (fun y => y-c)) _ _
  rw [centeredJitter_law_withDensity,bridgeTilt_withDensity v hv t]
  exact he.mono herr

/-- Total, measurable decoder, including a default for infeasible Gaussian cells. -/
def whitenedCountDecode {m K : ℕ} (n : Fin (m+1) → ℕ) (k₀ : FeasibleCounts n K)
    (c : Fin m → ℝ) (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0)
    (z : Fin (m+1) → ℝ) : FeasibleCounts n K :=
  decode freeCountEmbedding k₀ (roundCell (bridgeUnwhiten v hv z+c))

theorem measurable_whitenedCountDecode {m K : ℕ} (n : Fin (m+1) → ℕ) (k₀ : FeasibleCounts n K)
    (c : Fin m → ℝ) (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0) :
    Measurable (whitenedCountDecode n k₀ c v hv) :=
  (measurable_of_countable (decode freeCountEmbedding k₀)).comp
    (measurable_roundCell.comp (by unfold bridgeUnwhiten; fun_prop))

theorem encodedJitter_decode {m : ℕ} {X : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (e : X → (Fin m → ℤ)) (he : Function.Injective e) (x₀ : X) (P : FiniteLeCam.Law X) :
    ((lawMeasure P).bind (encodedJitter e)).map (decode e x₀ ∘ roundCell)=lawMeasure P := by
  have h := congrArg (fun J : Kernel X X => J ∘ₘ lawMeasure P) (decoded_roundtrip e he x₀)
  dsimp only at h
  rw [← Measure.comp_assoc,Measure.id_comp] at h
  unfold decodedRounding roundingKernel at h
  rw [Kernel.deterministic_comp_deterministic,Measure.deterministic_comp_eq_map] at h
  exact h

/-- Exact decode after the complete forward randomization for every count law. -/
theorem whitenedCountKernel_decode {m K : ℕ} (n : Fin (m+1) → ℕ) (k₀ : FeasibleCounts n K)
    (c : Fin m → ℝ) (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0)
    (P : FiniteLeCam.Law (FeasibleCounts n K)) :
    ((lawMeasure P).bind (whitenedCountKernel n c v hv)).map (whitenedCountDecode n k₀ c v hv)=
      lawMeasure P := by
  rw [whitenedCountKernel_bind]
  let D : (Fin m → ℝ) → FeasibleCounts n K := fun y => decode freeCountEmbedding k₀ (roundCell (y+c))
  have hD : Measurable D := (measurable_of_countable (decode freeCountEmbedding k₀)).comp
    (measurable_roundCell.comp (by fun_prop : Measurable (fun y : Fin m → ℝ => y+c)))
  change Measure.map (D ∘ bridgeUnwhiten v hv) _=_
  rw [← Measure.map_map hD (by unfold bridgeUnwhiten; fun_prop),bridgeWhiteningKernel_roundtrip,
    Measure.map_map hD (by fun_prop)]
  have he : D ∘ (fun y => y-c)=decode freeCountEmbedding k₀ ∘ roundCell := by
    funext y
    simp [D]
  rw [he]
  exact encodedJitter_decode freeCountEmbedding freeCountEmbedding_injective k₀ P

/-- Actual two-way Gaussian comparison. The reverse map and forward kernel
are independent of the score; the only error is the checked half-L1 estimate. -/
theorem whitenedCount_randomizations {m K : ℕ} (n : Fin (m+1) → ℕ) (k₀ : FeasibleCounts n K)
    (P : FiniteLeCam.Law (FeasibleCounts n K)) (c : Fin m → ℝ)
    (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0) (t : Fin (m+1) → ℝ) (ε : ℝ)
    (herr : (∫ x,|centeredJitterDensity freeCountEmbedding P c x-
      gaussianTiltWeight v t x/(∫ y,gaussianTiltWeight v t y)|)/2≤ε) :
    LeCamLikelihood.EventError ((lawMeasure P).bind (whitenedCountKernel n c v hv))
      (Measure.pi (fun i => gaussianReal (whitenedBridgeMean v t i) 1)) ε ∧
    LeCamLikelihood.EventError
      ((Measure.pi (fun i => gaussianReal (whitenedBridgeMean v t i) 1)).map (whitenedCountDecode n k₀ c v hv))
      (lawMeasure P) ε := by
  haveI : IsProbabilityMeasure (((lawMeasure P).bind (conservedBlockJitter n)).map (fun y => y-c)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  have h := bridgeWhiteningKernel_error v hv
    (((lawMeasure P).bind (conservedBlockJitter n)).map (fun y => y-c)) t ε
    (centeredJitter_bridge_error n P c v hv t ε herr)
  rw [← whitenedCountKernel_bind] at h
  refine ⟨h,?_⟩
  have hr := h.symm.map (whitenedCountDecode n k₀ c v hv) (measurable_whitenedCountDecode n k₀ c v hv)
  rw [whitenedCountKernel_decode] at hr
  exact hr

/-- End-to-end conserved-count theorem: no assumed Gaussian approximation,
whitening identity, coverage, normalization, or tail estimate remains. Only
the explicitly checkable finite numerical regime is an input. -/
theorem conserved_whitened_gaussian {m K : ℕ} (n : Fin (m+1) → ℕ)
    [Nonempty (BlockSample n K)] (k₀ : FeasibleCounts n K)
    (hn : ∀ i,0<n i) (p q L S R U W B ell T : ℝ)
    (hp : 0<p) (hq : 0<q) (hpq : p+q=1)
    (hK : (K:ℝ)=((∑ i,n i:ℕ):ℝ)*p)
    (hL : 0<L) (hS : 0≤S) (hR : 0≤R) (hU : 0≤U) (hW : 0<W)
    (hB : 0≤B) (hell : 0≤ell) (hsmall : B+ell≤1) (hT : 0≤T)
    (hsize : R*U+((m:ℝ)+1)/2≤L)
    (hpl : ∀ i,2*L≤(n i:ℝ)*p) (hql : ∀ i,2*L≤(n i:ℝ)*q)
    (hpu : ∀ i,(n i:ℝ)*p≤S) (hqu : ∀ i,(n i:ℝ)*q≤S)
    (hvl : ∀ i,W≤(n i:ℝ)*p*q) (hvu : ∀ i,(n i:ℝ)*p*q≤U^2)
    (hgap : ((m:ℝ)+1)*(T+((m:ℝ)+1)/2)^2<R^2*W)
    (t : Fin (m+1) → ℝ) (ht : ∀ i,|t i|≤B) :
    let P := tiltedLaw (conservedCountLaw n K) (fun k => countScore n p t k.val)
    let c := fun i : Fin m => (n i.castSucc:ℝ)*p
    let v := blockVariances n p q
    let hv := blockVariances_ne_zero n hn p q hp hq
    let ε := uniformTiltError m (∑ i,n i) L S R U W B ell T (conditioningMass n K p q)
    LeCamLikelihood.EventError ((lawMeasure P).bind (whitenedCountKernel n c v hv))
      (Measure.pi (fun i => gaussianReal (whitenedBridgeMean v t i) 1)) ε ∧
    LeCamLikelihood.EventError
      ((Measure.pi (fun i => gaussianReal (whitenedBridgeMean v t i) 1)).map (whitenedCountDecode n k₀ c v hv))
      (lawMeasure P) ε := by
  dsimp only
  apply whitenedCount_randomizations
  exact (conserved_tilted_global n p q L S R U W B ell T hp hq hpq hK
    hL hS hR hU hW hB hell hsmall hT hsize hpl hql hpu hqu hvl hvu hgap t ht).2

/-- Sharper normalized likelihood bound, with both reconstruction directions. -/
theorem conserved_whitened_gaussian_sharp {m K : ℕ} (n : Fin (m+1) → ℕ)
    [Nonempty (BlockSample n K)] (k₀ : FeasibleCounts n K)
    (hn : ∀ i,0<n i) (p q L S R U W B ell T : ℝ)
    (hp : 0<p) (hq : 0<q) (hpq : p+q=1)
    (hK : (K:ℝ)=((∑ i,n i:ℕ):ℝ)*p)
    (hL : 0<L) (hS : 0≤S) (hR : 0≤R) (hU : 0≤U) (hW : 0<W)
    (hB : 0≤B) (hell : 0≤ell) (hsmall : B+ell≤1) (hT : 0≤T)
    (hsize : R*U+((m:ℝ)+1)/2≤L)
    (hpl : ∀ i,2*L≤(n i:ℝ)*p) (hql : ∀ i,2*L≤(n i:ℝ)*q)
    (hpu : ∀ i,(n i:ℝ)*p≤S) (hqu : ∀ i,(n i:ℝ)*q≤S)
    (hvl : ∀ i,W≤(n i:ℝ)*p*q) (hvu : ∀ i,(n i:ℝ)*p*q≤U^2)
    (hgap : ((m:ℝ)+1)*(T+((m:ℝ)+1)/2)^2<R^2*W)
    (t : Fin (m+1) → ℝ) (ht : ∀ i,|t i|≤B) :
    let P := tiltedLaw (conservedCountLaw n K) (fun k => countScore n p t k.val)
    let c := fun i : Fin m => (n i.castSucc:ℝ)*p
    let v := blockVariances n p q
    let hv := blockVariances_ne_zero n hn p q hp hq
    let ε := practicalUniformTiltError m (∑ i,n i) L S R U W B ell T (conditioningMass n K p q)
    LeCamLikelihood.EventError ((lawMeasure P).bind (whitenedCountKernel n c v hv))
      (Measure.pi (fun i => gaussianReal (whitenedBridgeMean v t i) 1)) ε ∧
    LeCamLikelihood.EventError
      ((Measure.pi (fun i => gaussianReal (whitenedBridgeMean v t i) 1)).map (whitenedCountDecode n k₀ c v hv))
      (lawMeasure P) ε := by
  dsimp only
  apply whitenedCount_randomizations
  exact (conserved_tilted_global_sharp n p q L S R U W B ell T hp hq hpq hK
    hL hS hR hU hW hB hell hsmall hT hsize hpl hql hpu hqu hvl hvu hgap t ht).2

end
end OptimalQuadrature.LeCamBlock

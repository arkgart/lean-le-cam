import OptimalQuadrature.LeCamEnergyWindowEstimate
import OptimalQuadrature.LeCamNormalizedCountTilts
import OptimalQuadrature.LeCamGaussianExponentialTilts
import OptimalQuadrature.LeCamConditioningPenalty

/-! The central estimate survives all linear exponential tilts in a coefficient
box, including the difference between lattice and continuous scores. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal ENNReal
noncomputable section

theorem linear_score_cell_bound {ι : Type*} [Fintype ι] (t d x : ι → ℝ) (B H : ℝ)
    (hB : 0≤B) (ht : ∀ i,|t i|≤B) (hd : ∀ i,|d i-x i|≤H) :
    |(∑ i,t i*d i)-(∑ i,t i*x i)|≤(Fintype.card ι:ℝ)*B*H := by
  rw [← Finset.sum_sub_distrib]
  have h := Finset.abs_sum_le_sum_abs (fun i => t i*d i-t i*x i) Finset.univ
  apply h.trans
  calc
    _ ≤ ∑ _i : ι,B*H := Finset.sum_le_sum (fun i _ => by
      rw [← mul_sub,abs_mul]
      exact mul_le_mul (ht i) (hd i) (abs_nonneg _) hB)
    _ = _ := by simp; ring

/-- Uniform central comparison of unnormalized tilted densities. Normalizers
are retained explicitly; neither their agreement nor a tail bound is assumed. -/
theorem conserved_tilted_energy_window {m K : ℕ} (n : Fin (m+1) → ℕ)
    [Nonempty (BlockSample n K)] (p q L S R U W B : ℝ)
    (hp : 0<p) (hq : 0<q) (hpq : p+q=1)
    (hK : (K:ℝ)=((∑ i,n i:ℕ):ℝ)*p)
    (hL : 0<L) (hR : 0≤R) (hU : 0≤U) (hW : 0<W) (hB : 0≤B)
    (hsize : R*U+((m:ℝ)+1)/2≤L)
    (hpl : ∀ i,2*L≤(n i:ℝ)*p) (hql : ∀ i,2*L≤(n i:ℝ)*q)
    (hpu : ∀ i,(n i:ℝ)*p≤S) (hqu : ∀ i,(n i:ℝ)*q≤S)
    (hvl : ∀ i,W≤(n i:ℝ)*p*q) (hvu : ∀ i,(n i:ℝ)*p*q≤U^2)
    (t : Fin (m+1) → ℝ) (ht : ∀ i,|t i|≤B)
    (x : Fin m → ℝ) (hx : bridgeEnergy (blockVariances n p q) x≤R^2) :
    let P := conservedCountLaw n K
    let s := fun k : FeasibleCounts n K => countScore n p t k.val
    |centeredJitterDensity freeCountEmbedding (tiltedLaw P s) (fun i => (n i.castSucc:ℝ)*p) x*
      tiltNormalizer P s / gaussianTiltWeight (blockVariances n p q) t x-1|≤
      exp (windowLogError m L S R U W+((m:ℝ)+1)*B*(((m:ℝ)+1)/2))-1 := by
  dsimp only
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
    have hn0 : (n i:ℝ)*p+(n i:ℝ)*q=(n i:ℝ) := by nlinarith [congrArg (fun a => (n i:ℝ)*a) hpq]
    linarith
  obtain ⟨k,hcell,_,herr⟩ := energy_window_feasible n (fun i => (n i:ℝ)*p) hc
    (blockVariances n p q) hv R U hR hU (fun i => by rw [hvc]; exact hvu i) hlo hhi x hx
  have hs := linear_score_cell_bound t (fun i => (k.val i:ℝ)-(n i:ℝ)*p) (zeroSumLift x)
    B (((m:ℝ)+1)/2) hB ht herr
  change |countScore n p t k.val-bridgeLinearScore t x|≤_ at hs
  simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hs
  have hl := conserved_energy_window_log_estimate n p q L S R U W hp hq hpq hK hL hR hU hW
    hsize hpl hql hpu hqu hvl hvu x hx
  have hbase : centeredJitterDensity freeCountEmbedding (conservedCountLaw n K)
      (fun i => (n i.castSucc:ℝ)*p) x=(conservedCountLaw n K).mass k := by
    unfold centeredJitterDensity
    rw [jitterDensity_on_cell freeCountEmbedding freeCountEmbedding_injective _ k _ hcell,
      ENNReal.toReal_ofReal ((conservedCountLaw n K).nonneg k)]
  rw [hbase] at hl
  have hnum : centeredJitterDensity freeCountEmbedding
      (tiltedLaw (conservedCountLaw n K) (fun k => countScore n p t k.val)) (fun i => (n i.castSucc:ℝ)*p) x*
      tiltNormalizer (conservedCountLaw n K) (fun k => countScore n p t k.val)=
        (conservedCountLaw n K).mass k*exp (countScore n p t k.val) := by
    unfold centeredJitterDensity
    rw [jitterDensity_on_cell freeCountEmbedding freeCountEmbedding_injective _ k _ hcell,
      ENNReal.toReal_ofReal ((tiltedLaw _ _).nonneg k)]
    exact div_mul_cancel₀ _ (tiltNormalizer_pos _ _).ne'
  rw [hnum]
  unfold gaussianTiltWeight
  rw [← exp_add]
  apply relative_error_of_log_bound _ _ _ (mul_pos hl.1 (exp_pos _))
  rw [log_mul hl.1.ne' (exp_pos _).ne',log_exp]
  have he : log ((conservedCountLaw n K).mass k)+countScore n p t k.val-
      (bridgeLinearScore t x+bridgeVarianceLog (fun i => (blockVariances n p q i:ℝ)) x)=
      (log ((conservedCountLaw n K).mass k)-bridgeVarianceLog (fun i => (blockVariances n p q i:ℝ)) x)+
      (countScore n p t k.val-bridgeLinearScore t x) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hl.2 hs)

end
end OptimalQuadrature.LeCamBlock

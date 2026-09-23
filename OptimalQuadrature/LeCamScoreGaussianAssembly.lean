import OptimalQuadrature.LeCamFiniteMeasureStability
import OptimalQuadrature.LeCamDiscreteGaussianAssembly

/-! Score approximation, actual count-to-Gaussian comparison and optional
Gaussian tail repayment compose with additive statistical error. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology NNReal
noncomputable section

/-- Score discretization has a population-independent vanishing budget. -/
theorem conserved_score_budget_tendsto (A R d : ℝ) :
    Tendsto (fun m : ℕ => normalizedScoreBudget A d*(R/(m:ℝ))*
      (normalizedScoreBudget 1 d+2*normalizedScoreBudget A d)) atTop (𝓝 0) := by
  simpa using ((tendsto_const_nhds.mul (tendsto_const_div_atTop_nhds_zero_nat R)).mul_const
    (normalizedScoreBudget 1 d+2*normalizedScoreBudget A d) :
    Tendsto (fun m : ℕ => normalizedScoreBudget A d*(R/(m:ℝ))*
      (normalizedScoreBudget 1 d+2*normalizedScoreBudget A d)) atTop (𝓝 _))

/-- The actual score replacement can be inserted before any checked
randomization. Both directions pay exactly the same finite TV budget. -/
theorem score_replacement_randomizations {X Y : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    (P Q : FiniteLeCam.Law X) (J : Kernel X Y) [IsMarkovKernel J]
    (D : Y → X) (G : Measure Y) (δ ε : ℝ)
    (hscore : FiniteLeCam.tv P Q≤δ)
    (hforward : LeCamLikelihood.EventError ((lawMeasure Q).bind J) G ε)
    (hreverse : LeCamLikelihood.EventError (G.map D) (lawMeasure Q) ε) :
    LeCamLikelihood.EventError ((lawMeasure P).bind J) G (δ+ε) ∧
    LeCamLikelihood.EventError (G.map D) (lawMeasure P) (ε+δ) := by
  refine ⟨((lawMeasure_bind_eventError P Q J).mono hscore).trans hforward,?_⟩
  exact hreverse.trans ((lawMeasure_eventError P Q).symm.mono hscore)

/-- Concrete conserved-score assembly. The finite Gaussian comparison is
supplied by `conserved_whitened_gaussian`; the score error is derived here
from the actual law, not assumed as a coupling hypothesis. -/
theorem conserved_score_gaussian_assembly {m K : ℕ} (n : Fin (m+1) → ℕ)
    [Nonempty (BlockSample n K)] (k₀ : FeasibleCounts n K)
    (hK0 : 0<K) (hKN : K<∑ i,n i) (p q : ℝ) (hp : 0<p) (hq : 0<q) (hpq : p+q=1)
    (hK : (K:ℝ)=((∑ i,n i:ℕ):ℝ)*p) (d : ℝ) (hd : 0<d) (hpqd : d≤p*q)
    (a b : Fin (m+1) → ℝ) (A η : ℝ) (hA : 0≤A) (hη : 0<η)
    (ha : ∀ i,|a i|≤A) (hb : ∀ i,|b i|≤A) (hab : ∀ i,|a i-b i|≤η)
    (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0) (c : Fin m → ℝ) (ε : ℝ)
    (herr : (∫ x,|centeredJitterDensity freeCountEmbedding
      (tiltedLaw (conservedCountLaw n K) (fun k => normalizedCountScore n p q b k.val)) c x-
      gaussianTiltWeight v (fun i => b i/Real.sqrt (((∑ j,n j:ℕ):ℝ)*p*q)) x /
        (∫ y,gaussianTiltWeight v (fun i => b i/Real.sqrt (((∑ j,n j:ℕ):ℝ)*p*q)) y)|)/2≤ε) :
    let P := tiltedLaw (conservedCountLaw n K) (fun k => normalizedCountScore n p q a k.val)
    let t := fun i => b i/Real.sqrt (((∑ j,n j:ℕ):ℝ)*p*q)
    let G := Measure.pi (fun i => gaussianReal (whitenedBridgeMean v t i) 1)
    let δ := normalizedScoreBudget A d*η*(normalizedScoreBudget 1 d+2*normalizedScoreBudget A d)
    LeCamLikelihood.EventError ((lawMeasure P).bind (whitenedCountKernel n c v hv)) G (δ+ε) ∧
    LeCamLikelihood.EventError (G.map (whitenedCountDecode n k₀ c v hv)) (lawMeasure P) (ε+δ) := by
  dsimp only
  have h := whitenedCount_randomizations n k₀
    (tiltedLaw (conservedCountLaw n K) (fun k => normalizedCountScore n p q b k.val))
    c v hv (fun i => b i/Real.sqrt (((∑ j,n j:ℕ):ℝ)*p*q)) ε herr
  exact score_replacement_randomizations _ _ _ _ _ _ _
    (conserved_score_discretization n K hK0 hKN p q hp hq hpq hK d hd hpqd a b A η hA hη ha hb hab) h.1 h.2

/-- Final finite-design theorem for the fixed Lipschitz ball. Score error,
local limit, density normalization, Gaussian whitening and both statistical
directions are all proved; only design inequalities must be checked. -/
theorem conserved_lipschitz_whitened_gaussian {m K : ℕ} (n : Fin (m+1) → ℕ)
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
    (hK0 : 0<K) (hKN : K<∑ i,n i) (d : ℝ) (hd : 0<d) (hpqd : d≤p*q)
    (A : ℝ) (hA : 0<A) (g : LeCamLikelihood.LipschitzScoreBall A)
    (time : Fin (m+1) → ℝ) (htime : ∀ i,time i ∈ Set.Icc (0:ℝ) 1)
    (j : ℕ) (hj : 0<j)
    (hbudget : A/Real.sqrt (((∑ i,n i:ℕ):ℝ)*p*q)≤B) :
    let P := tiltedLaw (conservedCountLaw n K)
      (fun k => normalizedCountScore n p q (fun i => g.score (time i)) k.val)
    let t := fun i => g.score (LeCamLikelihood.gridPoint j (time i))/Real.sqrt (((∑ i,n i:ℕ):ℝ)*p*q)
    let c := fun i : Fin m => (n i.castSucc:ℝ)*p
    let v := blockVariances n p q
    let hv := blockVariances_ne_zero n hn p q hp hq
    let G := Measure.pi (fun i => gaussianReal (whitenedBridgeMean v t i) 1)
    let ε := uniformTiltError m (∑ i,n i) L S R U W B ell T (conditioningMass n K p q)
    let δ := normalizedScoreBudget A d*(A/(j:ℝ))*(normalizedScoreBudget 1 d+2*normalizedScoreBudget A d)
    LeCamLikelihood.EventError ((lawMeasure P).bind (whitenedCountKernel n c v hv)) G (δ+ε) ∧
    LeCamLikelihood.EventError (G.map (whitenedCountDecode n k₀ c v hv)) (lawMeasure P) (ε+δ) := by
  let b := fun i => g.score (LeCamLikelihood.gridPoint j (time i))
  have hb : ∀ i,|b i|≤A := fun i => g.bound _ (LeCamLikelihood.gridPoint_mem j hj _ (htime i))
  have ht : ∀ i,|b i/Real.sqrt (((∑ i,n i:ℕ):ℝ)*p*q)|≤B := by
    intro i
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_div_of_nonneg_right (hb i) (Real.sqrt_nonneg _)).trans hbudget
  have h := conserved_tilted_global n p q L S R U W B ell T hp hq hpq hK
    hL hS hR hU hW hB hell hsmall hT hsize hpl hql hpu hqu hvl hvu hgap
    (fun i => b i/Real.sqrt (((∑ i,n i:ℕ):ℝ)*p*q)) ht
  exact conserved_score_gaussian_assembly n k₀ hK0 hKN p q hp hq hpq hK d hd hpqd
    (fun i => g.score (time i)) b A (A/(j:ℝ)) hA.le (by positivity)
    (fun i => g.bound _ (htime i)) hb (fun i => g.grid_error hA.le j hj _ (htime i))
    (blockVariances n p q) (blockVariances_ne_zero n hn p q hp hq)
    (fun i => (n i.castSucc:ℝ)*p) _ h.2

end
end OptimalQuadrature.LeCamBlock

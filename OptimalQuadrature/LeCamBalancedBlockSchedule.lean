import OptimalQuadrature.LeCamWhitenedSequenceAssembly
import OptimalQuadrature.LeCamGrowingTiltWindow

/-! An actual balanced conserved design and verified eventual numerical regime.
Each block has 2(k+1)^8 sites, and exactly half of all sites are occupied. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators Topology NNReal
noncomputable section

def balancedBlockSize (k : ℕ) : ℕ := 2*(k+1)^8

def balancedBlocks (m k : ℕ) : Fin (m+1) → ℕ := fun _ => balancedBlockSize k

def balancedTotal (m k : ℕ) : ℕ := (m+1)*(k+1)^8

theorem balancedBlocks_sum (m k : ℕ) : ∑ i,balancedBlocks m k i=2*balancedTotal m k := by
  simp [balancedBlocks,balancedBlockSize,balancedTotal]
  ring

theorem balancedTotal_pos (m k : ℕ) : 0<balancedTotal m k := by unfold balancedTotal; positivity

theorem balancedTotal_lt (m k : ℕ) : balancedTotal m k<∑ i,balancedBlocks m k i := by
  rw [balancedBlocks_sum]
  have := balancedTotal_pos m k
  omega

theorem balanced_conservation (m k : ℕ) :
    (balancedTotal m k:ℝ)=((∑ i,balancedBlocks m k i:ℕ):ℝ)*(1/2) := by
  rw [balancedBlocks_sum]
  push_cast
  ring

/-- The numerical growth conditions are proved by limits of explicit rational
functions, rather than assumed eventual feasibility. -/
theorem balanced_window_eventually (m : ℕ) (B : ℝ) :
    ∀ᶠ r : ℝ in atTop,
      0<r ∧
      (4*((m:ℝ)+1)*r)*(r^4)+((m:ℝ)+1)/2≤(1/4)*r^8 ∧
      B/r^4+(1/(8*((m:ℝ)+1)))/r^3≤1 ∧
      ((m:ℝ)+1)*(r^5+((m:ℝ)+1)/2)^2 < (4*((m:ℝ)+1)*r)^2*((1/2)*r^8) := by
  let M : ℝ := (m:ℝ)+1
  have hM : 1≤M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hp (c : ℝ) (j : ℕ) (hj : j≠0) : Tendsto (fun r : ℝ => c/r^j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop hj)
  have hs : Tendsto (fun r : ℝ => 4*M/r^3+(M/2)/r^8) atTop (𝓝 0) := by
    simpa using (hp (4*M) 3 (by decide)).add (hp (M/2) 8 (by decide))
  have hb : Tendsto (fun r : ℝ => B/r^4+(1/(8*M))/r^3) atTop (𝓝 0) := by
    simpa using (hp B 4 (by decide)).add (hp (1/(8*M)) 3 (by decide))
  have hg : Tendsto (fun r : ℝ => M*(1+(M/2)/r^5)^2) atTop (𝓝 M) := by
    simpa using (((hp (M/2) 5 (by decide)).const_add 1).pow 2).const_mul M
  have hslack : M<8*M^2 := by nlinarith
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_order.mp hs).2 (1/4) (by norm_num),
    (tendsto_order.mp hb).2 1 (by norm_num),
    (tendsto_order.mp hg).2 (8*M^2) hslack] with r hr hsize hsmall hgap
  refine ⟨hr,?_,hsmall.le,?_⟩
  · have he : ((4*M*r)*r^4+M/2)/r^8=4*M/r^3+(M/2)/r^8 := by field_simp
    have h := (div_lt_iff₀ (pow_pos hr 8)).mp (he.trans_lt hsize)
    change (4*M*r)*r^4+M/2≤(1/4)*r^8
    exact h.le
  · have he : (M*(r^5+M/2)^2)/r^10=M*(1+(M/2)/r^5)^2 := by field_simp
    have h := (div_lt_iff₀ (pow_pos hr 10)).mp (he.trans_lt hgap)
    change M*(r^5+M/2)^2<(4*M*r)^2*((1/2)*r^8)
    convert h using 1
    ring

/-- Explicit vanishing budget for the balanced design at fixed block count. -/
def balancedGaussianBudget (m : ℕ) (B r : ℝ) :=
  growingTiltBudget m (1/4) 1 (4*((m:ℝ)+1)) 1 (1/2) B
    (2*((m:ℝ)+1)) (1/(8*((m:ℝ)+1))) 1
    (exp (1/4)*sqrt (2*π*(2*((m:ℝ)+1))*(1/2)*(1/2))) r

theorem balancedGaussianBudget_tendsto (m : ℕ) (B : ℝ) :
    Tendsto (balancedGaussianBudget m B) atTop (𝓝 0) := by
  apply growingTiltBudget_tendsto <;> try positivity
  have hM : 0<(m:ℝ)+1 := by positivity
  have he : 1/(8*((m:ℝ)+1))*1-2*(2*((m:ℝ)+1))*(1/(8*((m:ℝ)+1)))^2=
      1/(16*((m:ℝ)+1)) := by field_simp; norm_num
  rw [he]
  positivity

/-- A concrete occupied half-block exists at every sample size. -/
theorem balanced_halfBlock_exists (k : ℕ) :
    ∃ s : Finset (Fin (balancedBlockSize k)),s.card=(k+1)^8 := by
  classical
  obtain ⟨s,hs⟩ := (Finset.powersetCard_nonempty.mpr
    (show (k+1)^8≤(Finset.univ : Finset (Fin (balancedBlockSize k))).card by
      rw [Finset.card_univ,Fintype.card_fin]; unfold balancedBlockSize; omega))
  exact ⟨s,(Finset.mem_powersetCard.mp hs).2⟩

def balancedSample (m k : ℕ) : BlockSample (balancedBlocks m k) (balancedTotal m k) :=
  ⟨fun _ => Classical.choose (balanced_halfBlock_exists k),by
    change (∑ _ : Fin (m+1),(Classical.choose (balanced_halfBlock_exists k)).card)=balancedTotal m k
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Classical.choose_spec (balanced_halfBlock_exists k)]
    rfl⟩

instance balancedSample_nonempty (m k : ℕ) :
    Nonempty (BlockSample (balancedBlocks m k) (balancedTotal m k)) := ⟨balancedSample m k⟩

def balancedDefault (m k : ℕ) : FeasibleCounts (balancedBlocks m k) (balancedTotal m k) :=
  countStatistic (balancedSample m k)

theorem balancedBlocks_cast (m k : ℕ) (i : Fin (m+1)) :
    (balancedBlocks m k i:ℝ)=2*((k:ℝ)+1)^8 := by
  simp [balancedBlocks,balancedBlockSize]

theorem balancedScale_tendsto : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-- Every sufficiently large balanced design meets the complete finite
local-limit regime. The threshold is uniform over the coefficient box. -/
def BalancedGaussianValid (m : ℕ) (A : ℝ) (k : ℕ) : Prop :=
    ∀ a : Fin (m+1) → ℝ,(∀ i,|a i|≤A) →
    let n := balancedBlocks m k
    let K := balancedTotal m k
    let p : ℝ := 1/2
    let v := blockVariances n p p
    let hv := blockVariances_ne_zero n (fun i => by change 0<balancedBlocks m k i; unfold balancedBlocks balancedBlockSize; positivity) p p (by norm_num) (by norm_num)
    let c := fun i : Fin m => (n i.castSucc:ℝ)*p
    let t := fun i => a i/sqrt (((∑ i,n i:ℕ):ℝ)*p*p)
    let P := tiltedLaw (conservedCountLaw n K) (fun x => countScore n p t x.val)
    let G := Measure.pi (fun i => gaussianReal (whitenedBridgeMean v t i) 1)
    let ε := balancedGaussianBudget m (2*A) ((k:ℝ)+1)
    LeCamLikelihood.EventError ((lawMeasure P).bind (whitenedCountKernel n c v hv)) G ε ∧
    LeCamLikelihood.EventError (G.map (whitenedCountDecode n (balancedDefault m k) c v hv)) (lawMeasure P) ε

theorem balanced_gaussian_eventually (m : ℕ) (A : ℝ) (hA : 0≤A) :
    ∀ᶠ k : ℕ in atTop, BalancedGaussianValid m A k := by
  have hwin := balancedScale_tendsto.eventually (balanced_window_eventually m (2*A))
  filter_upwards [hwin] with k hk
  unfold BalancedGaussianValid
  intro a ha
  dsimp only
  let n := balancedBlocks m k
  let r : ℝ := (k:ℝ)+1
  let M : ℝ := (m:ℝ)+1
  have hr : 0<r := by dsimp [r]; positivity
  have hM : 1≤M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hn : ∀ i,0<n i := by intro i; dsimp [n,balancedBlocks,balancedBlockSize]; positivity
  have hnc : ∀ i,(n i:ℝ)=2*r^8 := fun i => balancedBlocks_cast m k i
  have hN : ((∑ i,n i:ℕ):ℝ)=2*M*r^8 := by
    rw [Nat.cast_sum]
    simp_rw [hnc]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    dsimp [M]
    ring
  have hV : 0<((∑ i,n i:ℕ):ℝ)*(1/2)*(1/2) := by rw [hN]; positivity
  have hden : r^4/2≤sqrt (((∑ i,n i:ℕ):ℝ)*(1/2)*(1/2)) := by
    rw [hN]
    have hs := sq_sqrt (show 0≤2*M*r^8*(1/2)*(1/2) by positivity)
    have hp : (r^4)^2=r^8 := by ring
    have hprod := mul_nonneg (by linarith : 0≤M-1) (show 0≤r^8 by positivity)
    nlinarith [sqrt_nonneg (2*M*r^8*(1/2)*(1/2)),pow_nonneg hr.le 4]
  have ht : ∀ i,|a i/sqrt (((∑ i,n i:ℕ):ℝ)*(1/2)*(1/2))|≤(2*A)/r^4 := by
    intro i
    rw [abs_div,abs_of_nonneg (sqrt_nonneg _)]
    calc
      _ ≤ A/sqrt (((∑ i,n i:ℕ):ℝ)*(1/2)*(1/2)) := div_le_div_of_nonneg_right (ha i) (sqrt_nonneg _)
      _ ≤ A/(r^4/2) := div_le_div_of_nonneg_left hA (by positivity) hden
      _ = _ := by field_simp
  have h := conserved_whitened_gaussian n (balancedDefault m k) hn
    (1/2) (1/2) ((1/4)*r^8) (r^8) (4*M*r) (r^4) ((1/2)*r^8)
    ((2*A)/r^4) ((1/(8*M))/r^3) (r^5)
    (by norm_num) (by norm_num) (by norm_num) (balanced_conservation m k)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) hk.2.2.1 (by positivity) hk.2.1
    (fun i => by rw [hnc]; nlinarith [pow_nonneg hr.le 8])
    (fun i => by rw [hnc]; nlinarith [pow_nonneg hr.le 8])
    (fun i => by rw [hnc]; ring_nf; exact le_rfl)
    (fun i => by rw [hnc]; ring_nf; exact le_rfl)
    (fun i => by rw [hnc]; ring_nf; exact le_rfl)
    (fun i => by rw [hnc]; nlinarith [pow_nonneg hr.le 8]) hk.2.2.2
    (fun i => a i/sqrt (((∑ i,n i:ℕ):ℝ)*(1/2)*(1/2))) ht
  have hb := conserved_uniformTiltError_le_growing n (balancedTotal_pos m k) (balancedTotal_lt m k)
    (1/2) (1/2) (1/4) 1 (4*M) 1 (1/2) (2*A) (2*M) (1/(8*M)) 1 r
    (by norm_num) (by norm_num) (by norm_num) (balanced_conservation m k) hr (by positivity) (by rw [hN])
  simp only [one_mul] at hb
  exact ⟨h.1.mono hb,h.2.mono hb⟩

/-- The error bound tends to zero on the actual integer sample-size schedule. -/
theorem balancedGaussianBudget_nat_tendsto (m : ℕ) (B : ℝ) :
    Tendsto (fun k : ℕ => balancedGaussianBudget m B ((k:ℝ)+1)) atTop (𝓝 0) :=
  (balancedGaussianBudget_tendsto m B).comp balancedScale_tendsto

end
end OptimalQuadrature.LeCamBlock

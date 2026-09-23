import OptimalQuadrature.LeCamBinaryContinuum
import OptimalQuadrature.LeCamSiteScoreDiscretization
import OptimalQuadrature.LeCamIntegralEnergyIdentification

/-! The complete balanced-design continuum theorem for genuine point-sampled
conserved binary data, uniformly over a fixed bounded Lipschitz score ball. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Topology
noncomputable section

/-- Left endpoints of the equally spaced fine grid within each coarse cell. -/
def continuumSiteTime (j k : ℕ) (z : BlockSite (balancedBlocks (dyadicBlockDim j) k)) : ℝ :=
  cellLeft (dyadicDim j) (dyadicBlockIndex j z.1)+
    (cellRight (dyadicDim j) (dyadicBlockIndex j z.1)-cellLeft (dyadicDim j) (dyadicBlockIndex j z.1))*
    ((z.2:ℝ)/(balancedBlocks (dyadicBlockDim j) k z.1:ℝ))

theorem continuumSiteTime_mem_cell (j k : ℕ)
    (z : BlockSite (balancedBlocks (dyadicBlockDim j) k)) :
    continuumSiteTime j k z∈Icc
      (cellLeft (dyadicDim j) (dyadicBlockIndex j z.1))
      (cellRight (dyadicDim j) (dyadicBlockIndex j z.1)) := by
  have hn : (0:ℝ)<balancedBlocks (dyadicBlockDim j) k z.1 := by
    unfold balancedBlocks balancedBlockSize
    positivity
  have ht : (z.2:ℝ)<balancedBlocks (dyadicBlockDim j) k z.1 := by exact_mod_cast z.2.isLt
  have ht0 : (0:ℝ)≤(z.2:ℝ)/(balancedBlocks (dyadicBlockDim j) k z.1:ℝ) := by positivity
  have ht1 : (z.2:ℝ)/(balancedBlocks (dyadicBlockDim j) k z.1:ℝ)≤1 :=
    (div_le_one hn).mpr ht.le
  have hep := cell_endpoints (dyadicDim j) (dyadicBlockIndex j z.1)
  unfold continuumSiteTime
  constructor <;> nlinarith

theorem continuumSiteTime_mem (j k : ℕ)
    (z : BlockSite (balancedBlocks (dyadicBlockDim j) k)) :
    continuumSiteTime j k z∈Icc (0:ℝ) 1 := by
  have he := cell_endpoints (dyadicDim j) (dyadicBlockIndex j z.1)
  have ht := continuumSiteTime_mem_cell j k z
  exact ⟨he.1.trans ht.1,ht.2.trans he.2.2⟩

/-- The actual fine experiment: each binary site's coefficient is g at its
own grid location, not a blockwise-constant replacement. -/
def continuumSiteLaw {R : ℝ} (g : LeCamLikelihood.LipschitzScoreBall R) (j k : ℕ) :
    FiniteLeCam.Law (BlockSample (balancedBlocks (dyadicBlockDim j) k) (balancedTotal (dyadicBlockDim j) k)) :=
  tiltedLaw (uniformBlockLaw (balancedBlocks (dyadicBlockDim j) k) (balancedTotal (dyadicBlockDim j) k))
    (normalizedSiteScore (balancedBlocks (dyadicBlockDim j) k) (1/2) (1/2)
      (fun z => g.score (continuumSiteTime j k z)))

def continuumScoreError (R : ℝ) (j : ℕ) : ℝ :=
  normalizedScoreBudget R (1/4)*continuumTailRadius R j*
    (normalizedScoreBudget 1 (1/4)+2*normalizedScoreBudget R (1/4))

theorem continuumScoreError_nonneg (R : ℝ) (hR : 0≤R) (j : ℕ) :
    0≤continuumScoreError R j := by
  have hb (A : ℝ) : 0≤normalizedScoreBudget A (1/4) := by
    unfold normalizedScoreBudget conservedMomentBudget
    positivity
  unfold continuumScoreError
  exact mul_nonneg (mul_nonneg (hb R) (continuumTailRadius_pos hR j).le)
    (add_nonneg (hb 1) (mul_nonneg (by norm_num) (hb R)))

theorem continuumSiteLaw_discretization (R : ℝ) (hR : 0≤R)
    (g : LeCamLikelihood.LipschitzScoreBall R) (j k : ℕ) :
    FiniteLeCam.tv (continuumSiteLaw g j k)
      (balancedBinaryLaw (dyadicBlockDim j) k (continuumBlockScore g j))≤continuumScoreError R j := by
  let n := balancedBlocks (dyadicBlockDim j) k
  let a := fun z : BlockSite n => g.score (continuumSiteTime j k z)
  let b := fun z : BlockSite n => continuumBlockScore g j z.1
  have h := conserved_site_score_discretization n (balancedTotal (dyadicBlockDim j) k)
    (balancedTotal_pos _ _) (balancedTotal_lt _ _)
    (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) (balanced_conservation _ _)
    (1/4) (by norm_num) (by norm_num) a b R (continuumTailRadius R j) hR
    (continuumTailRadius_pos hR j)
    (fun z => g.bound _ (continuumSiteTime_mem j k z))
    (fun z => continuumBlockScore_bound g j z.1) (by
      intro z
      have he := cellScoreMean_error hR g (dyadicDim j) (dyadicBlockIndex j z.1)
        (continuumSiteTime j k z) (continuumSiteTime_mem_cell j k z)
      rw [abs_sub_comm] at he
      refine he.trans ?_
      have hn : (0:ℝ)<dyadicDim j := by exact_mod_cast dyadicDim_pos j
      exact div_le_div_of_nonneg_right (by linarith) hn.le)
  have hb : (fun x : BlockSample n (balancedTotal (dyadicBlockDim j) k) =>
      normalizedSiteScore n (1/2) (1/2) b x)=
      ((fun x : FeasibleCounts n (balancedTotal (dyadicBlockDim j) k) =>
        normalizedCountScore n (1/2) (1/2) (continuumBlockScore g j) x.val) ∘ countStatistic) := by
    funext x
    exact normalizedSiteScore_block n (1/2) (1/2) (continuumBlockScore g j) x
  rw [hb] at h
  exact h

def fullContinuumBudget (R : ℝ) (j : ℕ) : ℝ :=
  continuumScoreError R j+continuumAssemblyBudget R j

theorem fullContinuumBudget_tendsto (R : ℝ) :
    Tendsto (fullContinuumBudget R) atTop (𝓝 0) := by
  have hs : Tendsto (continuumScoreError R) atTop (𝓝 0) := by
    simpa only [continuumScoreError,mul_zero,zero_mul] using
      ((continuumTailRadius_tendsto R).const_mul (normalizedScoreBudget R (1/4))).mul_const
        (normalizedScoreBudget 1 (1/4)+2*normalizedScoreBudget R (1/4))
  simpa only [fullContinuumBudget,zero_add] using hs.add (continuumAssemblyBudget_tendsto R)

/-- Full fine-site binary-to-continuum equivalence with proved uniform budget. -/
theorem full_continuum_uniform (R : ℝ) (hR : 0≤R) (j : ℕ)
    (g : LeCamLikelihood.LipschitzScoreBall R) :
    let k := certifiedBlockSchedule R hR j
    let P := continuumSiteLaw g j k
    let G := LeCamLikelihood.gaussianSequence (continuumScoreCoordinates hR g)
    LeCamLikelihood.EventError ((lawMeasure P).bind (continuumBinaryForward j k)) G (fullContinuumBudget R j) ∧
    LeCamLikelihood.EventError (G.bind (continuumBinaryReverse j k)) (lawMeasure P) (fullContinuumBudget R j) := by
  let k := certifiedBlockSchedule R hR j
  have h := conserved_binary_continuum_uniform R hR j g
  have ht := continuumSiteLaw_discretization R hR g j k
  have hf := (lawMeasure_bind_eventError (continuumSiteLaw g j k)
    (balancedBinaryLaw (dyadicBlockDim j) k (continuumBlockScore g j)) (continuumBinaryForward j k)).mono ht
  have hr := (lawMeasure_eventError (continuumSiteLaw g j k)
    (balancedBinaryLaw (dyadicBlockDim j) k (continuumBlockScore g j))).symm.mono ht
  refine ⟨hf.trans h.1,(h.2.trans hr).mono ?_⟩
  unfold fullContinuumBudget continuumAssemblyBudget
  have := continuumTailRadius_pos hR j
  linarith

/-- There are no unproved approximation hypotheses: for every tolerance a
single pair of explicit kernels works for every score in the fixed ball. -/
theorem full_continuum_leCam_equivalence (R : ℝ) (hR : 0≤R) (ε : ℝ) (hε : 0<ε) :
    ∃ J : ℕ,∀ j≥J,∀ g : LeCamLikelihood.LipschitzScoreBall R,
    let k := certifiedBlockSchedule R hR j
    let P := continuumSiteLaw g j k
    let G := LeCamLikelihood.gaussianSequence (continuumScoreCoordinates hR g)
    LeCamLikelihood.EventError ((lawMeasure P).bind (continuumBinaryForward j k)) G ε ∧
    LeCamLikelihood.EventError (G.bind (continuumBinaryReverse j k)) (lawMeasure P) ε := by
  obtain ⟨J,hJ⟩ := eventually_atTop.1 ((tendsto_order.mp (fullContinuumBudget_tendsto R)).2 ε hε)
  exact ⟨J,fun j hj g => ⟨(full_continuum_uniform R hR j g).1.mono (hJ j hj).le,
    (full_continuum_uniform R hR j g).2.mono (hJ j hj).le⟩⟩

end
end OptimalQuadrature.LeCamBlock

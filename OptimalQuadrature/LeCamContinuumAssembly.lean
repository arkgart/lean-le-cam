import OptimalQuadrature.LeCamEqualBlockMeans
import OptimalQuadrature.LeCamVerifiedDiagonalSchedule

/-! Concrete conserved count experiments converge uniformly to one fixed
infinite Gaussian experiment. All mean, tail, and numerical premises are
discharged for integral scores on a bounded Lipschitz ball. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators Topology NNReal
noncomputable section

def balancedLaw (m k : ℕ) (a : Fin (m+1) → ℝ) :
    FiniteLeCam.Law (FeasibleCounts (balancedBlocks m k) (balancedTotal m k)) :=
  tiltedLaw (conservedCountLaw (balancedBlocks m k) (balancedTotal m k))
    (fun x => countScore (balancedBlocks m k) (1/2)
      (fun i => a i/sqrt (((∑ i,balancedBlocks m k i:ℕ):ℝ)*(1/2)*(1/2))) x.val)

def balancedWhiteningKernel (m k : ℕ) :
    Kernel (FeasibleCounts (balancedBlocks m k) (balancedTotal m k)) (Fin (m+1) → ℝ) :=
  whitenedCountKernel (balancedBlocks m k)
    (fun i : Fin m => (balancedBlocks m k i.castSucc:ℝ)*(1/2))
    (blockVariances (balancedBlocks m k) (1/2) (1/2))
    (blockVariances_ne_zero _ (fun _ => by unfold balancedBlocks balancedBlockSize; positivity)
      _ _ (by norm_num) (by norm_num))

instance (m k : ℕ) : IsMarkovKernel (balancedWhiteningKernel m k) :=
  whitenedCountKernel_markov _ _ _ _

def balancedDecode (m k : ℕ) : (Fin (m+1) → ℝ) →
    FeasibleCounts (balancedBlocks m k) (balancedTotal m k) :=
  whitenedCountDecode (balancedBlocks m k) (balancedDefault m k)
    (fun i : Fin m => (balancedBlocks m k i.castSucc:ℝ)*(1/2))
    (blockVariances (balancedBlocks m k) (1/2) (1/2))
    (blockVariances_ne_zero _ (fun _ => by unfold balancedBlocks balancedBlockSize; positivity)
      _ _ (by norm_num) (by norm_num))

theorem balancedDecode_measurable (m k : ℕ) : Measurable (balancedDecode m k) :=
  measurable_whitenedCountDecode _ _ _ _ _

theorem balancedDecode_exact (m k : ℕ)
    (P : FiniteLeCam.Law (FeasibleCounts (balancedBlocks m k) (balancedTotal m k))) :
    ((lawMeasure P).bind (balancedWhiteningKernel m k)).map (balancedDecode m k)=lawMeasure P :=
  whitenedCountKernel_decode _ _ _ _ _ P

def continuumFiniteRotation (j : ℕ) :
    (Fin (dyadicBlockDim j+1) → ℝ) ≃ᵐ (Finset.range (dyadicDim j) → ℝ) :=
  (dyadicBlockCoordinates j).trans ((dyadicCoordinateEquiv j).trans (finRangeCoordinates (dyadicDim j)))

theorem continuumFiniteRotation_gaussian {R : ℝ} (hR : 0≤R)
    (g : LeCamLikelihood.LipschitzScoreBall R) (j k : ℕ) :
    (Measure.pi (fun i => gaussianReal
      (normalizedBridgeMean (blockVariances (balancedBlocks (dyadicBlockDim j) k) (1/2) (1/2))
        (continuumBlockScore g j) i) 1)).map (continuumFiniteRotation j)=
      Measure.pi (fun i : Finset.range (dyadicDim j) => gaussianReal (continuumScoreCoordinates hR g i) 1) := by
  let a := normalizedBridgeMean (blockVariances (balancedBlocks (dyadicBlockDim j) k) (1/2) (1/2))
    (continuumBlockScore g j)
  have hreindex : (Measure.pi (fun i => gaussianReal (a i) 1)).map (dyadicBlockCoordinates j)=
      Measure.pi (fun i => gaussianReal (dyadicBlockCoordinates j a i) 1) := by
    have he : (fun i => gaussianReal (dyadicBlockCoordinates j a (dyadicBlockIndex j i)) 1)=
        fun i => gaussianReal (a i) 1 := by
      funext i
      rw [show dyadicBlockCoordinates j a (dyadicBlockIndex j i)=a i from
        MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) (dyadicBlockIndex j) a i]
    rw [← he]
    exact Measure.pi_map_piCongrLeft (dyadicBlockIndex j)
      (fun i => gaussianReal (dyadicBlockCoordinates j a i) 1)
  change (Measure.pi (fun i => gaussianReal (a i) 1)).map
    (((finRangeCoordinates (dyadicDim j)) ∘ (dyadicCoordinateEquiv j)) ∘ (dyadicBlockCoordinates j))=_
  rw [← Measure.map_map (by fun_prop) (dyadicBlockCoordinates j).measurable,hreindex,
    ← Measure.map_map (finRangeCoordinates (dyadicDim j)).measurable (dyadicCoordinateEquiv j).measurable,
    dyadic_gaussian_shift]
  have hm := continuumBlockMean_identification hR g j k
  change dyadicTransform j (dyadicBlockCoordinates j a)=_ at hm
  rw [hm,finRangeCoordinates_gaussian]

def continuumCountKernel (j k : ℕ) :
    Kernel (FeasibleCounts (balancedBlocks (dyadicBlockDim j) k) (balancedTotal (dyadicBlockDim j) k))
      (Finset.range (dyadicDim j) → ℝ) :=
  (balancedWhiteningKernel (dyadicBlockDim j) k).map (continuumFiniteRotation j)

instance (j k : ℕ) : IsMarkovKernel (continuumCountKernel j k) :=
  Kernel.IsMarkovKernel.map _ (continuumFiniteRotation j).measurable

def continuumCountDecode (j k : ℕ) :
    (Finset.range (dyadicDim j) → ℝ) →
      FeasibleCounts (balancedBlocks (dyadicBlockDim j) k) (balancedTotal (dyadicBlockDim j) k) :=
  balancedDecode (dyadicBlockDim j) k ∘ (continuumFiniteRotation j).symm

theorem continuumCountDecode_measurable (j k : ℕ) : Measurable (continuumCountDecode j k) :=
  (balancedDecode_measurable _ _).comp (continuumFiniteRotation j).symm.measurable

theorem continuumCountDecode_exact (j k : ℕ)
    (P : FiniteLeCam.Law (FeasibleCounts (balancedBlocks (dyadicBlockDim j) k) (balancedTotal (dyadicBlockDim j) k))) :
    ((lawMeasure P).bind (continuumCountKernel j k)).map (continuumCountDecode j k)=lawMeasure P := by
  change Measure.map (balancedDecode _ _ ∘ (continuumFiniteRotation j).symm)
    (((balancedWhiteningKernel _ _).map (continuumFiniteRotation j)) ∘ₘ lawMeasure P)=_
  rw [← Measure.map_comp _ _ (continuumFiniteRotation j).measurable,
    ← Measure.map_map (balancedDecode_measurable _ _) (continuumFiniteRotation j).symm.measurable,
    MeasurableEquiv.map_symm_map,balancedDecode_exact]

/-- No continuum mean, tail, or local-limit hypothesis remains. Both
randomizations are parameter independent. -/
theorem conserved_continuum_uniform (R : ℝ) (hR : 0≤R) (j : ℕ)
    (g : LeCamLikelihood.LipschitzScoreBall R) :
    let k := certifiedBlockSchedule R hR j
    let P := balancedLaw (dyadicBlockDim j) k (continuumBlockScore g j)
    LeCamLikelihood.EventError
      (((lawMeasure P).bind (continuumCountKernel j k)).bind
        (LeCamLikelihood.gaussianFillKernel (Finset.range (dyadicDim j))))
      (LeCamLikelihood.gaussianSequence (continuumScoreCoordinates hR g)) (continuumAssemblyBudget R j) ∧
    LeCamLikelihood.EventError
      ((LeCamLikelihood.gaussianSequence (continuumScoreCoordinates hR g)).map
        (continuumCountDecode j k ∘ (Finset.range (dyadicDim j)).restrict))
      (lawMeasure P) (1/((j:ℝ)+1)) := by
  let k := certifiedBlockSchedule R hR j
  let P := balancedLaw (dyadicBlockDim j) k (continuumBlockScore g j)
  have hspec := certifiedBlockSchedule_spec R hR j
  have hf := (hspec.2.1 (continuumBlockScore g j) (continuumBlockScore_bound g j)).1
  have hm := normalizedBridgeMean_block (balancedBlocks (dyadicBlockDim j) k) (1/2) (1/2)
    (by norm_num) (by norm_num) (continuumBlockScore g j)
  change LeCamLikelihood.EventError ((lawMeasure P).bind (balancedWhiteningKernel _ k))
    (Measure.pi (fun i => gaussianReal
      (whitenedBridgeMean (blockVariances (balancedBlocks (dyadicBlockDim j) k) (1/2) (1/2))
        (fun i => continuumBlockScore g j i / sqrt (((∑ i,balancedBlocks (dyadicBlockDim j) k i:ℕ):ℝ)*(1/2)*(1/2))) i) 1))
    (balancedGaussianBudget (dyadicBlockDim j) (2*R) ((k:ℝ)+1)) at hf
  rw [← hm] at hf
  have hh := (hf.mono hspec.2.2).map (continuumFiniteRotation j) (continuumFiniteRotation j).measurable
  rw [continuumFiniteRotation_gaussian hR g j k,
    Measure.map_comp _ _ (continuumFiniteRotation j).measurable] at hh
  have ht (S : Finset ℕ) : (∑ i∈S \ Finset.range (dyadicDim j),(continuumScoreCoordinates hR g i)^2)≤
      (continuumTailRadius R j)^2 := by
    refine (continuumScoreCoordinates_tail hR g j S).trans ?_
    have hn : (0:ℝ)<dyadicDim j := by exact_mod_cast dyadicDim_pos j
    apply (sq_le_sq₀ (by positivity) (continuumTailRadius_pos hR j).le).mpr
    unfold continuumTailRadius
    exact div_le_div_of_nonneg_right (by linarith) hn.le
  exact LeCamLikelihood.discrete_gaussianSequence_randomizations (Finset.range (dyadicDim j))
    (lawMeasure P) (continuumCountKernel j k) (continuumCountDecode j k)
    (continuumCountDecode_measurable j k) (continuumCountDecode_exact j k P)
    (continuumScoreCoordinates hR g) (1/((j:ℝ)+1)) (continuumTailRadius R j)
    (continuumTailRadius_pos hR j) hh ht

end
end OptimalQuadrature.LeCamBlock

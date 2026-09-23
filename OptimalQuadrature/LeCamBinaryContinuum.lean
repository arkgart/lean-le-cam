import OptimalQuadrature.LeCamContinuumAssembly
import OptimalQuadrature.LeCamTiltedSufficiency

/-! Lift the continuum comparison from counts to actual conserved binary
configurations, by exact uniform-fiber reconstruction. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators Topology
noncomputable section

def balancedBinaryLaw (m k : ℕ) (a : Fin (m+1) → ℝ) :
    FiniteLeCam.Law (BlockSample (balancedBlocks m k) (balancedTotal m k)) :=
  tiltedLaw (uniformBlockLaw (balancedBlocks m k) (balancedTotal m k))
    ((fun x : FeasibleCounts (balancedBlocks m k) (balancedTotal m k) =>
      normalizedCountScore (balancedBlocks m k) (1/2) (1/2) a x.val) ∘ countStatistic)

theorem balancedBinaryLaw_pushforward (m k : ℕ) (a : Fin (m+1) → ℝ) :
    (lawMeasure (balancedBinaryLaw m k a)).map countStatistic=lawMeasure (balancedLaw m k a) :=
  conserved_tilted_pushforward _ _ _

theorem balancedBinaryLaw_reconstruction (m k : ℕ) (a : Fin (m+1) → ℝ) :
    (lawMeasure (balancedLaw m k a)).bind
      (fiberReconstruction countStatistic (countStatistic_surjective (balancedBlocks m k) (balancedTotal m k)))=
      lawMeasure (balancedBinaryLaw m k a) :=
  conserved_tilted_reconstruction _ _ _

def continuumBinaryForward (j k : ℕ) :
    Kernel (BlockSample (balancedBlocks (dyadicBlockDim j) k) (balancedTotal (dyadicBlockDim j) k)) (ℕ → ℝ) :=
  LeCamLikelihood.gaussianFillKernel (Finset.range (dyadicDim j)) ∘ₖ
    (continuumCountKernel j k ∘ₖ Kernel.deterministic countStatistic (measurable_of_countable _))

instance (j k : ℕ) : IsMarkovKernel (continuumBinaryForward j k) :=
  inferInstanceAs (IsMarkovKernel (_ ∘ₖ _))

def continuumBinaryReverse (j k : ℕ) :
    Kernel (ℕ → ℝ) (BlockSample (balancedBlocks (dyadicBlockDim j) k) (balancedTotal (dyadicBlockDim j) k)) :=
  fiberReconstruction countStatistic (countStatistic_surjective _ _) ∘ₖ
    Kernel.deterministic (continuumCountDecode j k ∘ (Finset.range (dyadicDim j)).restrict)
      ((continuumCountDecode_measurable j k).comp (by fun_prop))

instance (j k : ℕ) : IsMarkovKernel (continuumBinaryReverse j k) :=
  inferInstanceAs (IsMarkovKernel (_ ∘ₖ _))

theorem conserved_binary_continuum_uniform (R : ℝ) (hR : 0≤R) (j : ℕ)
    (g : LeCamLikelihood.LipschitzScoreBall R) :
    let k := certifiedBlockSchedule R hR j
    let P := balancedBinaryLaw (dyadicBlockDim j) k (continuumBlockScore g j)
    let G := LeCamLikelihood.gaussianSequence (continuumScoreCoordinates hR g)
    LeCamLikelihood.EventError ((lawMeasure P).bind (continuumBinaryForward j k)) G (continuumAssemblyBudget R j) ∧
    LeCamLikelihood.EventError (G.bind (continuumBinaryReverse j k)) (lawMeasure P) (1/((j:ℝ)+1)) := by
  let k := certifiedBlockSchedule R hR j
  have h := conserved_continuum_uniform R hR j g
  dsimp only at h ⊢
  constructor
  · change LeCamLikelihood.EventError ((continuumBinaryForward j k) ∘ₘ lawMeasure _) _ _
    unfold continuumBinaryForward
    rw [← Measure.comp_assoc,← Measure.comp_assoc,Measure.deterministic_comp_eq_map,
      balancedBinaryLaw_pushforward]
    exact h.1
  · have hdecode : Measurable (fun x : ℕ → ℝ => continuumCountDecode j k ((Finset.range (dyadicDim j)).restrict x)) :=
      (continuumCountDecode_measurable j k).comp (by fun_prop)
    letI : IsProbabilityMeasure ((LeCamLikelihood.gaussianSequence (continuumScoreCoordinates hR g)).map
      (continuumCountDecode j k ∘ (Finset.range (dyadicDim j)).restrict)) :=
      Measure.isProbabilityMeasure_map hdecode.aemeasurable
    have hh := finite_eventError_bind _ _ (fiberReconstruction countStatistic
      (countStatistic_surjective (balancedBlocks (dyadicBlockDim j) k) (balancedTotal (dyadicBlockDim j) k)))
      _ h.2
    rw [balancedBinaryLaw_reconstruction] at hh
    change LeCamLikelihood.EventError ((continuumBinaryReverse j k) ∘ₘ _) _ _
    unfold continuumBinaryReverse
    rw [← Measure.comp_assoc,Measure.deterministic_comp_eq_map]
    exact hh

/-- Uniform equivalence, with the quantifiers in their full statistical order:
one pair of kernels per design works for every score in the ball. -/
theorem conserved_binary_continuum_limit (R : ℝ) (hR : 0≤R) (δ : ℝ) (hδ : 0<δ) :
    ∃ J : ℕ,∀ j≥J,∀ g : LeCamLikelihood.LipschitzScoreBall R,
    let k := certifiedBlockSchedule R hR j
    let P := balancedBinaryLaw (dyadicBlockDim j) k (continuumBlockScore g j)
    let G := LeCamLikelihood.gaussianSequence (continuumScoreCoordinates hR g)
    LeCamLikelihood.EventError ((lawMeasure P).bind (continuumBinaryForward j k)) G δ ∧
    LeCamLikelihood.EventError (G.bind (continuumBinaryReverse j k)) (lawMeasure P) δ := by
  have he := (tendsto_order.mp (continuumAssemblyBudget_tendsto R)).2 δ hδ
  obtain ⟨J,hJ⟩ := eventually_atTop.1 he
  refine ⟨J,fun j hj g => ?_⟩
  have h := conserved_binary_continuum_uniform R hR j g
  refine ⟨h.1.mono (hJ j hj).le,h.2.mono ?_⟩
  have ht := continuumTailRadius_pos hR j
  have hb := hJ j hj
  unfold continuumAssemblyBudget at hb
  linarith

end
end OptimalQuadrature.LeCamBlock

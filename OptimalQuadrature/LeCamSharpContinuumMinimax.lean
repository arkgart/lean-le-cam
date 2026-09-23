import OptimalQuadrature.LeCamSharpZigzag
import OptimalQuadrature.LeCamSharpGaussianProfile

/-! Exactly sharp noise reconstruction and asymptotically sharp minimax
reconstruction for the fixed dyadic Gaussian observation scheme. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Real Filter Set LeCamLikelihood
open scoped BigOperators Topology
noncomputable section

def sharpContinuumRadius (R : ℝ) (j : ℕ) : ℝ := R/(sqrt 12*(dyadicDim j:ℝ))

theorem sharpContinuumRadius_pos {R : ℝ} (hR : 0 < R) (j : ℕ) :
    0 < sharpContinuumRadius R j := by
  have hn : (0:ℝ)<dyadicDim j := by exact_mod_cast dyadicDim_pos j
  unfold sharpContinuumRadius
  positivity

theorem sharpContinuumRadius_sq (R : ℝ) (j : ℕ) :
    (sharpContinuumRadius R j)^2 = R^2/(12*(dyadicDim j:ℝ)^2) := by
  unfold sharpContinuumRadius
  rw [div_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 12)]

def continuumFiniteGaussian {R : ℝ} (hR : 0 ≤ R) (j : ℕ)
    (g : LipschitzScoreBall R) : Measure (Finset.range (dyadicDim j) → ℝ) :=
  Measure.pi (fun i => gaussianReal (continuumScoreCoordinates hR g i) 1)

def continuumGaussian {R : ℝ} (hR : 0 ≤ R) (g : LipschitzScoreBall R) : Measure (ℕ → ℝ) :=
  gaussianSequence (continuumScoreCoordinates hR g)

/-- Error requirement on an actual, parameter-independent Markov kernel. -/
def ContinuumReconstructionBound {R : ℝ} (hR : 0 ≤ R) (j : ℕ)
    (K : Kernel (Finset.range (dyadicDim j) → ℝ) (ℕ → ℝ)) (ε : ℝ) : Prop :=
  ∀ g : LipschitzScoreBall R,
    EventError ((continuumFiniteGaussian hR j g).bind K) (continuumGaussian hR g) ε

theorem continuum_residual_finite_energy {R : ℝ} (hR : 0 ≤ R)
    (g : LipschitzScoreBall R) (j : ℕ) (S : Finset ℕ) :
    (∑ i ∈ S, (continuumScoreCoordinates hR g i -
      truncateMean (Finset.range (dyadicDim j)) (continuumScoreCoordinates hR g) i)^2) ≤
      (sharpContinuumRadius R j)^2 := by
  rw [sharpContinuumRadius_sq]
  have he : (∑ i ∈ S, (continuumScoreCoordinates hR g i -
      truncateMean (Finset.range (dyadicDim j)) (continuumScoreCoordinates hR g) i)^2) =
      ∑ i ∈ S \ Finset.range (dyadicDim j), (continuumScoreCoordinates hR g i)^2 := by
    unfold truncateMean
    simp only [sub_ite,sub_self,sub_zero,ite_pow,zero_pow (by decide : 2 ≠ 0)]
    have hi (i : ℕ) : (if i ∈ Finset.range (dyadicDim j) then (0:ℝ)
        else (continuumScoreCoordinates hR g i)^2) =
        if i ∉ Finset.range (dyadicDim j) then (continuumScoreCoordinates hR g i)^2 else 0 := by
      split_ifs <;> simp_all
    simp_rw [hi]
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  rw [he]
  exact continuumScoreCoordinates_tail_sharp hR g j S

theorem continuum_residual_summable {R : ℝ} (hR : 0 ≤ R)
    (g : LipschitzScoreBall R) (j : ℕ) :
    Summable (fun i => (continuumScoreCoordinates hR g i -
      truncateMean (Finset.range (dyadicDim j)) (continuumScoreCoordinates hR g) i)^2) :=
  summable_of_sum_le (fun _ => sq_nonneg _) (continuum_residual_finite_energy hR g j)

/-- The existing explicit kernel achieves the sharper Gaussian CDF budget
uniformly over the entire original Lipschitz score ball. -/
theorem continuum_gaussianFill_upper {R : ℝ} (hR : 0 < R) (j : ℕ) :
    ContinuumReconstructionBound hR.le j (gaussianFillKernel (Finset.range (dyadicDim j)))
      (gaussianTVProfile (sharpContinuumRadius R j)) := by
  intro g
  unfold continuumFiniteGaussian continuumGaussian
  rw [gaussianFillKernel_exact]
  apply EventError.symm
  apply (gaussianSequence_eventError_iff _ _ (continuum_residual_summable hR.le g j) _).mpr
  apply gaussianTVProfile_mono
  have hsum := Real.tsum_le_of_sum_le (fun i => sq_nonneg
    (continuumScoreCoordinates hR.le g i -
      truncateMean (Finset.range (dyadicDim j)) (continuumScoreCoordinates hR.le g) i))
    (continuum_residual_finite_energy hR.le g j)
  exact (sqrt_le_sqrt hsum).trans_eq (sqrt_sq (sharpContinuumRadius_pos hR j).le)

theorem zigzag_truncate_zero (R : ℝ) (hR : 0 ≤ R) (j : ℕ) :
    truncateMean (Finset.range (dyadicDim j))
      (continuumScoreCoordinates hR (zigzagScoreBall R hR j)) = 0 := by
  funext i
  unfold truncateMean
  split_ifs with hi
  · exact zigzagScoreBall_prefix_zero R hR j ⟨i,Finset.mem_range.mp hi⟩
  · rfl

/-- Exact worst-case error of the explicit noise-fill kernel, expressed as an
iff: no smaller uniform error bound is valid. -/
theorem continuum_gaussianFill_exact {R : ℝ} (hR : 0 < R) (j : ℕ) (ε : ℝ) :
    ContinuumReconstructionBound hR.le j (gaussianFillKernel (Finset.range (dyadicDim j))) ε ↔
      gaussianTVProfile (sharpContinuumRadius R j) ≤ ε := by
  constructor
  · intro h
    have hh := (h (zigzagScoreBall R hR.le j)).symm
    unfold continuumFiniteGaussian continuumGaussian at hh
    rw [gaussianFillKernel_exact,zigzag_truncate_zero] at hh
    have hs : Summable (fun i => (continuumScoreCoordinates hR.le (zigzagScoreBall R hR.le j) i-(0:ℝ))^2) := by
      simpa only [sub_zero] using continuumScoreCoordinates_summable hR.le (zigzagScoreBall R hR.le j)
    have ht := (gaussianSequence_eventError_iff _ _ hs ε).mp hh
    simp only [sub_zero] at ht
    change gaussianTVProfile (sqrt (continuumEnergy hR.le (zigzagScoreBall R hR.le j))) ≤ ε at ht
    rw [zigzagScoreBall_energy,← sharpContinuumRadius_sq,sqrt_sq (sharpContinuumRadius_pos hR j).le] at ht
    exact ht
  · intro h g
    exact (continuum_gaussianFill_upper hR j g).mono h

/-- A kernel cannot distinguish the two signs of the invisible zigzag. This
lower bound applies even without imposing the Markov property on the kernel. -/
theorem continuum_reconstruction_lower {R : ℝ} (hR : 0 < R) (j : ℕ)
    (K : Kernel (Finset.range (dyadicDim j) → ℝ) (ℕ → ℝ)) (ε : ℝ)
    (hK : ContinuumReconstructionBound hR.le j K ε) :
    gaussianTVProfile (2*sharpContinuumRadius R j)/2 ≤ ε := by
  let g := zigzagScoreBall R hR.le j
  have hp (i : Finset.range (dyadicDim j)) : continuumScoreCoordinates hR.le g i = 0 :=
    zigzagScoreBall_prefix_zero R hR.le j ⟨i,Finset.mem_range.mp i.property⟩
  have he : continuumFiniteGaussian hR.le j g = continuumFiniteGaussian hR.le j (negScoreBall g) := by
    unfold continuumFiniteGaussian
    congr 1
    funext i
    rw [continuumScoreCoordinates_neg,hp,neg_zero]
  have h1 := hK g
  have h2 := hK (negScoreBall g)
  rw [← he] at h2
  have hh := h1.symm.trans h2
  have hs : Summable (fun i => (continuumScoreCoordinates hR.le g i -
      continuumScoreCoordinates hR.le (negScoreBall g) i)^2) := by
    simp_rw [continuumScoreCoordinates_neg,show ∀ x : ℝ,(x- -x)^2=4*x^2 from fun x => by ring]
    exact (continuumScoreCoordinates_summable hR.le g).mul_left 4
  have ht := (gaussianSequence_eventError_iff _ _ hs _).mp hh
  simp_rw [continuumScoreCoordinates_neg,show ∀ x : ℝ,(x- -x)^2=4*x^2 from fun x => by ring] at ht
  rw [tsum_mul_left] at ht
  change gaussianTVProfile (sqrt (4*continuumEnergy hR.le g)) ≤ ε+ε at ht
  dsimp [g] at ht
  rw [zigzagScoreBall_energy,← sharpContinuumRadius_sq,
    show 4*(sharpContinuumRadius R j)^2=(2*sharpContinuumRadius R j)^2 by ring,
    sqrt_sq (by have := sharpContinuumRadius_pos hR j; positivity)] at ht
  linarith

/-- Achievable uniform errors, quantified over every parameter-independent
Markov kernel for this fixed observation scheme. -/
def continuumAchievableErrors (R : ℝ) (hR : 0 ≤ R) (j : ℕ) : Set ℝ :=
  {ε | ∃ K : Kernel (Finset.range (dyadicDim j) → ℝ) (ℕ → ℝ),
    IsMarkovKernel K ∧ ContinuumReconstructionBound hR j K ε}

def continuumMinimaxError (R : ℝ) (hR : 0 ≤ R) (j : ℕ) : ℝ :=
  sInf (continuumAchievableErrors R hR j)

theorem continuumAchievableErrors_bddBelow (R : ℝ) (hR : 0 ≤ R) (j : ℕ) :
    BddBelow (continuumAchievableErrors R hR j) := by
  refine ⟨0,?_⟩
  rintro ε ⟨K,_,hK⟩
  have h := hK (zigzagScoreBall R hR j) ∅ MeasurableSet.empty
  simpa using h

theorem continuumAchievableErrors_nonempty {R : ℝ} (hR : 0 < R) (j : ℕ) :
    (continuumAchievableErrors R hR.le j).Nonempty :=
  ⟨gaussianTVProfile (sharpContinuumRadius R j),gaussianFillKernel _,inferInstance,
    continuum_gaussianFill_upper hR j⟩

/-- The finite-resolution minimax error is trapped between explicit Gaussian
CDF expressions with the same leading constant. -/
theorem continuum_minimax_sandwich {R : ℝ} (hR : 0 < R) (j : ℕ) :
    gaussianTVProfile (2*sharpContinuumRadius R j)/2 ≤ continuumMinimaxError R hR.le j ∧
    continuumMinimaxError R hR.le j ≤ gaussianTVProfile (sharpContinuumRadius R j) := by
  constructor
  · apply le_csInf (continuumAchievableErrors_nonempty hR j)
    rintro ε ⟨K,_,hK⟩
    exact continuum_reconstruction_lower hR j K ε hK
  · exact csInf_le (continuumAchievableErrors_bddBelow R hR.le j)
      ⟨gaussianFillKernel _,inferInstance,continuum_gaussianFill_upper hR j⟩

/-- A finite-resolution envelope for the minimax error. Its relative gap is
bounded by `1 - exp(-r^2/2)`, not merely an unspecified asymptotic remainder. -/
theorem continuum_minimax_exp_enclosure {R : ℝ} (hR : 0 < R) (j : ℕ) :
    sharpContinuumRadius R j*gaussianTVSlope*exp (-(sharpContinuumRadius R j)^2/2) ≤
      continuumMinimaxError R hR.le j ∧
    continuumMinimaxError R hR.le j ≤ sharpContinuumRadius R j*gaussianTVSlope := by
  obtain ⟨hl,hu⟩ := continuum_minimax_sandwich hR j
  have hr := sharpContinuumRadius_pos hR j
  have hb := gaussianTVProfile_bounds (2*sharpContinuumRadius R j) (by positivity)
  have he : -(2*sharpContinuumRadius R j)^2/8 = -(sharpContinuumRadius R j)^2/2 := by ring
  rw [he] at hb
  constructor
  · nlinarith [hb.1]
  · exact hu.trans (gaussianTVProfile_bounds _ hr.le).2

/-- The exact explicit-kernel theorem in the usual normal-CDF notation. -/
theorem continuum_gaussianFill_exact_cdf {R : ℝ} (hR : 0 < R) (j : ℕ) (ε : ℝ) :
    ContinuumReconstructionBound hR.le j (gaussianFillKernel (Finset.range (dyadicDim j))) ε ↔
      2*standardNormalCDF (sharpContinuumRadius R j/2)-1 ≤ ε := by
  rw [continuum_gaussianFill_exact hR j ε,
    gaussianTVProfile_cdf _ (sharpContinuumRadius_pos hR j).le]

theorem sharpContinuumRadius_tendsto (R : ℝ) :
    Tendsto (sharpContinuumRadius R) atTop (𝓝 0) := by
  have h : Tendsto (fun j => (R/sqrt 12)/(dyadicDim j:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp dyadicDim_tendsto)
  convert h using 1
  funext j
  unfold sharpContinuumRadius
  ring

/-- Minimax optimality includes the leading constant, rather than only the
order of decay. The infimum ranges over all Markov reconstruction kernels. -/
theorem continuum_minimax_asymptotic {R : ℝ} (hR : 0 < R) :
    Tendsto (fun j => continuumMinimaxError R hR.le j / sharpContinuumRadius R j)
      atTop (𝓝 gaussianTVSlope) :=
  gaussian_sandwich_asymptotic (sharpContinuumRadius R) (continuumMinimaxError R hR.le)
    (sharpContinuumRadius_pos hR) (sharpContinuumRadius_tendsto R)
    (fun j => (continuum_minimax_sandwich hR j).1)
    (fun j => (continuum_minimax_sandwich hR j).2)

/-- Headline normalization: `M * minimax error → R / sqrt(24 π)`, where
`M = 2^j` is the number of retained coordinates, including the constant mode. -/
theorem continuum_minimax_asymptotic_constant {R : ℝ} (hR : 0 < R) :
    Tendsto (fun j => (dyadicDim j:ℝ)*continuumMinimaxError R hR.le j)
      atTop (𝓝 (R/sqrt (24*Real.pi))) := by
  have h := (continuum_minimax_asymptotic hR).const_mul (R/sqrt 12)
  have he (j : ℕ) : (R/sqrt 12)*(continuumMinimaxError R hR.le j / sharpContinuumRadius R j) =
      (dyadicDim j:ℝ)*continuumMinimaxError R hR.le j := by
    have hn : (dyadicDim j:ℝ) ≠ 0 := by exact_mod_cast (dyadicDim_pos j).ne'
    have hs : sqrt (12:ℝ) ≠ 0 := (sqrt_pos.mpr (by norm_num : (0:ℝ)<12)).ne'
    unfold sharpContinuumRadius
    field_simp
  have hc : (R/sqrt 12)*gaussianTVSlope = R/sqrt (24*Real.pi) := by
    rw [gaussianTVSlope_eq]
    rw [show (24:ℝ)*Real.pi=12*(2*Real.pi) by ring,sqrt_mul (by norm_num : (0:ℝ) ≤ 12)]
    ring
  simpa only [he,hc] using h

end
end OptimalQuadrature.LeCamBlock

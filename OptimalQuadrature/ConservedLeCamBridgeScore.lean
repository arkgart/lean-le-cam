import OptimalQuadrature.LeCamBridgeScore
import OptimalQuadrature.ConservedLeCamExperiment

/-! Exact bridge-score representation of the existing fixed-count binary law.
This identifies the score to which the likelihood estimate must be applied.
It does not assert a probabilistic coupling or an exponential-moment bound. -/
namespace OptimalQuadrature.LeCamLikelihood
open scoped BigOperators
open OptimalQuadrature.FiniteLeCam
noncomputable section

def centeredPath (p scale : ℝ) (x : ℕ → ℝ) (m : ℕ) : ℝ :=
  (∑ i ∈ Finset.range m, (x i-p))/scale

theorem centeredPath_zero (p scale : ℝ) (x : ℕ → ℝ) :
    centeredPath p scale x 0 = 0 := by simp [centeredPath]

theorem centeredPath_step (p scale : ℝ) (x : ℕ → ℝ) (i : ℕ) :
    centeredPath p scale x (i+1)-centeredPath p scale x i = (x i-p)/scale := by
  simp only [centeredPath,Finset.sum_range_succ,add_div]
  ring

theorem bridgeScore_centeredPath (n : ℕ) (g x : ℕ → ℝ) (p scale : ℝ) :
    bridgeScore n g (centeredPath p scale x) =
      (∑ i ∈ Finset.range n, g i*x i)/scale-p*(∑ i ∈ Finset.range n, g i)/scale := by
  unfold bridgeScore
  simp_rw [centeredPath_step,← mul_div_assoc,mul_sub]
  rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.sum_mul]
  ring

theorem centeredPath_end (n : ℕ) (hn : 0 < n) (K scale : ℝ) (x : ℕ → ℝ)
    (hx : ∑ i ∈ Finset.range n, x i=K) : centeredPath (K/(n : ℝ)) scale x n=0 := by
  unfold centeredPath
  rw [Finset.sum_sub_distrib,hx]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mul_div_cancel₀ _ hn0,sub_self,zero_div]

def binaryExtension {N K : ℕ} (x : BinaryFiber N K) (i : ℕ) : ℝ :=
  if h : i < N then binaryCoordinate x ⟨i,h⟩ else 0

theorem binaryExtension_total {N K : ℕ} (x : BinaryFiber N K) :
    (∑ i ∈ Finset.range N, binaryExtension x i) = (K : ℝ) := by
  rw [← Fin.sum_univ_eq_sum_range]
  simpa [binaryExtension] using binaryCoordinate_total x

def binaryBridge {N K : ℕ} (scale : ℝ) (x : BinaryFiber N K) : ℕ → ℝ :=
  centeredPath ((K : ℝ)/(N : ℝ)) scale (binaryExtension x)

theorem binaryBridge_endpoints {N K : ℕ} (hN : 0 < N) (scale : ℝ) (x : BinaryFiber N K) :
    binaryBridge scale x 0=0 ∧ binaryBridge scale x N=0 :=
  ⟨centeredPath_zero _ _ _,centeredPath_end N hN (K : ℝ) scale _ (binaryExtension_total x)⟩

/-- The bridge score produces exactly the previously defined conserved binary
experiment. Centering changes only a configuration-independent normalizer. -/
theorem conservedBinaryExperiment_eq_bridgeScore (N K : ℕ) [Nonempty (BinaryFiber N K)]
    (scale : ℝ) (g : ℕ → ℝ) :
    exponentialLaw (fun x : BinaryFiber N K => bridgeScore N g (binaryBridge scale x)) =
      conservedBinaryExperiment N K scale (fun i => g i.val) := by
  have hs (x : BinaryFiber N K) : bridgeScore N g (binaryBridge scale x) =
      (∑ i : Fin N, g i.val*binaryCoordinate x i)/scale+
        (-((K : ℝ)/(N : ℝ))*(∑ i ∈ Finset.range N, g i)/scale) := by
    unfold binaryBridge
    rw [bridgeScore_centeredPath,← Fin.sum_univ_eq_sum_range]
    simp only [binaryExtension,dif_pos (Fin.isLt _)]
    ring
  simp_rw [hs]
  exact exponentialLaw_add_const _ _

end
end OptimalQuadrature.LeCamLikelihood

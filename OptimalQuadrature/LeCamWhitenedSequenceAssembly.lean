import OptimalQuadrature.LeCamScoreGaussianAssembly
import OptimalQuadrature.LeCamWhitenedScoreEnergy

/-! Connect the actual count whitening kernel to infinite Gaussian reconstruction.
The prefix mean and omitted energy are stated explicitly; no finite Gaussian
comparison or exact-decoder premise is left to the caller. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
noncomputable section

def finRangeIndex (n : ℕ) : Fin n ≃ Finset.range n where
  toFun i := ⟨i,Finset.mem_range.mpr i.isLt⟩
  invFun i := ⟨i,Finset.mem_range.mp i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def finRangeCoordinates (n : ℕ) : (Fin n → ℝ) ≃ᵐ (Finset.range n → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Finset.range n => ℝ) (finRangeIndex n)

theorem finRangeCoordinates_gaussian (n : ℕ) (u : ℕ → ℝ) :
    (Measure.pi (fun i : Fin n => gaussianReal (u i) 1)).map (finRangeCoordinates n)=
      Measure.pi (fun i : Finset.range n => gaussianReal (u i) 1) :=
  Measure.pi_map_piCongrLeft (finRangeIndex n) (fun i => gaussianReal (u i) 1)

/-- A finite-prefix output of the genuine centered-jitter/whitening kernel. -/
def sequenceCountKernel {m K : ℕ} (n : Fin (m+1) → ℕ) (c : Fin m → ℝ)
    (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0) :
    Kernel (FeasibleCounts n K) (Finset.range (m+1) → ℝ) :=
  (whitenedCountKernel n c v hv).map (finRangeCoordinates (m+1))

instance sequenceCountKernel_markov {m K : ℕ} (n : Fin (m+1) → ℕ) (c : Fin m → ℝ)
    (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0) :
    IsMarkovKernel (sequenceCountKernel (K := K) n c v hv) :=
  Kernel.IsMarkovKernel.map _ (finRangeCoordinates (m+1)).measurable

def sequenceCountDecode {m K : ℕ} (n : Fin (m+1) → ℕ) (k₀ : FeasibleCounts n K)
    (c : Fin m → ℝ) (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0) :
    (Finset.range (m+1) → ℝ) → FeasibleCounts n K :=
  whitenedCountDecode n k₀ c v hv ∘ (finRangeCoordinates (m+1)).symm

theorem sequenceCountDecode_measurable {m K : ℕ} (n : Fin (m+1) → ℕ) (k₀ : FeasibleCounts n K)
    (c : Fin m → ℝ) (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0) :
    Measurable (sequenceCountDecode n k₀ c v hv) :=
  (measurable_whitenedCountDecode n k₀ c v hv).comp (finRangeCoordinates (m+1)).symm.measurable

theorem sequenceCountKernel_decode {m K : ℕ} (n : Fin (m+1) → ℕ) (k₀ : FeasibleCounts n K)
    (c : Fin m → ℝ) (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0)
    (P : FiniteLeCam.Law (FeasibleCounts n K)) :
    ((lawMeasure P).bind (sequenceCountKernel n c v hv)).map (sequenceCountDecode n k₀ c v hv)=lawMeasure P := by
  change Measure.map (whitenedCountDecode n k₀ c v hv ∘ (finRangeCoordinates (m+1)).symm)
    (((whitenedCountKernel n c v hv).map (finRangeCoordinates (m+1))) ∘ₘ lawMeasure P)=_
  rw [← Measure.map_comp _ _ (finRangeCoordinates (m+1)).measurable,
    ← Measure.map_map (measurable_whitenedCountDecode n k₀ c v hv) (finRangeCoordinates (m+1)).symm.measurable,
    MeasurableEquiv.map_symm_map,whitenedCountKernel_decode]

/-- Actual count randomizations into an infinite Gaussian experiment. Whitening
and exact decoding are proved, while identification with the chosen continuum
mean sequence and its discarded energy remain transparent inputs. -/
theorem whitenedCount_gaussianSequence {m K : ℕ} (n : Fin (m+1) → ℕ) (k₀ : FeasibleCounts n K)
    (P : FiniteLeCam.Law (FeasibleCounts n K)) (c : Fin m → ℝ)
    (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0) (t : Fin (m+1) → ℝ) (ε r : ℝ) (hr : 0<r)
    (herr : (∫ x,|centeredJitterDensity freeCountEmbedding P c x-
      gaussianTiltWeight v t x/(∫ y,gaussianTiltWeight v t y)|)/2≤ε)
    (u : ℕ → ℝ) (hmean : ∀ i : Fin (m+1),u i=whitenedBridgeMean v t i)
    (htail : ∀ S : Finset ℕ,∑ i∈S \ Finset.range (m+1),(u i)^2≤r^2) :
    LeCamLikelihood.EventError
      (((lawMeasure P).bind (sequenceCountKernel n c v hv)).bind
        (LeCamLikelihood.gaussianFillKernel (Finset.range (m+1))))
      (LeCamLikelihood.gaussianSequence u) (ε+r/2) ∧
    LeCamLikelihood.EventError
      ((LeCamLikelihood.gaussianSequence u).map
        (sequenceCountDecode n k₀ c v hv ∘ (Finset.range (m+1)).restrict)) (lawMeasure P) ε := by
  have h := (whitenedCount_randomizations n k₀ P c v hv t ε herr).1
  have he : (fun i : Fin (m+1) => gaussianReal (whitenedBridgeMean v t i) 1)=
      (fun i : Fin (m+1) => gaussianReal (u i) 1) := by funext i; rw [hmean i]
  rw [he] at h
  have hh := h.map (finRangeCoordinates (m+1)) (finRangeCoordinates (m+1)).measurable
  rw [finRangeCoordinates_gaussian,Measure.map_comp _ _ (finRangeCoordinates (m+1)).measurable] at hh
  exact LeCamLikelihood.discrete_gaussianSequence_randomizations (Finset.range (m+1))
    (lawMeasure P) (sequenceCountKernel n c v hv) (sequenceCountDecode n k₀ c v hv)
    (sequenceCountDecode_measurable n k₀ c v hv) (sequenceCountKernel_decode n k₀ c v hv P)
    u ε r hr hh htail

/-- All three errors compose: discrete score replacement, the proved finite
local limit, and Gaussian tail repayment. The continuum identification is
exactly `hmean` plus `htail`, not an assumed finite coupling. -/
theorem conserved_score_gaussianSequence {m K : ℕ} (n : Fin (m+1) → ℕ)
    [Nonempty (BlockSample n K)] (k₀ : FeasibleCounts n K)
    (hK0 : 0<K) (hKN : K<∑ i,n i) (p q : ℝ) (hp : 0<p) (hq : 0<q) (hpq : p+q=1)
    (hK : (K:ℝ)=((∑ i,n i:ℕ):ℝ)*p) (d : ℝ) (hd : 0<d) (hpqd : d≤p*q)
    (a b : Fin (m+1) → ℝ) (A η : ℝ) (hA : 0≤A) (hη : 0<η)
    (ha : ∀ i,|a i|≤A) (hb : ∀ i,|b i|≤A) (hab : ∀ i,|a i-b i|≤η)
    (c : Fin m → ℝ) (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0) (ε r : ℝ) (hr : 0<r)
    (herr : (∫ x,|centeredJitterDensity freeCountEmbedding
      (tiltedLaw (conservedCountLaw n K) (fun k => normalizedCountScore n p q b k.val)) c x-
      gaussianTiltWeight v (fun i => b i/Real.sqrt (((∑ j,n j:ℕ):ℝ)*p*q)) x /
        (∫ y,gaussianTiltWeight v (fun i => b i/Real.sqrt (((∑ j,n j:ℕ):ℝ)*p*q)) y)|)/2≤ε)
    (u : ℕ → ℝ)
    (hmean : ∀ i : Fin (m+1),u i=whitenedBridgeMean v
      (fun i => b i/Real.sqrt (((∑ j,n j:ℕ):ℝ)*p*q)) i)
    (htail : ∀ S : Finset ℕ,∑ i∈S \ Finset.range (m+1),(u i)^2≤r^2) :
    let P := tiltedLaw (conservedCountLaw n K) (fun k => normalizedCountScore n p q a k.val)
    let δ := normalizedScoreBudget A d*η*(normalizedScoreBudget 1 d+2*normalizedScoreBudget A d)
    LeCamLikelihood.EventError
      (((lawMeasure P).bind (sequenceCountKernel n c v hv)).bind
        (LeCamLikelihood.gaussianFillKernel (Finset.range (m+1))))
      (LeCamLikelihood.gaussianSequence u) (δ+(ε+r/2)) ∧
    LeCamLikelihood.EventError
      ((LeCamLikelihood.gaussianSequence u).map
        (sequenceCountDecode n k₀ c v hv ∘ (Finset.range (m+1)).restrict)) (lawMeasure P) (ε+δ) := by
  let P := tiltedLaw (conservedCountLaw n K) (fun k => normalizedCountScore n p q a k.val)
  let Q := tiltedLaw (conservedCountLaw n K) (fun k => normalizedCountScore n p q b k.val)
  have h := whitenedCount_gaussianSequence n k₀ Q c v hv
    (fun i => b i/Real.sqrt (((∑ j,n j:ℕ):ℝ)*p*q)) ε r hr herr u hmean htail
  have hs := conserved_score_discretization n K hK0 hKN p q hp hq hpq hK d hd hpqd
    a b A η hA hη ha hb hab
  have hf := (lawMeasure_bind_eventError P Q
    (LeCamLikelihood.gaussianFillKernel (Finset.range (m+1)) ∘ₖ sequenceCountKernel n c v hv)).mono hs
  change LeCamLikelihood.EventError
    ((LeCamLikelihood.gaussianFillKernel (Finset.range (m+1)) ∘ₖ sequenceCountKernel n c v hv) ∘ₘ lawMeasure P)
    ((LeCamLikelihood.gaussianFillKernel (Finset.range (m+1)) ∘ₖ sequenceCountKernel n c v hv) ∘ₘ lawMeasure Q) _ at hf
  rw [← Measure.comp_assoc,← Measure.comp_assoc] at hf
  exact ⟨hf.trans h.1,h.2.trans ((lawMeasure_eventError P Q).symm.mono hs)⟩

end
end OptimalQuadrature.LeCamBlock

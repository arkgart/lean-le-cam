import OptimalQuadrature.LeCamCosecantRemainder

/-! Assembly of a finite discrete comparison with an actual infinite Gaussian
experiment. Model-specific finite comparison and energy bounds are explicit. -/
namespace OptimalQuadrature.LeCamLikelihood
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology
noncomputable section

/-- A finite randomized encoding with an exact decoder gives two statistical
directions. Only the forward direction pays for unobserved Gaussian energy. -/
theorem discrete_gaussianSequence_randomizations {X : Type*} [MeasurableSpace X]
    (I : Finset ℕ) (P : Measure X) [IsProbabilityMeasure P]
    (J : Kernel X (I → ℝ)) [IsMarkovKernel J]
    (decode : (I → ℝ) → X) (hdecode : Measurable decode)
    (hexact : (P.bind J).map decode=P) (u : ℕ → ℝ) (ε r : ℝ) (hr : 0<r)
    (hfinite : EventError (P.bind J) (Measure.pi (fun i : I => gaussianReal (u i) 1)) ε)
    (htail : ∀ S : Finset ℕ,∑ i∈S \ I,(u i)^2≤r^2) :
    EventError ((P.bind J).bind (gaussianFillKernel I)) (gaussianSequence u) (ε+r/2) ∧
    EventError ((gaussianSequence u).map (decode ∘ I.restrict)) P ε := by
  constructor
  · exact finite_to_gaussianSequence I (P.bind J) u ε r hr hfinite htail
  · have h := hfinite.symm.map decode hdecode
    rw [hexact,← gaussianSequence_finite_marginal u I,
      Measure.map_map hdecode (Finset.measurable_restrict I)] at h
    exact h

/-- Repay both the controlled-band cosecant correction and the omitted modes.
This does not assume that an inverse multiplier itself is a Markov kernel. -/
theorem corrected_finite_to_gaussianSequence (I : Finset ℕ)
    (P : Measure (I → ℝ)) [IsProbabilityMeasure P] (u ω : ℕ → ℝ)
    (ε r h C : ℝ) (hr : 0<r) (hh : 0<h) (hC : 0<C)
    (hfinite : EventError P (Measure.pi (fun i : I => gaussianReal (u i*inverseSinc (h*ω i)) 1)) ε)
    (hband : ∀ i∈I,|h*ω i|≤1)
    (henergy : ∑ i∈I,(ω i)^4*(u i)^2≤C^2)
    (htail : ∀ S : Finset ℕ,∑ i∈S \ I,(u i)^2≤r^2) :
    EventError (P.bind (gaussianFillKernel I)) (gaussianSequence u) (ε+(r+h^2*C)/2) := by
  have he : Measure.pi (fun i : I => gaussianReal (correctedMean I h ω u i) 1)=
      Measure.pi (fun i : I => gaussianReal (u i*inverseSinc (h*ω i)) 1) := by
    congr 1
    funext i
    simp [correctedMean,i.property]
  rw [← he] at hfinite
  have hd := gaussianFillKernel_stability I hfinite
  rw [gaussianFillKernel_exact] at hd
  have ht : truncateMean I (correctedMean I h ω u)=correctedMean I h ω u := by
    funext i
    by_cases hi : i∈I <;> simp [truncateMean,correctedMean,hi]
  rw [ht] at hd
  have hrepay := cosecant_gaussian_repayment I u ω h C hh hC hband henergy
  have hdiscard := (gaussianSequence_randomizations I u r hr htail).2
  rw [gaussianFillKernel_exact] at hdiscard
  convert hd.trans (hrepay.trans hdiscard) using 1
  ring

/-- Uniform finite errors and discarded energy tending to zero suffice for
uniform two-way comparison with the actual infinite Gaussian target. -/
theorem discrete_gaussianSequence_uniform_limit {Θ : Type*} {X : ℕ → Type*}
    [∀ n,MeasurableSpace (X n)]
    (I : ℕ → Finset ℕ) (P : ∀ n,Θ → Measure (X n)) [∀ n θ,IsProbabilityMeasure (P n θ)]
    (J : ∀ n,Kernel (X n) (I n → ℝ)) [∀ n,IsMarkovKernel (J n)]
    (decode : ∀ n,(I n → ℝ) → X n) (hdecode : ∀ n,Measurable (decode n))
    (hexact : ∀ n θ,((P n θ).bind (J n)).map (decode n)=P n θ)
    (u : Θ → ℕ → ℝ) (ε r : ℕ → ℝ) (hr : ∀ n,0<r n)
    (hfinite : ∀ n θ,EventError ((P n θ).bind (J n))
      (Measure.pi (fun i : I n => gaussianReal (u θ i) 1)) (ε n))
    (htail : ∀ n θ S,∑ i∈S \ I n,(u θ i)^2≤(r n)^2)
    (hεlim : Tendsto ε atTop (𝓝 0)) (hrlim : Tendsto r atTop (𝓝 0)) :
    ∀ δ : ℝ,0<δ → ∃ N : ℕ,∀ n≥N,∀ θ,
      EventError (((P n θ).bind (J n)).bind (gaussianFillKernel (I n))) (gaussianSequence (u θ)) δ ∧
      EventError ((gaussianSequence (u θ)).map (decode n ∘ (I n).restrict)) (P n θ) δ := by
  have hl : Tendsto (fun n => ε n+r n/2) atTop (𝓝 0) := by
    simpa using hεlim.add (hrlim.div_const 2)
  intro δ hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp hl).2 δ hδ)
  refine ⟨N,fun n hn θ => ?_⟩
  have h := discrete_gaussianSequence_randomizations (I n) (P n θ) (J n) (decode n)
    (hdecode n) (hexact n θ) (u θ) (ε n) (r n) (hr n) (hfinite n θ) (htail n θ)
  refine ⟨h.1.mono (hN n hn).le,h.2.mono ?_⟩
  have := hr n
  linarith [hN n hn]

end
end OptimalQuadrature.LeCamLikelihood

import OptimalQuadrature.LeCamFiniteGaussianShift
import OptimalQuadrature.LeCamCylinderExtension

/-! Residual-energy comparison for actual infinite Gaussian sequence laws.
Uniform finite-coordinate bounds extend to all measurable events. -/
namespace OptimalQuadrature.LeCamLikelihood
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology
noncomputable section

/-- The finite energy comparison survives passage to infinitely many
coordinates, with the same constant and for all measurable events. -/
theorem gaussianSequence_eventError (u v : ℕ → ℝ) (r : ℝ) (hr : 0<r)
    (henergy : ∀ I : Finset ℕ,∑ i∈I,(u i-v i)^2≤r^2) :
    EventError (gaussianSequence u) (gaussianSequence v) (r/2) := by
  apply eventError_of_finite_coordinates
  intro I
  rw [gaussianSequence_finite_marginal,gaussianSequence_finite_marginal]
  apply gaussianProduct_eventError _ _ r hr
  rw [← Finset.sum_subtype I (fun _ => Iff.rfl) (fun i => (u i-v i)^2)]
  exact henergy I

/-- A summable residual Dirichlet energy gives a genuine infinite-observation
TV bound; no Gaussian-score law is assumed. -/
theorem gaussianSequence_eventError_of_summable (u v : ℕ → ℝ) (r : ℝ)
    (hr : 0<r) (hs : Summable (fun i => (u i-v i)^2))
    (he : ∑' i,(u i-v i)^2≤r^2) :
    EventError (gaussianSequence u) (gaussianSequence v) (r/2) := by
  apply gaussianSequence_eventError u v r hr
  intro I
  exact (hs.sum_le_tsum I (fun _ _ => sq_nonneg _)).trans he

/-- Uniform vanishing energy residual gives uniform comparison on the entire
infinite product sigma-algebra. -/
theorem gaussianSequence_uniform_energy_limit {Θ : Type*}
    (u : Θ → ℕ → ℝ) (v : ℕ → Θ → ℕ → ℝ) (r : ℕ → ℝ)
    (hr : ∀ n,0<r n) (henergy : ∀ n θ I,∑ i∈I,(u θ i-v n θ i)^2≤(r n)^2)
    (hlim : Tendsto r atTop (𝓝 0)) :
    ∀ ε : ℝ,0<ε → ∃ N : ℕ,∀ n≥N,∀ θ,
      EventError (gaussianSequence (u θ)) (gaussianSequence (v n θ)) ε := by
  have hl : Tendsto (fun n => r n/2) atTop (𝓝 0) := by simpa using hlim.div_const 2
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp hl).2 ε hε)
  exact ⟨N,fun n hn θ => (gaussianSequence_eventError _ _ (r n) (hr n)
    (henergy n θ)).mono (hN n hn).le⟩

end
end OptimalQuadrature.LeCamLikelihood

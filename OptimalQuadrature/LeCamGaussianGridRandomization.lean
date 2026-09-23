import OptimalQuadrature.LeCamGaussianPathDiscretization

/-! Gaussian score-law identities plus the fixed Lipschitz ball yield actual
uniform observation/reconstruction bounds. The identities describe the Gaussian
model; constructing their Brownian-bridge realization remains separate. -/
namespace OptimalQuadrature.LeCamLikelihood
open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal ENNReal Topology
noncomputable section
variable {Ω Y : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [MeasurableSpace Y] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Both conditional randomizations have error at most `2 exp(R²) R/m`,
uniformly over the entire fixed Lipschitz ball. No approximation error is an input. -/
theorem gaussian_grid_randomizations (R : ℝ) (hR : 0<R) (m : ℕ) (hm : 0<m)
    (stat : Ω → Y) (hstat : Measurable stat)
    (S : LipschitzScoreBall R → Ω → ℝ) (T : LipschitzScoreBall R → Y → ℝ)
    (hTmeas : ∀ g,Measurable (T g))
    (hS : ∀ g,μ.map (S g)=gaussianReal 0 (bridgeCoefficientVariance g.score))
    (hT : ∀ g,μ.map (T g ∘ stat)=gaussianReal 0
      (bridgeCoefficientVariance (fun t => g.score (gridPoint m t))))
    (hDiff : ∀ g,μ.map (fun ω => S g ω-T g (stat ω))=gaussianReal 0
      (bridgeCoefficientVariance (fun t => g.score t-g.score (gridPoint m t)))) :
    (∀ g,EventError ((likelihoodMeasure μ (S g)).map stat)
      (likelihoodMeasure (μ.map stat) (T g)) (2*exp (R^2)*R/(m:ℝ))) ∧
    (∀ g,EventError ((likelihoodMeasure (μ.map stat) (T g)).bind (referenceReconstruction μ stat))
      (likelihoodMeasure μ (S g)) (2*exp (R^2)*R/(m:ℝ))) := by
  have hs g := centeredExpScore_of_gaussianLaw (S g) _ (R^2) (hS g) g.variance_le
  have ht g := centeredExpScore_of_gaussianLaw (T g ∘ stat) _ (R^2) (hT g) (g.grid_variance_le m hm)
  have he g := (likelihood_event_error μ (hs g) (ht g)).mono
    (g.gaussian_grid_likelihood_error μ hR m hm (S g) (T g ∘ stat) (hS g) (hT g) (hDiff g))
  constructor
  · intro g
    have hh := (he g).map stat hstat
    rw [likelihoodMeasure_statistic μ stat hstat (T g) (hTmeas g)] at hh
    exact hh
  · intro g
    rw [referenceReconstruction_likelihood μ stat hstat (T g) (hTmeas g)]
    exact (he g).symm

/-- Uniform convergence in both directions, including all measurable events.
The threshold is independent of the score in the Lipschitz ball. -/
theorem gaussian_grid_uniform_equivalence (R : ℝ) (hR : 0<R)
    (stat : ℕ → Ω → Y) (hstat : ∀ m,Measurable (stat m))
    (S : LipschitzScoreBall R → Ω → ℝ) (T : ℕ → LipschitzScoreBall R → Y → ℝ)
    (hTmeas : ∀ m g,Measurable (T m g))
    (hS : ∀ g,μ.map (S g)=gaussianReal 0 (bridgeCoefficientVariance g.score))
    (hT : ∀ m,0<m → ∀ g,μ.map (T m g ∘ stat m)=gaussianReal 0
      (bridgeCoefficientVariance (fun t => g.score (gridPoint m t))))
    (hDiff : ∀ m,0<m → ∀ g,μ.map (fun ω => S g ω-T m g (stat m ω))=gaussianReal 0
      (bridgeCoefficientVariance (fun t => g.score t-g.score (gridPoint m t)))) :
    ∀ ε : ℝ,0<ε → ∃ M : ℕ,∀ m≥M,
      (∀ g,EventError ((likelihoodMeasure μ (S g)).map (stat m))
        (likelihoodMeasure (μ.map (stat m)) (T m g)) ε) ∧
      (∀ g,EventError ((likelihoodMeasure (μ.map (stat m)) (T m g)).bind (referenceReconstruction μ (stat m)))
        (likelihoodMeasure μ (S g)) ε) := by
  have hlim : Tendsto (fun m : ℕ => 2*exp (R^2)*R/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  intro ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 ε hε)
  refine ⟨max M 1,?_⟩
  intro m hm
  have hm0 : 0<m := by omega
  have h := gaussian_grid_randomizations μ R hR m hm0 (stat m) (hstat m) S (T m)
    (hTmeas m) hS (hT m hm0) (hDiff m hm0)
  have he := (hM m (le_trans (le_max_left _ _) hm)).le
  exact ⟨fun g => (h.1 g).mono he,fun g => (h.2 g).mono he⟩

end
end OptimalQuadrature.LeCamLikelihood

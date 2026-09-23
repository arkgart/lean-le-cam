import OptimalQuadrature.LeCamMeasureEventError

/-! Actual forward observation and reverse conditional kernels for path-score
approximations. A single reference reconstruction works for every parameter. -/
namespace OptimalQuadrature.LeCamLikelihood
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- Event-error bounds are contracted by deterministic observations. -/
theorem EventError.map {P Q : Measure Ω} {ε : ℝ} (h : EventError P Q ε)
    (stat : Ω → Y) (hstat : Measurable stat) : EventError (P.map stat) (Q.map stat) ε := by
  intro A hA
  simp only [measureReal_def,Measure.map_apply hstat hA]
  exact h (stat ⁻¹' A) (hstat hA)

theorem EventError.symm {P Q : Measure Ω} {ε : ℝ} (h : EventError P Q ε) : EventError Q P ε := by
  intro A hA
  rw [abs_sub_comm]
  exact h A hA

theorem EventError.mono {P Q : Measure Ω} {ε δ : ℝ} (h : EventError P Q ε) (hεδ : ε≤δ) :
    EventError P Q δ := fun A hA => (h A hA).trans hεδ

variable (μ : Measure Ω)

theorem normalizer_statistic (stat : Ω → Y) (hstat : Measurable stat)
    (T : Y → ℝ) (hT : Measurable T) : normalizer (μ.map stat) T=normalizer μ (T ∘ stat) := by
  unfold normalizer
  exact integral_map hstat.aemeasurable (hT.exp.aestronglyMeasurable)

theorem likelihood_statistic (stat : Ω → Y) (hstat : Measurable stat)
    (T : Y → ℝ) (hT : Measurable T) (ω : Ω) :
    likelihood (μ.map stat) T (stat ω)=likelihood μ (T ∘ stat) ω := by
  simp only [likelihood,normalizer_statistic μ stat hstat T hT,Function.comp_apply]

set_option maxHeartbeats 800000 in
/-- Exact forward observation of a grid-measurable likelihood. -/
theorem likelihoodMeasure_statistic (stat : Ω → Y) (hstat : Measurable stat)
    (T : Y → ℝ) (hT : Measurable T) :
    (likelihoodMeasure μ (T ∘ stat)).map stat=likelihoodMeasure (μ.map stat) T := by
  unfold likelihoodMeasure
  have hw : Measurable (fun y => ENNReal.ofReal (likelihood (μ.map stat) T y)) := by
    unfold likelihood
    fun_prop
  have he : (fun ω => ENNReal.ofReal (likelihood μ (T ∘ stat) ω))=
      (fun ω => ENNReal.ofReal (likelihood (μ.map stat) T (stat ω))) := by
    funext ω
    rw [likelihood_statistic μ stat hstat T hT]
  rw [he]
  exact statistic_weighted_map μ stat hstat _ hw

variable [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]

/-- The reverse kernel is exact for every grid score, even on a continuous
path space. It does not depend on that score. -/
theorem referenceReconstruction_likelihood (stat : Ω → Y) (hstat : Measurable stat)
    (T : Y → ℝ) (hT : Measurable T) :
    (likelihoodMeasure (μ.map stat) T).bind (referenceReconstruction μ stat)=
      likelihoodMeasure μ (T ∘ stat) := by
  unfold likelihoodMeasure
  rw [referenceReconstruction_weighted μ stat hstat _ (by unfold likelihood; fun_prop)]
  congr 1
  funext ω
  rw [likelihood_statistic μ stat hstat T hT]

/-- Both directions of a measure-level Le Cam randomization bound. The score
error controls every measurable path event with the same parameter-independent
reference kernel. Gaussian/continuum score estimates remain model inputs. -/
theorem statistic_likelihood_randomizations {Θ : Type*}
    (stat : Ω → Y) (hstat : Measurable stat) (S : Θ → Ω → ℝ) (T : Θ → Y → ℝ)
    (hTmeas : ∀ θ,Measurable (T θ)) (M r : ℝ) (hr : 0<r)
    (hS : ∀ θ,CenteredExpScore μ (S θ) M)
    (hT : ∀ θ,CenteredExpScore μ (T θ ∘ stat) M)
    (hInt : ∀ θ,Integrable (fun ω => (S θ ω-T θ (stat ω))^2) μ)
    (hscore : ∀ θ,(∫ ω,(S θ ω-T θ (stat ω))^2 ∂μ)≤r^2) :
    (∀ θ,EventError ((likelihoodMeasure μ (S θ)).map stat)
      (likelihoodMeasure (μ.map stat) (T θ)) (2*Real.sqrt M*r)) ∧
    (∀ θ,EventError ((likelihoodMeasure (μ.map stat) (T θ)).bind (referenceReconstruction μ stat))
      (likelihoodMeasure μ (S θ)) (2*Real.sqrt M*r)) := by
  have h θ := (likelihood_event_error μ (hS θ) (hT θ)).mono
    (likelihoodError_le_of_score_l2 (hS θ) (hT θ) hr (hInt θ) (hscore θ))
  constructor
  · intro θ
    have hh := (h θ).map stat hstat
    rw [likelihoodMeasure_statistic μ stat hstat (T θ) (hTmeas θ)] at hh
    exact hh
  · intro θ
    rw [referenceReconstruction_likelihood μ stat hstat (T θ) (hTmeas θ)]
    exact (h θ).symm

end
end OptimalQuadrature.LeCamLikelihood

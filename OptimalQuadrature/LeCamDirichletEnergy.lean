import OptimalQuadrature.LeCamGaussianGridRandomization
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Gaussian statistical comparison directly in the energy space.
No topology, continuity, or time parameter is required on the observation
space. A Dirichlet Hilbert space can be used after quotienting the zero-energy
directions. The energy is that of deterministic shifts, not random samples. -/
namespace OptimalQuadrature.LeCamLikelihood
open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal ENNReal Topology
noncomputable section
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω]

/-- A Gaussian linear-score experiment indexed by an energy Hilbert space.
This is model data: it does not assert existence of a Gaussian random element
with identity covariance in the Hilbert space itself. Observations may be
Gaussian coordinates or distributions rather than finite-energy paths. -/
structure GaussianEnergyModel (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) where
  score : H →ₗ[ℝ] (Ω → ℝ)
  gaussian_law : ∀ u,μ.map (score u)=gaussianReal 0 ⟨‖u‖^2,sq_nonneg _⟩

variable {μ : Measure Ω} (G : GaussianEnergyModel H μ)

/-- Orthogonal resolved and unresolved shifts split the Dirichlet energy. -/
theorem dirichlet_energy_repayment (u v : H) (horth : inner ℝ v (u-v)=0) :
    ‖u‖^2=‖v‖^2+‖u-v‖^2 := by
  have h := norm_add_sq_real v (u-v)
  rw [horth,show v+(u-v)=u by abel] at h
  linarith

/-- The energy normalizer is exact in every dimension. -/
theorem GaussianEnergyModel.normalizer (u : H) :
    normalizer μ (G.score u)=exp (‖u‖^2/2) :=
  gaussian_normalizer _ _ (G.gaussian_law u)

theorem GaussianEnergyModel.likelihood (u : H) (ω : Ω) :
    likelihood μ (G.score u) ω=exp (G.score u ω-‖u‖^2/2) :=
  gaussian_likelihood _ _ (G.gaussian_law u) ω

/-- Borrow the resolved likelihood and repay the orthogonal Gaussian factor.
The energy normalization splits exactly along with the linear score. -/
theorem GaussianEnergyModel.orthogonal_likelihood_repayment (u v : H)
    (horth : inner ℝ v (u-v)=0) (ω : Ω) :
    LeCamLikelihood.likelihood μ (G.score u) ω=
      LeCamLikelihood.likelihood μ (G.score v) ω*
      LeCamLikelihood.likelihood μ (G.score (u-v)) ω := by
  rw [G.likelihood,G.likelihood,G.likelihood,← exp_add,dirichlet_energy_repayment u v horth]
  simp only [map_sub,Pi.sub_apply]
  congr 1
  ring

/-- The entire random score error is exactly the deterministic residual energy. -/
theorem GaussianEnergyModel.score_error (u v : H) :
    Integrable (fun ω => (G.score u ω-G.score v ω)^2) μ ∧
    (∫ ω,(G.score u ω-G.score v ω)^2 ∂μ)=‖u-v‖^2 := by
  simpa only [map_sub,Pi.sub_apply] using
    gaussian_score_square μ (G.score (u-v)) _ (G.gaussian_law (u-v))

/-- Exact Gaussian Hellinger affinity, written directly as the integral of
the product of the two square-root likelihoods. -/
theorem GaussianEnergyModel.affinity (u v : H) :
    (∫ ω,exp ((G.score u ω-‖u‖^2/2)/2)*
      exp ((G.score v ω-‖v‖^2/2)/2) ∂μ)=exp (-‖u-v‖^2/8) := by
  have hp (ω : Ω) : exp ((G.score u ω-‖u‖^2/2)/2)*
      exp ((G.score v ω-‖v‖^2/2)/2)=
      exp (G.score (((1:ℝ)/2) • (u+v)) ω)*exp (-(‖u‖^2+‖v‖^2)/4) := by
    rw [← exp_add,← exp_add]
    congr 1
    simp only [map_smul,map_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  simp_rw [hp]
  rw [integral_mul_const]
  change LeCamLikelihood.normalizer μ (G.score (((1:ℝ)/2) • (u+v)))*_= _
  rw [G.normalizer,← exp_add,norm_smul,Real.norm_eq_abs]
  norm_num only [abs_div,abs_one,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  congr 1
  have he := parallelogram_law_with_norm ℝ u v
  nlinarith

variable [IsProbabilityMeasure μ]

/-- An energy residual bound yields a likelihood bound, without a path model. -/
theorem GaussianEnergyModel.likelihoodError_le (u v : H) (V r : ℝ)
    (hu : ‖u‖^2≤V) (hv : ‖v‖^2≤V) (hr : 0<r) (hres : ‖u-v‖^2≤r^2) :
    likelihoodError μ (G.score u) (G.score v)≤2*exp V*r := by
  obtain ⟨hi,he⟩ := G.score_error u v
  exact likelihoodError_le_against_gaussian _ _ _ V r (G.gaussian_law v) hv
    (centeredExpScore_of_gaussianLaw _ _ V (G.gaussian_law u) hu) hr hi (he.trans_le hres)

variable {Y Θ : Type*} [MeasurableSpace Y] [StandardBorelSpace Ω] [Nonempty Ω]

/-- Energy approximation of deterministic shifts supplies both randomizations.
Only the projected score needs to factor through the observation. -/
theorem GaussianEnergyModel.energy_randomizations
    (stat : Ω → Y) (hstat : Measurable stat) (u v : Θ → H) (T : Θ → Y → ℝ)
    (hT : ∀ θ,Measurable (T θ)) (hfactor : ∀ θ,G.score (v θ)=T θ ∘ stat)
    (V r : ℝ) (hr : 0<r) (hu : ∀ θ,‖u θ‖^2≤V) (hv : ∀ θ,‖v θ‖^2≤V)
    (hres : ∀ θ,‖u θ-v θ‖^2≤r^2) :
    (∀ θ,EventError ((likelihoodMeasure μ (G.score (u θ))).map stat)
      (likelihoodMeasure (μ.map stat) (T θ)) (2*exp V*r)) ∧
    (∀ θ,EventError ((likelihoodMeasure (μ.map stat) (T θ)).bind (referenceReconstruction μ stat))
      (likelihoodMeasure μ (G.score (u θ))) (2*exp V*r)) := by
  have he θ := (likelihood_event_error μ
    (centeredExpScore_of_gaussianLaw _ _ V (G.gaussian_law (u θ)) (hu θ))
    (centeredExpScore_of_gaussianLaw _ _ V (G.gaussian_law (v θ)) (hv θ))).mono
    (G.likelihoodError_le (u θ) (v θ) V r (hu θ) (hv θ) hr (hres θ))
  constructor
  · intro θ
    have hh := (he θ).map stat hstat
    rw [hfactor θ,likelihoodMeasure_statistic μ stat hstat (T θ) (hT θ)] at hh
    exact hh
  · intro θ
    rw [referenceReconstruction_likelihood μ stat hstat (T θ) (hT θ),← hfactor θ]
    exact (he θ).symm

/-- The limit is controlled by a uniform deterministic energy tail. No
convergence theorem for random sample paths is used. -/
theorem GaussianEnergyModel.uniform_energy_equivalence
    (stat : ℕ → Ω → Y) (hstat : ∀ n,Measurable (stat n))
    (u : Θ → H) (v : ℕ → Θ → H) (T : ℕ → Θ → Y → ℝ)
    (hT : ∀ n θ,Measurable (T n θ)) (hfactor : ∀ n θ,G.score (v n θ)=T n θ ∘ stat n)
    (V : ℝ) (r : ℕ → ℝ) (hr : ∀ n,0<r n)
    (hu : ∀ θ,‖u θ‖^2≤V) (hv : ∀ n θ,‖v n θ‖^2≤V)
    (hres : ∀ n θ,‖u θ-v n θ‖^2≤(r n)^2) (hlim : Tendsto r atTop (𝓝 0)) :
    ∀ ε : ℝ,0<ε → ∃ N : ℕ,∀ n≥N,
      (∀ θ,EventError ((likelihoodMeasure μ (G.score (u θ))).map (stat n))
        (likelihoodMeasure (μ.map (stat n)) (T n θ)) ε) ∧
      (∀ θ,EventError ((likelihoodMeasure (μ.map (stat n)) (T n θ)).bind
        (referenceReconstruction μ (stat n))) (likelihoodMeasure μ (G.score (u θ))) ε) := by
  have hl : Tendsto (fun n => 2*exp V*r n) atTop (𝓝 0) := by
    simpa using hlim.const_mul (2*exp V)
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp hl).2 ε hε)
  refine ⟨N,fun n hn => ?_⟩
  have h := G.energy_randomizations (stat n) (hstat n) u (v n) (T n) (hT n)
    (hfactor n) V (r n) (hr n) hu (hv n) (hres n)
  exact ⟨fun θ => (h.1 θ).mono (hN n hn).le,fun θ => (h.2 θ).mono (hN n hn).le⟩

/- A concrete coordinate example. The general model permits arbitrary energy
spaces; this construction checks that its Gaussian-law interface is inhabited. -/
def realGaussianEnergyModel : GaussianEnergyModel ℝ (gaussianReal 0 1) where
  score :=
    { toFun := fun u ω => u*ω
      map_add' := by intro u v; funext ω; simp [add_mul]
      map_smul' := by intro a u; funext ω; simp; ring }
  gaussian_law u := by
    simpa [Real.norm_eq_abs,sq_abs] using
      (gaussianReal_map_const_mul (μ := 0) (v := 1) u)

end
end OptimalQuadrature.LeCamLikelihood

import OptimalQuadrature.LeCamDirichletEnergy
import OptimalQuadrature.LeCamSpectralEnergy

/-! A dimension-free statistical error bound from residual Dirichlet energy.
The exact affinity removes the exponential dependence on the parameter radius. -/
namespace OptimalQuadrature.LeCamLikelihood
open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal ENNReal Topology
noncomputable section
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def GaussianEnergyModel.rootLikelihood (G : GaussianEnergyModel H μ) (u : H) (ω : Ω) : ℝ :=
  exp ((G.score u ω-‖u‖^2/2)/2)

variable (G : GaussianEnergyModel H μ)

omit [IsProbabilityMeasure μ] in
theorem GaussianEnergyModel.rootLikelihood_sq (u : H) (ω : Ω) :
    (G.rootLikelihood u ω)^2=LeCamLikelihood.likelihood μ (G.score u) ω := by
  rw [G.likelihood]
  unfold GaussianEnergyModel.rootLikelihood
  rw [exp_sq]
  congr 1
  ring

omit [IsProbabilityMeasure μ] in
theorem GaussianEnergyModel.rootLikelihood_product (u v : H) (ω : Ω) :
    G.rootLikelihood u ω*G.rootLikelihood v ω=
      exp (G.score (((1:ℝ)/2) • (u+v)) ω)*exp (-(‖u‖^2+‖v‖^2)/4) := by
  unfold GaussianEnergyModel.rootLikelihood
  rw [← exp_add,← exp_add]
  congr 1
  simp only [map_smul,map_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem GaussianEnergyModel.rootLikelihood_square_integrable (u : H) :
    Integrable (fun ω => (G.rootLikelihood u ω)^2) μ := by
  simp_rw [G.rootLikelihood_sq]
  exact (centeredExpScore_of_gaussianLaw _ _ _ (G.gaussian_law u) le_rfl).likelihood_integrable

theorem GaussianEnergyModel.rootLikelihood_square_integral (u : H) :
    (∫ ω,(G.rootLikelihood u ω)^2 ∂μ)=1 := by
  simp_rw [G.rootLikelihood_sq]
  exact (centeredExpScore_of_gaussianLaw _ _ _ (G.gaussian_law u) le_rfl).likelihood_total

theorem GaussianEnergyModel.rootLikelihood_product_integrable (u v : H) :
    Integrable (fun ω => G.rootLikelihood u ω*G.rootLikelihood v ω) μ := by
  simp_rw [G.rootLikelihood_product]
  exact (centeredExpScore_of_gaussianLaw _ _ _
    (G.gaussian_law (((1:ℝ)/2) • (u+v))) le_rfl).integrable_exp.mul_const _

/-- Integral of the squared difference of the square-root likelihoods. -/
theorem GaussianEnergyModel.rootLikelihood_difference (u v : H) :
    Integrable (fun ω => (G.rootLikelihood u ω-G.rootLikelihood v ω)^2) μ ∧
    (∫ ω,(G.rootLikelihood u ω-G.rootLikelihood v ω)^2 ∂μ)=
      2-2*exp (-‖u-v‖^2/8) := by
  have he : (fun ω => (G.rootLikelihood u ω-G.rootLikelihood v ω)^2)=
      (fun ω => (G.rootLikelihood u ω)^2+(G.rootLikelihood v ω)^2-
        2*(G.rootLikelihood u ω*G.rootLikelihood v ω)) := by funext ω; ring
  rw [he]
  have ha := G.rootLikelihood_square_integrable u
  have hb := G.rootLikelihood_square_integrable v
  have hc := G.rootLikelihood_product_integrable u v
  have hab : Integrable (fun ω => (G.rootLikelihood u ω)^2+(G.rootLikelihood v ω)^2) μ := ha.add hb
  refine ⟨hab.sub (hc.const_mul 2),?_⟩
  rw [integral_sub hab (hc.const_mul 2),integral_add ha hb,integral_const_mul,
    G.rootLikelihood_square_integral,G.rootLikelihood_square_integral]
  change 1+1-2*(∫ ω,exp ((G.score u ω-‖u‖^2/2)/2)*
    exp ((G.score v ω-‖v‖^2/2)/2) ∂μ)=_
  rw [G.affinity]
  ring

theorem GaussianEnergyModel.rootLikelihood_sum (u v : H) :
    Integrable (fun ω => (G.rootLikelihood u ω+G.rootLikelihood v ω)^2) μ ∧
    (∫ ω,(G.rootLikelihood u ω+G.rootLikelihood v ω)^2 ∂μ)=
      2+2*exp (-‖u-v‖^2/8) := by
  have he : (fun ω => (G.rootLikelihood u ω+G.rootLikelihood v ω)^2)=
      (fun ω => (G.rootLikelihood u ω)^2+(G.rootLikelihood v ω)^2+
        2*(G.rootLikelihood u ω*G.rootLikelihood v ω)) := by funext ω; ring
  rw [he]
  have ha := G.rootLikelihood_square_integrable u
  have hb := G.rootLikelihood_square_integrable v
  have hc := G.rootLikelihood_product_integrable u v
  have hab : Integrable (fun ω => (G.rootLikelihood u ω)^2+(G.rootLikelihood v ω)^2) μ := ha.add hb
  refine ⟨hab.add (hc.const_mul 2),?_⟩
  rw [integral_add hab (hc.const_mul 2),integral_add ha hb,integral_const_mul,
    G.rootLikelihood_square_integral,G.rootLikelihood_square_integral]
  change 1+1+2*(∫ ω,exp ((G.score u ω-‖u‖^2/2)/2)*
    exp ((G.score v ω-‖v‖^2/2)/2) ∂μ)=_
  rw [G.affinity]
  ring

/-- A direct energy estimate: TV is at most half the energy norm of the
residual. There is no bound on the total energy or the dimension. -/
theorem GaussianEnergyModel.likelihoodError_le_energy_radius (u v : H) (r : ℝ)
    (hr : 0<r) (hres : ‖u-v‖^2≤r^2) :
    likelihoodError μ (G.score u) (G.score v)≤r/2 := by
  let c := r/4
  have hc : 0<c := by dsimp [c]; positivity
  obtain ⟨hdi,hde⟩ := G.rootLikelihood_difference u v
  obtain ⟨hsi,hse⟩ := G.rootLikelihood_sum u v
  have hiu := (centeredExpScore_of_gaussianLaw _ _ _ (G.gaussian_law u) le_rfl).likelihood_integrable
  have hiv := (centeredExpScore_of_gaussianLaw _ _ _ (G.gaussian_law v) le_rfl).likelihood_integrable
  have hpoint (ω : Ω) : |LeCamLikelihood.likelihood μ (G.score u) ω-LeCamLikelihood.likelihood μ (G.score v) ω|≤
      (G.rootLikelihood u ω-G.rootLikelihood v ω)^2/(2*c)+
      c/2*(G.rootLikelihood u ω+G.rootLikelihood v ω)^2 := by
    rw [← G.rootLikelihood_sq,← G.rootLikelihood_sq]
    have hsq := sq_nonneg (|G.rootLikelihood u ω-G.rootLikelihood v ω|-
      c*|G.rootLikelihood u ω+G.rootLikelihood v ω|)
    have hab : |(G.rootLikelihood u ω)^2-(G.rootLikelihood v ω)^2|=
      |G.rootLikelihood u ω-G.rootLikelihood v ω| *|G.rootLikelihood u ω+G.rootLikelihood v ω| := by
      rw [← abs_mul]
      congr 1
      ring
    rw [hab]
    have hh : (|G.rootLikelihood u ω-G.rootLikelihood v ω| *
        |G.rootLikelihood u ω+G.rootLikelihood v ω|)*(2*c)≤
        (G.rootLikelihood u ω-G.rootLikelihood v ω)^2+
        c^2*(G.rootLikelihood u ω+G.rootLikelihood v ω)^2 := by
      nlinarith [sq_abs (G.rootLikelihood u ω-G.rootLikelihood v ω),
        sq_abs (G.rootLikelihood u ω+G.rootLikelihood v ω)]
    have hh' := (le_div_iff₀ (show 0<2*c by positivity)).mpr hh
    convert hh' using 1
    field_simp
  have hb := integral_mono (hiu.sub hiv).abs
    ((hdi.div_const (2*c)).add (hsi.const_mul (c/2))) hpoint
  simp only [Pi.add_apply,Pi.sub_apply] at hb
  rw [integral_add (hdi.div_const (2*c)) (hsi.const_mul (c/2)),integral_div,
    integral_const_mul,hde,hse] at hb
  have hA : exp (-‖u-v‖^2/8)≤1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖u-v‖])
  have hB : 2-2*exp (-‖u-v‖^2/8)≤r^2/4 := by
    have := add_one_le_exp (-‖u-v‖^2/8)
    linarith
  have hb' := hb.trans (add_le_add
    (div_le_div_of_nonneg_right hB (by positivity))
    (mul_le_mul_of_nonneg_left (show 2+2*exp (-‖u-v‖^2/8)≤4 by linarith) (by positivity)))
  have he : r^2/4/(2*c)+c/2*4=r := by dsimp [c]; field_simp; ring
  rw [he] at hb'
  exact div_le_div_of_nonneg_right hb' (by norm_num)

/-- Residual energy controls every measurable event. -/
theorem GaussianEnergyModel.energy_event_error (u v : H) (r : ℝ)
    (hr : 0<r) (hres : ‖u-v‖^2≤r^2) :
    EventError (likelihoodMeasure μ (G.score u)) (likelihoodMeasure μ (G.score v)) (r/2) := by
  have hu := centeredExpScore_of_gaussianLaw _ _ _ (G.gaussian_law u) (le_max_left (‖u‖^2) (‖v‖^2))
  have hv := centeredExpScore_of_gaussianLaw _ _ _ (G.gaussian_law v) (le_max_right (‖u‖^2) (‖v‖^2))
  exact (likelihood_event_error μ hu hv).mono (G.likelihoodError_le_energy_radius u v r hr hres)

variable {Y Θ : Type*} [MeasurableSpace Y] [StandardBorelSpace Ω] [Nonempty Ω]

/-- Both statistical directions cost at most half the residual energy radius.
There is no assumption on the total energies of the parameter shifts. -/
theorem GaussianEnergyModel.energy_randomizations_of_affinity
    (stat : Ω → Y) (hstat : Measurable stat) (u v : Θ → H) (T : Θ → Y → ℝ)
    (hT : ∀ θ,Measurable (T θ)) (hfactor : ∀ θ,G.score (v θ)=T θ ∘ stat)
    (r : ℝ) (hr : 0<r) (hres : ∀ θ,‖u θ-v θ‖^2≤r^2) :
    (∀ θ,EventError ((likelihoodMeasure μ (G.score (u θ))).map stat)
      (likelihoodMeasure (μ.map stat) (T θ)) (r/2)) ∧
    (∀ θ,EventError ((likelihoodMeasure (μ.map stat) (T θ)).bind (referenceReconstruction μ stat))
      (likelihoodMeasure μ (G.score (u θ))) (r/2)) := by
  have he θ := G.energy_event_error (u θ) (v θ) r hr (hres θ)
  constructor
  · intro θ
    have hh := (he θ).map stat hstat
    rw [hfactor θ,likelihoodMeasure_statistic μ stat hstat (T θ) (hT θ)] at hh
    exact hh
  · intro θ
    rw [referenceReconstruction_likelihood μ stat hstat (T θ) (hT θ),← hfactor θ]
    exact (he θ).symm

/-- Uniform energy approximation alone suffices for the Gaussian statistical
limit; the observation space need not consist of continuous paths. -/
theorem GaussianEnergyModel.uniform_energy_equivalence_of_affinity
    (stat : ℕ → Ω → Y) (hstat : ∀ n,Measurable (stat n))
    (u : Θ → H) (v : ℕ → Θ → H) (T : ℕ → Θ → Y → ℝ)
    (hT : ∀ n θ,Measurable (T n θ)) (hfactor : ∀ n θ,G.score (v n θ)=T n θ ∘ stat n)
    (r : ℕ → ℝ) (hr : ∀ n,0<r n)
    (hres : ∀ n θ,‖u θ-v n θ‖^2≤(r n)^2) (hlim : Tendsto r atTop (𝓝 0)) :
    ∀ ε : ℝ,0<ε → ∃ N : ℕ,∀ n≥N,
      (∀ θ,EventError ((likelihoodMeasure μ (G.score (u θ))).map (stat n))
        (likelihoodMeasure (μ.map (stat n)) (T n θ)) ε) ∧
      (∀ θ,EventError ((likelihoodMeasure (μ.map (stat n)) (T n θ)).bind
        (referenceReconstruction μ (stat n))) (likelihoodMeasure μ (G.score (u θ))) ε) := by
  have hl : Tendsto (fun n => r n/2) atTop (𝓝 0) := by simpa using hlim.div_const 2
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp hl).2 ε hε)
  refine ⟨N,fun n hn => ?_⟩
  have h := G.energy_randomizations_of_affinity (stat n) (hstat n) u (v n) (T n) (hT n)
    (hfactor n) (r n) (hr n) (hres n)
  exact ⟨fun θ => (h.1 θ).mono (hN n hn).le,fun θ => (h.2 θ).mono (hN n hn).le⟩

/-- For the selected Lipschitz class, an energy realization of the coefficient
residual gives `R/(2m)` in both directions. The energy identification and the
observable-score factorization are explicit model inputs. -/
theorem GaussianEnergyModel.lipschitz_energy_randomizations (R : ℝ) (hR : 0<R)
    (m : ℕ) (hm : 0<m) (stat : Ω → Y) (hstat : Measurable stat)
    (u v : LipschitzScoreBall R → H) (T : LipschitzScoreBall R → Y → ℝ)
    (hT : ∀ g,Measurable (T g)) (hfactor : ∀ g,G.score (v g)=T g ∘ stat)
    (henergy : ∀ g,‖u g-v g‖^2≤
      ∫ t in Set.Icc (0:ℝ) 1,(g.score t-g.score (gridPoint m t))^2) :
    (∀ g,EventError ((likelihoodMeasure μ (G.score (u g))).map stat)
      (likelihoodMeasure (μ.map stat) (T g)) (R/(2*(m:ℝ)))) ∧
    (∀ g,EventError ((likelihoodMeasure (μ.map stat) (T g)).bind (referenceReconstruction μ stat))
      (likelihoodMeasure μ (G.score (u g))) (R/(2*(m:ℝ)))) := by
  have h := G.energy_randomizations_of_affinity stat hstat u v T hT hfactor
    (R/(m:ℝ)) (div_pos hR (by exact_mod_cast hm))
    (fun g => (henergy g).trans (g.dirichletResidual_le hR.le m hm))
  simpa only [div_div,mul_comm (m:ℝ) 2] using h

end
end OptimalQuadrature.LeCamLikelihood

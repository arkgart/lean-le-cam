import OptimalQuadrature.LeCamGaussianTailTransfer
import OptimalQuadrature.LeCamJitterDensity

/-! Global error assembly for the explicit centered jitter density. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section
variable {m : ℕ} {X : Type*} [Fintype X]

theorem jitterDensity_measurable (e : X → (Fin m → ℤ)) (P : FiniteLeCam.Law X) :
    Measurable (jitterDensity e P) := by
  unfold jitterDensity
  exact Finset.measurable_sum _ (fun x _ => measurable_const.indicator (measurableSet_latticeCell _))

theorem jitterDensity_ne_top (e : X → (Fin m → ℤ)) (P : FiniteLeCam.Law X) (y : Fin m → ℝ) :
    jitterDensity e P y≠⊤ := by
  unfold jitterDensity
  apply ENNReal.sum_ne_top.mpr
  intro x _
  by_cases hy : y∈latticeCell (e x) <;> simp [hy]

variable [MeasurableSpace X] [MeasurableSingletonClass X]

theorem jitterDensity_normalization (e : X → (Fin m → ℤ)) (P : FiniteLeCam.Law X) :
    ∫⁻ y,jitterDensity e P y=1 := by
  have h : ((lawMeasure P).bind (encodedJitter e)) univ=1 := by
    rw [Measure.bind_apply MeasurableSet.univ (Kernel.measurable _).aemeasurable]
    simp
  rw [jitter_law_withDensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  exact h

/-- Density in count-displacement coordinates; `c` is the known centering vector. -/
def centeredJitterDensity (e : X → (Fin m → ℤ)) (P : FiniteLeCam.Law X)
    (c : Fin m → ℝ) (x : Fin m → ℝ) : ℝ := (jitterDensity e P (x+c)).toReal

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem centeredJitterDensity_measurable (e : X → (Fin m → ℤ)) (P : FiniteLeCam.Law X)
    (c : Fin m → ℝ) : Measurable (centeredJitterDensity e P c) :=
  ENNReal.measurable_toReal.comp ((jitterDensity_measurable e P).comp (by fun_prop))

theorem centeredJitterDensity_lintegral (e : X → (Fin m → ℤ)) (P : FiniteLeCam.Law X)
    (c : Fin m → ℝ) : ∫⁻ x,ENNReal.ofReal (centeredJitterDensity e P c x)=1 := by
  unfold centeredJitterDensity
  simp_rw [ENNReal.ofReal_toReal (jitterDensity_ne_top e P _)]
  rw [(measurePreserving_add_right volume c).lintegral_comp (jitterDensity_measurable e P)]
  exact jitterDensity_normalization e P

theorem centeredJitterDensity_integrable (e : X → (Fin m → ℤ)) (P : FiniteLeCam.Law X)
    (c : Fin m → ℝ) : Integrable (centeredJitterDensity e P c) := by
  refine ⟨(centeredJitterDensity_measurable e P c).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun x => show 0≤centeredJitterDensity e P c x from ENNReal.toReal_nonneg)),
    centeredJitterDensity_lintegral]
  norm_num

theorem centeredJitterDensity_integral (e : X → (Fin m → ℤ)) (P : FiniteLeCam.Law X)
    (c : Fin m → ℝ) : ∫ x,centeredJitterDensity e P c x=1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun x => show 0≤centeredJitterDensity e P c x from ENNReal.toReal_nonneg))
    (centeredJitterDensity_measurable e P c).aestronglyMeasurable,centeredJitterDensity_lintegral]
  norm_num

/-- Identification with the actual jitter kernel followed by subtraction of the
known mean. -/
theorem centeredJitter_law_withDensity (e : X → (Fin m → ℤ)) (P : FiniteLeCam.Law X)
    (c : Fin m → ℝ) :
    ((lawMeasure P).bind (encodedJitter e)).map (fun y => y-c)=
      volume.withDensity (fun x => ENNReal.ofReal (centeredJitterDensity e P c x)) := by
  rw [jitter_law_withDensity]
  have h := preserving_map_withDensity volume (MeasurableEquiv.subRight c)
    (measurePreserving_sub_right volume c) (jitterDensity e P) (jitterDensity_measurable e P)
  convert h using 1
  congr 1
  funext x
  exact ENNReal.ofReal_toReal (jitterDensity_ne_top e P (x+c))

/-- A certified central estimate for the actual jitter density yields a global
half-L1 estimate and a tail estimate, with no discrete tail assumption. -/
theorem centeredJitter_gaussian_global (e : X → (Fin m → ℤ)) (P : FiniteLeCam.Law X)
    (c : Fin m → ℝ) (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0)
    (R ε : ℝ) (hR : 0<R) (hε : 0≤ε)
    (hlocal : ∀ x,bridgeEnergy v x<R^2 →
      |centeredJitterDensity e P c x/Real.exp (bridgeVarianceLog (fun i => (v i:ℝ)) x)-1|≤ε) :
    (∫ x in {x | R^2≤bridgeEnergy v x},centeredJitterDensity e P c x≤ε+(m:ℝ)/R^2) ∧
    (∫ x,|centeredJitterDensity e P c x-Real.exp (bridgeVarianceLog (fun i => (v i:ℝ)) x)|)/2
      ≤ε+(m:ℝ)/R^2 :=
  gaussian_local_to_global v hv _ (centeredJitterDensity_integrable e P c)
    (fun _ => ENNReal.toReal_nonneg) (centeredJitterDensity_integral e P c) R ε hR hε hlocal

end
end OptimalQuadrature.LeCamBlock

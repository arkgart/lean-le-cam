import OptimalQuadrature.LeCamGaussianBridgeAlgebra
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.Pi

/-! Volume-preserving conservation coordinates and density transport. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
variable {ι : Type*} [Fintype ι]

/-- Replace the last independent coordinate by the total. -/
def totalShear : ((ι → ℝ) × ℝ) ≃ᵐ ((ι → ℝ) × ℝ) where
  toFun z := (z.1,z.2+∑ i,z.1 i)
  invFun z := (z.1,z.2-∑ i,z.1 i)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

/-- Subtract each free block's share of the total. -/
def centerShear (c : ι → ℝ) : ((ι → ℝ) × ℝ) ≃ᵐ ((ι → ℝ) × ℝ) where
  toFun z := (fun i => z.1 i-c i*z.2,z.2)
  invFun z := (fun i => z.1 i+c i*z.2,z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

theorem totalShear_preserving : MeasurePreserving (totalShear (ι := ι))
    ((volume : Measure (ι → ℝ)).prod volume) (volume.prod volume) := by
  change MeasurePreserving (fun z : (ι → ℝ) × ℝ => (z.1,z.2+∑ i,z.1 i)) _ _
  apply (MeasurePreserving.id volume).skew_product (g := fun (x : ι → ℝ) (t : ℝ) => t+∑ i,x i) (by fun_prop)
  exact Filter.Eventually.of_forall (fun x => (measurePreserving_add_right volume (∑ i,x i)).map_eq)

theorem centerShear_preserving (c : ι → ℝ) : MeasurePreserving (centerShear c)
    ((volume : Measure (ι → ℝ)).prod volume) (volume.prod volume) := by
  have hs : MeasurePreserving (fun z : ℝ × (ι → ℝ) => (z.1,fun i => z.2 i-c i*z.1))
      (volume.prod volume) (volume.prod volume) := by
    apply (MeasurePreserving.id volume).skew_product (g := fun (t : ℝ) (x : ι → ℝ) i => x i-c i*t) (by fun_prop)
    exact Filter.Eventually.of_forall (fun t => (measurePreserving_sub_right volume (fun i => c i*t)).map_eq)
  exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ι → ℝ)))).comp
    (hs.comp (Measure.measurePreserving_swap))

def bridgeCoordinates (c : ι → ℝ) := (totalShear (ι := ι)).trans (centerShear c)

theorem bridgeCoordinates_preserving (c : ι → ℝ) : MeasurePreserving (bridgeCoordinates c)
    ((volume : Measure (ι → ℝ)).prod volume) (volume.prod volume) :=
  (centerShear_preserving c).comp totalShear_preserving

/-- A volume-preserving measurable equivalence transports a density by its
inverse. No Jacobian or normalizing constant is left as a hypothesis. -/
theorem preserving_map_withDensity {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (e : α ≃ᵐ α) (he : MeasurePreserving e μ μ)
    (f : α → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity f).map e = μ.withDensity (fun y => f (e.symm y)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs]
  rw [← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs]
  have h := he.lintegral_comp ((hf.comp e.symm.measurable).indicator hs)
  change _ = ∫⁻ x, s.indicator (f ∘ e.symm) x ∂μ
  rw [← h]
  apply lintegral_congr
  intro x
  by_cases hx : e x ∈ s <;> simp [hx]

end
end OptimalQuadrature.LeCamBlock

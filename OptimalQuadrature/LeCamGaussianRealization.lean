import OptimalQuadrature.LeCamGaussianEnergyAffinity
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.InfinitePi

/-! Actual Gaussian reference measures, with no assumed Gaussian score laws. -/
namespace OptimalQuadrature.LeCamLikelihood
open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal BigOperators
noncomputable section

/-- Realize the energy experiment on every finite-dimensional real energy
space by the standard Gaussian measure. -/
def finiteGaussianEnergyModel (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] :
    GaussianEnergyModel H (stdGaussian H) where
  score :=
    { toFun := fun u x => inner ℝ u x
      map_add' := by intro u v; funext x; exact inner_add_left u v x
      map_smul' := by intro a u; funext x; simp [real_inner_smul_left] }
  gaussian_law u := by
    change (stdGaussian H).map (innerSL ℝ u)=_
    rw [IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,
      variance_dual_stdGaussian,innerSL_apply_norm]
    congr 1
    exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _))

/-- An actual Gaussian sequence experiment on all countably many coordinates.
This definition allows every mean sequence; energy assumptions enter comparison
theorems, not the construction of the probability measure. -/
def gaussianSequence (u : ℕ → ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun i => gaussianReal (u i) 1)

instance gaussianSequence_probability (u : ℕ → ℝ) : IsProbabilityMeasure (gaussianSequence u) := by
  unfold gaussianSequence
  infer_instance

theorem gaussianSequence_finite_marginal (u : ℕ → ℝ) (I : Finset ℕ) :
    (gaussianSequence u).map I.restrict=Measure.pi (fun i : I => gaussianReal (u i) 1) :=
  Measure.infinitePi_map_restrict _

theorem gaussianSequence_coordinate_law (u : ℕ → ℝ) (i : ℕ) :
    (gaussianSequence u).map (fun x => x i)=gaussianReal (u i) 1 :=
  Measure.infinitePi_map_eval _ i

theorem gaussianSequence_independent (u : ℕ → ℝ) :
    iIndepFun (fun i (x : ℕ → ℝ) => x i) (gaussianSequence u) :=
  iIndepFun_infinitePi (fun _ => measurable_id)

/-- The infinite target is obtained from the centered reference by coordinate
translation. There is no continuous-path realization hypothesis. -/
theorem gaussianSequence_translation (u : ℕ → ℝ) :
    (gaussianSequence 0).map (fun x i => x i+u i)=gaussianSequence u := by
  unfold gaussianSequence
  rw [Measure.infinitePi_map_pi _ (f := fun i x => x+u i) (fun _ => by fun_prop)]
  congr 1
  funext i
  simpa using (gaussianReal_map_add_const (μ := 0) (v := 1) (u i))

end
end OptimalQuadrature.LeCamLikelihood

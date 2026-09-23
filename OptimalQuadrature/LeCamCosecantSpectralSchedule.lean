import OptimalQuadrature.LeCamDiscreteGaussianAssembly

/-! Borrow higher spectral regularity only on a finite controlled band, then
repay from a single weighted energy bound. No global fourth-order bound is used. -/
namespace OptimalQuadrature.LeCamLikelihood
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology
noncomputable section

/-- Band restriction converts the fourth-order remainder to a second-order
weighted energy budget. -/
theorem cosecant_gaussian_repayment_of_band_energy (I : Finset ℕ) (u ω : ℕ → ℝ)
    (h R : ℝ) (hh : 0<h) (hR : 0<R)
    (hband : ∀ i∈I,|h*ω i|≤1)
    (henergy : ∑ i∈I,(ω i)^2*(u i)^2≤R^2) :
    EventError (gaussianSequence (correctedMean I h ω u))
      (gaussianSequence (truncateMean I u)) (h*R/2) := by
  apply gaussianSequence_eventError _ _ (h*R) (by positivity)
  intro S
  have hb : ∀ i∈S,(correctedMean I h ω u i-truncateMean I u i)^2≤
      if i∈I then h^2*((ω i)^2*(u i)^2) else 0 := by
    intro i _
    by_cases hi : i∈I
    · simp only [correctedMean,truncateMean,if_pos hi]
      have hx := hband i hi
      have hx2 : (h*ω i)^2≤1 := by nlinarith [sq_abs (h*ω i),abs_nonneg (h*ω i)]
      have hx4 : (h*ω i)^4≤(h*ω i)^2 := by nlinarith [sq_nonneg (h*ω i)]
      calc
        _ ≤ (h*ω i)^4*(u i)^2 := inverseSinc_energy_remainder _ _ hx
        _ ≤ (h*ω i)^2*(u i)^2 := mul_le_mul_of_nonneg_right hx4 (sq_nonneg _)
        _ = _ := by ring
    · simp [correctedMean,truncateMean,hi]
  calc
    _ ≤ ∑ i∈S,if i∈I then h^2*((ω i)^2*(u i)^2) else 0 := Finset.sum_le_sum hb
    _ = h^2*(∑ i∈S∩I,(ω i)^2*(u i)^2) := by rw [Finset.sum_ite_mem,Finset.mul_sum]
    _ ≤ h^2*(∑ i∈I,(ω i)^2*(u i)^2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg h)
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun i _ _ => by positivity)
    _ ≤ h^2*R^2 := mul_le_mul_of_nonneg_left henergy (sq_nonneg h)
    _ = _ := by ring

/-- Concrete correction/cutoff schedule. Both repayment and omitted modes
are controlled by the same energy; the bound is independent of dimension. -/
theorem cosecant_spectral_schedule (u : ℕ → ℝ) (R : ℝ) (hR : 0<R)
    (henergy : ∀ S : Finset ℕ,∑ i∈S,((i:ℝ)+1)^2*(u i)^2≤R^2) (N : ℕ) :
    EventError (gaussianSequence (correctedMean (Finset.range N) (1/((N:ℝ)+1))
      (fun i => (i:ℝ)+1) u)) (gaussianSequence u) (R/((N:ℝ)+1)) := by
  have hb : ∀ i∈Finset.range N,|1/((N:ℝ)+1)*((i:ℝ)+1)|≤1 := by
    intro i hi
    rw [abs_of_nonneg (by positivity)]
    have hin : i < N := Finset.mem_range.mp hi
    have hic : (i:ℝ)+1≤(N:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hin.le 1
    have hpos : 0<(N:ℝ)+1 := by positivity
    rw [one_div_mul_eq_div]
    exact (div_le_one hpos).mpr hic
  have hc := cosecant_gaussian_repayment_of_band_energy (Finset.range N) u
    (fun i => (i:ℝ)+1) (1/((N:ℝ)+1)) R (by positivity) hR hb (henergy _)
  have ht := gaussianSequence_spectral_randomizations u R hR henergy N
  rw [gaussianFillKernel_exact] at ht
  convert hc.trans ht using 1
  field_simp
  ring

/-- A finite discrete-to-corrected-Gaussian bound pays only `R/(N+1)` to
reach the actual infinite target under the common weighted energy bound. -/
theorem finite_to_gaussianSequence_cosecant_schedule (N : ℕ)
    (P : Measure (Finset.range N → ℝ)) [IsProbabilityMeasure P]
    (u : ℕ → ℝ) (ε R : ℝ) (hR : 0<R)
    (henergy : ∀ S : Finset ℕ,∑ i∈S,((i:ℝ)+1)^2*(u i)^2≤R^2)
    (hfinite : EventError P (Measure.pi (fun i : Finset.range N =>
      gaussianReal (u i*inverseSinc (((i:ℝ)+1)/((N:ℝ)+1))) 1)) ε) :
    EventError (P.bind (gaussianFillKernel (Finset.range N))) (gaussianSequence u)
      (ε+R/((N:ℝ)+1)) := by
  let v := correctedMean (Finset.range N) (1/((N:ℝ)+1)) (fun i => (i:ℝ)+1) u
  have he : Measure.pi (fun i : Finset.range N => gaussianReal (v i) 1)=
      Measure.pi (fun i : Finset.range N => gaussianReal (u i*inverseSinc (((i:ℝ)+1)/((N:ℝ)+1))) 1) := by
    congr 1
    funext i
    simp only [v,correctedMean,if_pos i.property,one_div_mul_eq_div]
  rw [← he] at hfinite
  have h := gaussianFillKernel_stability (Finset.range N) hfinite
  rw [gaussianFillKernel_exact] at h
  have hv : truncateMean (Finset.range N) v=v := by
    funext i
    by_cases hi : i∈Finset.range N <;> simp [v,truncateMean,correctedMean,hi]
  rw [hv] at h
  exact h.trans (cosecant_spectral_schedule u R hR henergy N)

/-- The actual corrected Gaussian laws converge uniformly over any parameter
class satisfying the common weighted energy bound. -/
theorem cosecant_spectral_uniform_limit {Θ : Type*} (u : Θ → ℕ → ℝ)
    (R : ℝ) (hR : 0<R)
    (henergy : ∀ θ (S : Finset ℕ),∑ i∈S,((i:ℝ)+1)^2*(u θ i)^2≤R^2) :
    ∀ ε : ℝ,0<ε → ∃ N : ℕ,∀ n≥N,∀ θ,
      EventError (gaussianSequence (correctedMean (Finset.range n) (1/((n:ℝ)+1))
        (fun i => (i:ℝ)+1) (u θ))) (gaussianSequence (u θ)) ε := by
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (R/ε)
  refine ⟨N,fun n hn θ => (cosecant_spectral_schedule (u θ) R hR (henergy θ) n).mono ?_⟩
  apply (div_le_iff₀ (show 0<(n:ℝ)+1 by positivity)).mpr
  have hne : (N:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have hRε : R<(N:ℝ)*ε := (div_lt_iff₀ hε).mp hN
  nlinarith

end
end OptimalQuadrature.LeCamLikelihood

import OptimalQuadrature.LeCamGaussianBridgeLaw

/-! Identification of the local-limit profile with the Gaussian bridge measure. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem bridgeVarianceLog_eq_bridgeLogDensity {m : ℕ}
    (n : Fin (m+1) → ℕ) (hn : ∀ i,0<n i) (p q : ℝ) (hp : 0<p) (hq : 0<q)
    (x : Fin m → ℝ) :
    bridgeVarianceLog (fun i => (n i:ℝ)*p*q) x=bridgeLogDensity n p q (zeroSumLift x) := by
  have hn' : ∀ i,0<(n i:ℝ) := fun i => by exact_mod_cast hn i
  have hN : 0<((∑ i,n i:ℕ):ℝ) := by
    exact_mod_cast Finset.sum_pos (fun i _ => hn i) Finset.univ_nonempty
  have hs : varianceTotal (fun i => (n i:ℝ)*p*q)=((∑ i,n i:ℕ):ℝ)*p*q := by
    simp [varianceTotal, ← Finset.sum_mul]
  have hlog : ∀ a : ℝ, 0<a → Real.log (a*p*q)=Real.log a+Real.log p+Real.log q := by
    intro a ha
    rw [Real.log_mul (ne_of_gt (mul_pos ha hp)) (ne_of_gt hq),
      Real.log_mul (ne_of_gt ha) (ne_of_gt hp)]
  unfold bridgeVarianceLog bridgeLogDensity
  rw [hs,hlog _ hN]
  simp_rw [hlog _ (hn' _)]
  have hden : ∀ a d : ℝ,d^2/(2*(a*p*q))=d^2/(2*a*p*q) := by intros; ring
  simp_rw [hden]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

def blockVariances {m : ℕ} (n : Fin (m+1) → ℕ) (p q : ℝ) : Fin (m+1) → ℝ≥0 :=
  fun i => ⟨(n i:ℝ)*max p 0*max q 0, by positivity⟩

theorem blockVariances_coe {m : ℕ} (n : Fin (m+1) → ℕ) (p q : ℝ)
    (hp : 0≤p) (hq : 0≤q) :
    (fun i => (blockVariances n p q i:ℝ))=fun i => (n i:ℝ)*p*q := by
  funext i
  simp only [blockVariances,max_eq_left hp,max_eq_left hq]
  rfl

theorem blockVariances_ne_zero {m : ℕ} (n : Fin (m+1) → ℕ) (hn : ∀ i,0<n i)
    (p q : ℝ) (hp : 0<p) (hq : 0<q) : ∀ i,blockVariances n p q i≠0 := by
  intro i
  apply NNReal.coe_ne_zero.mp
  have h := congrFun (blockVariances_coe n p q hp.le hq.le) i
  rw [h]
  exact ne_of_gt (mul_pos (mul_pos (by exact_mod_cast hn i) hp) hq)

/-- The same Gaussian density that occurs in the conditioned local-limit bound. -/
theorem blockGaussian_withDensity {m : ℕ} (n : Fin (m+1) → ℕ) (hn : ∀ i,0<n i)
    (p q : ℝ) (hp : 0<p) (hq : 0<q) :
    bridgeGaussianMeasure (blockVariances n p q)=
      (volume : Measure (Fin m → ℝ)).withDensity
        (fun x => ENNReal.ofReal (Real.exp (bridgeLogDensity n p q (zeroSumLift x)))) := by
  rw [bridgeGaussianMeasure_withDensity _ (blockVariances_ne_zero n hn p q hp hq),
    blockVariances_coe n p q hp.le hq.le]
  simp_rw [bridgeVarianceLog_eq_bridgeLogDensity n hn p q hp hq]

theorem blockGaussian_normalization {m : ℕ} (n : Fin (m+1) → ℕ) (hn : ∀ i,0<n i)
    (p q : ℝ) (hp : 0<p) (hq : 0<q) :
    ∫⁻ x : Fin m → ℝ, ENNReal.ofReal (Real.exp (bridgeLogDensity n p q (zeroSumLift x)))=1 := by
  have h := bridgeGaussian_normalization _ (blockVariances_ne_zero n hn p q hp hq)
  rw [blockVariances_coe n p q hp.le hq.le] at h
  simpa only [bridgeVarianceLog_eq_bridgeLogDensity n hn p q hp hq] using h

end
end OptimalQuadrature.LeCamBlock

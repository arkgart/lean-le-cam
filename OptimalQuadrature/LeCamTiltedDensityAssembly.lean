import OptimalQuadrature.LeCamGaussianTailTransfer

/-! Global normalization and half-L1 assembly for unnormalized tilted densities. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory Set Real
noncomputable section

theorem normalized_halfL1_le_unnormalized_div {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g : α → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : ∀ x,0≤f x) (hZ : 0<∫ x,f x ∂μ) (hW : 0<∫ x,g x ∂μ) :
    (∫ x,|f x/(∫ y,f y ∂μ)-g x/(∫ y,g y ∂μ)| ∂μ)/2≤(∫ x,|f x-g x| ∂μ)/(∫ x,g x ∂μ) := by
  let Z := ∫ x,f x ∂μ
  let W := ∫ x,g x ∂μ
  let d := ∫ x,|f x-g x| ∂μ
  have hZp : 0<Z := hZ
  have hWp : 0<W := by dsimp [W]; linarith
  have hdiff : |W-Z|≤d := by
    dsimp [W,Z,d]
    rw [abs_sub_comm,← integral_sub hf hg]
    exact abs_integral_le_integral_abs
  have he : |1/Z-1/W|=|W-Z|/(Z*W) := by
    rw [show 1/Z-1/W=(W-Z)/(Z*W) by field_simp [hZp.ne',hWp.ne']]
    rw [abs_div,abs_of_pos (mul_pos hZ hWp)]
  have hp : ∀ x,|f x/Z-g x/W|≤f x*|1/Z-1/W|+|f x-g x|/W := by
    intro x
    calc _ = |f x*(1/Z-1/W)+(f x-g x)/W| := by congr 1; ring
         _ ≤ |f x*(1/Z-1/W)|+|(f x-g x)/W| := abs_add_le _ _
         _ = _ := by rw [abs_mul,abs_of_nonneg (hf0 x),abs_div,abs_of_pos hWp]
  have hi2 : Integrable (fun x => |f x-g x|/W) μ := (hf.sub hg).abs.div_const W
  have hi := integral_mono ((hf.div_const Z).sub (hg.div_const W)).abs
    ((hf.mul_const _).add ((hf.sub hg).abs.div_const W)) hp
  simp only [Pi.add_apply,Pi.sub_apply] at hi
  rw [integral_add (hf.mul_const _) hi2,integral_mul_const,integral_div] at hi
  change (∫ x,|f x/Z-g x/W| ∂μ)/2≤d/W
  have hratio : Z*|1/Z-1/W|+d/W=(|W-Z|+d)/W := by rw [he]; field_simp [hZp.ne',hWp.ne']
  change (∫ x,|f x/Z-g x/W| ∂μ)≤Z*|1/Z-1/W|+d/W at hi
  rw [hratio] at hi
  have hbound : (|W-Z|+d)/W≤2*(d/W) := by
    calc _ ≤ (2*d)/W := div_le_div_of_nonneg_right (by linarith) hWp.le
         _ = _ := by ring
  linarith

theorem normalized_halfL1_le_unnormalized {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g : α → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : ∀ x,0≤f x) (hZ : 0<∫ x,f x ∂μ) (hW : 1≤∫ x,g x ∂μ) :
    (∫ x,|f x/(∫ y,f y ∂μ)-g x/(∫ y,g y ∂μ)| ∂μ)/2≤∫ x,|f x-g x| ∂μ := by
  exact (normalized_halfL1_le_unnormalized_div μ f g hf hg hf0 hZ (by linarith)).trans
    (div_le_self (integral_nonneg (fun _ => abs_nonneg _)) hW)

/-- No normalizer approximation is an input: it is proved from the same central
and tail estimates as the normalized density comparison. -/
theorem tilted_density_assembly {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g : α → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : ∀ x,0≤f x) (hg0 : ∀ x,0≤g x)
    (hZ : 0<∫ x,f x ∂μ) (hW : 1≤∫ x,g x ∂μ)
    (s : Set α) (hs : MeasurableSet s) (ε M A B : ℝ) (hε : 0≤ε)
    (hM : ∫ x,g x ∂μ≤M) (hlocal : ∀ x∈s,|f x-g x|≤ε*g x)
    (htf : ∫ x in sᶜ,f x ∂μ≤A) (htg : ∫ x in sᶜ,g x ∂μ≤B) :
    |(∫ x,f x ∂μ)-(∫ x,g x ∂μ)|≤ε*M+A+B ∧
    (∫ x,|f x/(∫ y,f y ∂μ)-g x/(∫ y,g y ∂μ)| ∂μ)/2≤ε*M+A+B := by
  have hd : Integrable (fun x => |f x-g x|) μ := (hf.sub hg).abs
  have hc : ∫ x in s,|f x-g x| ∂μ≤ε*M := by
    calc _ ≤ ∫ x in s,ε*g x ∂μ := setIntegral_mono_on hd.integrableOn (hg.const_mul ε).integrableOn hs hlocal
         _ = ε*(∫ x in s,g x ∂μ) := integral_const_mul _ _
         _ ≤ ε*M := mul_le_mul_of_nonneg_left
           ((integral_mono_measure μ.restrict_le_self (Filter.Eventually.of_forall hg0) hg).trans hM) hε
  have ht : ∫ x in sᶜ,|f x-g x| ∂μ≤A+B := by
    calc _ ≤ ∫ x in sᶜ,f x+g x ∂μ := setIntegral_mono_on hd.integrableOn (hf.add hg).integrableOn hs.compl
           (fun x _ => (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hf0 x),abs_of_nonneg (hg0 x)]))
         _ ≤ _ := by rw [integral_add hf.integrableOn hg.integrableOn]; exact add_le_add htf htg
  have hsum := integral_add_compl hs hd
  have hglobal : ∫ x,|f x-g x| ∂μ≤ε*M+A+B := by linarith
  constructor
  · rw [← integral_sub hf hg]
    exact abs_integral_le_integral_abs.trans hglobal
  · exact (normalized_halfL1_le_unnormalized μ f g hf hg hf0 hZ hW).trans hglobal

/-- Central relative error survives normalization without a moment multiplier.
The two tail budgets are repaid in units of the reference normalizer. -/
theorem tilted_density_assembly_relative {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g : α → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : ∀ x,0≤f x) (hg0 : ∀ x,0≤g x)
    (hZ : 0<∫ x,f x ∂μ) (hW : 0<∫ x,g x ∂μ)
    (s : Set α) (hs : MeasurableSet s) (ε A B : ℝ) (hε : 0≤ε)
    (hlocal : ∀ x∈s,|f x-g x|≤ε*g x)
    (htf : ∫ x in sᶜ,f x ∂μ≤A) (htg : ∫ x in sᶜ,g x ∂μ≤B) :
    (∫ x,|f x/(∫ y,f y ∂μ)-g x/(∫ y,g y ∂μ)| ∂μ)/2
      ≤ε+(A+B)/(∫ x,g x ∂μ) := by
  have hd : Integrable (fun x => |f x-g x|) μ := (hf.sub hg).abs
  have hc : ∫ x in s,|f x-g x| ∂μ≤ε*(∫ x,g x ∂μ) := by
    calc _ ≤ ∫ x in s,ε*g x ∂μ := setIntegral_mono_on hd.integrableOn (hg.const_mul ε).integrableOn hs hlocal
         _ = ε*(∫ x in s,g x ∂μ) := integral_const_mul _ _
         _ ≤ _ := mul_le_mul_of_nonneg_left
           (integral_mono_measure μ.restrict_le_self (Filter.Eventually.of_forall hg0) hg) hε
  have ht : ∫ x in sᶜ,|f x-g x| ∂μ≤A+B := by
    calc _ ≤ ∫ x in sᶜ,f x+g x ∂μ := setIntegral_mono_on hd.integrableOn (hf.add hg).integrableOn hs.compl
           (fun x _ => (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hf0 x),abs_of_nonneg (hg0 x)]))
         _ ≤ _ := by rw [integral_add hf.integrableOn hg.integrableOn]; exact add_le_add htf htg
  have hsum := integral_add_compl hs hd
  calc
    _ ≤ (∫ x,|f x-g x| ∂μ)/(∫ x,g x ∂μ) :=
      normalized_halfL1_le_unnormalized_div μ f g hf hg hf0 hZ hW
    _ ≤ (ε*(∫ x,g x ∂μ)+(A+B))/(∫ x,g x ∂μ) :=
      div_le_div_of_nonneg_right (by linarith) hW.le
    _ = _ := by field_simp

end
end OptimalQuadrature.LeCamBlock

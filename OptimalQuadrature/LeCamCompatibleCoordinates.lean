import OptimalQuadrature.LeCamDyadicCoordinates

/-! A single infinite coordinate system assembled from coherent dyadic prefixes.
Finite energy ledgers imply uniform omitted energy on every finite index set. -/
namespace OptimalQuadrature.LeCamBlock
open scoped BigOperators
noncomputable section

theorem dyadicDim_ge (j : ℕ) : j+1≤dyadicDim j := by
  induction j with
  | zero => rfl
  | succ j ih => dsimp [dyadicDim]; have := dyadicDim_pos j; omega

theorem dyadicDim_mono : Monotone dyadicDim := by
  apply monotone_nat_of_le_succ
  intro j
  dsimp [dyadicDim]
  omega

structure DyadicCoefficientSystem where
  row : (j : ℕ) → Fin (dyadicDim j) → ℝ
  coherent : ∀ j i,row (j+1) (i.castAdd (dyadicDim j))=row j i

def DyadicCoefficientSystem.coordinate (c : DyadicCoefficientSystem) (i : ℕ) : ℝ :=
  c.row (i+1) ⟨i,by have := dyadicDim_ge (i+1); omega⟩

theorem DyadicCoefficientSystem.extend (c : DyadicCoefficientSystem) (j l : ℕ) (h : j≤l)
    (i : Fin (dyadicDim j)) : c.row l (i.castLE (dyadicDim_mono h))=c.row j i := by
  induction l,h using Nat.le_induction with
  | base => rfl
  | succ l hjl ih =>
    have he : i.castLE (dyadicDim_mono (Nat.le_succ_of_le hjl))=
        (i.castLE (dyadicDim_mono hjl)).castAdd (dyadicDim l) := by ext; rfl
    rw [he,c.coherent,ih]

/-- Every finite row is literally a prefix of the same infinite sequence. -/
theorem DyadicCoefficientSystem.prefix (c : DyadicCoefficientSystem) (j : ℕ) (i : Fin (dyadicDim j)) :
    c.coordinate i=c.row j i := by
  let l := max j (i.val+1)
  have h1 := c.extend j l (le_max_left _ _) i
  have h2 := c.extend (i.val+1) l (le_max_right _ _)
    (⟨i.val,by have := dyadicDim_ge (i.val+1); omega⟩ : Fin (dyadicDim (i.val+1)))
  have he : i.castLE (dyadicDim_mono (le_max_left j (i.val+1)))=
      (⟨i.val,by have := dyadicDim_ge (i.val+1); omega⟩ : Fin (dyadicDim (i.val+1))).castLE
        (dyadicDim_mono (le_max_right j (i.val+1))) := by ext; rfl
  change c.row (i.val+1) _=c.row j i
  exact h2.symm.trans ((congrArg (c.row l) he.symm).trans h1)

def DyadicCoefficientSystem.energy (c : DyadicCoefficientSystem) (j : ℕ) : ℝ :=
  ∑ i,(c.row j i)^2

theorem DyadicCoefficientSystem.energy_range (c : DyadicCoefficientSystem) (j : ℕ) :
    (∑ i∈Finset.range (dyadicDim j),(c.coordinate i)^2)=c.energy j := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [c.prefix,DyadicCoefficientSystem.energy]

theorem DyadicCoefficientSystem.energy_step (c : DyadicCoefficientSystem) (j : ℕ) :
    c.energy (j+1)=c.energy j+∑ i : Fin (dyadicDim j),(c.row (j+1) (i.natAdd (dyadicDim j)))^2 := by
  unfold DyadicCoefficientSystem.energy
  change (∑ i : Fin (dyadicDim j+dyadicDim j),(c.row (j+1) i)^2)=_
  rw [Fin.sum_univ_add]
  simp only [c.coherent]

/-- A decreasing remainder ledger telescopes across any number of refinements. -/
theorem DyadicCoefficientSystem.energy_ledger (c : DyadicCoefficientSystem) (B : ℕ → ℝ)
    (hstep : ∀ j,(∑ i : Fin (dyadicDim j),(c.row (j+1) (i.natAdd (dyadicDim j)))^2)≤B j-B (j+1))
    (j l : ℕ) (hjl : j≤l) : c.energy l≤c.energy j+B j-B l := by
  induction l,hjl using Nat.le_induction with
  | base => linarith
  | succ l hjl ih => rw [c.energy_step]; linarith [hstep l]

/-- The omitted energy is certified for arbitrary finite sets, exactly the
hypothesis needed by the infinite Gaussian comparison theorem. -/
theorem DyadicCoefficientSystem.tail_energy (c : DyadicCoefficientSystem) (B : ℕ → ℝ)
    (hB : ∀ j,0≤B j)
    (hstep : ∀ j,(∑ i : Fin (dyadicDim j),(c.row (j+1) (i.natAdd (dyadicDim j)))^2)≤B j-B (j+1))
    (j : ℕ) (S : Finset ℕ) :
    (∑ i∈S \ Finset.range (dyadicDim j),(c.coordinate i)^2)≤B j := by
  let l := max j (S.sup id+1)
  have hjl : j≤l := le_max_left _ _
  have hsub : S⊆Finset.range (dyadicDim l) := by
    intro i hi
    apply Finset.mem_range.mpr
    have hs : i≤S.sup id := Finset.le_sup (f := id) hi
    have hl : S.sup id+1≤l := le_max_right _ _
    have hd := dyadicDim_ge l
    omega
  have hprefix : Finset.range (dyadicDim j)⊆Finset.range (dyadicDim l) :=
    Finset.range_mono (dyadicDim_mono hjl)
  have he := c.energy_ledger B hstep j l hjl
  have hdiff : S \ Finset.range (dyadicDim j) ⊆ Finset.range (dyadicDim l) \ Finset.range (dyadicDim j) := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_sdiff.mp hi).1, (Finset.mem_sdiff.mp hi).2⟩
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hdiff
    (fun i _ _ => sq_nonneg (c.coordinate i))
  have hid : (∑ i∈Finset.range (dyadicDim l) \ Finset.range (dyadicDim j),(c.coordinate i)^2)=
      c.energy l-c.energy j := by
    have hid := Finset.sum_sdiff hprefix (f := fun i => (c.coordinate i)^2)
    rw [c.energy_range,c.energy_range] at hid
    linarith
  rw [hid] at hs
  linarith [hB l]

end
end OptimalQuadrature.LeCamBlock

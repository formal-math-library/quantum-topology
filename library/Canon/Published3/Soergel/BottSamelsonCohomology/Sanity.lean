import Canon.Lemmas.Soergel.Basic
import Canon.Published3.Soergel.BottSamelsonCohomology

/-!
# Tests for the Hochschild cohomology of the bimodule `B_i`

The family of a class is read off any cocycle. The lowest classes of the Hochschild degrees zero,
one and two are those of the Poincaré series `(1 - Q²)⁻² (1 + Q⁻² A) (Q + Q⁻³ A)` on two strands.
-/

namespace Published3.Soergel.BottSamelsonCohomologySanity

open TensorProduct _root_.Soergel _root_.Soergel.BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {i : Fin (n - 1)}

/-- A cocycle differs from the cochain of the family of its class by a coboundary. -/
theorem exists_koszulD_eq_sub (a j : ℤ)
    (φ : Finset (Fin n) → MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    (hφ : φ ∈ (soergel k n i).hochschildCocycle a j 0) :
    ∃ ψ, (soergel k n i).koszulD ψ = bottSamelsonCochain k n i
      ((bottSamelsonCohomology k n i a j).symm (Submodule.Quotient.mk ⟨φ, hφ⟩)) - φ := by
  obtain ⟨ψ, -, hψ⟩ := (Submodule.Quotient.eq _).mp
    ((bottSamelsonCohomology k n i a j).apply_symm_apply (Submodule.Quotient.mk ⟨φ, hφ⟩))
  exact ⟨ψ, hψ⟩

/-- At a set that contains `x_i` the family of a class is read off a cocycle by the multiplication
`f ⊗ g ↦ f g`. -/
theorem bottSamelsonCohomology_symm_of_mem (a j : ℤ)
    (φ : Finset (Fin n) → MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    (hφ : φ ∈ (soergel k n i).hochschildCocycle a j 0)
    (S : {S : Finset (Fin n) // (S.card : ℤ) = j}) (h : lo n i ∈ S.1) :
    ((bottSamelsonCohomology k n i a j).symm (Submodule.Quotient.mk ⟨φ, hφ⟩) S :
      MvPolynomial (Fin n) k) = mulMap k n i (φ S) := by
  obtain ⟨ψ, hψ⟩ := exists_koszulD_eq_sub a j φ hφ
  set f := (bottSamelsonCohomology k n i a j).symm (Submodule.Quotient.mk ⟨φ, hφ⟩)
  have h1 := (koszulD_soergel_of_mem k n i ψ S.1 h).symm.trans (congrFun hψ S.1)
  rw [Pi.sub_apply, bottSamelsonCochain_of_mem f h] at h1
  have h2 := congrArg (mulMap k n i) h1
  rw [map_zsmul, mulMap_differenceElement_mul, smul_zero, map_sub, mulMap_tmul, mul_one, eq_comm,
    sub_eq_zero, BottSamelsonFamily.value, dif_pos S.2] at h2
  exact h2

/-- At a set `S` that does not contain `x_i` the polynomial that belongs to the class of a cocycle
is determined by its image under the map `R → B_i` with `1 ↦ x_i ⊗ 1 - 1 ⊗ x_(i+1)`: this is the
value of the cocycle at `S` and, if `S` contains `x_(i+1)`, its value at the set with `x_i` in the
place of `x_(i+1)` added to it. -/
theorem unitMap_bottSamelsonCohomology_symm (a j : ℤ)
    (φ : Finset (Fin n) → MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    (hφ : φ ∈ (soergel k n i).hochschildCocycle a j 0)
    (S : {S : Finset (Fin n) // (S.card : ℤ) = j}) (h : lo n i ∉ S.1) :
    unitMap k n i ((bottSamelsonCohomology k n i a j).symm (Submodule.Quotient.mk ⟨φ, hφ⟩) S) =
      φ S + if hi n i ∈ S.1 then φ (insert (lo n i) (S.1.erase (hi n i))) else 0 := by
  obtain ⟨ψ, hψ⟩ := exists_koszulD_eq_sub a j φ hφ
  set f := (bottSamelsonCohomology k n i a j).symm (Submodule.Quotient.mk ⟨φ, hφ⟩)
  have h1 := (congrArg (fun φ => foldedValue k n i φ S.1) hψ).symm.trans
    (foldedValue_koszulD_soergel k n i ψ S.1 h)
  rw [foldedValue_sub, foldedValue_bottSamelsonCochain f h, sub_eq_zero, BottSamelsonFamily.value,
    dif_pos S.2, foldedValue] at h1
  rw [h1]
  split_ifs with hh
  · rw [swapSet_eq_insert n i S.1 h hh]
  · rfl

/-- In Hochschild degree zero there is one copy of the polynomial ring, which starts in degree one
and not in the degree `-1` of `1 ⊗ 1`. -/
theorem finrank_hochschildCohomology_soergel_zero [Nontrivial k] (a : ℤ) :
    Module.finrank k ((soergel k n i).hochschildCohomology a 0 0) =
      Module.finrank k (polyPiece k n (a - 1)) := by
  have h0 := free_polyPiece k n
  have h1 := finite_polyPiece k n
  rw [← (bottSamelsonCohomology k n i a 0).finrank_eq, Module.finrank_pi_fintype,
    ← Finset.sum_subtype {∅} (fun S => by simp)
      fun S => Module.finrank k
        (polyPiece k n (if lo n i ∈ S then a + 2 * 0 + 1 else a + 2 * 0 - 1)),
    Finset.sum_singleton, if_neg (Finset.notMem_empty _), mul_zero, add_zero]

/-- The number of the sets of `j` variables that do not contain a given one. -/
theorem card_filter_notMem (m : Fin n) (j : ℕ) :
    ((Finset.powersetCard j Finset.univ).filter fun S => m ∉ S).card = (n - 1).choose j := by
  have h : (Finset.powersetCard j Finset.univ).filter (fun S => m ∉ S) =
      Finset.powersetCard j (Finset.univ.erase m) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    rw [Finset.subset_erase]
    simp [and_comm]
  rw [h, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ,
    Fintype.card_fin]

/-- The number of the sets of `j + 1` variables that contain a given one. -/
theorem card_filter_mem (m : Fin n) (j : ℕ) :
    ((Finset.powersetCard (j + 1) Finset.univ).filter fun S => m ∈ S).card = (n - 1).choose j := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.powersetCard (j + 1) Finset.univ)
    fun S => m ∈ S
  have hn : n = n - 1 + 1 := by have := m.pos; omega
  rw [card_filter_notMem, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h
  have h2 : n.choose (j + 1) = (n - 1).choose j + (n - 1).choose (j + 1) := by
    conv_lhs => rw [hn]
    exact Nat.choose_succ_succ _ _
  omega

/-- The ranks of the Hochschild cohomology of `B_i` in positive Hochschild degrees: they are the
coefficients of `(1 - Q²)⁻ⁿ (1 + Q⁻² A)ⁿ⁻¹ (Q + Q⁻³ A)`. -/
theorem finrank_hochschildCohomology_soergel [Nontrivial k] (a : ℤ) (j : ℕ) :
    Module.finrank k ((soergel k n i).hochschildCohomology a (j + 1 : ℕ) 0) =
      (n - 1).choose (j + 1) * Module.finrank k (polyPiece k n (a + 2 * (j + 1 : ℕ) - 1)) +
        (n - 1).choose j * Module.finrank k (polyPiece k n (a + 2 * (j + 1 : ℕ) + 1)) := by
  have h0 := free_polyPiece k n
  have h1 := finite_polyPiece k n
  rw [← (bottSamelsonCohomology k n i a (j + 1 : ℕ)).finrank_eq, Module.finrank_pi_fintype,
    ← Finset.sum_subtype (Finset.powersetCard (j + 1) Finset.univ)
      (fun S => by rw [Finset.mem_powersetCard_univ, Nat.cast_inj])
      fun S => Module.finrank k (polyPiece k n (if lo n i ∈ S then a + 2 * (j + 1 : ℕ) + 1
        else a + 2 * (j + 1 : ℕ) - 1))]
  simp only [apply_ite (fun d => Module.finrank k (polyPiece k n d))]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, card_filter_mem, card_filter_notMem,
    smul_eq_mul, smul_eq_mul, add_comm]

end Published3.Soergel.BottSamelsonCohomologySanity

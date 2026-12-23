/-
Tests of the image of a colour under a functor.
-/
import Canon.Lemmas.TensorCat.VecG.External
import Canon.Lemmas.TensorCat.VecG.Pushforward
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Published3.QuantumInvariant.ImageColour
import Canon.QuantumInvariant.Dichromatic

/-!
# Tests for the image of a colour

* A homomorphism of groups adds up the coefficients of the lines that it sends to one line.
* The product with a sum of `n` lines of degree `g` moves the coefficients by `g` and multiplies
  them by `n`.
* The identity functor does not change a colour.
* The image of the Kirby colour is the colour that the dichromatic invariants use.
-/

namespace Published3.ImageColourSanity

universe w v v' u u' u₁ u₂

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG Module groupCohomology

section Lines

variable {k : Type u} [Field k] {H : Type u₁} [Group H] {G : Type u₂} [Group G]
  {ωH : mulCocycles₃ H kˣ} {ωG : mulCocycles₃ G kˣ}

/-- The multiplicity of a line in an object may be computed with the line of its degree. -/
theorem finrank_out_hom {F : VecG k ωH ⥤ VecG k ωG} (g : G) (h : H) :
    finrank k ((simpleClassEquiv k ωG g).out ⟶ F.obj (simpleClassEquiv k ωH h).out) =
      finrank k (single k ωG g ⟶ F.obj (single k ωH h)) :=
  (Linear.homCongr k (nonempty_out_simpleClassEquiv_iso k ωG g).some
    (F.mapIso (nonempty_out_simpleClassEquiv_iso k ωH h).some)).finrank_eq

/-- A homomorphism of groups sends the line of degree `h` to the line of degree `φ h`: the
coefficient of the line of degree `g` in the image is the sum of the coefficients of the lines over
`g`. -/
theorem imageColour_pushforward [Fintype H] [DecidableEq G] (φ : CocycleHom ωH ωG)
    (c : SimpleClass (VecG k ωH) → k) (g : G) :
    imageColour (pushforward φ) c (simpleClassEquiv k ωG g) =
      ∑ h with φ.toMonoidHom h = g, c (simpleClassEquiv k ωH h) := by
  rw [imageColour, ← finsum_comp_equiv (simpleClassEquiv k ωH), finsum_eq_sum_of_fintype,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [finrank_out_hom]
  have h1 : finrank k (single k ωG g ⟶ (pushforward φ).obj (single k ωH h)) =
      if g = φ.toMonoidHom h then 1 else 0 := finrank_single_hom_single g (φ.toMonoidHom h)
  rw [h1]
  by_cases h2 : φ.toMonoidHom h = g
  · simp [h2]
  · rw [if_neg h2, if_neg (Ne.symm h2), Nat.cast_zero, mul_zero]

/-- The multiplicity of a line in the product of a sum of `n` equal lines with a line. -/
theorem finrank_hom_lines_tensor [DecidableEq G] (n : ℕ) (g g' h : G) :
    finrank k (single k ωG g' ⟶ (Obj.of k ωG (Fin n) fun _ => g : VecG k ωG) ⊗ single k ωG h) =
      if g' = g * h then n else 0 := by
  classical
  let Y : VecG k ωG := (Obj.of k ωG (Fin n) fun _ => g : VecG k ωG) ⊗ single k ωG h
  rw [(homEquivFun (single k ωG g') Y).finrank_eq, finrank_fintype_fun_eq_card]
  have key : ∀ p : PUnit × (Fin n × PUnit), (single k ωG g').deg p.1 = Y.deg p.2 ↔ g' = g * h :=
    fun _ => Iff.rfl
  split_ifs with h1
  · refine (Fintype.card_congr (Equiv.subtypeUnivEquiv fun p => (key p).2 h1)).trans ?_
    simp
  · exact Fintype.card_eq_zero_iff.2 ⟨fun p => h1 ((key p.1).1 p.2)⟩

/-- The image of a colour under the product with a sum of `n` lines of degree `g`: the coefficients
move by `g` and are multiplied by `n`. -/
theorem imageColour_tensorLeft [Fintype G] (n : ℕ) (c : SimpleClass (VecG k ωG) → k) (g g' : G) :
    imageColour (tensorLeft (Obj.of k ωG (Fin n) fun _ => g : VecG k ωG)) c
      (simpleClassEquiv k ωG (g * g')) = n * c (simpleClassEquiv k ωG g') := by
  classical
  rw [imageColour, ← finsum_comp_equiv (simpleClassEquiv k ωG), finsum_eq_sum_of_fintype,
    Finset.sum_eq_single g' (fun h _ hh => ?_) (fun h => absurd (Finset.mem_univ _) h)]
  · rw [finrank_out_hom, mul_comm]
    exact congrArg (fun m : ℕ => (m : k) * _)
      ((finrank_hom_lines_tensor n g (g * g') g').trans (if_pos rfl))
  · rw [finrank_out_hom]
    have h1 := (finrank_hom_lines_tensor (k := k) (ωG := ωG) n g (g * g') h).trans
      (if_neg fun h1 => hh (mul_left_cancel h1).symm)
    exact mul_eq_zero_of_right _ ((congrArg Nat.cast h1).trans Nat.cast_zero)

/-- The identity functor does not change a colour. -/
theorem imageColour_id [Fintype G] (c : SimpleClass (VecG k ωG) → k) :
    imageColour (𝟭 (VecG k ωG)) c = c := by
  classical
  funext a
  obtain ⟨g, rfl⟩ := (simpleClassEquiv k ωG).surjective a
  rw [imageColour, ← finsum_comp_equiv (simpleClassEquiv k ωG), finsum_eq_sum_of_fintype,
    Finset.sum_eq_single g (fun h _ hh => ?_) (fun h => absurd (Finset.mem_univ _) h)]
  · rw [finrank_out_hom, Functor.id_obj, finrank_single_hom_single, if_pos rfl, Nat.cast_one,
      mul_one]
  · rw [finrank_out_hom, Functor.id_obj, finrank_single_hom_single, if_neg hh.symm, Nat.cast_zero,
      mul_zero]

end Lines

/-- The image of the Kirby colour is the colour that the dichromatic invariants use. -/
theorem imageColour_scalarDim (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] {D : Type u'}
    [Category.{v'} D] [Preadditive D] [Linear k D] (F : C ⥤ D) :
    imageColour F (fun b => PivotalCategoryB.scalarDim k b.out) = Dichromatic.imageKirbyColour k F :=
  rfl

end Published3.ImageColourSanity

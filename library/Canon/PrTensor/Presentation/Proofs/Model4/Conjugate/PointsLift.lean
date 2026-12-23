import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.StringLift
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.RestrictLemmas
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.StringColumn

/-!
# Lifting isomorphisms of strings from points of the first direction

Isomorphisms of the restrictions of a string of grids to distinct points of the first direction
have nothing to agree on, so they lift to an isomorphism of the string with exactly the given
restrictions.

## Main results

* `BraidedDualizability.BrTensModel.GridCondition.exists_lift_points`.
* `BraidedDualizability.BrTensModel.GridCondition.exists_lift_atSecond`: for the ends of an edge.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

variable {k : Type u} [Field k] {C : GridCondition k} {m : ℕ} {P Q R R' ι : Type} [Preorder P]
  [Preorder Q] [Preorder R] [Preorder R'] [Subsingleton R']

namespace GridHom

/-- Isomorphisms on distinct points of the first direction agree on overlaps. -/
theorem agreeOnBoxes_points {L L' : GridData k m P Q} (F : GridHom L L') (f : ι → R' →o P)
    (hf : ∀ i i' a a', f i a = f i' a' → i = i')
    (G : ∀ i, GridHom (L.pullback (ColourMap.id m) (f i) OrderHom.id)
      (L'.pullback (ColourMap.id m) (f i) OrderHom.id))
    (φ : ∀ i, F.pullback (ColourMap.id m) (f i) OrderHom.id ≅ G i) :
    F.AgreeOnBoxes f (fun _ ↦ OrderHom.id) G φ := by
  intro S t t' a b h p q g a' b' h' p' q' g' e₁ e₂ e₃ e₄
  obtain rfl : t = t' := hf _ _ _ _ e₁
  obtain rfl : a = a' := Subsingleton.elim _ _
  obtain rfl : b = b' := Subsingleton.elim _ _
  cases e₃
  cases e₄
  exact ⟨HEq.rfl, HEq.rfl⟩

end GridHom

namespace GridCondition

/-- Isomorphisms of the restrictions of a string to distinct points of the first direction
lift. -/
theorem exists_lift_points (f : ι → R' →o P) (hf : ∀ i i' a a', f i a = f i' a' → i = i')
    (x : C.StringCat m P Q R) (w : ι → C.StringCat m R' Q R)
    (e : ∀ i, (restrictStrings (ColourMap.id m) (f i) OrderHom.id OrderHom.id).obj x ≅ w i) :
    ∃ (x' : C.StringCat m P Q R) (u : x ≅ x'), ∀ i,
      (restrictStrings (ColourMap.id m) (f i) OrderHom.id OrderHom.id).obj x' = w i ∧
        HEq ((restrictStrings (ColourMap.id m) (f i) OrderHom.id OrderHom.id).map u.hom)
          (e i).hom := by
  obtain ⟨V, s⟩ := x
  have hw : ∀ i, ∃ (t : C.StringsWith fun β ↦ (V β).pullback (ColourMap.id m) (f i) OrderHom.id)
      (η : s.pullback (ColourMap.id m) (f i) OrderHom.id OrderHom.id ≅ t),
      w i = ⟨_, t⟩ ∧ HEq (e i).hom
        ((C.stringIncl fun β ↦ (V β).pullback (ColourMap.id m) (f i) OrderHom.id).map η.hom) := by
    intro i
    generalize w i = w₀, e i = e₀
    obtain ⟨W, t⟩ := w₀
    obtain rfl : (fun β ↦ (V β).pullback (ColourMap.id m) (f i) OrderHom.id) = W := fst_eq e₀.hom
    exact ⟨t, (C.stringIncl _).preimageIso e₀, rfl,
      heq_of_eq ((C.stringIncl _).map_preimage e₀.hom).symm⟩
  choose t η hw he using hw
  obtain ⟨s', v, hv⟩ := GridString.exists_lift_boxes s f (fun _ ↦ OrderHom.id) t η
    fun h ↦ GridHom.agreeOnBoxes_points (s.map h) f hf _ _
  refine ⟨⟨V, s'⟩, (C.stringIncl V).mapIso v, fun i ↦ ⟨(congrArg
    (Sigma.mk fun β ↦ (V β).pullback (ColourMap.id m) (f i) OrderHom.id) (hv i).1).trans
      (hw i).symm, ?_⟩⟩
  have key : ∀ (z : C.StringsWith fun β ↦ (V β).pullback (ColourMap.id m) (f i) OrderHom.id)
      (ψ : s.pullback (ColourMap.id m) (f i) OrderHom.id OrderHom.id ⟶ z), z = t i →
      HEq ψ (η i).hom →
      HEq ((C.stringIncl fun β ↦ (V β).pullback (ColourMap.id m) (f i) OrderHom.id).map ψ)
        ((C.stringIncl fun β ↦ (V β).pullback (ColourMap.id m) (f i) OrderHom.id).map
          (η i).hom) := by
    rintro z ψ rfl hψ
    rw [eq_of_heq hψ]
  exact (key _ _ (hv i).1 (hv i).2).trans (he i).symm

/-- With the second index fixed, isomorphisms of the vertices of an edge lift. -/
theorem exists_lift_atSecond (q : SimplexCategory) {b : ℕ}
    (x : (C.stringDiagram.atSecond q).cat 1 1 b)
    (w : Fin 2 → (C.stringDiagram.atSecond q).cat 1 0 b)
    (e : ∀ i : Fin 2,
      ((C.stringDiagram.atSecond q).restrA 1 (SimplexCategory.δ i) b).obj x ≅ w i) :
    ∃ (x' : (C.stringDiagram.atSecond q).cat 1 1 b) (u : x ≅ x'), ∀ i : Fin 2,
      ((C.stringDiagram.atSecond q).restrA 1 (SimplexCategory.δ i) b).obj x' = w i ∧
        HEq (((C.stringDiagram.atSecond q).restrA 1 (SimplexCategory.δ i) b).map u.hom)
          (e i).hom :=
  have : Subsingleton (Fin (⦋0⦌.len + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  exists_lift_points (fun i ↦ (SimplexCategory.δ i).toOrderHom)
    (fun i i' a a' h ↦ by
      revert h
      fin_cases i <;> fin_cases i' <;> fin_cases a <;> fin_cases a' <;> decide)
    x w e

end GridCondition

end BraidedDualizability.BrTensModel

end

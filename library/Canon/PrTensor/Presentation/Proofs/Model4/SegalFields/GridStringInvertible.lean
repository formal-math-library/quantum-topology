import Canon.PrTensor.Presentation.Proofs.Model.TwoSidedEquivalence
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringPoint
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.StringColumn

/-!
# Recognition of invertible strings of grids

A string of length one with inverse triangles on both sides has equivalences as the functors of
its edge, because a functor with equivalences as composites on both sides is one itself.

## Main results

* `BraidedDualizability.BrTensModel.GridCondition.isEquivalence_of_inverses`: inverse triangles
  make every box of the edge an equivalence.
-/

noncomputable section

open CategoryTheory Simplicial

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {C : GridCondition k} {m : ℕ} {P Q R : Type} [Preorder P]
    [Preorder Q] [Preorder R]

namespace GridCondition

/-- Being an equivalence at an edge is invariant under isomorphisms of strings. -/
theorem isEquivalence_map_of_iso {a b : C.StringCat m P Q R} (e : a ≅ b) {β γ : R} (h : β ≤ γ)
    (S : Fin m → Bool) {p q : Q} (g : p ≤ q) {i j : P} (hij : i ≤ j)
    (ha : ((((a.2.map h).hom S).row p q g).app i j hij).IsEquivalence) :
    ((((b.2.map h).hom S).row p q g).app i j hij).IsEquivalence := by
  obtain ⟨V, x⟩ := a
  obtain ⟨W, y⟩ := b
  obtain rfl : V = W := fst_eq e.hom
  exact Functor.isEquivalence_of_iso
    (GridString.cellIso (GridString.appIso ((C.stringIncl V).preimageIso e) h) S g hij)

/-- A string has equivalences at its degenerate edges. -/
theorem isEquivalence_map_refl (a : C.StringCat m P Q R) (β : R) (S : Fin m → Bool) {p q : Q}
    (g : p ≤ q) {i j : P} (hij : i ≤ j) :
    ((((a.2.map (le_refl β)).hom S).row p q g).app i j hij).IsEquivalence :=
  Functor.isEquivalence_of_iso (F := 𝟭 _) (GridString.cellIso (a.2.idIso β) S g hij)

/-- In a triangle whose long edge is degenerate the short edges compose to equivalences. -/
theorem isEquivalence_comp_of_triangle (r : C.StringCat m P Q (Fin 3))
    (v : C.StringCat m P Q (Fin 1))
    (e : (restrictVertices (C := C) (SimplexCategory.δ 1).toOrderHom).obj r ≅
      (restrictVertices (C := C) (SimplexCategory.σ 0).toOrderHom).obj v)
    (S : Fin m → Bool) (p q : Q) (g : p ≤ q) (i j : P) (hij : i ≤ j) :
    ((((r.2.map (Fin.zero_le (1 : Fin 3))).hom S).row p q g).app i j hij ⋙
      (((r.2.map (Fin.le_last (1 : Fin 3))).hom S).row p q g).app i j hij).IsEquivalence := by
  have : ((((r.2.map (Fin.zero_le (2 : Fin 3))).hom S).row p q g).app i j hij).IsEquivalence :=
    isEquivalence_map_of_iso e.symm (Fin.zero_le (1 : Fin 2)) S g hij
      (isEquivalence_map_refl v (0 : Fin 1) S g hij)
  exact Functor.isEquivalence_of_iso
    (GridString.cellIso (r.2.compIso (Fin.zero_le (1 : Fin 3)) (Fin.le_last (1 : Fin 3))) S g
      hij).symm

/-- A right inverse triangle gives functors after an edge composing to equivalences. -/
theorem exists_comp_isEquivalence_right {f : C.StringCat m P Q (Fin 2)}
    {s : C.StringCat m P Q (Fin 3)} {z : C.StringCat m P Q (Fin 1)}
    (hs : (restrictVertices (C := C) (SimplexCategory.δ 2).toOrderHom).obj s ≅ f)
    (hz : (restrictVertices (C := C) (SimplexCategory.δ 1).toOrderHom).obj s ≅
      (restrictVertices (C := C) (SimplexCategory.σ 0).toOrderHom).obj z)
    (S : Fin m → Bool) (p q : Q) (g : p ≤ q) (i j : P) (hij : i ≤ j) :
    ∃ (L : GridData k m P Q)
      (G : ((f.1 1).1.plane S).Cell i j hij p q g ⥤ (L.plane S).Cell i j hij p q g),
      ((((f.2.map (Fin.zero_le (1 : Fin 2))).hom S).row p q g).app i j hij ⋙ G).IsEquivalence := by
  have := isEquivalence_comp_of_triangle s z hz S p q g i j hij
  obtain ⟨V, x⟩ := f
  obtain rfl : _ = V := fst_eq hs.hom
  exact ⟨_, (((s.2.map (Fin.le_last (1 : Fin 3))).hom S).row p q g).app i j hij,
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ (Functor.isoWhiskerRight
      (GridString.cellIso (GridString.appIso ((C.stringIncl _).preimageIso hs)
        (Fin.zero_le (1 : Fin 2))) S g hij) _) this⟩

/-- A left inverse triangle gives functors before an edge composing to equivalences. -/
theorem exists_comp_isEquivalence_left {f : C.StringCat m P Q (Fin 2)}
    {t : C.StringCat m P Q (Fin 3)} {w : C.StringCat m P Q (Fin 1)}
    (ht : (restrictVertices (C := C) (SimplexCategory.δ 0).toOrderHom).obj t ≅ f)
    (hw : (restrictVertices (C := C) (SimplexCategory.δ 1).toOrderHom).obj t ≅
      (restrictVertices (C := C) (SimplexCategory.σ 0).toOrderHom).obj w)
    (S : Fin m → Bool) (p q : Q) (g : p ≤ q) (i j : P) (hij : i ≤ j) :
    ∃ (L : GridData k m P Q)
      (G : (L.plane S).Cell i j hij p q g ⥤ ((f.1 0).1.plane S).Cell i j hij p q g),
      (G ⋙ (((f.2.map (Fin.zero_le (1 : Fin 2))).hom S).row p q g).app i j hij).IsEquivalence := by
  have := isEquivalence_comp_of_triangle t w hw S p q g i j hij
  obtain ⟨V, x⟩ := f
  obtain rfl : _ = V := fst_eq ht.hom
  exact ⟨_, (((t.2.map (Fin.zero_le (1 : Fin 3))).hom S).row p q g).app i j hij,
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ (Functor.isoWhiskerLeft _
      (GridString.cellIso (GridString.appIso ((C.stringIncl _).preimageIso ht)
        (Fin.zero_le (1 : Fin 2))) S g hij)) this⟩

/-- A string of length one with inverse triangles on both sides has equivalences at its edge. -/
theorem isEquivalence_of_inverses (f : C.StringCat m P Q (Fin 2))
    {s t : C.StringCat m P Q (Fin 3)} {z w : C.StringCat m P Q (Fin 1)}
    (hs : (restrictVertices (SimplexCategory.δ 2).toOrderHom).obj s ≅ f)
    (hz : (restrictVertices (SimplexCategory.δ 1).toOrderHom).obj s ≅
      (restrictVertices (SimplexCategory.σ 0).toOrderHom).obj z)
    (ht : (restrictVertices (SimplexCategory.δ 0).toOrderHom).obj t ≅ f)
    (hw : (restrictVertices (SimplexCategory.δ 1).toOrderHom).obj t ≅
      (restrictVertices (SimplexCategory.σ 0).toOrderHom).obj w)
    (S : Fin m → Bool) (p q : Q) (g : p ≤ q) (i j : P) (h : i ≤ j) :
    ((((f.2.map (Fin.zero_le (1 : Fin 2))).hom S).row p q g).app i j h).IsEquivalence := by
  obtain ⟨_, G, _⟩ := exists_comp_isEquivalence_right hs hz S p q g i j h
  obtain ⟨_, G', _⟩ := exists_comp_isEquivalence_left ht hw S p q g i j h
  exact isEquivalence_of_comp_left_of_comp_right G' _ G

end GridCondition

end BraidedDualizability.BrTensModel

import Canon.PrTensor.Presentation.Proofs.Model4.Cut.SubDiagram
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.BoundaryLifts

/-!
# Cells of a subdiagram of strings of grids

For a property of strings of grids that is local with either direction fixed, a triangle, a pair
or a composable string of the diagram has it when its pieces have it, and the lifts relative to
the boundary of a square stay inside it.

## Main definitions

* `BraidedDualizability.BrTensModel.DiagramProperty.IsGridLocal`.

## Main results

* `DiagramProperty.IsGridLocal.isSegalGrid`, `DiagramProperty.IsGridLocal.hasBoundaryLifts`.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel.DiagramProperty

open GridDiagram

variable {G : GridDiagram.{w}} (P : DiagramProperty G)

/-- The property at `(m, [p], [q], [l])`. -/
abbrev atCat (m p q l : ℕ) : ObjectProperty (G.cat m p q l) :=
  P.holds (Canon.SegalGamma.mk m, op ⦋p⦌, op ⦋q⦌, op ⦋l⦌)

/-- A property of strings of grids is local with either direction of the grids fixed. -/
structure IsGridLocal : Prop where
  /-- It is local with the second direction fixed. -/
  atSecond : ∀ q, IsLocal (P := GridDiagram.atSecond G q)
    (P.precomp (GridDiagram.secondIndex q))
  /-- It is local with the first direction fixed. -/
  atFirst : ∀ a, IsLocal (P := GridDiagram.atFirst G a) (P.precomp (GridDiagram.firstIndex a))

variable {P}

/-- A morphism of a full subcategory that is an identity is one of the ambient category. -/
theorem hom_eqToHom {C : Type*} [Category C] {S : ObjectProperty C} {a b : S.FullSubcategory}
    (h : a = b) : (eqToHom h).hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj h) := by
  cases h
  rfl

/-- A morphism of the subdiagram that fixes the ends in the first direction does so in the
diagram. -/
theorem fixesP_hom {m q l : ℕ} {x y : GridDiagram.cat P.sub m 1 q l} {v : x ⟶ y} (hv : FixesP v) :
    FixesP (G := G) v.hom := fun i ↦
  let ⟨h, hv⟩ := hv i
  ⟨congrArg ObjectProperty.FullSubcategory.obj h,
    (congrArg InducedCategory.Hom.hom hv).trans (hom_eqToHom h)⟩

/-- A morphism of the subdiagram fixes the ends in the first direction as soon as it does so in
the diagram. -/
theorem fixesP_of_hom {m q l : ℕ} {x y : GridDiagram.cat P.sub m 1 q l} {v : x ⟶ y}
    (hv : FixesP (G := G) v.hom) : FixesP v := fun i ↦
  let ⟨h, hv⟩ := hv i
  have e : (GridDiagram.restrP P.sub m (SimplexCategory.δ i) q l).obj x =
      (GridDiagram.restrP P.sub m (SimplexCategory.δ i) q l).obj y :=
    ObjectProperty.FullSubcategory.ext h
  ⟨e, ObjectProperty.hom_ext _ (hv.trans (hom_eqToHom e).symm)⟩

/-- A morphism of the subdiagram that fixes the ends in the second direction does so in the
diagram. -/
theorem fixesQ_hom {m p l : ℕ} {x y : GridDiagram.cat P.sub m p 1 l} {v : x ⟶ y} (hv : FixesQ v) :
    FixesQ (G := G) v.hom := fun i ↦
  let ⟨h, hv⟩ := hv i
  ⟨congrArg ObjectProperty.FullSubcategory.obj h,
    (congrArg InducedCategory.Hom.hom hv).trans (hom_eqToHom h)⟩

/-- A morphism of the subdiagram fixes the ends in the second direction as soon as it does so in
the diagram. -/
theorem fixesQ_of_hom {m p l : ℕ} {x y : GridDiagram.cat P.sub m p 1 l} {v : x ⟶ y}
    (hv : FixesQ (G := G) v.hom) : FixesQ v := fun i ↦
  let ⟨h, hv⟩ := hv i
  have e : (GridDiagram.restrQ P.sub m p (SimplexCategory.δ i) l).obj x =
      (GridDiagram.restrQ P.sub m p (SimplexCategory.δ i) l).obj y :=
    ObjectProperty.FullSubcategory.ext h
  ⟨e, ObjectProperty.hom_ext _ (hv.trans (hom_eqToHom e).symm)⟩

/-- A morphism of the subdiagram fixes the ends of strings as soon as it does so in the
diagram. -/
theorem fixesS_of_hom {m p q : ℕ} {x y : GridDiagram.cat P.sub m p q 1} {v : x ⟶ y}
    (hv : FixesS (G := G) v.hom) : FixesS v := fun i ↦
  let ⟨h, hv⟩ := hv i
  have e : (GridDiagram.restrS P.sub m p q (SimplexCategory.δ i)).obj x =
      (GridDiagram.restrS P.sub m p q (SimplexCategory.δ i)).obj y :=
    ObjectProperty.FullSubcategory.ext h
  ⟨e, ObjectProperty.hom_ext _ (hv.trans (hom_eqToHom e).symm)⟩

/-- A morphism of the subdiagram that fixes the ends of strings does so in the diagram. -/
theorem fixesS_hom {m p q : ℕ} {x y : GridDiagram.cat P.sub m p q 1} {v : x ⟶ y} (hv : FixesS v) :
    FixesS (G := G) v.hom := fun i ↦
  let ⟨h, hv⟩ := hv i
  ⟨congrArg ObjectProperty.FullSubcategory.obj h,
    (congrArg InducedCategory.Hom.hom hv).trans (hom_eqToHom h)⟩

/-- The front of a triangle is its first side. -/
theorem frontIncl_one_one : Canon.SimplicialSpace.frontIncl 1 1 = SimplexCategory.δ 2 := by
  ext i : 3
  fin_cases i <;> rfl

/-- The back of a triangle is its second side. -/
theorem backIncl_one_one : Canon.SimplicialSpace.backIncl 1 1 = SimplexCategory.δ 0 := by
  ext i : 3
  fin_cases i <;> rfl

namespace IsGridLocal

variable (hP : P.IsGridLocal)

include hP

/-- The subdiagram has the hypotheses of the homotopical pipeline. -/
theorem isSegalGrid (hG : GridDiagram.IsSegalGrid G) : GridDiagram.IsSegalGrid P.sub :=
  isSegalGrid_sub P hG hP.atSecond hP.atFirst

/-- The property is invariant under isomorphisms. -/
theorem of_iso {m p q l : ℕ} {x y : G.cat m p q l} (e : x ≅ y) (h : P.atCat m p q l x) :
    P.atCat m p q l y :=
  (hP.atSecond ⦋q⦌).of_iso (j := (Canon.SegalGamma.mk m, op ⦋p⦌, op ⦋l⦌)) e h

/-- The property passes along an invertible string from its source. -/
theorem of_invertible {m p q : ℕ} {f : G.cat m p q 1}
    (hf : Universe.IsInvertibleString (G.column (Canon.SegalGamma.mk m) (op ⦋p⦌) (op ⦋q⦌)) f)
    (h : P.atCat m p q 0 ((G.restrS m p q (SimplexCategory.δ 1)).obj f)) : P.atCat m p q 1 f :=
  (hP.atSecond ⦋q⦌).of_invertible (Canon.SegalGamma.mk m) (op ⦋p⦌) f hf h

/-- An invertible string in the property is invertible in the subdiagram. -/
theorem isInvertibleString {m p q : ℕ}
    (f : GridDiagram.cat P.sub m p q 1)
    (hf : Universe.IsInvertibleString (G.column (Canon.SegalGamma.mk m) (op ⦋p⦌) (op ⦋q⦌)) f.obj) :
    Universe.IsInvertibleString
      (GridDiagram.column P.sub (Canon.SegalGamma.mk m) (op ⦋p⦌) (op ⦋q⦌)) f :=
  (hP.atSecond ⦋q⦌).isInvertibleString (Canon.SegalGamma.mk m) (op ⦋p⦌) f hf

/-- A triangle in the first direction has the property when its two short sides have. -/
theorem of_glueP {q l : ℕ} (hl : l ≤ 1) (z : G.cat 1 2 q l)
    (h₂ : P.atCat 1 1 q l ((G.restrP 1 (SimplexCategory.δ 2) q l).obj z))
    (h₀ : P.atCat 1 1 q l ((G.restrP 1 (SimplexCategory.δ 0) q l).obj z)) :
    P.atCat 1 2 q l z := by
  refine (hP.atSecond ⦋q⦌).of_glue (a := 1) hl z ?_ ?_
  · show P.atCat 1 1 q l ((G.restrP 1 (Canon.SimplicialSpace.frontIncl 1 1) q l).obj z)
    rwa [frontIncl_one_one]
  · show P.atCat 1 1 q l ((G.restrP 1 (Canon.SimplicialSpace.backIncl 1 1) q l).obj z)
    rwa [backIncl_one_one]

/-- A triangle in the second direction has the property when its two short sides have. -/
theorem of_glueQ {p l : ℕ} (hl : l ≤ 1) (z : G.cat 1 p 2 l)
    (h₂ : P.atCat 1 p 1 l ((G.restrQ 1 p (SimplexCategory.δ 2) l).obj z))
    (h₀ : P.atCat 1 p 1 l ((G.restrQ 1 p (SimplexCategory.δ 0) l).obj z)) :
    P.atCat 1 p 2 l z := by
  refine (hP.atFirst ⦋p⦌).of_glue (a := 1) hl z ?_ ?_
  · show P.atCat 1 p 1 l ((G.restrQ 1 p (Canon.SimplicialSpace.frontIncl 1 1) l).obj z)
    rwa [frontIncl_one_one]
  · show P.atCat 1 p 1 l ((G.restrQ 1 p (Canon.SimplicialSpace.backIncl 1 1) l).obj z)
    rwa [backIncl_one_one]

/-- A string of length two has the property when its two edges have. -/
theorem of_stringTwo {m p q : ℕ} (z : G.cat m p q 2)
    (h₂ : P.atCat m p q 1 ((G.restrS m p q (SimplexCategory.δ 2)).obj z))
    (h₀ : P.atCat m p q 1 ((G.restrS m p q (SimplexCategory.δ 0)).obj z)) :
    P.atCat m p q 2 z := by
  refine (hP.atSecond ⦋q⦌).of_string (Canon.SegalGamma.mk m) (op ⦋p⦌) (n := 1) z ?_ ?_
  · show P.atCat m p q 1 ((G.restrS m p q (Canon.SimplicialSpace.frontIncl 1 1)).obj z)
    rwa [frontIncl_one_one]
  · show P.atCat m p q 1 ((G.restrS m p q (Canon.SimplicialSpace.backIncl 1 1)).obj z)
    rwa [backIncl_one_one]

/-- A pair has the property when both components have. -/
theorem of_pair {p q l : ℕ} (hl : l ≤ 1) (z : G.cat 2 p q l)
    (h₁ : P.atCat 1 p q l ((G.restrG fstMap p q l).obj z))
    (h₂ : P.atCat 1 p q l ((G.restrG sndMap p q l).obj z)) :
    P.atCat 2 p q l z :=
  (hP.atSecond ⦋q⦌).of_tuple hl z (Fin.forall_fin_two.2 ⟨h₁, h₂⟩)

/-- The subdiagram has lifts relative to the boundary of a square. -/
theorem hasBoundaryLifts (hG : G.HasBoundaryLifts) : GridDiagram.HasBoundaryLifts P.sub where
  exists_lift_sides {l} x y e he := by
    obtain ⟨x', u, hu, h⟩ := hG.exists_lift_sides x.obj (fun i ↦ (y i).obj)
      (fun i ↦ (P.holds _).ι.mapIso (e i)) fun i ↦ fixesP_hom (he i)
    exact ⟨⟨x', hP.of_iso u x.property⟩, ObjectProperty.isoMk _ u, fixesP_of_hom hu, fun i ↦
      ⟨ObjectProperty.FullSubcategory.ext (h i).1, hom_heq_of_hom rfl (h i).1 (h i).2⟩⟩
  exists_lift_ends x y e he he' := by
    obtain ⟨x', u, hu, hu', h⟩ := hG.exists_lift_ends x.obj (fun i ↦ (y i).obj)
      (fun i ↦ (P.holds _).ι.mapIso (e i)) (fun i ↦ fixesP_hom (he i)) fun i ↦ fixesQ_hom (he' i)
    exact ⟨⟨x', hP.of_iso u x.property⟩, ObjectProperty.isoMk _ u, fixesP_of_hom hu,
      fixesQ_of_hom hu', fun i ↦
        ⟨ObjectProperty.FullSubcategory.ext (h i).1, hom_heq_of_hom rfl (h i).1 (h i).2⟩⟩
  exists_lift_invertible_sides x e z hx he hs := by
    obtain ⟨f, hf, h₁, hQ, hP'⟩ := hG.exists_lift_invertible_sides x.obj (fun i ↦ (e i).obj)
      (fun j ↦ (z j).obj) (fun j ↦ congrArg ObjectProperty.FullSubcategory.obj (hx j))
      (fun i j ↦ congrArg ObjectProperty.FullSubcategory.obj (he i j))
      fun i ↦ congrArg ObjectProperty.FullSubcategory.obj (hs i)
    let f' : GridDiagram.cat P.sub 1 1 1 1 :=
      ⟨f, hP.of_invertible hf (by rw [h₁]; exact x.property)⟩
    exact ⟨f', hP.isInvertibleString f' hf, ObjectProperty.FullSubcategory.ext h₁,
      fun i ↦ ObjectProperty.FullSubcategory.ext (hQ i),
      fun j ↦ ObjectProperty.FullSubcategory.ext (hP' j)⟩

end IsGridLocal

end BraidedDualizability.BrTensModel.DiagramProperty

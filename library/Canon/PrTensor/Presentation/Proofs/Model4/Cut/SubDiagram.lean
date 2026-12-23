import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StringGlue
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Diagram
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Subdiagrams of diagrams of strings cut out by a property of cells

A property of the objects of a diagram of categories that restriction preserves cuts out a
diagram of full subcategories.  For a diagram of strings of grids the hypotheses of the
homotopical pipeline pass to it when the property is invariant under isomorphisms and
invertible strings and can be read on the pieces of gluings and on the points of tuples.

## Main definitions

* `BraidedDualizability.BrTensModel.DiagramProperty`, `DiagramProperty.sub`: the property and the
  diagram of full subcategories.
* `BraidedDualizability.BrTensModel.DiagramProperty.IsLocal`: the locality conditions on a
  property of a diagram of strings.

## Main results

* `DiagramProperty.IsLocal.isStringDiagram`, `DiagramProperty.IsLocal.isSegalDiagram`.
* `DiagramProperty.isSegalGrid_sub`.
-/

universe w v' u'

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

/-- A property of the objects of a diagram of categories that restriction preserves. -/
structure DiagramProperty {J : Type u'} [Category.{v'} J] (F : J ⥤ Cat.{w, w}) where
  /-- The property at an index. -/
  holds : ∀ j, ObjectProperty (F.obj j)
  /-- Restriction preserves it. -/
  map : ∀ {i j : J} (u : i ⟶ j) (x : F.obj i), holds i x → holds j ((F.map u).toFunctor.obj x)

namespace DiagramProperty

/-- Morphisms of a full subcategory between objects with equal underlying objects are equal as
soon as the underlying morphisms are. -/
theorem hom_heq_of_hom {C : Type*} [Category C] {P : ObjectProperty C}
    {a b a' b' : P.FullSubcategory} {f : a ⟶ b} {g : a' ⟶ b'} (ha : a.obj = a'.obj)
    (hb : b.obj = b'.obj) (h : HEq f.hom g.hom) : HEq f g := by
  obtain ⟨a, pa⟩ := a
  obtain ⟨b, pb⟩ := b
  obtain ⟨a', pa'⟩ := a'
  obtain ⟨b', pb'⟩ := b'
  cases ha
  cases hb
  exact heq_of_eq (ObjectProperty.hom_ext _ (eq_of_heq h))

section General

variable {J : Type u'} [Category.{v'} J] {F : J ⥤ Cat.{w, w}} (S : DiagramProperty F)

/-- Restriction between the full subcategories. -/
def subMap {i j : J} (u : i ⟶ j) : (S.holds i).FullSubcategory ⥤ (S.holds j).FullSubcategory :=
  ObjectProperty.lift _ ((S.holds i).ι ⋙ (F.map u).toFunctor) fun x ↦ S.map u x.obj x.property

/-- The diagram of full subcategories. -/
def sub : J ⥤ Cat.{w, w} where
  obj j := Cat.of (S.holds j).FullSubcategory
  map u := (S.subMap u).toCatHom
  map_id j := by
    refine Cat.Hom.ext ?_
    refine CategoryTheory.Functor.hext (fun x ↦ ObjectProperty.FullSubcategory.ext ?_) ?_
    · exact congrArg (fun G : F.obj j ⥤ F.obj j ↦ G.obj x.obj)
        (congrArg Cat.Hom.toFunctor (F.map_id j))
    · intro x y f
      have h : (F.map (𝟙 j)).toFunctor = 𝟭 _ := congrArg Cat.Hom.toFunctor (F.map_id j)
      have h' : HEq ((F.map (𝟙 j)).toFunctor.map f.hom) f.hom := by
        rw [h]
        rfl
      exact hom_heq_of_hom (Functor.congr_obj h x.obj) (Functor.congr_obj h y.obj) h'
  map_comp {i j l} u v := by
    refine Cat.Hom.ext ?_
    have h : (F.map (u ≫ v)).toFunctor = (F.map u).toFunctor ⋙ (F.map v).toFunctor :=
      congrArg Cat.Hom.toFunctor (F.map_comp u v)
    refine CategoryTheory.Functor.hext
      (fun x ↦ ObjectProperty.FullSubcategory.ext (Functor.congr_obj h x.obj)) ?_
    intro x y f
    have h' : HEq ((F.map (u ≫ v)).toFunctor.map f.hom)
        ((F.map v).toFunctor.map ((F.map u).toFunctor.map f.hom)) := by
      rw [h]
      rfl
    exact hom_heq_of_hom (Functor.congr_obj h x.obj) (Functor.congr_obj h y.obj) h'

/-- The property restricted along a functor of indices. -/
def precomp {J' : Type*} [Category J'] (G : J' ⥤ J) : DiagramProperty (G ⋙ F) where
  holds j := S.holds (G.obj j)
  map u x h := S.map (G.map u) x h

end General

/-- Equal morphisms of full subcategories between objects with equal underlying objects have
equal underlying morphisms. -/
theorem hom_of_heq {C : Type*} [Category C] {P : ObjectProperty C}
    {a b a' b' : P.FullSubcategory} {f : a ⟶ b} {g : a' ⟶ b'} (ha : a.obj = a'.obj)
    (hb : b.obj = b'.obj) (h : HEq f g) : HEq f.hom g.hom := by
  obtain ⟨a, pa⟩ := a
  obtain ⟨b, pb⟩ := b
  obtain ⟨a', pa'⟩ := a'
  obtain ⟨b', pb'⟩ := b'
  cases ha
  cases hb
  cases h
  rfl

section Strings

variable {P : Universe.TensorMoritaDiagram.{w}} (S : DiagramProperty P)

/-- The property at `(γ, [a], [b])`. -/
abbrev at' (γ : Canon.SegalGamma) (a b : ℕ) : ObjectProperty (P.obj (γ, op ⦋a⦌, op ⦋b⦌)) :=
  S.holds (γ, op ⦋a⦌, op ⦋b⦌)

/-- The conditions on a property under which its full subdiagram of a diagram of strings is again
one with gluings and tuples: it is invariant under isomorphisms and along invertible strings, and
holds of a string, a gluing or a tuple as soon as it holds of the pieces. -/
structure IsLocal : Prop where
  /-- It is invariant under isomorphisms. -/
  of_iso : ∀ {j} {x y : P.obj j}, (x ≅ y) → S.holds j x → S.holds j y
  /-- It passes along an invertible string from its source. -/
  of_invertible : ∀ γ (a : SimplexCategoryᵒᵖ) (f : (P.column γ a).obj (op ⦋1⦌)),
    Universe.IsInvertibleString (P.column γ a) f →
      S.holds (γ, a, op ⦋0⦌)
          ((Universe.restrictFunctor (P.column γ a) (SimplexCategory.δ 1)).obj f) →
        S.holds (γ, a, op ⦋1⦌) f
  /-- It holds of a triangle with an invertible first edge and degenerate long edge. -/
  triangle_fst : ∀ γ (a : SimplexCategoryᵒᵖ) (s : (P.column γ a).obj (op ⦋2⦌))
    (z : (P.column γ a).obj (op ⦋0⦌)),
    Nonempty ((Universe.restrictFunctor (P.column γ a) (SimplexCategory.δ 1)).obj s ≅
      (Universe.restrictFunctor (P.column γ a) (SimplexCategory.σ 0)).obj z) →
    Universe.IsInvertibleString (P.column γ a)
      ((Universe.restrictFunctor (P.column γ a) (SimplexCategory.δ 2)).obj s) →
    S.holds (γ, a, op ⦋1⦌)
      ((Universe.restrictFunctor (P.column γ a) (SimplexCategory.δ 2)).obj s) →
    S.holds (γ, a, op ⦋2⦌) s ∧ S.holds (γ, a, op ⦋0⦌) z
  /-- It holds of a triangle with an invertible second edge and degenerate long edge. -/
  triangle_snd : ∀ γ (a : SimplexCategoryᵒᵖ) (s : (P.column γ a).obj (op ⦋2⦌))
    (z : (P.column γ a).obj (op ⦋0⦌)),
    Nonempty ((Universe.restrictFunctor (P.column γ a) (SimplexCategory.δ 1)).obj s ≅
      (Universe.restrictFunctor (P.column γ a) (SimplexCategory.σ 0)).obj z) →
    Universe.IsInvertibleString (P.column γ a)
      ((Universe.restrictFunctor (P.column γ a) (SimplexCategory.δ 0)).obj s) →
    S.holds (γ, a, op ⦋1⦌)
      ((Universe.restrictFunctor (P.column γ a) (SimplexCategory.δ 0)).obj s) →
    S.holds (γ, a, op ⦋2⦌) s ∧ S.holds (γ, a, op ⦋0⦌) z
  /-- A string is in it when its front and its last edge are. -/
  of_string : ∀ γ (a : SimplexCategoryᵒᵖ) {n : ℕ} (z : (P.column γ a).obj (op ⦋n + 1⦌)),
    S.holds (γ, a, op ⦋n⦌)
        ((Universe.restrictFunctor (P.column γ a) (Canon.SimplicialSpace.frontIncl n 1)).obj z) →
      S.holds (γ, a, op ⦋1⦌)
          ((Universe.restrictFunctor (P.column γ a) (Canon.SimplicialSpace.backIncl n 1)).obj z) →
        S.holds (γ, a, op ⦋n + 1⦌) z
  /-- A glued string is in it when its front and back are, its ends being glued too. -/
  of_glue : ∀ {a b : ℕ}, b ≤ 1 → ∀ z : P.cat 1 (a + 1) b,
    S.at' (Canon.SegalGamma.mk 1) a b ((P.restrFront 1 a b).obj z) →
      S.at' (Canon.SegalGamma.mk 1) 1 b ((P.restrBack 1 a b).obj z) →
        S.at' (Canon.SegalGamma.mk 1) (a + 1) b z
  /-- A tuple is in it when it is at each point. -/
  of_tuple : ∀ {m a b : ℕ}, b ≤ 1 → ∀ z : P.cat m a b,
    (∀ i, S.at' (Canon.SegalGamma.mk 1) a b ((P.restrPoint i a b).obj z)) →
      S.at' (Canon.SegalGamma.mk m) a b z

variable {S}

/-- An edge that is invertible in the ambient diagram is invertible in the subdiagram. -/
theorem IsLocal.isInvertibleString (hS : S.IsLocal) (γ : Canon.SegalGamma)
    (a : SimplexCategoryᵒᵖ)
    (f : (Universe.TensorMoritaDiagram.column S.sub γ a).obj (op ⦋1⦌))
    (hf : Universe.IsInvertibleString (P.column γ a) f.obj) :
    Universe.IsInvertibleString (Universe.TensorMoritaDiagram.column S.sub γ a) f := by
  obtain ⟨⟨s, z, ⟨e⟩, ⟨d⟩⟩, t, z', ⟨e'⟩, ⟨d'⟩⟩ := hf
  have hf : Universe.IsInvertibleString (P.column γ a) f.obj :=
    ⟨⟨s, z, ⟨e⟩, ⟨d⟩⟩, t, z', ⟨e'⟩, ⟨d'⟩⟩
  have inv : ∀ g, (g ≅ f.obj) → Universe.IsInvertibleString (P.column γ a) g := fun g i ↦ by
    obtain ⟨⟨s, z, ⟨e⟩, h⟩, t, z', ⟨e'⟩, h'⟩ := hf
    exact ⟨⟨s, z, ⟨e ≪≫ i.symm⟩, h⟩, t, z', ⟨e' ≪≫ i.symm⟩, h'⟩
  obtain ⟨hs, hz⟩ := hS.triangle_fst γ a s z ⟨d⟩ (inv _ e) (hS.of_iso e.symm f.property)
  obtain ⟨ht, hz'⟩ := hS.triangle_snd γ a t z' ⟨d'⟩ (inv _ e') (hS.of_iso e'.symm f.property)
  exact ⟨⟨⟨s, hs⟩, ⟨z, hz⟩, ⟨ObjectProperty.isoMk _ e⟩, ⟨ObjectProperty.isoMk _ d⟩⟩,
    ⟨t, ht⟩, ⟨z', hz'⟩, ⟨ObjectProperty.isoMk _ e'⟩, ⟨ObjectProperty.isoMk _ d'⟩⟩

/-- The strings of the subdiagram form string diagrams. -/
theorem IsLocal.isStringDiagram (hS : S.IsLocal) (hP : P.IsStringDiagram) :
    Universe.TensorMoritaDiagram.IsStringDiagram S.sub where
  isStringColumn γ a :=
    { isThin := fun x y ↦ ⟨fun f g ↦ ObjectProperty.hom_ext _
        (@Subsingleton.elim _ ((hP.isStringColumn γ a).isThin x.obj y.obj) _ _)⟩
      isGroupoid := ⟨fun f ↦ (ObjectProperty.isIso_hom_iff f).1
        ((hP.isStringColumn γ a).isGroupoid.all_isIso f.hom)⟩
      exists_lift := fun {n} i x y e ↦ by
        obtain ⟨x', ⟨u⟩, hx'⟩ :=
          (hP.isStringColumn γ a).exists_lift i x.obj y.obj ((S.holds _).ι.mapIso e)
        exact ⟨⟨x', hS.of_iso u x.property⟩, ⟨ObjectProperty.isoMk _ u⟩,
          ObjectProperty.FullSubcategory.ext hx'⟩
      hom_ext := fun u v h₁ h₂ ↦ ObjectProperty.hom_ext _ ((hP.isStringColumn γ a).hom_ext _ _
        ((S.holds _).ι.congr_map h₁) ((S.holds _).ι.congr_map h₂))
      exists_hom := fun {n x y} u v ↦ by
        obtain ⟨w, h₁, h₂⟩ := (hP.isStringColumn γ a).exists_hom u.hom v.hom
        exact ⟨ObjectProperty.homMk w, ObjectProperty.hom_ext _ h₁,
          ObjectProperty.hom_ext _ h₂⟩
      exists_obj := fun {n} x y h ↦ by
        obtain ⟨z, ⟨e₁⟩, ⟨e₂⟩⟩ := (hP.isStringColumn γ a).exists_obj x.obj y.obj
          (congrArg ObjectProperty.FullSubcategory.obj h)
        exact ⟨⟨z, hS.of_string γ a z (hS.of_iso e₁.symm x.property)
          (hS.of_iso e₂.symm y.property)⟩, ⟨ObjectProperty.isoMk _ e₁⟩,
          ⟨ObjectProperty.isoMk _ e₂⟩⟩ }
  isInvertibleString γ f := hS.isInvertibleString γ _ f (hP.isInvertibleString γ f.obj)
  isGroupoid γ b := ⟨fun f ↦ (ObjectProperty.isIso_hom_iff f).1
    ((hP.isGroupoid γ b).all_isIso f.hom)⟩

/-- An isomorphism of objects of the subdiagram gives one in the ambient diagram. -/
theorem nonempty_iso_obj {j} {x y : (S.holds j).FullSubcategory} (h : Nonempty (x ≅ y)) :
    Nonempty (x.obj ≅ y.obj) :=
  h.map (S.holds j).ι.mapIso

/-- The subdiagram has gluings and tuples. -/
theorem IsLocal.isSegalDiagram (hS : S.IsLocal) (hP : P.IsSegalDiagram) :
    Universe.TensorMoritaDiagram.IsSegalDiagram S.sub where
  nonempty_iso_zero x y := (hP.nonempty_iso_zero x.obj y.obj).map (ObjectProperty.isoMk _)
  exists_lift {b} x w e := by
    obtain ⟨x', u, h⟩ := hP.exists_lift x.obj (fun i ↦ (w i).obj)
      fun i ↦ (S.holds _).ι.mapIso (e i)
    exact ⟨⟨x', hS.of_iso u x.property⟩, ObjectProperty.isoMk _ u, fun i ↦
      ⟨ObjectProperty.FullSubcategory.ext (h i).1, hom_heq_of_hom rfl (h i).1 (h i).2⟩⟩
  exists_lift_vertices x z h₁ h₂ := by
    obtain ⟨x', u, h, h'⟩ := hP.exists_lift_vertices x.obj (fun i ↦ (z i).obj)
      (fun i j ↦ congrArg ObjectProperty.FullSubcategory.obj (h₁ i j))
      fun i ↦ nonempty_iso_obj (h₂ i)
    exact ⟨⟨x', hS.of_iso u x.property⟩, ObjectProperty.isoMk _ u,
      fun i ↦ ObjectProperty.FullSubcategory.ext (h i), fun j ↦
        ⟨ObjectProperty.FullSubcategory.ext (h' j).1, hom_heq_of_hom rfl (h' j).1 (h' j).2⟩⟩
  exists_lift_invertible x e he := by
    obtain ⟨f, hf, ⟨i₀⟩, hi⟩ := hP.exists_lift_invertible x.obj (fun i ↦ (e i).obj)
      fun i ↦ nonempty_iso_obj (he i)
    let f' : (Universe.TensorMoritaDiagram.column S.sub (Canon.SegalGamma.mk 1) (op ⦋1⦌)).obj
        (op ⦋1⦌) :=
      ⟨f, hS.of_invertible _ _ f hf (hS.of_iso i₀.symm x.property)⟩
    exact ⟨f', hS.isInvertibleString _ _ f' hf, ⟨ObjectProperty.isoMk _ i₀⟩,
      fun i ↦ (hi i).map (ObjectProperty.isoMk _)⟩
  exists_glue x y h := by
    obtain ⟨z, ⟨e₁⟩, ⟨e₂⟩⟩ := hP.exists_glue x.obj y.obj (nonempty_iso_obj h)
    exact ⟨⟨z, hS.of_glue zero_le_one z (hS.of_iso e₁.symm x.property)
      (hS.of_iso e₂.symm y.property)⟩, ⟨ObjectProperty.isoMk _ e₁⟩, ⟨ObjectProperty.isoMk _ e₂⟩⟩
  glue_hom_ext u v h₁ h₂ := ObjectProperty.hom_ext _ (hP.glue_hom_ext _ _
    ((S.holds _).ι.congr_map h₁) ((S.holds _).ι.congr_map h₂))
  exists_glue_hom {a f g} h u v huv := by
    obtain ⟨w, h₁, h₂⟩ := hP.exists_glue_hom (fun i ↦ nonempty_iso_obj (h i)) u.hom v.hom
      (hom_of_heq
        (Functor.congr_obj (P.restrFront_restrLast 1 a 1) f.obj)
        (Functor.congr_obj (P.restrFront_restrLast 1 a 1) g.obj) huv)
    exact ⟨ObjectProperty.homMk w, ObjectProperty.hom_ext _ h₁, ObjectProperty.hom_ext _ h₂⟩
  exists_glue_edge z s t hst hends := by
    obtain ⟨f, u, v, h, huv⟩ := hP.exists_glue_edge (fun i ↦ (z i).obj) s.obj t.obj
      (congrArg ObjectProperty.FullSubcategory.obj hst)
      fun i ↦ ⟨nonempty_iso_obj (hends i).1, nonempty_iso_obj (hends i).2⟩
    refine ⟨⟨f, hS.of_glue le_rfl f (hS.of_iso u.symm s.property) (hS.of_iso v.symm t.property)⟩,
      ObjectProperty.isoMk _ u, ObjectProperty.isoMk _ v,
      fun i ↦ (h i).map (ObjectProperty.isoMk _), ?_⟩
    exact hom_heq_of_hom (Functor.congr_obj (P.restrFront_restrLast 1 _ 1) f)
      (congrArg ObjectProperty.FullSubcategory.obj hst) huv
  exists_tuple x := by
    obtain ⟨z, hz⟩ := hP.exists_tuple fun i ↦ (x i).obj
    exact ⟨⟨z, hS.of_tuple zero_le_one z fun i ↦
      hS.of_iso (hz i).some.symm (x i).property⟩, fun i ↦ (hz i).map (ObjectProperty.isoMk _)⟩
  tuple_hom_bijective {m a f g} h := by
    have hb := hP.tuple_hom_bijective (fun i ↦ nonempty_iso_obj (h i))
    refine ⟨fun u v huv ↦ ObjectProperty.hom_ext _ (hb.1 (funext fun i ↦
      (S.holds _).ι.congr_map (congrFun huv i))), fun v ↦ ?_⟩
    obtain ⟨u, hu⟩ := hb.2 fun i ↦ (v i).hom
    exact ⟨ObjectProperty.homMk u, funext fun i ↦ ObjectProperty.hom_ext _ (congrFun hu i)⟩
  exists_tuple_edge z s h := by
    obtain ⟨f, h₁, h₂⟩ := hP.exists_tuple_edge (fun j ↦ (z j).obj) (fun i ↦ (s i).obj)
      fun i j ↦ nonempty_iso_obj (h i j)
    exact ⟨⟨f, hS.of_tuple le_rfl f fun i ↦ hS.of_iso (h₂ i).some.symm (s i).property⟩,
      fun j ↦ (h₁ j).map (ObjectProperty.isoMk _), fun i ↦ (h₂ i).map (ObjectProperty.isoMk _)⟩

end Strings

/-- The subdiagram of a diagram of strings of grids has the hypotheses of the homotopical
pipeline when the property is local in both directions. -/
theorem isSegalGrid_sub {G : GridDiagram.{w}} (S : DiagramProperty G) (hG : G.IsSegalGrid)
    (h₂ : ∀ q, DiagramProperty.IsLocal (P := G.atSecond q)
      (S.precomp (GridDiagram.secondIndex q)))
    (h₁ : ∀ a, DiagramProperty.IsLocal (P := G.atFirst a)
      (S.precomp (GridDiagram.firstIndex a))) :
    GridDiagram.IsSegalGrid S.sub where
  isStringDiagram_atSecond q := (h₂ q).isStringDiagram (hG.isStringDiagram_atSecond q)
  isSegalDiagram_atSecond q := (h₂ q).isSegalDiagram (hG.isSegalDiagram_atSecond q)
  isStringDiagram_atFirst a := (h₁ a).isStringDiagram (hG.isStringDiagram_atFirst a)
  isSegalDiagram_atFirst a := (h₁ a).isSegalDiagram (hG.isSegalDiagram_atFirst a)

end DiagramProperty

end BraidedDualizability.BrTensModel

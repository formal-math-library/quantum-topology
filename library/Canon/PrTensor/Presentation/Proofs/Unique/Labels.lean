/-
Complete fold Segal spaces with the same labels have the same homotopy category.
-/
import Canon.TensorCat.TC.Presentation.Proofs.ArrowClasses

/-!
# Labels determine the homotopy category

Let the objects and the arrows of two complete fold Segal spaces be labelled by one set of labels,
up to equivalence, such that the same labels are equivalent in both and identities and composites
have a common label. Then the two homotopy categories are equivalent, and the equivalence carries
each label to the same label.

* `RefinedNotions.exists_equivalence_of_labels`: the lemma for two categories.
* `RefinedNotions.LabelEquivalence`: such an equivalence, for two multisimplicial spaces.
* `RefinedNotions.nonempty_labelEquivalence`: the lemma for two complete fold Segal spaces.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace
open TensorCat (IsCompositeArrow)

universe v v' u₁ u₂ v₁ v₂

namespace RefinedNotions

/-- Two categories whose objects and morphisms have the same labels are equivalent. The objects
`o i` and the morphisms `a r` exhaust the first category, up to isomorphism of objects, and the
`o' i` and `a' r` the second; two labels give one morphism in the first category exactly if they
do in the second, and identities and composites have a common label. Then an equivalence takes
`o i` to `o' i` and `a r` to `a' r`. -/
theorem exists_equivalence_of_labels {C : Type u₁} [Category.{v₁} C] {C' : Type u₂}
    [Category.{v₂} C'] {I : Type*} {R : I → I → Type*} {o : I → C} {o' : I → C'}
    {a : ∀ {i j : I}, R i j → (o i ⟶ o j)} {a' : ∀ {i j : I}, R i j → (o' i ⟶ o' j)}
    (ho : ∀ x, ∃ i, Nonempty (o i ≅ x)) (ho' : ∀ x, ∃ i, Nonempty (o' i ≅ x))
    (ha : ∀ {i j : I} (f : o i ⟶ o j), ∃ r : R i j, a r = f)
    (ha' : ∀ {i j : I} (f : o' i ⟶ o' j), ∃ r : R i j, a' r = f)
    (haa' : ∀ {i j : I} (r s : R i j), a r = a s ↔ a' r = a' s)
    (hid : ∀ i, ∃ r : R i i, a r = 𝟙 _ ∧ a' r = 𝟙 _)
    (hcomp : ∀ {i j l : I} (r : R i j) (s : R j l), ∃ t : R i l,
      a r ≫ a s = a t ∧ a' r ≫ a' s = a' t) :
    ∃ (e : C ≌ C') (φ : ∀ i, e.functor.obj (o i) ≅ o' i),
      ∀ {i j : I} (r : R i j), e.functor.map (a r) ≫ (φ j).hom = (φ i).hom ≫ a' r := by
  choose label hlabel using @ha
  have hmap {i j : I} (r : R i j) : a' (label (a r)) = a' r := (haa' _ _).1 (hlabel _)
  let G : InducedCategory C o ⥤ C' :=
    { obj := o'
      map f := a' (label f.hom)
      map_id i := by
        obtain ⟨r, hr, hr'⟩ := hid i
        rw [InducedCategory.id_hom, ← hr, hmap, hr']
      map_comp f g := by
        obtain ⟨t, ht, ht'⟩ := hcomp (label f.hom) (label g.hom)
        rw [InducedCategory.comp_hom, ht', ← hmap t, ← ht, hlabel, hlabel] }
  have : G.Full := ⟨fun f => by
    obtain ⟨r, hr⟩ := ha' f
    exact ⟨⟨a r⟩, (hmap r).trans hr⟩⟩
  have : G.Faithful := ⟨fun {_ _ f g} h => InducedCategory.hom_ext (by
    rw [← hlabel f.hom, ← hlabel g.hom]
    exact (haa' _ _).2 h)⟩
  have : G.EssSurj := ⟨fun x => ho' x⟩
  have : (inducedFunctor o).EssSurj := ⟨fun x => ho x⟩
  have : G.IsEquivalence := {}
  have : (inducedFunctor o).IsEquivalence := {}
  let F := (inducedFunctor o).asEquivalence
  refine ⟨F.symm.trans G.asEquivalence, fun i => G.mapIso (F.unitIso.symm.app i), fun {i j} r => ?_⟩
  have h := F.unitInv.naturality (X := i) (Y := j) ⟨a r⟩
  exact (G.map_comp _ _).symm.trans ((congrArg G.map h).trans ((G.map_comp _ _).trans
    (congrArg (_ ≫ ·) (hmap r))))

variable {n : ℕ}

/-- An equivalence of the homotopy categories of two multisimplicial spaces that respects labels.
The objects `o i` and the arrows `a r` of `X` and the objects `o' i` and the arrows `a' r` of `X'`
carry the same labels; the equivalence takes `o i` to `o' i` and the class of `a r` to that of
`a' r`. -/
structure LabelEquivalence (X : NUpleSimplicialSpace.{v} (n + 1))
    (X' : NUpleSimplicialSpace.{v'} (n + 1)) {I : Type*} {R : I → I → Type*} (o : I → X.Obj)
    (o' : I → X'.Obj) (a : ∀ {i j : I}, R i j → (X.homSpace (o i) (o j)).Obj)
    (a' : ∀ {i j : I}, R i j → (X'.homSpace (o' i) (o' j)).Obj) where
  /-- The equivalence of the homotopy categories. -/
  equivalence : hoCat X ≌ hoCat X'
  /-- An object goes to the object with the same label. -/
  iso (i : I) : equivalence.functor.obj (hoCat.mk (o i)) ≅ hoCat.mk (o' i)
  /-- An arrow goes to the arrow with the same label. -/
  map_homMk {i j : I} (r : R i j) : equivalence.functor.map (hoCat.homMk (a r)) ≫ (iso j).hom =
    (iso i).hom ≫ hoCat.homMk (a' r)

/-- Two complete fold Segal spaces with the same labels have the same homotopy category: the
labels exhaust the objects and the arrows of both up to equivalence, the same arrows are
equivalent in both, and identities and composites have a common label. -/
theorem nonempty_labelEquivalence {X : NUpleSimplicialSpace.{v} (n + 1)}
    {X' : NUpleSimplicialSpace.{v'} (n + 1)} (hX : IsCompleteNFoldSegal X)
    (hX' : IsCompleteNFoldSegal X') {I : Type*} {R : I → I → Type*} {o : I → X.Obj}
    {o' : I → X'.Obj} {a : ∀ {i j : I}, R i j → (X.homSpace (o i) (o j)).Obj}
    {a' : ∀ {i j : I}, R i j → (X'.homSpace (o' i) (o' j)).Obj}
    (ho : ∀ x, ∃ i, IsEquivalentObj X (o i) x) (ho' : ∀ x, ∃ i, IsEquivalentObj X' (o' i) x)
    (ha : ∀ {i j : I} (x : (X.homSpace (o i) (o j)).Obj), ∃ r : R i j, IsEquivalentObj _ (a r) x)
    (ha' : ∀ {i j : I} (x : (X'.homSpace (o' i) (o' j)).Obj),
      ∃ r : R i j, IsEquivalentObj _ (a' r) x)
    (haa' : ∀ {i j : I} (r s : R i j),
      IsEquivalentObj _ (a r) (a s) ↔ IsEquivalentObj _ (a' r) (a' s))
    (hid : ∀ i, ∃ r : R i i,
      IsEquivalentObj _ (a r) (X.idHom (o i)) ∧ IsEquivalentObj _ (a' r) (X'.idHom (o' i)))
    (hcomp : ∀ {i j l : I} (r : R i j) (s : R j l), ∃ t : R i l,
      IsCompositeArrow X (a r) (a s) (a t) ∧ IsCompositeArrow X' (a' r) (a' s) (a' t)) :
    Nonempty (LabelEquivalence X X' o o' a a') := by
  suffices h : ∃ (e : hoCat X ≌ hoCat X') (φ : ∀ i, e.functor.obj (hoCat.mk (o i)) ≅
      hoCat.mk (o' i)), ∀ {i j : I} (r : R i j),
        e.functor.map (hoCat.homMk (a r)) ≫ (φ j).hom = (φ i).hom ≫ hoCat.homMk (a' r) by
    obtain ⟨e, φ, h⟩ := h
    exact ⟨⟨e, φ, h⟩⟩
  refine exists_equivalence_of_labels (o := fun i => hoCat.mk (o i))
    (o' := fun i => hoCat.mk (o' i)) (a := fun r => hoCat.homMk (a r))
    (a' := fun r => hoCat.homMk (a' r)) (fun x => ?_) (fun x => ?_) (fun f => ?_) (fun f => ?_)
    (fun r s => ?_) (fun i => ?_) fun r s => ?_
  · obtain ⟨i, hi⟩ := ho x.as
    exact ⟨i, HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj hi⟩
  · obtain ⟨i, hi⟩ := ho' x.as
    exact ⟨i, HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj hi⟩
  · obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hX).1 f
    exact (ha b).imp fun _ => hoCat.homMk_eq_of_isEquivalentObj
  · obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hX').1 f
    exact (ha' b).imp fun _ => hoCat.homMk_eq_of_isEquivalentObj
  · exact ⟨fun h => hoCat.homMk_eq_of_isEquivalentObj
        ((haa' r s).1 (FusionFieldTheory.isEquivalentObj_of_homMk_eq hX h)),
      fun h => hoCat.homMk_eq_of_isEquivalentObj
        ((haa' r s).2 (FusionFieldTheory.isEquivalentObj_of_homMk_eq hX' h))⟩
  · obtain ⟨r, hr, hr'⟩ := hid i
    exact ⟨r, (hoCat.homMk_eq_of_isEquivalentObj hr).trans (hoCat.homMk_idHom _),
      (hoCat.homMk_eq_of_isEquivalentObj hr').trans (hoCat.homMk_idHom _)⟩
  · obtain ⟨t, ht, ht'⟩ := hcomp r s
    exact ⟨t, (FusionFieldTheory.isCompositeArrow_iff_homMk hX).1 ht,
      (FusionFieldTheory.isCompositeArrow_iff_homMk hX').1 ht'⟩

end RefinedNotions

/-
Tests of equivalences of tricategories.
-/
import Canon.CategoryTheory.Bicategory.TwoCore
import Canon.Lemmas.StatementNotions.Tricategory.PseudofunctorEquivalence
import Canon.StatementNotions.Triequivalence
import Canon.StatementNotions.Trifunctor.Sanity

/-!
# Tests of equivalences of tricategories

* Equivalence of objects is an equivalence relation, in any tricategory. Objects are equivalent if
  and only if composition with some 1-morphism between them is bijective up to equivalence.
* In a bicategory, as a tricategory with identity 3-morphisms, it is the usual equivalence of
  objects; among categories, it is equivalence of categories.
* A pseudofunctor, as a trifunctor, is an equivalence of tricategories if and only if it is one of
  bicategories; a functor, if and only if it is one of categories.
* An additive map, as a trifunctor of triple deloopings, is an equivalence of tricategories if and
  only if it is bijective.
-/

namespace StatementNotions.TriequivalenceTests

universe w v u w' v' u' u₀ v₁ u₁ v₂ u₂

open CategoryTheory Bicategory AlgebraicTricategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

section General

variable {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} {a b c : 𝒯.Obj}

/-- Equivalence is transitive in a bicategory. -/
theorem equivalent_trans {H : Type u} [Bicategory.{w, v} H] {x y z : H}
    (h : Bicategory.Equivalent H x y) (h' : Bicategory.Equivalent H y z) :
    Bicategory.Equivalent H x z :=
  let ⟨_, hf⟩ := h
  let ⟨_, hg⟩ := h'
  ⟨_, hf.comp hg⟩

/-- Equivalent pseudofunctors have equivalent values. -/
theorem equivalent_app {X : Type u'} [Bicategory.{w', v'} X] {H : Type u} [Bicategory.{w, v} H]
    {F G : X ⥤ᵖ H} (e : Bicategory.Equivalence F G) (x : X) :
    Bicategory.Equivalent H (F.obj x) (G.obj x) :=
  ⟨e.hom.app x, e.inv.app x,
    ⟨⟨e.unit.hom.as.app x, e.unit.inv.as.app x, congrArg (fun m => m.as.app x) e.unit.hom_inv_id,
      congrArg (fun m => m.as.app x) e.unit.inv_hom_id⟩⟩,
    ⟨⟨e.counit.hom.as.app x, e.counit.inv.as.app x,
      congrArg (fun m => m.as.app x) e.counit.hom_inv_id,
      congrArg (fun m => m.as.app x) e.counit.inv_hom_id⟩⟩⟩

/-- Composites of equivalent 1-morphisms are equivalent. -/
theorem equivalent_comp {f f' : 𝒯.Hom a b} {g g' : 𝒯.Hom b c}
    (hf : Bicategory.Equivalent _ f f') (hg : Bicategory.Equivalent _ g g') :
    Bicategory.Equivalent _ (compObj 𝒯.comp f g) (compObj 𝒯.comp f' g') :=
  let ⟨x, x', ⟨u⟩, ⟨v⟩⟩ := hf
  let ⟨y, y', ⟨u'⟩, ⟨v'⟩⟩ := hg
  let F := 𝒯.comp a b c
  ⟨F.map (x ×ₘ y), F.map (x' ×ₘ y'),
    ⟨(F.mapId _).symm ≪≫ F.map₂Iso (Iso.prod u u') ≪≫ F.mapComp (x ×ₘ y) (x' ×ₘ y')⟩,
    ⟨(F.mapComp (x' ×ₘ y') (x ×ₘ y)).symm ≪≫ F.map₂Iso (Iso.prod v v') ≪≫ F.mapId _⟩⟩

/-- An equivalence in the middle of a composite can be cancelled. -/
theorem equivalent_cancel {f : 𝒯.Hom a b} {g : 𝒯.Hom b a} {f' : 𝒯.Hom b c} {g' : 𝒯.Hom c b}
    (h : Bicategory.Equivalent _ (compObj 𝒯.comp f g) (idObj 𝒯.id a))
    (h' : Bicategory.Equivalent _ (compObj 𝒯.comp f' g') (idObj 𝒯.id b)) :
    Bicategory.Equivalent _ (compObj 𝒯.comp (compObj 𝒯.comp f f') (compObj 𝒯.comp g' g))
      (idObj 𝒯.id a) :=
  have refl {x y : 𝒯.Obj} (f : 𝒯.Hom x y) : Bicategory.Equivalent _ f f :=
    ⟨𝟙 f, 𝟙 f, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
  equivalent_trans (equivalent_app (𝒯.associator a b c a) ((f, f'), compObj 𝒯.comp g' g))
    (equivalent_trans (equivalent_comp (refl f) (equivalent_trans
      (Pseudofunctor.equivalent_symm' (equivalent_app (𝒯.associator b c b a) ((f', g'), g)))
      (equivalent_trans (equivalent_comp h' (refl g)) (equivalent_app (𝒯.leftUnitor b a) g)))) h)

/-- Equivalence of objects is an equivalence relation. -/
theorem equivalence_areEquivalent : Equivalence (AreEquivalent (𝒯 := 𝒯)) where
  refl a := ⟨idObj 𝒯.id a, idObj 𝒯.id a, equivalent_app (𝒯.leftUnitor a a) _,
    equivalent_app (𝒯.leftUnitor a a) _⟩
  symm := fun ⟨f, g, h₁, h₂⟩ => ⟨g, f, h₂, h₁⟩
  trans := fun ⟨_, _, h₁, h₂⟩ ⟨_, _, h₁', h₂'⟩ =>
    ⟨_, _, equivalent_cancel h₁ h₁', equivalent_cancel h₂' h₂⟩

/-- If `f` followed by `g` is equivalent to the identity, composing with both changes nothing, up to
equivalence. -/
theorem equivalent_comp_comp {f : 𝒯.Hom a b} {g : 𝒯.Hom b a}
    (h : Bicategory.Equivalent _ (compObj 𝒯.comp f g) (idObj 𝒯.id a)) (x : 𝒯.Hom c a) :
    Bicategory.Equivalent _ (compObj 𝒯.comp (compObj 𝒯.comp x f) g) x :=
  equivalent_trans (equivalent_app (𝒯.associator c a b a) ((x, f), g))
    (equivalent_trans (equivalent_comp ⟨𝟙 x, 𝟙 x, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩ h)
      (equivalent_app (𝒯.rightUnitor c a) x))

/-- Two objects are equivalent if and only if composition with some 1-morphism from one to the other
is, up to equivalence, a bijection from the 1-morphisms to the one onto those to the other. -/
theorem areEquivalent_iff_exists_comp :
    AreEquivalent a b ↔ ∃ f : 𝒯.Hom a b, ∀ c : 𝒯.Obj,
      (∀ x y : 𝒯.Hom c a, Bicategory.Equivalent _ (compObj 𝒯.comp x f) (compObj 𝒯.comp y f) →
        Bicategory.Equivalent _ x y) ∧
      ∀ y : 𝒯.Hom c b, ∃ x : 𝒯.Hom c a, Bicategory.Equivalent _ (compObj 𝒯.comp x f) y := by
  have refl {x y : 𝒯.Obj} (f : 𝒯.Hom x y) : Bicategory.Equivalent _ f f :=
    ⟨𝟙 f, 𝟙 f, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
  constructor
  · rintro ⟨f, g, h, h'⟩
    exact ⟨f, fun c => ⟨fun x y hxy => equivalent_trans
      (Pseudofunctor.equivalent_symm' (equivalent_comp_comp h x))
      (equivalent_trans (equivalent_comp hxy (refl g)) (equivalent_comp_comp h y)),
      fun y => ⟨compObj 𝒯.comp y g, equivalent_comp_comp h' y⟩⟩⟩
  · rintro ⟨f, h⟩
    obtain ⟨g, hg⟩ := (h b).2 (idObj 𝒯.id b)
    exact ⟨f, g, (h a).1 _ _ (equivalent_trans (equivalent_comp_comp hg f)
      (Pseudofunctor.equivalent_symm' (equivalent_app (𝒯.leftUnitor a b) f))), hg⟩

end General

section Bicategories

variable {A : Type u} [Bicategory.{w, v} A] {B : Type u'} [Bicategory.{w', v'} B]

/-- In a bicategory, as a tricategory, equivalence of objects is the usual one. -/
theorem areEquivalent_ofBicategory_iff {a b : B} :
    AreEquivalent (𝒯 := ofBicategory B) a b ↔ Bicategory.Equivalent B a b := by
  constructor
  · rintro ⟨f, g, h₁, h₂⟩
    obtain ⟨e⟩ := equivalent_locallyDiscrete_iff.1 h₁
    obtain ⟨e'⟩ := equivalent_locallyDiscrete_iff.1 h₂
    exact ⟨f.as, g.as, ⟨e.symm⟩, ⟨e'⟩⟩
  · rintro ⟨f, g, ⟨e⟩, ⟨e'⟩⟩
    exact ⟨⟨f⟩, ⟨g⟩, equivalent_locallyDiscrete_iff.2 ⟨e.symm⟩,
      equivalent_locallyDiscrete_iff.2 ⟨e'⟩⟩

/-- Among categories, equivalence of objects is equivalence of categories. -/
theorem areEquivalent_cat_iff {C D : Cat.{v, u}} :
    AreEquivalent (𝒯 := ofBicategory Cat.{v, u}) C D ↔
      Nonempty (CategoryTheory.Equivalence C D) :=
  areEquivalent_ofBicategory_iff.trans
    ⟨fun ⟨f, g, ⟨e⟩, ⟨e'⟩⟩ =>
      ⟨.mk f.toFunctor g.toFunctor (Cat.Hom.toNatIso e) (Cat.Hom.toNatIso e')⟩,
    fun ⟨e⟩ => ⟨e.functor.toCatHom, e.inverse.toCatHom, ⟨Cat.Hom.isoMk e.unitIso⟩,
      ⟨Cat.Hom.isoMk e.counitIso⟩⟩⟩

/-- A point is not equivalent to the category `0 ⟶ 1`, although `0` is initial there. -/
theorem not_areEquivalent_point_arrow :
    ¬ AreEquivalent (𝒯 := ofBicategory Cat.{0, 0}) (Cat.of (Discrete Unit)) (Cat.of (Fin 2)) := by
  intro h
  obtain ⟨e⟩ := areEquivalent_cat_iff.1 h
  exact Fin.zero_ne_one (Iso.to_eq (X := Fin 2) (e.inverse.preimageIso
    (eqToIso (Discrete.ext (Subsingleton.elim _ _)))))

/-- A pseudofunctor is an equivalence of tricategories if and only if it is one of bicategories. -/
theorem isTriequivalence_ofPseudofunctor_iff (Φ : A ⥤ᵖ B) :
    (Trifunctor.ofPseudofunctor Φ).IsTriequivalence ↔ Φ.IsEquivalence := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact Pseudofunctor.isEquivalence_of_essSurj_of_mapFunctor _
      (fun b => (h₂ b).imp fun _ => areEquivalent_ofBicategory_iff.1)
      fun a b => (isEquivalence_value_iff Φ a b).1 (h₁ a b)
  · intro h
    obtain ⟨h₁, h₂⟩ := h.isBiequivalence
    exact ⟨fun a b => (isEquivalence_value_iff Φ a b).2 (h₂ a b), fun b => (h₁ b).imp fun _ ⟨e⟩ =>
      areEquivalent_ofBicategory_iff.2 ⟨e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩⟩

/-- A functor is an equivalence of tricategories if and only if it is one of categories. -/
theorem isTriequivalence_ofFunctor_iff {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (F : C ⥤ D) :
    (Trifunctor.ofPseudofunctor F.toPseudofunctor).IsTriequivalence ↔ F.IsEquivalence :=
  (isTriequivalence_ofPseudofunctor_iff _).trans (isEquivalence_toPseudofunctor_iff F)

end Bicategories

section Deloopings

open DoubleDeloop

variable {M : Type u} [AddCommGroup M] {A : Type u'} [AddCommGroup A]

/-- An additive map is an equivalence of double deloopings if and only if it is bijective. -/
theorem isEquivalence_cellMap_iff (f : M →+ A) :
    (cellMap f).toPseudofunctor.IsEquivalence ↔ Function.Bijective f := by
  constructor
  · intro h
    have h := h.isBiequivalence.2 ⟨⟩ ⟨⟩
    exact (Functor.FullyFaithful.ofFullyFaithful
      ((cellMap f).toPseudofunctor.mapFunctor ⟨⟩ ⟨⟩)).map_bijective ⟨⟩ ⟨⟩
  · intro h
    exact Pseudofunctor.isEquivalence_of_essSurj_of_mapFunctor _
      (fun _ => ⟨⟨⟩, 𝟙 _, 𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩)
      fun _ _ => ⟨⟨fun h' => h.1 h'⟩, ⟨fun x => h.2 x⟩, ⟨fun _ => ⟨⟨⟩, ⟨Iso.refl _⟩⟩⟩⟩

/-- An additive map is an equivalence of triple deloopings if and only if it is bijective. -/
theorem isTriequivalence_ofAddMonoidHom_iff (f : M →+ A) :
    (TrifunctorTests.ofAddMonoidHom f).IsTriequivalence ↔ Function.Bijective f := by
  have h : Function.Bijective fun x : strings M 1 => x.1 0 1 := by
    refine ⟨fun x y h => Subtype.ext (funext fun i => funext fun j => ?_), fun y =>
      ⟨⟨fun i j => ![0, y] j - ![0, y] i, fun _ _ _ => sub_add_sub_cancel' _ _ _⟩, sub_zero y⟩⟩
    have hz (x : strings M 1) (i : Fin 2) : x.1 i i = 0 := by simpa using x.2 i i i
    have hn (x : strings M 1) : x.1 1 0 = -x.1 0 1 :=
      eq_neg_of_add_eq_zero_right ((x.2 0 1 0).trans (hz x 0))
    fin_cases i <;> fin_cases j
    exacts [(hz x 0).trans (hz y 0).symm, h, (hn x).trans ((congrArg _ h).trans (hn y).symm),
      (hz x 1).trans (hz y 1).symm]
  constructor
  · intro h'
    exact (Function.Bijective.of_comp_iff _ h).1 ((isEquivalence_cellMap_iff _).1
      (h'.isEquivalence_hom ⟨⟩ ⟨⟩))
  · intro h'
    exact ⟨fun _ _ => (isEquivalence_cellMap_iff _).2 (h'.comp h), fun _ =>
      ⟨⟨⟩, equivalence_areEquivalent.refl _⟩⟩

end Deloopings

end StatementNotions.TriequivalenceTests

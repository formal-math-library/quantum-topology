/-
Tests for bicolimits.
-/
import Canon.Published2.Bicolimit
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Limits.IsLimit

/-!
# Tests for bicolimits

* In a category, seen as a bicategory with identities as its only 2-morphisms, the bicolimits of a
  functor are its colimits.
* Each object is the bicolimit of the constant diagram at it whose shape is a point.
* The bicolimits of the empty diagram are the objects with a 1-morphism to each object, any two of
  which have exactly one 2-morphism between them: among the categories the one without objects, but
  not the one with a single morphism.
* Two bicolimits of one diagram are equivalent objects, and an object that is equivalent to a
  bicolimit is one too.
-/

namespace Published2.BicolimitSanity

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory Limits Published2.Bicolimit
open scoped Pseudofunctor.StrongTrans

section Category

variable {J : Type u₁} [Category.{v₁} J] {C : Type u₂} [Category.{v₂} C] {F : J ⥤ C}

/-- A cocone of a functor as a pseudonatural transformation. -/
def ofCocone (c : Cocone F) :
    F.toPseudofunctor ⟶ constant (LocallyDiscrete J) (LocallyDiscrete.mk c.pt) where
  app j := (c.ι.app j.as).toLoc
  naturality f := eqToIso (Discrete.ext (c.ι.naturality f.as))
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _

/-- In a category the bicolimits are the colimits. -/
theorem isBicolimit_iff_isColimit (c : Cocone F) :
    IsBicolimit (ofCocone c) ↔ Nonempty (IsColimit c) := by
  constructor
  · refine fun h => ⟨IsColimit.ofExistsUnique fun s => ?_⟩
    let Φ := constantMap (LocallyDiscrete J) (LocallyDiscrete.mk c.pt) (LocallyDiscrete.mk s.pt) ⋙
      precomp _ (ofCocone c)
    have : Φ.IsEquivalence := h _
    obtain ⟨f, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := Φ) (ofCocone s)
    refine ⟨f.as, fun j => congrArg Discrete.as (LocallyDiscrete.eq_of_hom (e.hom.as.app ⟨j⟩)),
      fun m hm => ?_⟩
    let Γ : Φ.obj m.toLoc ⟶ Φ.obj f := ⟨{
      app j := eqToHom (Discrete.ext ((hm j.as).trans
        (congrArg Discrete.as (LocallyDiscrete.eq_of_hom (e.hom.as.app j))).symm))
      naturality _ := Subsingleton.elim _ _ }⟩
    exact congrArg Discrete.as (LocallyDiscrete.eq_of_hom (Φ.preimage Γ))
  · rintro ⟨hc⟩ E
    refine
      { faithful := ⟨fun _ => Subsingleton.elim _ _⟩
        full := ⟨fun {f g} Γ => ?_⟩
        essSurj := ⟨fun τ => ?_⟩ }
    · obtain rfl : f = g := Discrete.ext (hc.hom_ext fun j =>
        congrArg Discrete.as (LocallyDiscrete.eq_of_hom (Γ.as.app ⟨j⟩)))
      refine ⟨𝟙 f, ?_⟩
      ext j
      exact Subsingleton.elim _ _
    · let s : Cocone F := ⟨E.as, {
        app j := (τ.app ⟨j⟩).as
        naturality j k u :=
          congrArg Discrete.as (LocallyDiscrete.eq_of_hom (τ.naturality u.toLoc).hom) }⟩
      exact ⟨(hc.desc s).toLoc, ⟨Pseudofunctor.StrongTrans.isoMk
        (fun j => eqToIso (Discrete.ext (hc.fac s j.as))) fun _ => Subsingleton.elim _ _⟩⟩

end Category

section Empty

variable {B : Type u₂} [Bicategory.{w₂, v₂} B] {F G : LocallyDiscrete (Discrete PEmpty.{1}) ⥤ᵖ B}

/-- Between two cocones of the empty diagram there is exactly one modification. -/
theorem nonempty_unique_modification (σ τ : F ⟶ G) : Nonempty (Unique (σ ⟶ τ)) :=
  ⟨{ default := { as := { app a := a.as.as.elim, naturality {a _} _ := a.as.as.elim } }
     uniq _ := Pseudofunctor.StrongTrans.homCategory.ext fun a => a.as.as.elim }⟩

/-- The bicolimits of the empty diagram are the objects with a 1-morphism to each object, any two of
which have exactly one 2-morphism between them. -/
theorem isBicolimit_empty_iff {D : B} (σ : F ⟶ constant _ D) :
    IsBicolimit σ ↔ ∀ E : B, Nonempty (D ⟶ E) ∧ ∀ f g : D ⟶ E, Nonempty (Unique (f ⟶ g)) := by
  refine forall_congr' fun E => ⟨fun h => ⟨?_, fun f g => ?_⟩, fun ⟨⟨f₀⟩, h⟩ => ?_⟩
  · exact ⟨Functor.objPreimage (constantMap _ D E ⋙ precomp _ σ)
      { app a := a.as.as.elim
        naturality {a _} _ := a.as.as.elim
        naturality_naturality {a _ _ _} _ := a.as.as.elim
        naturality_id a := a.as.as.elim
        naturality_comp {a _ _} _ _ := a.as.as.elim }⟩
  · obtain ⟨hu⟩ := nonempty_unique_modification ((constantMap _ D E ⋙ precomp _ σ).obj f)
      ((constantMap _ D E ⋙ precomp _ σ).obj g)
    exact ⟨((Functor.FullyFaithful.ofFullyFaithful
      (constantMap _ D E ⋙ precomp _ σ)).homEquiv (X := f) (Y := g)).unique⟩
  · exact
      { faithful := ⟨fun {f g} a b _ => by
          obtain ⟨h⟩ := h f g
          exact Subsingleton.elim a b⟩
        full := ⟨fun {f g} a => by
          obtain ⟨h⟩ := h f g
          exact ⟨default, Pseudofunctor.StrongTrans.homCategory.ext fun a => a.as.as.elim⟩⟩
        essSurj := ⟨fun τ => ⟨f₀, ⟨Pseudofunctor.StrongTrans.isoMk (fun a => a.as.as.elim)
          fun {a _} _ => a.as.as.elim⟩⟩⟩ }

/-- The category without objects is a bicolimit of the empty diagram of categories. -/
theorem isBicolimit_cat_empty {F : LocallyDiscrete (Discrete PEmpty.{1}) ⥤ᵖ Cat.{0, 0}}
    (σ : F ⟶ constant _ (Cat.of (Discrete PEmpty.{1}))) : IsBicolimit σ :=
  (isBicolimit_empty_iff σ).2 fun E => ⟨⟨(Discrete.functor PEmpty.elim : _ ⥤ E).toCatHom⟩,
    fun _ _ => ⟨{
      default := ⟨{ app a := a.as.elim, naturality a := a.as.elim }⟩
      uniq _ := Cat.Hom₂.ext (NatTrans.ext (funext fun a => a.as.elim)) }⟩⟩

/-- The category with a single morphism is no bicolimit of the empty diagram of categories. -/
theorem not_isBicolimit_cat_point {F : LocallyDiscrete (Discrete PEmpty.{1}) ⥤ᵖ Cat.{0, 0}}
    (σ : F ⟶ constant _ (Cat.of (Discrete PUnit.{1}))) : ¬ IsBicolimit σ := fun h => by
  obtain ⟨f⟩ := ((isBicolimit_empty_iff σ).1 h (Cat.of (Discrete PEmpty.{1}))).1
  exact (f.toFunctor.obj ⟨⟨⟩⟩).as.elim

end Empty

section Bicategory

variable {J : Type u₁} [Bicategory.{w₁, v₁} J] {B : Type u₂} [Bicategory.{w₂, v₂} B] {F : J ⥤ᵖ B}
  {D D' E : B}

/-- Each object is the bicolimit of the constant diagram at it whose shape is a point. -/
theorem isBicolimit_id (D : B) :
    IsBicolimit (𝟙 (constant (LocallyDiscrete (Discrete PUnit)) D)) := by
  intro E
  have hE (f : D ⟶ E) (θ : 𝟙 D ≫ f ⟶ f ≫ 𝟙 E)
      (h : θ ≫ f ◁ 𝟙 (𝟙 E) = 𝟙 (𝟙 D) ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv) :
      𝟙 D ◁ 𝟙 f ≫ θ = ((λ_ f).hom ≫ (ρ_ f).inv) ≫ 𝟙 f ▷ 𝟙 E := by
    simpa using h
  have : (constantMap (LocallyDiscrete (Discrete PUnit)) D E).IsEquivalence :=
    { faithful := ⟨fun h => congrArg (fun Γ => Γ.as.app ⟨⟨⟨⟩⟩⟩) h⟩
      full := ⟨fun Γ => ⟨Γ.as.app ⟨⟨⟨⟩⟩⟩, rfl⟩⟩
      essSurj := ⟨fun τ => ⟨τ.app ⟨⟨⟨⟩⟩⟩, ⟨Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _)
        @fun ⟨⟨⟨⟩⟩⟩ ⟨⟨⟨⟩⟩⟩ f => hE _ (τ.naturality f).hom (τ.naturality_id _)⟩⟩⟩ }
  exact Functor.isEquivalence_of_iso
    ((Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ (leftUnitorNatIso _ _).symm)

/-- The maps of constant diagrams respect composition. -/
def constantMapComp (u : D ⟶ D') (v : D' ⟶ E) :
    (constantMap J D D').obj u ≫ (constantMap J D' E).obj v ≅ (constantMap J D E).obj (u ≫ v) :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl (u ≫ v)) fun f => by
    rw [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom]
    change 𝟙 D ◁ 𝟙 (u ≫ v) ≫ (λ_ (u ≫ v)).hom ≫ (ρ_ (u ≫ v)).inv =
      ((α_ _ _ _).inv ≫ ((λ_ u).hom ≫ (ρ_ u).inv) ▷ v ≫ (α_ _ _ _).hom ≫
        u ◁ ((λ_ v).hom ≫ (ρ_ v).inv) ≫ (α_ _ _ _).inv) ≫ 𝟙 (u ≫ v) ▷ 𝟙 E
    bicategory

/-- The maps of constant diagrams respect identities. -/
def constantMapId : (constantMap J D D).obj (𝟙 D) ≅ 𝟙 (constant J D) :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl (𝟙 D)) fun f => by
    rw [Pseudofunctor.StrongTrans.categoryStruct_id_naturality_hom]
    change 𝟙 D ◁ 𝟙 (𝟙 D) ≫ (ρ_ (𝟙 D)).hom ≫ (λ_ (𝟙 D)).inv =
      ((λ_ (𝟙 D)).hom ≫ (ρ_ (𝟙 D)).inv) ≫ 𝟙 (𝟙 D) ▷ 𝟙 D
    bicategory

/-- If two bicolimits factor through each other, the composite of the factorizations is isomorphic
to the identity. -/
theorem nonempty_comp_iso_id {σ : F ⟶ constant J D} {σ' : F ⟶ constant J D'} (h : IsBicolimit σ)
    {u : D ⟶ D'} {v : D' ⟶ D} (e : σ ≫ (constantMap J D D').obj u ≅ σ')
    (e' : σ' ≫ (constantMap J D' D).obj v ≅ σ) : Nonempty (u ≫ v ≅ 𝟙 D) := by
  let Φ := constantMap J D D ⋙ precomp (constant J D) σ
  have : Φ.IsEquivalence := h D
  exact ⟨Φ.preimageIso ((whiskerLeftIso σ (constantMapComp u v).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso e _ ≪≫ e') ≪≫ (ρ_ σ).symm ≪≫ whiskerLeftIso σ constantMapId.symm)⟩

/-- Two bicolimits of one diagram are equivalent. -/
theorem nonempty_equivalence {σ : F ⟶ constant J D} {σ' : F ⟶ constant J D'} (h : IsBicolimit σ)
    (h' : IsBicolimit σ') : Nonempty (D ≌ D') := by
  have := h D'
  have := h' D
  obtain ⟨u, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (F := constantMap J D D' ⋙ precomp (constant J D') σ) σ'
  obtain ⟨v, ⟨e'⟩⟩ := Functor.EssSurj.mem_essImage
    (F := constantMap J D' D ⋙ precomp (constant J D) σ') σ
  obtain ⟨η⟩ := nonempty_comp_iso_id h e e'
  obtain ⟨ε⟩ := nonempty_comp_iso_id h' e' e
  exact ⟨.mkOfAdjointifyCounit η.symm ε⟩

/-- A bicolimit followed by an equivalence is again a bicolimit. -/
theorem isBicolimit_comp_equivalence {σ : F ⟶ constant J D} (h : IsBicolimit σ) (u : D ≌ D') :
    IsBicolimit (σ ≫ (constantMap J D D').obj u.hom) := by
  intro E
  have := h E
  have : (precomp E u.hom).IsEquivalence :=
    (CategoryTheory.Equivalence.mk (precomp E u.hom) (precomp E u.inv)
      ((leftUnitorNatIso _ E).symm ≪≫ (precomposing _ _ E).mapIso u.counit.symm ≪≫
        associatorNatIsoRight _ _ E)
      ((associatorNatIsoRight _ _ E).symm ≪≫ (precomposing _ _ E).mapIso u.unit.symm ≪≫
        leftUnitorNatIso _ E)).isEquivalence_functor
  refine Functor.isEquivalence_of_iso
    (F := precomp E u.hom ⋙ constantMap J D E ⋙ precomp (constant J E) σ)
    (NatIso.ofComponents (fun v => whiskerLeftIso σ (constantMapComp u.hom v).symm ≪≫
      (α_ _ _ _).symm) fun {v w} η => ?_)
  have key : (constantMap J D E).map (u.hom ◁ η) ≫ (constantMapComp u.hom w).inv =
      (constantMapComp u.hom v).inv ≫
        (constantMap J D D').obj u.hom ◁ (constantMap J D' E).map η := by
    ext j
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  change σ ◁ (constantMap J D E).map (u.hom ◁ η) ≫ σ ◁ (constantMapComp u.hom w).inv ≫
    (α_ _ _ _).inv = (σ ◁ (constantMapComp u.hom v).inv ≫ (α_ _ _ _).inv) ≫
      (σ ≫ (constantMap J D D').obj u.hom) ◁ (constantMap J D' E).map η
  rw [← whiskerLeft_comp_assoc, key, comp_whiskerLeft]
  simp

end Bicategory

end Published2.BicolimitSanity

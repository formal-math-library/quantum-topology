import Canon.TangleGeneral.Free.Proofs.Freeness.Supported
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

/-!
# Predicates that descend to small subdiagrams

A predicate on the elements of a functor of diagrams of simplicial sets is *supported* when maps
keep it and, where it holds at the image of an element of a countable diagram, it holds already at
a countable stage in between.  Such predicates are closed under conjunctions, equations between
natural families, pullbacks along them, existential quantifiers over countably supported functors
and countable conjunctions.  The part that one cuts out of a countably supported functor is
countably supported, and so is the quotient by the equivalence that one generates.  So a statement
built in this way from supported ones holds at a subdiagram onto which countable diagrams retract
as soon as it holds in the whole diagram.

## Main definitions

* `TangleGeneral.Freeness.IsSupportedPred P`

## Main results

* `TangleGeneral.Freeness.IsSupportedPred.exists_`: existential quantifiers.
* `TangleGeneral.Freeness.IsCountablySupported.of_surjective`,
  `TangleGeneral.Freeness.IsCountablySupported.of_injective`: quotients and parts.
* `TangleGeneral.Freeness.IsSupportedPred.of_incl`: descent to retracting subdiagrams.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace TangleGeneral.Freeness

variable {N : ℕ} {F G H : NUpleSimplicialSpace.{u} N ⥤ Type u}

/-- **A supported predicate**: maps keep it, and it holds at the image of an element of a
countable diagram only if it holds at the image in a countable stage. -/
structure IsSupportedPred (P : ∀ X, F.obj X → Prop) : Prop where
  /-- Maps keep the predicate. -/
  map : ∀ {X X' : NUpleSimplicialSpace.{u} N} (f : X ⟶ X') {a : F.obj X}, P X a →
    P X' (F.map f a)
  /-- Where it holds at the image of a countable diagram it holds at a countable stage. -/
  exists_stage : ∀ {W X : NUpleSimplicialSpace.{u} N} (f : W ⟶ X), IsCountableDiagram W →
    ∀ a : F.obj W, P X (F.map f a) →
      ∃ W', ∃ (g : W ⟶ W') (f' : W' ⟶ X),
        IsCountableDiagram W' ∧ g ≫ f' = f ∧ P W' (F.map g a)

namespace IsSupportedPred

variable {P Q : ∀ X, F.obj X → Prop}

/-- Conjunctions of supported predicates are supported. -/
theorem and (hP : IsSupportedPred P) (hQ : IsSupportedPred Q) :
    IsSupportedPred fun X a ↦ P X a ∧ Q X a where
  map f _ h := ⟨hP.map f h.1, hQ.map f h.2⟩
  exists_stage f hW a h := by
    obtain ⟨W', g, f', hW', hg, hP'⟩ := hP.exists_stage f hW a h.1
    obtain ⟨W'', g', f'', hW'', hg', hQ'⟩ := hQ.exists_stage f' hW' (F.map g a) (by
      rw [← Functor.map_comp_apply, hg]
      exact h.2)
    refine ⟨W'', g ≫ g', f'', hW'', by rw [Category.assoc, hg', hg], ?_⟩
    rw [Functor.map_comp_apply]
    exact ⟨hP.map g' hP', hQ'⟩

/-- A supported predicate at a natural family is supported. -/
theorem comap {R : ∀ X, G.obj X → Prop} (hR : IsSupportedPred R) (u : ∀ X, F.obj X → G.obj X)
    (hu : ∀ {X X' : NUpleSimplicialSpace.{u} N} (f : X ⟶ X') (a : F.obj X),
      u X' (F.map f a) = G.map f (u X a)) :
    IsSupportedPred fun X a ↦ R X (u X a) where
  map f a h := by
    rw [hu]
    exact hR.map f h
  exists_stage f hW a h := by
    rw [hu] at h
    obtain ⟨W', g, f', hW', hg, hR'⟩ := hR.exists_stage f hW _ h
    refine ⟨W', g, f', hW', hg, ?_⟩
    rw [hu]
    exact hR'

/-- Equations between natural families in a countably supported functor are supported. -/
theorem eq (hG : IsCountablySupported G) (u v : ∀ X, F.obj X → G.obj X)
    (hu : ∀ {X X' : NUpleSimplicialSpace.{u} N} (f : X ⟶ X') (a : F.obj X),
      u X' (F.map f a) = G.map f (u X a))
    (hv : ∀ {X X' : NUpleSimplicialSpace.{u} N} (f : X ⟶ X') (a : F.obj X),
      v X' (F.map f a) = G.map f (v X a)) :
    IsSupportedPred fun X a ↦ u X a = v X a where
  map f a h := by rw [hu, hv, h]
  exists_stage f hW a h := by
    rw [hu, hv] at h
    obtain ⟨W', g, f', hW', hg, h'⟩ := hG.exists_map_eq f hW _ _ h
    exact ⟨W', g, f', hW', hg, by rw [hu, hv, h']⟩

/-- **Existential quantifiers over countably supported functors** keep predicates supported. -/
theorem exists_ (hH : IsCountablySupported H) (R : ∀ X, F.obj X → H.obj X → Prop)
    (hR : IsSupportedPred (F := FunctorToTypes.prod F H) fun X p ↦ R X p.1 p.2) :
    IsSupportedPred fun X a ↦ ∃ b, R X a b where
  map {X X'} f a h := by
    obtain ⟨b, hb⟩ := h
    exact ⟨H.map f b, hR.map f (a := (a, b)) hb⟩
  exists_stage {W X} f hW a h := by
    obtain ⟨b, hb⟩ := h
    obtain ⟨W₁, f₁, b₁, hW₁, rfl⟩ := hH.exists_preimage X b
    obtain ⟨S, g₁, g₂, hS, rfl, rfl⟩ := exists_cover₂ hW hW₁ f f₁
    rw [Functor.map_comp_apply, Functor.map_comp_apply] at hb
    obtain ⟨W', g, f', hW', hg, h'⟩ := hR.exists_stage S.incl hS (F.map g₁ a, H.map g₂ b₁) hb
    refine ⟨W', g₁ ≫ g, f', hW', by rw [Category.assoc, hg], H.map g (H.map g₂ b₁), ?_⟩
    rw [Functor.map_comp_apply]
    exact h'

/-- **Supported predicates descend to retracting subdiagrams.** -/
theorem of_incl (hP : IsSupportedPred P) (hF : IsCountablySupported F)
    {X : NUpleSimplicialSpace.{u} N} {Y : SubDiagram X} (hY : RetractsCountable Y)
    (y : F.obj Y.diagram) (h : P X (F.map Y.incl y)) : P Y.diagram y := by
  obtain ⟨W, g₀, b, hW, rfl⟩ := hF.exists_preimage _ y
  rw [← Functor.map_comp_apply] at h
  obtain ⟨W', g, f', hW', hg, h'⟩ := hP.exists_stage _ hW b h
  obtain ⟨r, rfl⟩ := hY.exists_retraction hW' g f' g₀ hg
  rw [Functor.map_comp_apply]
  exact hP.map r h'

end IsSupportedPred

/-- The image of a construction with countable support has countable support when the identified
values are those joined by chains of a supported relation. -/
theorem IsCountablySupported.of_surjective (hF : IsCountablySupported F) (q : F ⟶ G)
    (hq : ∀ X, Function.Surjective (q.app X)) (R : ∀ X, F.obj X → F.obj X → Prop)
    (hR : IsSupportedPred (F := FunctorToTypes.prod F F) fun X p ↦ R X p.1 p.2)
    (hqR : ∀ X a b, R X a b → q.app X a = q.app X b)
    (hRq : ∀ X a b, q.app X a = q.app X b → Relation.EqvGen (R X) a b) :
    IsCountablySupported G where
  exists_preimage X a := by
    obtain ⟨a, rfl⟩ := hq X a
    obtain ⟨W, f, b, hW, rfl⟩ := hF.exists_preimage X a
    exact ⟨W, f, q.app W b, hW, (NatTrans.naturality_apply q f b).symm⟩
  exists_map_eq {W X} f hW a b h := by
    obtain ⟨a, rfl⟩ := hq W a
    obtain ⟨b, rfl⟩ := hq W b
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply] at h
    suffices ∀ x y, Relation.EqvGen (R X) x y →
        ∀ (W : NUpleSimplicialSpace.{u} N) (f : W ⟶ X), IsCountableDiagram W →
        ∀ a b : F.obj W, F.map f a = x → F.map f b = y → ∃ (W' : NUpleSimplicialSpace.{u} N)
          (g : W ⟶ W') (f' : W' ⟶ X), IsCountableDiagram W' ∧ g ≫ f' = f ∧
            q.app W' (F.map g a) = q.app W' (F.map g b) by
      obtain ⟨W', g, f', hW', hg, he⟩ := this _ _ (hRq _ _ _ h) W f hW a b rfl rfl
      exact ⟨W', g, f', hW', hg, by
        rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, he]⟩
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      intro W f hW a b ha hb
      obtain ⟨W', g, f', hW', hg, h'⟩ := hR.exists_stage f hW (a, b) (by
        show R X (F.map f a) (F.map f b)
        rw [ha, hb]
        exact hxy)
      exact ⟨W', g, f', hW', hg, hqR _ _ _ h'⟩
    | refl x =>
      intro W f hW a b ha hb
      obtain ⟨W', g, f', hW', hg, h'⟩ := hF.exists_map_eq f hW a b (ha.trans hb.symm)
      exact ⟨W', g, f', hW', hg, congrArg _ h'⟩
    | symm x y _ ih =>
      intro W f hW a b ha hb
      obtain ⟨W', g, f', hW', hg, h'⟩ := ih W f hW b a hb ha
      exact ⟨W', g, f', hW', hg, h'.symm⟩
    | trans x z y _ _ ih₁ ih₂ =>
      intro W f hW a b ha hb
      obtain ⟨W₁, f₁, c, hW₁, hc⟩ := hF.exists_preimage X z
      obtain ⟨S, g₁, g₂, hW₂, hg₁, hg₂⟩ := exists_cover₂ hW hW₁ f f₁
      obtain ⟨W₃, g₃, f₃, hW₃, hg₃, h₁⟩ := ih₁ S.diagram S.incl hW₂ (F.map g₁ a) (F.map g₂ c)
        (by rw [← Functor.map_comp_apply, hg₁, ha])
        (by rw [← Functor.map_comp_apply, hg₂, hc])
      obtain ⟨W₄, g₄, f₄, hW₄, hg₄, h₂⟩ := ih₂ W₃ f₃ hW₃ (F.map g₃ (F.map g₂ c))
        (F.map g₃ (F.map g₁ b))
        (by rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, hg₃, hg₂, hc])
        (by rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, hg₃, hg₁, hb])
      refine ⟨W₄, g₁ ≫ g₃ ≫ g₄, f₄, hW₄, by
        rw [Category.assoc, Category.assoc, hg₄, hg₃, hg₁], ?_⟩
      simp only [Functor.map_comp_apply]
      rw [← h₂, NatTrans.naturality_apply, h₁, ← NatTrans.naturality_apply]

/-- A part cut out by a supported predicate of a construction with countable support has
countable support. -/
theorem IsCountablySupported.of_injective (hF : IsCountablySupported F) (ι : G ⟶ F)
    (hι : ∀ X, Function.Injective (ι.app X)) {P : ∀ X, F.obj X → Prop} (hP : IsSupportedPred P)
    (hGP : ∀ X a, P X a ↔ a ∈ Set.range (ι.app X)) : IsCountablySupported G where
  exists_preimage X a := by
    obtain ⟨W, f, b, hW, hb⟩ := hF.exists_preimage X (ι.app X a)
    obtain ⟨W', g, f', hW', hg, h'⟩ := hP.exists_stage f hW b
      (hb ▸ (hGP X _).2 ⟨a, rfl⟩)
    obtain ⟨c, hc⟩ := (hGP W' _).1 h'
    refine ⟨W', f', c, hW', hι X ?_⟩
    rw [NatTrans.naturality_apply, hc, ← Functor.map_comp_apply, hg, hb]
  exists_map_eq {W X} f hW a b h := by
    obtain ⟨W', g, f', hW', hg, h'⟩ := hF.exists_map_eq f hW (ι.app W a) (ι.app W b)
      (by rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, h])
    refine ⟨W', g, f', hW', hg, hι W' ?_⟩
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h']

/-- A countable family of supported predicates holds jointly as a supported predicate. -/
theorem IsSupportedPred.forall_ {ι : Type*} [Countable ι] {P : ι → ∀ X, F.obj X → Prop}
    (hP : ∀ i, IsSupportedPred (P i)) : IsSupportedPred fun X a ↦ ∀ i, P i X a where
  map f _ h i := (hP i).map f (h i)
  exists_stage {W X} f hW a h := by
    choose W₁ g₁ f₁ hW₁ hg₁ h₁ using fun i ↦ (hP i).exists_stage f hW a (h i)
    obtain ⟨S₁, g, hS₁, hg⟩ := exists_common_cover hW₁ f₁
    obtain ⟨S, v, w, hS, hv, hw⟩ := exists_cover₂ hW hS₁ f S₁.incl
    refine ⟨S.diagram, v, S.incl, hS, hv, fun i ↦ ?_⟩
    have e : g₁ i ≫ g i ≫ w = v := S.incl_cancel (by
      rw [Category.assoc, Category.assoc, hw, hg i, hg₁ i, hv])
    rw [← e, Functor.map_comp_apply]
    exact (hP i).map _ (h₁ i)

/-- A ternary supported predicate, quantified in the middle, with a natural third entry. -/
theorem IsSupportedPred.exists_snd (hF : IsCountablySupported F)
    {C : ∀ X, F.obj X × F.obj X × F.obj X → Prop}
    (hC : IsSupportedPred (F := FunctorToTypes.prod F (FunctorToTypes.prod F F)) C)
    (k : ∀ X, F.obj X → F.obj X)
    (hk : ∀ {X X' : NUpleSimplicialSpace.{u} N} (f : X ⟶ X') (a : F.obj X),
      k X' (F.map f a) = F.map f (k X a)) :
    IsSupportedPred (F := F) fun X a ↦ ∃ b, C X (a, b, k X a) :=
  IsSupportedPred.exists_ hF (fun X a b ↦ C X (a, b, k X a))
    (hC.comap (F := FunctorToTypes.prod F F) (fun X p ↦ (p.1, p.2, k X p.1))
      fun f p ↦ Prod.ext rfl (Prod.ext rfl (hk f p.1)))

/-- A ternary supported predicate, quantified in front, with a natural third entry. -/
theorem IsSupportedPred.exists_fst (hF : IsCountablySupported F)
    {C : ∀ X, F.obj X × F.obj X × F.obj X → Prop}
    (hC : IsSupportedPred (F := FunctorToTypes.prod F (FunctorToTypes.prod F F)) C)
    (k : ∀ X, F.obj X → F.obj X)
    (hk : ∀ {X X' : NUpleSimplicialSpace.{u} N} (f : X ⟶ X') (a : F.obj X),
      k X' (F.map f a) = F.map f (k X a)) :
    IsSupportedPred (F := F) fun X a ↦ ∃ b, C X (b, a, k X a) :=
  IsSupportedPred.exists_ hF (fun X a b ↦ C X (b, a, k X a))
    (hC.comap (F := FunctorToTypes.prod F F) (fun X p ↦ (p.2, p.1, k X p.1))
      fun f p ↦ Prod.ext rfl (Prod.ext rfl (hk f p.1)))

end TangleGeneral.Freeness

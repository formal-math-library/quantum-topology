/-
Pure subdiagrams of diagrams of simplicial spaces on Segal's category.
-/
import Canon.HigherCat.Gamma
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.Closure
import Mathlib.Data.Countable.Defs
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Pure subdiagrams

A functor from Segal's category to n-uple simplicial spaces is a family of sets on a countable
category. A set of its elements closed under the structure maps gives a subdiagram. When the
set is pure, a lifting property for functors with countable supports passes from the whole
diagram to the subdiagram.

## Main definitions

* `BraidedDualizability.FFTEngine.Diagram n`: the diagrams.
* `BraidedDualizability.FFTEngine.sub B hB`: the subdiagram of a closed set of elements.
* `BraidedDualizability.FFTEngine.IsSupported Φ`: a set-valued functor of diagrams preserves
  monomorphisms and its elements have countable supports.

## Main results

* `BraidedDualizability.FFTEngine.exists_small_pure`: small pure sets of elements exist.
* `BraidedDualizability.FFTEngine.IsSupported.exists_lift`: the lifting property.
-/

universe v

open CategoryTheory Opposite HigherCat

namespace BraidedDualizability.FFTEngine

/-- Diagrams of n-uple simplicial spaces on Segal's category. -/
abbrev Diagram (n : ℕ) := SegalGamma ⥤ NUpleSimplicialSpace.{v} n

/-- The index category of the sets of simplices of a diagram. -/
abbrev Idx (n : ℕ) : Type :=
  (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) × SimplexCategoryᵒᵖ

variable {n : ℕ}

/-- The sets of simplices of a diagram, as one functor. -/
def flat : Diagram.{v} n ⥤ (Idx n ⥤ Type v) :=
  Functor.uncurry ⋙ Functor.uncurry

/-- An element of a diagram. -/
abbrev El (X : Diagram.{v} n) : Type v :=
  Σ d : Idx n, (flat.obj X).obj d

/-- The image of an element under an arrow of the index category. -/
def act (X : Diagram.{v} n) (d d' : Idx n) (f : d ⟶ d') (x : (flat.obj X).obj d) :
    (flat.obj X).obj d' :=
  (flat.obj X).map f x

/-- A set of elements is closed under the structure maps. -/
def IsClosedSet {X : Diagram.{v} n} (B : Set (El X)) : Prop :=
  ∀ {d d' : Idx n} (f : d ⟶ d') (x : (flat.obj X).obj d),
    (⟨d, x⟩ : El X) ∈ B → (⟨d', act X d d' f x⟩ : El X) ∈ B

/-- The subfunctor of the sets of simplices given by a closed set. -/
def subFlat {X : Diagram.{v} n} (B : Set (El X)) (hB : IsClosedSet B) : Idx n ⥤ Type v where
  obj d := {x : (flat.obj X).obj d // (⟨d, x⟩ : El X) ∈ B}
  map f := ↾fun x => ⟨(flat.obj X).map f x.1, hB f x.1 x.2⟩
  map_id d := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (by simp)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (Functor.map_comp_apply (flat.obj X) f g x.1)

/-- The subdiagram of a closed set of elements. -/
def sub {X : Diagram.{v} n} (B : Set (El X)) (hB : IsClosedSet B) : Diagram.{v} n :=
  Functor.curry.obj (Functor.curry.obj (subFlat B hB))

variable {X : Diagram.{v} n}

/-- The inclusion of a subdiagram. -/
def subι (B : Set (El X)) (hB : IsClosedSet B) : sub B hB ⟶ X where
  app m :=
    { app := fun K =>
        { app := fun j => ↾fun x => x.1
          naturality := fun j j' ψ => ConcreteCategory.hom_ext _ _ fun x => by
            change (flat.obj X).map (X := ((m, K), j)) (Y := ((m, K), j'))
              ((𝟙 (m, K), ψ) : ((m, K), j) ⟶ ((m, K), j')) x.1 = _
            simp [flat]
            rfl }
      naturality := fun K K' g => by
        ext j x
        change (flat.obj X).map (X := ((m, K), j)) (Y := ((m, K'), j))
          ((((𝟙 m, g) : (m, K) ⟶ (m, K')), 𝟙 j) : ((m, K), j) ⟶ ((m, K'), j)) x.1 = _
        simp [flat]
        rfl }
  naturality m m' g := by
    ext K j x
    change (flat.obj X).map (X := ((m, K), j)) (Y := ((m', K), j))
      ((((g, 𝟙 K) : (m, K) ⟶ (m', K)), 𝟙 j) : ((m, K), j) ⟶ ((m', K), j)) x.1 = _
    simp [flat]
    rfl

/-- The map of subdiagrams of an assignment of elements that commutes with the structure
maps. -/
def subHom {Y : Diagram.{v} n} (S : Set (El X)) (hS : IsClosedSet S) (B : Set (El Y))
    (hB : IsClosedSet B)
    (r : ∀ d, {x : (flat.obj X).obj d // (⟨d, x⟩ : El X) ∈ S} → (flat.obj Y).obj d)
    (hr : ∀ d x, (⟨d, r d x⟩ : El Y) ∈ B)
    (hnat : ∀ {d d' : Idx n} (f : d ⟶ d') (x : {x : (flat.obj X).obj d // (⟨d, x⟩ : El X) ∈ S}),
      r d' ⟨_, hS f x.1 x.2⟩ = act Y d d' f (r d x)) :
    sub S hS ⟶ sub B hB :=
  Functor.curry.map (Functor.curry.map
    ({ app := fun d => ↾fun x => ⟨r d x, hr d x⟩
       naturality := fun d d' f => ConcreteCategory.hom_ext _ _ fun x =>
         Subtype.ext (hnat f x) } : subFlat S hS ⟶ subFlat B hB))

/-- The inclusion of one subdiagram in another. -/
def subLe {S B : Set (El X)} (hS : IsClosedSet S) (hB : IsClosedSet B) (h : S ⊆ B) :
    sub S hS ⟶ sub B hB :=
  subHom S hS B hB (fun _ x => x.1) (fun _ x => h x.2) fun _ _ => rfl

/-- The image of an element under a map of diagrams. -/
def elMap {Y : Diagram.{v} n} (α : Y ⟶ X) (y : El Y) : El X :=
  ⟨y.1, (flat.map α).app y.1 y.2⟩

/-- A map of diagrams that is injective on all sets of simplices. -/
def IsInjective {Y : Diagram.{v} n} (α : Y ⟶ X) : Prop :=
  ∀ m K j, Function.Injective (((α.app m).app K).app j)

theorem isInjective_subι (B : Set (El X)) (hB : IsClosedSet B) : IsInjective (subι B hB) :=
  fun _ _ _ => Subtype.val_injective

theorem isInjective_subLe {S B : Set (El X)} (hS : IsClosedSet S) (hB : IsClosedSet B)
    (h : S ⊆ B) : IsInjective (subLe hS hB h) :=
  fun m K j x y e => Subtype.ext (Subtype.mk.inj e)

/-- The structure maps generate from a set its smallest closed superset. -/
def generated (S : Set (El X)) : Set (El X) :=
  {y | ∃ x ∈ S, ∃ f : x.1 ⟶ y.1, act X _ _ f x.2 = y.2}

theorem isClosedSet_generated (S : Set (El X)) : IsClosedSet (generated S) := by
  rintro d d' f x ⟨z, hz, g, hg⟩
  exact ⟨z, hz, g ≫ f, by simp only [act, Functor.map_comp_apply] at hg ⊢; rw [hg]⟩

theorem subset_generated (S : Set (El X)) : S ⊆ generated S :=
  fun x hx => ⟨x, hx, 𝟙 _, by simp [act]⟩

instance : Countable SegalGamma := inferInstanceAs (Countable ℕ)

instance (m m' : SegalGamma) : Countable (m ⟶ m') :=
  have : Finite (m ⟶ m') :=
    Finite.of_injective (fun f => fun i => f.hom.toFun i) fun f g h => by
      apply InducedCategory.hom_ext
      exact Pointed.Hom.ext h
  inferInstance

instance : Countable SimplexCategory :=
  Function.Injective.countable (f := SimplexCategory.len) fun a b h => SimplexCategory.ext h

instance (a b : SimplexCategory) : Countable (a ⟶ b) :=
  have : Finite (a ⟶ b) :=
    Finite.of_injective (fun f => (f.toOrderHom : Fin _ → Fin _)) fun f g h =>
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ h)
  inferInstance

instance (K K' : Fin n → SimplexCategory) : Countable (K ⟶ K') :=
  inferInstanceAs (Countable (∀ i, K i ⟶ K' i))

instance {C : Type} [Countable C] : Countable Cᵒᵖ :=
  Opposite.unop_injective.countable

instance {C : Type} [Category C] (a b : Cᵒᵖ) [Countable (b.unop ⟶ a.unop)] :
    Countable (a ⟶ b) :=
  Quiver.Hom.unop_inj.countable

instance (d d' : Idx n) : Countable (d ⟶ d') :=
  inferInstanceAs (Countable (((d.1.1 ⟶ d'.1.1) × (d.1.2 ⟶ d'.1.2)) × (d.2 ⟶ d'.2)))

theorem countable_generated {S : Set (El X)} (hS : S.Countable) : (generated S).Countable := by
  have := hS.to_subtype
  refine (Set.countable_range fun p : Σ x : S, Σ d : Idx n, x.1.1 ⟶ d =>
    (⟨p.2.1, act X _ _ p.2.2 p.1.1.2⟩ : El X)).mono ?_
  rintro ⟨d, y⟩ ⟨x, hx, f, hf⟩
  exact ⟨⟨⟨x, hx⟩, d, f⟩, congrArg (Sigma.mk d) hf⟩

/-- A pure set of elements. -/
abbrev IsPureSet (B : Set (El X)) : Prop :=
  IsPure (fun d d' (f : d ⟶ d') x => act X d d' f x) B

theorem IsPure.isClosedSet {B : Set (El X)} (h : IsPureSet B) : IsClosedSet B :=
  fun f x hx => h.op_mem f x hx

/-- A small set of elements is contained in a small pure one. -/
theorem exists_small_pure (S : Set (El X)) [Small.{0} S] :
    ∃ B : Set (El X), S ⊆ B ∧ Small.{0} B ∧ IsPureSet B :=
  exists_isPure _ S

/-- A set-valued functor of diagrams is supported: it preserves monomorphisms, and every
element comes from every subdiagram that contains a certain countable set. -/
structure IsSupported (Φ : Diagram.{v} n ⥤ Type v) : Prop where
  /-- Monomorphisms go to injections. -/
  injective : ∀ {X Y : Diagram.{v} n} (α : X ⟶ Y), IsInjective α → Function.Injective (Φ.map α)
  /-- Elements have countable supports. -/
  support : ∀ (X : Diagram.{v} n) (a : Φ.obj X), ∃ T : Set (El X), T.Countable ∧
    ∀ (Y : Diagram.{v} n) (α : Y ⟶ X), IsInjective α → T ⊆ Set.range (elMap α) →
      a ∈ Set.range (Φ.map α)

/-- A countable subdiagram of a diagram. -/
structure Stage (X : Diagram.{v} n) where
  /-- The elements of the subdiagram. -/
  carrier : Set (El X)
  /-- They are closed under the structure maps. -/
  closed : IsClosedSet carrier
  /-- There are countably many of them. -/
  countable : carrier.Countable

namespace Stage

instance : Preorder (Stage X) :=
  Preorder.lift Stage.carrier

/-- The stage generated by a countable set of elements. -/
def of (S : Set (El X)) (hS : S.Countable) : Stage X :=
  ⟨generated S, isClosedSet_generated S, countable_generated hS⟩

instance : Nonempty (Stage X) :=
  ⟨Stage.of ∅ Set.countable_empty⟩

instance : IsDirectedOrder (Stage X) :=
  ⟨fun T T' => ⟨Stage.of _ (T.countable.union T'.countable),
    Set.subset_union_left.trans (subset_generated _),
    Set.subset_union_right.trans (subset_generated _)⟩⟩

/-- All large stages contain a given countable set. -/
theorem eventually_subset {S : Set (El X)} (hS : S.Countable) :
    ∀ᶠ T : Stage X in Filter.atTop, S ⊆ T.carrier :=
  Filter.eventually_atTop.2 ⟨Stage.of S hS, fun _ hT => (subset_generated S).trans hT⟩

/-- The diagram of a stage. -/
abbrev obj (T : Stage X) : Diagram.{v} n :=
  sub T.carrier T.closed

/-- The inclusion of a stage. -/
abbrev ι (T : Stage X) : T.obj ⟶ X :=
  subι T.carrier T.closed

/-- The inclusion of a stage in a larger one. -/
abbrev map {T T' : Stage X} (h : T ≤ T') : T.obj ⟶ T'.obj :=
  subLe T.closed T'.closed h

/-- An element of a supported functor comes from all large stages. -/
theorem eventually_mem_range {Φ : Diagram.{v} n ⥤ Type v} (hΦ : IsSupported Φ) (a : Φ.obj X) :
    ∀ᶠ T : Stage X in Filter.atTop, a ∈ Set.range (Φ.map T.ι) := by
  obtain ⟨S, hS, h⟩ := hΦ.support X a
  filter_upwards [eventually_subset hS] with T hT
  exact h _ _ (isInjective_subι _ _) fun x hx => ⟨⟨x.1, ⟨x.2, hT hx⟩⟩, rfl⟩

/-- Large stages map to a pure subdiagram by maps fixing a given element of a supported
functor. -/
theorem eventually_exists_retraction {Φ : Diagram.{v} n ⥤ Type v} (hΦ : IsSupported Φ)
    {B : Set (El X)} (hB : IsPureSet B) (b : Φ.obj (sub B hB.isClosedSet)) :
    ∀ᶠ T : Stage X in Filter.atTop, ∃ r : T.obj ⟶ sub B hB.isClosedSet,
      ∀ a, Φ.map T.ι a = Φ.map (subι B hB.isClosedSet) b → Φ.map r a = b := by
  obtain ⟨S, hS, hs⟩ := hΦ.support _ b
  filter_upwards [eventually_subset (hS.image (elMap (subι B hB.isClosedSet)))] with T hT
  obtain ⟨m, hmB, hmfix, hmnat⟩ := hB.exists_map T.carrier T.countable
  have hTB : IsClosedSet (T.carrier ∩ B) := fun f x hx =>
    ⟨T.closed f x hx.1, hB.isClosedSet f x hx.2⟩
  let i := subLe hTB T.closed Set.inter_subset_left
  let j := subLe hTB hB.isClosedSet Set.inter_subset_right
  let r : T.obj ⟶ sub B hB.isClosedSet :=
    subHom T.carrier T.closed B hB.isClosedSet (fun d x => m d x.1) (fun d x => hmB d x.1 x.2)
      (fun f x => hmnat f x.1 x.2 (T.closed f x.1 x.2))
  have hir : i ≫ r = j := by
    ext m' K l x
    exact Subtype.ext (hmfix _ x.1 x.2.1 x.2.2)
  obtain ⟨c, hc⟩ := hs _ j (isInjective_subLe _ _ _) fun y hy =>
    ⟨⟨y.1, ⟨y.2.1, hT ⟨y, hy, rfl⟩, y.2.2⟩⟩, rfl⟩
  refine ⟨r, fun a ha => ?_⟩
  have hi : a = Φ.map i c := by
    apply hΦ.injective T.ι (isInjective_subι _ _)
    rw [ha, ← hc, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
    rfl
  rw [hi, ← Functor.map_comp_apply, hir, hc]

end Stage

/-- **Lifting into a pure subdiagram.** An element of a supported functor at a pure subdiagram
that lifts at the whole diagram lifts at the subdiagram. -/
theorem IsSupported.exists_lift {Φ Ψ : Diagram.{v} n ⥤ Type v} (hΦ : IsSupported Φ)
    (hΨ : IsSupported Ψ) (τ : Φ ⟶ Ψ) {B : Set (El X)} (hB : IsPureSet B)
    (b : Ψ.obj (sub B hB.isClosedSet))
    (h : ∃ a, τ.app X a = Ψ.map (subι B hB.isClosedSet) b) :
    ∃ a', τ.app _ a' = b := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨T, ⟨a₁, ha₁⟩, r, hr⟩ := ((Stage.eventually_mem_range hΦ a).and
    (Stage.eventually_exists_retraction hΨ hB b)).exists
  refine ⟨Φ.map r a₁, ?_⟩
  rw [NatTrans.naturality_apply, hr]
  rw [← NatTrans.naturality_apply, ha₁, ha]

end BraidedDualizability.FFTEngine

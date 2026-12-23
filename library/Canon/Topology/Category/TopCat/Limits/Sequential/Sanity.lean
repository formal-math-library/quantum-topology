import Canon.Topology.Category.TopCat.Limits.Sequential
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.PUnit

universe u u₁ v₁ u₂ v₂

open CategoryTheory Limits Opposite

namespace TopCat

section Amalgamation

variable {Γ : Type u₁} [Quiver.{v₁} Γ] (X : Γ ⥤q TopCat.{u})

/-- Each canonical map `X v → ⊔X` is continuous for the topology of the amalgamation.
Catalogue: ht-con-colimit-of-a-diagram-of-spaces. -/
theorem Amalgamation.continuous_ι (v : Γ) : Continuous (Amalgamation.ι X v) :=
  continuous_quot_mk.comp continuous_sigmaMk

/-- The amalgamation identifies `x ∈ X v` with its image `f_e(x) ∈ X w` along every edge
`e : v ⟶ w`.
Catalogue: ht-con-colimit-of-a-diagram-of-spaces. -/
theorem Amalgamation.ι_map {v w : Γ} (e : v ⟶ w) (x : X.obj v) :
    Amalgamation.ι X w ((X.map e).hom x) = Amalgamation.ι X v x :=
  (Quot.sound ⟨e, rfl⟩).symm

/-- Continuous maps `g v : X v → Z` compatible with every edge map descend to a continuous map
`⊔X → Z` (the existence half of the universal property of the colimit).
Catalogue: ht-con-colimit-of-a-diagram-of-spaces. -/
theorem Amalgamation.exists_continuous_desc {Z : Type u₂} [TopologicalSpace Z]
    (g : ∀ v, C(X.obj v, Z))
    (hg : ∀ {v w : Γ} (e : v ⟶ w) (x : X.obj v), g w ((X.map e).hom x) = g v x) :
    ∃ h : C(Amalgamation X, Z), ∀ v x, h (Amalgamation.ι X v x) = g v x :=
  ⟨⟨Quot.lift (fun a => g a.1 a.2) (by rintro a b ⟨e, he⟩; rw [← he, hg]),
    continuous_quot_lift _ (continuous_sigma fun v => (g v).continuous)⟩, fun _ _ => rfl⟩

/-- For a graph without edges nothing is identified: each map `X v → ⊔X` is injective, so the
amalgamation is the disjoint union of the vertex spaces.
Catalogue: ht-con-colimit-of-a-diagram-of-spaces. -/
theorem Amalgamation.ι_injective_of_isEmpty (hΓ : ∀ v w : Γ, IsEmpty (v ⟶ w)) (v : Γ) :
    Function.Injective (Amalgamation.ι X v) := by
  intro x y h
  have key : ∀ a b : Σ v, X.obj v,
      Relation.EqvGen (fun a b : Σ v, X.obj v => ∃ e : a.1 ⟶ b.1, (X.map e).hom a.2 = b.2) a b →
        a = b := by
    intro a b hab
    induction hab with
    | rel a b hr => obtain ⟨e, -⟩ := hr; exact ((hΓ _ _).false e).elim
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact eq_of_heq (Sigma.mk.inj (key _ _ (Quot.eqvGen_exact h))).2

end Amalgamation

section Sequential

/-- Helper space sequence `∅ → ∗ → ∗ → ⋯`: empty at stage `0`, a point afterwards. -/
def emptyThenPoint : ℕ → TopCat.{u}
  | 0 => TopCat.of PEmpty
  | _ + 1 => TopCat.of PUnit

/-- Helper maps of the sequence `∅ → ∗ → ∗ → ⋯`. -/
def emptyThenPoint.map : ∀ n, emptyThenPoint.{u} n ⟶ emptyThenPoint (n + 1)
  | 0 => TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩
  | _ + 1 => 𝟙 _

/-- Helper tower `⋯ → ∅ → ∅ → ∗`: a point at stage `0`, empty afterwards. -/
def pointThenEmpty : ℕ → TopCat.{u}
  | 0 => TopCat.of PUnit
  | _ + 1 => TopCat.of PEmpty

/-- Helper maps of the tower `⋯ → ∅ → ∅ → ∗`. -/
def pointThenEmpty.map : ∀ n, pointThenEmpty.{u} (n + 1) ⟶ pointThenEmpty n
  | 0 => TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩
  | _ + 1 => 𝟙 _

/-- The colimit of the constant sequence `X → X → X → ⋯` of identity maps is `X`.
Catalogue: ht-def-colimit-direct-limit-of-a-sequence-of-spaces. -/
theorem sequentialColimit_const (X : TopCat.{u}) :
    Nonempty (sequentialColimit (fun _ : ℕ => 𝟙 X) ≅ X) := by
  have : IsConnected ℕ := IsFiltered.isConnected ℕ
  let α : Functor.ofSequence (fun _ : ℕ => 𝟙 X) ⟶ (Functor.const ℕ).obj X :=
    NatTrans.ofSequence (fun _ => 𝟙 X) (fun n => by simp; rfl)
  have : ∀ n, IsIso (α.app n) := fun _ => inferInstanceAs (IsIso (𝟙 X))
  have : IsIso α := NatIso.isIso_of_isIso_app α
  exact ⟨HasColimit.isoOfNatIso (asIso α) ≪≫
    colimit.isoColimitCocone ⟨_, isColimitConstCocone ℕ X⟩⟩

/-- The colimit of `∅ → ∗ → ∗ → ⋯` is nonempty (it is a point): a point appearing at a later
stage survives in the colimit, even though stage `0` is empty.
Catalogue: ht-def-colimit-direct-limit-of-a-sequence-of-spaces. -/
theorem sequentialColimit_emptyThenPoint_nonempty :
    Nonempty (sequentialColimit emptyThenPoint.map.{u}) :=
  ⟨(colimit.ι (Functor.ofSequence emptyThenPoint.map.{u}) 1).hom (PUnit.unit : PUnit.{u + 1})⟩

/-- The limit of the constant tower `⋯ → X → X → X` of identity maps is `X`.
Catalogue: ht-def-limit-inverse-limit-of-a-sequence-of-spaces. -/
theorem sequentialLimit_const (X : TopCat.{u}) :
    Nonempty (sequentialLimit (X := fun _ => X) (fun _ => 𝟙 X) ≅ X) := by
  have : IsConnected ℕᵒᵖ := IsCofiltered.isConnected ℕᵒᵖ
  let α : (Functor.const ℕᵒᵖ).obj X ⟶ Functor.ofOpSequence (X := fun _ => X) (fun _ => 𝟙 X) :=
    NatTrans.ofOpSequence (fun _ => 𝟙 X) (fun n => by simp; rfl)
  have : ∀ n, IsIso (α.app n) := fun _ => inferInstanceAs (IsIso (𝟙 X))
  have : IsIso α := NatIso.isIso_of_isIso_app α
  exact ⟨HasLimit.isoOfNatIso (asIso α).symm ≪≫
    limit.isoLimitCone ⟨_, isLimitConstCone ℕᵒᵖ X⟩⟩

/-- The limit of `⋯ → ∅ → ∅ → ∗` is empty: a compatible sequence would need a point of the
empty space at stage `1`, although stage `0` is a point.
Catalogue: ht-def-limit-inverse-limit-of-a-sequence-of-spaces. -/
theorem sequentialLimit_pointThenEmpty_isEmpty :
    IsEmpty (sequentialLimit pointThenEmpty.map.{u}) :=
  ⟨fun x => PEmpty.elim ((limit.π (Functor.ofOpSequence pointThenEmpty.map.{u}) (op 1)).hom x)⟩

end Sequential

end TopCat

/-- `ℵ₀` is regular in May–Ponto's sense, derived from Mathlib's `Cardinal.IsRegular`: a
finite union of finite sets is finite.
Catalogue: ht-def-regular-cardinal. -/
theorem Cardinal.isRegular_aleph0_mk_iUnion_lt {ι α : Type u} (t : ι → Set α)
    (hι : Cardinal.mk ι < Cardinal.aleph0) (ht : ∀ i, Cardinal.mk (t i) < Cardinal.aleph0) :
    Cardinal.mk (⋃ i, t i) < Cardinal.aleph0 :=
  (Cardinal.card_iUnion_lt_iff_forall_of_isRegular Cardinal.isRegular_aleph0 hι).2 ht

namespace CategoryTheory

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- A category is `ω`-filtered (`λ = ℵ₀`) if and only if it is filtered in the sense of
May–Ponto's Definition 2.5.1 (Mathlib's `IsFiltered`).
Catalogue: ht-def-filtered-category-3. -/
theorem isCardinalFiltered_aleph0_iff_isFiltered (J : Type u₁) [Category.{v₁} J] :
    IsCardinalFiltered J Cardinal.aleph0.{u₂} ↔ IsFiltered J :=
  isCardinalFiltered_aleph0_iff J

namespace Functor

variable {N : Type u₁} [Category.{v₁} N] {M : Type u₂} [Category.{v₂} M]

/-- For the property ⸢is an isomorphism⸣ on both sides, reflecting the property is Mathlib's
`Functor.ReflectsIsomorphisms`.
Catalogue: ht-def-a-functor-reflects-or-creates-a-property-of-maps. -/
theorem reflectsMorphismProperty_isomorphisms_iff (U : N ⥤ M) :
    U.ReflectsMorphismProperty (MorphismProperty.isomorphisms N)
      (MorphismProperty.isomorphisms M) ↔ U.ReflectsIsomorphisms := by
  constructor
  · intro h
    exact ⟨fun f => by intros; exact h f ‹IsIso (U.map f)›⟩
  · intro _ X Y f hf
    exact (isIso_iff_of_reflects_iso f U).1 hf

/-- The functor from `ℕ` to the one-object category does not reflect isomorphisms: it sends the
non-invertible map `0 ⟶ 1` to an identity.
Catalogue: ht-def-a-functor-reflects-or-creates-a-property-of-maps. -/
theorem not_reflectsMorphismProperty_star_isomorphisms :
    ¬ (Functor.star ℕ : ℕ ⥤ Discrete PUnit.{1}).ReflectsMorphismProperty
      (MorphismProperty.isomorphisms ℕ) (MorphismProperty.isomorphisms (Discrete PUnit.{1})) := by
  intro h
  have hf : IsIso (homOfLE (Nat.zero_le 1)) :=
    h _ (⟨⟨𝟙 _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩ :
      IsIso ((Functor.star ℕ : ℕ ⥤ Discrete PUnit.{1}).map (homOfLE (Nat.zero_le 1))))
  have := leOfHom (CategoryTheory.inv (homOfLE (Nat.zero_le 1)))
  omega

/-- Creating a property is preserving it (`P ≤ Q.inverseImage U`) and reflecting it.
Catalogue: ht-def-a-functor-reflects-or-creates-a-property-of-maps. -/
theorem createsMorphismProperty_iff (U : N ⥤ M) (P : MorphismProperty N)
    (Q : MorphismProperty M) :
    U.CreatesMorphismProperty P Q ↔ P ≤ Q.inverseImage U ∧ U.ReflectsMorphismProperty P Q :=
  ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩

/-- A fully faithful functor creates isomorphisms: `f` is invertible iff `U f` is.
Catalogue: ht-def-a-functor-reflects-or-creates-a-property-of-maps. -/
theorem createsMorphismProperty_isomorphisms_of_full_of_faithful (U : N ⥤ M) [U.Full]
    [U.Faithful] :
    U.CreatesMorphismProperty (MorphismProperty.isomorphisms N)
      (MorphismProperty.isomorphisms M) :=
  MorphismProperty.ext _ _ fun _ _ f => isIso_iff_of_reflects_iso f U

end Functor

end CategoryTheory

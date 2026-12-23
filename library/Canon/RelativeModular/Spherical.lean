/-
Relative spherical categories.
-/
import Canon.Lemmas.FurtherTheorems.RelativeSpherical.EndomorphismLaw
import Canon.ModifiedTrace
import Canon.RelativeModular.Grading
import Canon.RelativeModular.SmallSet
import Canon.RelativeModular.Spherical.TrivalentAmbidextrous
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# Relative spherical categories

A `k`-linear pivotal monoidal category `C` graded by an abelian group `G` is *relative spherical*
for a small symmetric subset `X` of `G` and a modified dimension `d` when the objects of the generic
degrees `g ∉ X` are finite direct sums of simple objects, finitely many in each such degree, and the
simple objects of generic degree form a trivalent-ambidextrous pair with `d`, which is not zero on
them. It is the datum from which the modified 6j-symbols of Geer, Patureau-Mirand and Turaev are
built: the number `d(V)⟨T_V⟩` of a trivalent graph on the sphere with generic simple colours does
not depend on the edge `V` at which it is cut.

For graphs of any valence this amounts to a law on `d` for all endomorphisms of `V ⊗ W`, which holds
when `d` comes from an ambidextrous trace, `FurtherTheory.IsAmbidextrousTrace`.

## Main definitions

* `RelativeModular.IsGenericSimple k 𝒞 X V`: `V` is simple, of a degree outside `X`.
* `RelativeModular.IsRelativeSpherical k 𝒞 X d`: the category is relative spherical.
-/

namespace RelativeModular

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w₁ w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {G : Type w₁}

/-- An object is a *generic simple* object when its endomorphisms are the scalars and it lies in
some class `𝒞 g` with `g` outside `X`.

See more: gpt-modified-6j-symbols p.25
Convention: the source names the simple objects `V_i`, `i ∈ I^g`, `g ∉ X`, of its basic data; a simple object is one whose endomorphisms are the scalars, and all of those in generic degrees are taken. -/
def IsGenericSimple (𝒞 : G → ObjectProperty C) (X : Set G) (V : C) : Prop :=
  ModifiedTrace.IsSimple k V ∧ ∃ g : G, g ∉ X ∧ 𝒞 g V

variable [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [AddCommGroup G]

/-- A `k`-linear pivotal category `C` with classes `𝒞 g` of objects, for `g` in the abelian group
`G`, is an *`X`-relative `G`-spherical category* with modified dimension `d` when

* the tensor product is bilinear, `𝒞` is a grading and `X` is small and symmetric;
* the unit object has degree `0`, and its endomorphisms are the scalars;
* there are simple objects `V i` in degrees outside `X`, without non-zero morphisms between
  different ones: finitely many in each such degree, of which every object of that degree is a
  finite direct sum;
* the generic simple objects form a trivalent-ambidextrous pair with `d`, which is not zero on them.

The source also asks that the `V i` have basic data, isomorphisms `w_i` with the dual of `V i*` for
which two pairings agree. That excludes the generic simple objects isomorphic to their duals with
the Frobenius–Schur indicator `-1`, and nothing else: without such objects the definition is the
source's, by `RelativeModular.isRelativeSpherical_iff_exists_indexedPair`. With them it is wider.

See more: gpt-modified-6j-symbols p.25
See more: gpt-modified-6j-symbols p.5
See more: gpt-modified-6j-symbols p.7
See more: costantino-geer-patureau-surgery-non-semisimple p.23
See more: geer-patureau-virelizier-traces-ideals p.18
Convention: the passage has two notions: the requirements on `C`, defined here, and a map `b` for the state sum, apart (`IsStateSumWeight`): asking for one adds nothing, as `b = 0` is one; `I = I₀`, so the graphs of the pair have generic simple colours only; objects need not be sums of homogeneous ones; the `w_i` are not asked for. -/
structure IsRelativeSpherical [MonoidalPreadditive C] [MonoidalLinear k C]
    (𝒞 : G → ObjectProperty C) (X : Set G) (d : C → k) : Prop where
  /-- The endomorphisms of the unit object are the scalars. -/
  unit_simple : ModifiedTrace.IsSimple k (𝟙_ C)
  /-- The set `X` is small and symmetric. -/
  small : IsSmallSymmetric X
  /-- The family `𝒞` is a grading. -/
  grading : IsGrading 𝒞
  /-- The unit object has degree `0`. -/
  unit_mem : 𝒞 0 (𝟙_ C)
  /-- There are generic simple objects `V i` without non-zero morphisms between different ones,
  finitely many of each degree outside `X`, of which the objects of that degree are finite direct
  sums. -/
  exists_family : ∃ (I : Type u) (V : I → C), (∀ i, IsGenericSimple k 𝒞 X (V i)) ∧
    (∀ i j, i ≠ j → ∀ f : V i ⟶ V j, f = 0) ∧
    ∀ g, g ∉ X → {i | 𝒞 g (V i)}.Finite ∧ ∀ W : C, 𝒞 g W →
      ∃ (n : ℕ) (s : Fin n → {i | 𝒞 g (V i)}) (b : Bicone fun q => V (s q)),
        b.pt = W ∧ Nonempty b.IsBilimit
  /-- The generic simple objects and the modified dimension are a trivalent-ambidextrous pair. -/
  isTrivalentAmbidextrous : FurtherTheory.IsTrivalentAmbidextrous k (IsGenericSimple k 𝒞 X) d
  /-- The modified dimension of a generic simple object is not zero. -/
  dim_ne_zero : ∀ V : C, IsGenericSimple k 𝒞 X V → d V ≠ 0

namespace IsRelativeSpherical

variable {k} [MonoidalPreadditive C] [MonoidalLinear k C] {𝒞 : G → ObjectProperty C} {X : Set G}
  {d : C → k} (h : IsRelativeSpherical k 𝒞 X d)
include h

/-- Isomorphic generic simple objects have the same modified dimension. -/
theorem dim_eq_of_iso (V W : C) (hV : IsGenericSimple k 𝒞 X V) (hW : IsGenericSimple k 𝒞 X W)
    (e : V ≅ W) : d V = d W :=
  h.isTrivalentAmbidextrous.apply_eq_of_iso V W hV hW e

/-- A generic simple object and its dual have the same modified dimension. -/
theorem dim_rightDual (V : C) (hV : IsGenericSimple k 𝒞 X V) : d (Vᘁ : C) = d V :=
  h.isTrivalentAmbidextrous.apply_rightDual V hV

/-- The objects of a degree outside `X` form a semisimple class. -/
theorem isSemisimpleClass (g : G) (hg : g ∉ X) : FurtherTheory.IsSemisimpleClass k (𝒞 g) :=
  let ⟨_, _, hV, h0, hI⟩ := h.exists_family
  FurtherTheorems.RelativeSpherical.isSemisimpleClass_of_family (fun i => (hV i).1) h0 (hI g hg).2

/-- An object of a degree outside `X` is a direct sum of finitely many simple objects of that
degree. -/
theorem generic_semisimple (g : G) (hg : g ∉ X) (V : C) (hV : 𝒞 g V) :
    ∃ (n : ℕ) (W : Fin n → C) (b : Bicone W),
      b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, 𝒞 g (W i) ∧ ModifiedTrace.IsSimple k (W i) :=
  (h.isSemisimpleClass g hg).exists_bicone V hV

/-- Simple objects of a degree outside `X` that are not isomorphic have no non-zero morphism. -/
theorem generic_hom_eq_zero (g : G) (hg : g ∉ X) (V W : C) (hV : 𝒞 g V) (hW : 𝒞 g W)
    (hs : ModifiedTrace.IsSimple k V) (hs' : ModifiedTrace.IsSimple k W) (he : IsEmpty (V ≅ W))
    (f : V ⟶ W) : f = 0 :=
  (h.isSemisimpleClass g hg).eq_zero_of_isEmpty_iso V W hV hW hs hs' he f

/-- A degree outside `X` has finitely many simple objects up to isomorphism. -/
theorem generic_finite (g : G) (hg : g ∉ X) : ∃ (n : ℕ) (S : Fin n → C),
    (∀ i, 𝒞 g (S i) ∧ ModifiedTrace.IsSimple k (S i)) ∧
      ∀ V : C, 𝒞 g V → ModifiedTrace.IsSimple k V → ∃ i, Nonempty (V ≅ S i) := by
  obtain ⟨I, V, hV, -, hI⟩ := h.exists_family
  have := (hI g hg).1.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {i | 𝒞 g (V i)}
  refine ⟨n, fun q => V (e.symm q), fun q => ⟨(e.symm q).2, (hV _).1⟩, fun W hW hsW => ?_⟩
  obtain ⟨m, s, b, hb, ⟨hl⟩⟩ := (hI g hg).2 W hW
  obtain ⟨q, hq⟩ := FurtherTheorems.RelativeSpherical.exists_iso_of_isBilimit hsW hl hb
  exact ⟨e (s q), by simpa using hq⟩

end IsRelativeSpherical

end RelativeModular

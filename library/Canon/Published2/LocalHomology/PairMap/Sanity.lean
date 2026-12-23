/-
Tests for `Published2.LocalHomology.pairMap`.
-/
import Canon.Published2.LocalHomology.PairMap
import Mathlib.Topology.Category.TopPair
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tests for maps of pairs

* A map of pairs takes the values of its map of spaces, and maps of pairs compose like these.
* Every morphism `(X, A) → (Y, B)` is given by a continuous map `X → Y`, and a continuous map gives
  a morphism exactly when it carries `A` into `B`.
* The inclusions `(X, A) → (X, B)`, the maps `(M, M ∖ f⁻¹(L)) → (N, N ∖ L)` and the morphisms of
  Mathlib's category of topological pairs are of this form.
* No map of pairs from `(ℝ, ℝ ∖ 0)` to itself is given by the constant map with value `0`.
-/

namespace Published2.LocalHomology.PairMapSanity

universe u

open CategoryTheory TopCat

variable {X Y Z : TopCat.{u}} {A : Set X} {B : Set Y} {C : Set Z}

/-- Value.  On a point of the subspace the map of pairs takes the value of `f`. -/
theorem pairMap_left_apply (f : X ⟶ Y) (h : Set.MapsTo f A B) (x : A) :
    ((pairMap f h).left x : B).1 = f x.1 := rfl

/-- Property.  The identity of a space gives the identity of the pair `(X, A)`. -/
theorem pairMap_id : pairMap (𝟙 X) (Set.mapsTo_id A) = 𝟙 (pair X A) := rfl

/-- Property.  Maps of pairs compose like the maps of spaces that give them. -/
theorem pairMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B C) :
    pairMap f hf ≫ pairMap g hg = pairMap (f ≫ g) (hg.comp hf) := rfl

/-- Property.  Every morphism from the pair `(X, A)` to the pair `(Y, B)` is given by a continuous
map of spaces that carries `A` into `B`. -/
theorem exists_pairMap_eq (g : pair X A ⟶ pair Y B) :
    ∃ h, pairMap (A := A) (B := B) g.right h = g := by
  have hg (x : A) : g.right x.1 = (g.left x : B).1 := (congrArg (fun φ => φ.hom x) g.w).symm
  exact ⟨fun x hx => Set.mem_of_eq_of_mem (hg ⟨x, hx⟩) (g.left ⟨x, hx⟩ : B).2,
    Arrow.hom_ext _ _ (by ext x; exact Subtype.ext (hg x)) rfl⟩

/-- Property.  A continuous map `f` gives a map of pairs `(X, X ∖ K) → (Y, Y ∖ L)` exactly when the
preimage of `L` lies in `K`. -/
theorem exists_pair_compl_iff (f : X ⟶ Y) (K : Set X) (L : Set Y) :
    (∃ g : pair X Kᶜ ⟶ pair Y Lᶜ, g.right = f) ↔ f ⁻¹' L ⊆ K := by
  constructor
  · rintro ⟨g, rfl⟩ x hx
    obtain ⟨h, -⟩ := exists_pairMap_eq g
    exact not_not.1 fun hK => h hK hx
  · exact fun h => ⟨pairMap f fun x hx hL => hx (h hL), rfl⟩

/-- Link.  The inclusion of pairs `(X, A) → (X, B)` for `A ⊆ B` is the map of pairs given by the
identity of `X`. -/
theorem pairRestrict_eq_pairMap {A B : Set X} (h : A ⊆ B) :
    pairRestrict X h = pairMap (𝟙 X) h := rfl

/-- Link.  The map `(M, M ∖ f⁻¹(L)) → (N, N ∖ L)` is the map of pairs given by `f`. -/
theorem preimagePairMap_eq_pairMap (f : X ⟶ Y) (L : Set Y) :
    preimagePairMap f L = pairMap (A := (f ⁻¹' L)ᶜ) (B := Lᶜ) f fun _ hx => hx := rfl

/-- Link.  In Mathlib's category of topological pairs, the morphism between pairs of a space and a
subset is the map of pairs of its map of spaces. -/
theorem topPair_hom_eq_pairMap (g : TopPair.ofSubset A ⟶ TopPair.ofSubset B) :
    ∃ h, pairMap (A := A) (B := B) (TopPair.Hom.fst g) h = g.hom :=
  exists_pairMap_eq g.hom

/-- Non-example.  The constant map of the real line with value `0` gives no map of pairs from
`(ℝ, ℝ ∖ 0)` to itself. -/
theorem right_ne_const (g : pair (of ℝ) {0}ᶜ ⟶ pair (of ℝ) {0}ᶜ) :
    g.right ≠ ofHom (ContinuousMap.const ℝ 0) := fun h =>
  one_ne_zero ((exists_pair_compl_iff (ofHom (ContinuousMap.const ℝ (0 : ℝ))) {0} {0}).1 ⟨g, h⟩
    (show (1 : ℝ) ∈ _ from rfl))

end Published2.LocalHomology.PairMapSanity

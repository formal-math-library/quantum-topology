import Canon.Other.Proofs.Category.PartialTrace
import Canon.Other.Proofs.Category.Ribbon.Pivotal
import Canon.Other.Proofs.QuantumInvariant.Evaluation
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Logic.Relation
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Colours for counting arguments in skein modules

What the finiteness proof for skein modules uses of a ribbon category linear over a domain:
finitely many colours at each level, that is objects with idempotents up to scalars, into which
every object decomposes up to a scalar, invariants detected by pairing, combinations of loops that
project a pair of colours onto its invariants, and a number of states of a graph which grows
alike for connected graphs of equal first Betti number.

## Main definitions

* `Canon.Skein.SkeinColours`: the package of these properties.
* `Canon.Skein.loopEndomorphism`: the endomorphism of a strand encircled by a loop with a coupon.
* `Canon.Skein.graphStateCount`: the number of states of a graph at a level.
-/

noncomputable section

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon.Skein

universe w v u

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The tensor product of the endomorphisms `proj` or their transposes along a line of coloured
ends. -/
def endsProj {C : Type} {obj : C → V} (proj : ∀ a, obj a ⟶ obj a) :
    ∀ s : List (C × Bool), endsObject id (s.map (Prod.map obj id)) ⟶
      endsObject id (s.map (Prod.map obj id))
  | [] => 𝟙 _
  | (a, true) :: s => proj a ⊗ₘ endsProj proj s
  | (a, false) :: s => (proj a)ᘁ ⊗ₘ endsProj proj s

variable [Preadditive V] (R : Type w) [CommRing R] [Linear R V]

/-- The rank of the morphisms out of a line of coloured ends into the unit that pass through the
endomorphisms of the colours. -/
def endsRank {C : Type} {obj : C → V} (proj : ∀ a, obj a ⟶ obj a) (s : List (C × Bool)) : ℕ :=
  Module.finrank R (LinearMap.range (Linear.leftComp R (𝟙_ V) (endsProj proj s)))

/-- The number of states at level `N` of a graph whose ends at each vertex are listed by `ends`:
over the colourings of the edges, the product of the ranks at the vertices, the end `(e, s)`
pointing into its vertex exactly if `s`. -/
def graphStateCount {C : Type} {obj : C → V} (proj : ∀ a, obj a ⟶ obj a) (colours : ℕ → Finset C)
    {Vertex Edge : Type} [Fintype Vertex] [Fintype Edge] (ends : Vertex → List (Edge × Bool))
    (N : ℕ) : ℕ :=
  open Classical in
  ∑ c : Edge → colours N,
    ∏ v, endsRank R proj ((ends v).map fun a => ((c a.1 : C), a.2))

variable [BraidedCategory V] [RibbonCategory V]

/-- The endomorphism of `X` encircled by a loop coloured `W` with the coupon `f`. -/
def loopEndomorphism (X : V) {W : V} (f : W ⟶ W) : X ⟶ X :=
  rightPartialTrace W ((β_ X W).hom ≫ f ▷ X ≫ (β_ W X).hom)

variable (V) in
/-- The properties of a ribbon category linear over a domain that the finiteness of its skein
modules uses. -/
structure SkeinColours where
  /-- The colours. -/
  Colour : Type
  /-- The object of a colour. -/
  obj : Colour → V
  /-- The idempotent up to a scalar that cuts the colour out of its object. -/
  proj : ∀ a, obj a ⟶ obj a
  /-- The colours of a level. -/
  colours : ℕ → Finset Colour
  /-- The level of an object. -/
  lvl : V → ℕ
  lvl_endsObject : ∀ s : List (TangleEnd V), lvl (endsObject id s) ≤ (s.map fun a => lvl a.1).sum
  colours_mono : Monotone colours
  lvl_obj : ∀ N, ∀ a ∈ colours N, lvl (obj a) ≤ N
  exists_proj_comp : ∀ a, ∃ r : R, r ≠ 0 ∧ proj a ≫ proj a = r • proj a
  /-- Up to a scalar every object is a sum of colours of at most its level. -/
  exists_decomposition : ∀ X : V, ∃ (c : R) (m : ℕ) (a : Fin m → Colour)
    (p : ∀ k, X ⟶ obj (a k)) (i : ∀ k, obj (a k) ⟶ X), c ≠ 0 ∧ (∀ k, a k ∈ colours (lvl X)) ∧
      c • 𝟙 X = ∑ k, p k ≫ proj (a k) ≫ i k
  finite_hom : ∀ X Y : V, Module.Finite R (X ⟶ Y)
  smul_eq_zero : ∀ {X Y : V} (c : R) (f : X ⟶ Y), c • f = 0 → c = 0 ∨ f = 0
  scalar_bijective : Function.Bijective fun c : R => c • 𝟙 (𝟙_ V)
  exists_pairing : ∀ {X : V} (ψ : X ⟶ 𝟙_ V), ψ ≠ 0 → ∃ φ : 𝟙_ V ⟶ X, φ ≫ ψ ≠ 0
  /-- A combination of loops of linearly bounded level projects the pairs of colours of a level on
  their invariants. -/
  exists_loops : ∃ C : ℕ, ∀ N, ∃ (m : ℕ) (W : Fin m → V) (f : ∀ j, W j ⟶ W j) (w : Fin m → R),
    (∀ j, lvl (W j) ≤ C * (N + 1)) ∧
    (∀ a ∈ colours N, ∀ a' ∈ colours N, a ≠ a' → (proj a ⊗ₘ (proj a')ᘁ) ≫
      (∑ j, w j • loopEndomorphism (obj a ⊗ (obj a')ᘁ) (f j)) = 0) ∧
    ∀ a ∈ colours N, ∃ z : R, z ≠ 0 ∧ (proj a ⊗ₘ (proj a)ᘁ) ≫
      (∑ j, w j • loopEndomorphism (obj a ⊗ (obj a)ᘁ) (f j)) =
      z • ((proj a ⊗ₘ (proj a)ᘁ) ≫ RibbonCategory.leftEvaluation (obj a) ≫
        η_ (obj a) (obj a)ᘁ ≫ (proj a ⊗ₘ (proj a)ᘁ))
  one_le_stateCount : ∀ {Vertex Edge : Type} [Fintype Vertex] [Fintype Edge]
    (endPoint : Edge × Bool → Vertex) (ends : Vertex → List (Edge × Bool)),
    (∀ v, (ends v).Nodup ∧ ∀ a, a ∈ ends v ↔ endPoint a = v) →
      ∀ N, 1 ≤ graphStateCount R proj colours ends N
  /-- The states of a connected graph of no larger first Betti number grow no faster. -/
  exists_frequently_stateCount_le : ∀ {V₁ E₁ V₂ E₂ : Type} [Fintype V₁] [Fintype E₁]
    [Fintype V₂] [Fintype E₂] [Nonempty V₁] [Nonempty V₂]
    (p₁ : E₁ × Bool → V₁) (p₂ : E₂ × Bool → V₂)
    (ends₁ : V₁ → List (E₁ × Bool)) (ends₂ : V₂ → List (E₂ × Bool)),
    (∀ v, (ends₁ v).Nodup ∧ ∀ a, a ∈ ends₁ v ↔ p₁ a = v) →
    (∀ v, (ends₂ v).Nodup ∧ ∀ a, a ∈ ends₂ v ↔ p₂ a = v) →
    (∀ x y, Relation.ReflTransGen (fun x y => ∃ e s, p₁ (e, s) = x ∧ p₁ (e, !s) = y) x y) →
    (∀ x y, Relation.ReflTransGen (fun x y => ∃ e s, p₂ (e, s) = x ∧ p₂ (e, !s) = y) x y) →
    (Fintype.card E₂ : ℤ) - Fintype.card V₂ ≤ (Fintype.card E₁ : ℤ) - Fintype.card V₁ →
      ∀ k, ∃ C, ∀ n, ∃ m ≥ n, graphStateCount R proj colours ends₂ (k * (m + 1)) ≤
        C * graphStateCount R proj colours ends₁ m

end Canon.Skein

end

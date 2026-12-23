import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Basic

universe u v w x

open unitInterval

/-- The *free path space* `Y^I = Map(I, Y)`: all paths in `Y`, no endpoint fixed, with the
compact-open topology; the cotensor of `Y` with the interval.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.4.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §112.5, Definition and Proposition 5.4;
Druţu–Kapovich, Geometric Group Theory.
Original citation: Riehl, Categorical Homotopy Theory, Example 6.5.2.
See more: Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, §3.1, opening prose.
Catalogue: ht-def-free-path-space. -/
abbrev FreePathSpace (Y : Type u) [TopologicalSpace Y] : Type u := C(I, Y)

namespace FreePathSpace

variable (Y : Type u) [TopologicalSpace Y]

/-- The evaluation map `p : Y^I → Y` at the endpoint of a path, `p(α) = α(1)`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.4.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §112.5, Definition and Proposition 5.4;
Druţu–Kapovich, Geometric Group Theory.
Original citation: Riehl, Categorical Homotopy Theory, Example 6.5.2.
See more: Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, §3.1, opening prose.
Catalogue: ht-def-free-path-space. -/
def evalOne : C(FreePathSpace Y, Y) := ⟨fun α ↦ α 1, continuous_eval_const 1⟩

/-- Evaluation `Y^I → Y` at the starting point of a path, `α ↦ α(0)`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.4.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §112.5, Definition and Proposition 5.4;
Druţu–Kapovich, Geometric Group Theory.
Original citation: Riehl, Categorical Homotopy Theory, Example 6.5.2.
See more: Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, §3.1, opening prose.
Catalogue: ht-def-free-path-space. -/
def evalZero : C(FreePathSpace Y, Y) := ⟨fun α ↦ α 0, continuous_eval_const 0⟩

/-- The constant-path map `Y → Y^I`, `y ↦ const_y`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.4.
See more: Friedl, Algebraic topology I-VI, §112.5, Definition and Proposition 5.4.
Original citation: Riehl, Categorical Homotopy Theory, Example 6.5.2.
See more: Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, §3.1, opening prose.
Catalogue: ht-def-free-path-space. -/
def const : C(Y, FreePathSpace Y) := ContinuousMap.const'

/-- Evaluation at `1` applies the path at `1`.
Catalogue: ht-def-free-path-space. -/
@[simp] lemma evalOne_apply (α : FreePathSpace Y) : evalOne Y α = α 1 := rfl

/-- Evaluation at `0` applies the path at `0`.
Catalogue: ht-def-free-path-space. -/
@[simp] lemma evalZero_apply (α : FreePathSpace Y) : evalZero Y α = α 0 := rfl

/-- The constant path at `y` takes the value `y`.
Catalogue: ht-def-free-path-space. -/
@[simp] lemma const_apply (y : Y) (t : I) : const Y y t = y := rfl

end FreePathSpace

namespace ContinuousMap

variable {E : Type u} {B : Type v} {E' : Type w} {B' : Type x} [TopologicalSpace E]
  [TopologicalSpace B] [TopologicalSpace E'] [TopologicalSpace B']

/-- A *fiber homotopy* from the morphism `(f₀, g₀)` to the morphism `(f₁, g₁)` of fibrations
`(p : E → B) → (p' : E' → B')`, with total-space maps `f₀, f₁ : E → E'` and base maps
`g₀, g₁ : B → B'`: a homotopy `H̃ : E × I → E'` from `f₀` to `f₁` and a homotopy `H : B × I → B'`
from `g₀` to `g₁` with `p' ∘ H̃_t = H_t ∘ p` for every `t` (the base may move).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.16.
See more: Lück, A Basic Introduction to Surgery Theory.
Catalogue: ht-def-fiber-homotopy. -/
structure FiberHomotopy (p : C(E, B)) (p' : C(E', B')) (f₀ f₁ : C(E, E')) (g₀ g₁ : C(B, B')) where
  /-- The homotopy `H̃` of total spaces, from `f₀` to `f₁`. -/
  total : Homotopy f₀ f₁
  /-- The homotopy `H` of base spaces, from `g₀` to `g₁`. -/
  base : Homotopy g₀ g₁
  /-- The square commutes at every time: `p' (H̃ (t, e)) = H (t, p e)`. -/
  comm : ∀ t e, p' (total (t, e)) = base (t, p e)

/-- A *fiber homotopy equivalence* between `p : E → B` and `q : E' → B` over the same base: maps
`f̃ : E → E'` and `g̃ : E' → E` covering `id_B`, with `g̃ ∘ f̃ ≃ id_E` and `f̃ ∘ g̃ ≃ id_{E'}` by
homotopies through maps over `B`; `p` and `q` then have the same fiber homotopy type.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.5.
See more: May, A Concise Course in Algebraic Topology, Ch. 7 §5; Warner, Topics in Topology and
Homotopy Theory, arXiv:2007.02467; Lück, A Basic Introduction to Surgery Theory.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §4, opening pages; May, A
Concise Course in Algebraic Topology, §5; Lück, A Basic Introduction to Surgery Theory.
See more: May, A concise course in algebraic topology, §5, unnumbered (p. 52).
Catalogue: ht-def-fiber-homotopy-equivalence. -/
structure FiberHomotopyEquiv (p : C(E, B)) (q : C(E', B)) where
  /-- The map `f̃ : E → E'` over `B`. -/
  toFun : C(E, E')
  /-- The map `g̃ : E' → E` over `B`. -/
  invFun : C(E', E)
  /-- `f̃` covers the identity of `B`: `q ∘ f̃ = p`. -/
  comm_toFun : q.comp toFun = p
  /-- `g̃` covers the identity of `B`: `p ∘ g̃ = q`. -/
  comm_invFun : p.comp invFun = q
  /-- `g̃ ∘ f̃` is homotopic to `id_E` through maps over `B`. -/
  left_inv : (invFun.comp toFun).HomotopicWith (ContinuousMap.id E) fun h ↦ p.comp h = p
  /-- `f̃ ∘ g̃` is homotopic to `id_{E'}` through maps over `B`. -/
  right_inv : (toFun.comp invFun).HomotopicWith (ContinuousMap.id E') fun h ↦ q.comp h = q

end ContinuousMap

namespace Set

variable {X : Type u} [TopologicalSpace X]

/-- `L(X, A)`, the homotopy fiber of the inclusion `A ↪ X` for `x₀ ∈ A ⊆ X`: the subspace of the
free path space of paths `α` with `α(0) ∈ A` and `α(1) = x₀`, i.e. `e⁻¹(A)` for the path-space
fibration `e : PX → X`, `α ↦ α(0)`, where `PX` is the space of paths ending at `x₀`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.15.
See more: May, A Concise Course in Algebraic Topology, Ch. 9 §1–2; Cohen, Bundles, Manifolds, and
Homotopy, Definition 4.5; Cohen, Bundles, Homotopy, and Manifolds.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 65).
Catalogue: ht-con-l-x-a-homotopy-fiber-of-the-inclusion-a-into-x. -/
abbrev InclusionHomotopyFiber (A : Set X) (x₀ : X) : Type u :=
  {α : FreePathSpace X // FreePathSpace.evalZero X α ∈ A ∧ FreePathSpace.evalOne X α = x₀}

namespace InclusionHomotopyFiber

variable {A : Set X} {x₀ : X}

/-- The basepoint of `L(X, A)`: the constant path at `x₀ ∈ A`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.15.
See more: May, A Concise Course in Algebraic Topology, Ch. 9 §1–2; Cohen, Bundles, Manifolds, and
Homotopy, Definition 4.5; Cohen, Bundles, Homotopy, and Manifolds.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 65).
Catalogue: ht-con-l-x-a-homotopy-fiber-of-the-inclusion-a-into-x. -/
def basepoint (hx₀ : x₀ ∈ A) : A.InclusionHomotopyFiber x₀ :=
  ⟨FreePathSpace.const X x₀, hx₀, rfl⟩

/-- The restricted path-space fibration `L(X, A) → A`, `α ↦ α(0)`, with fiber `ΩX` over `x₀`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.15.
See more: May, A Concise Course in Algebraic Topology, Ch. 9 §1–2; Cohen, Bundles, Manifolds, and
Homotopy, Definition 4.5; Cohen, Bundles, Homotopy, and Manifolds.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 65).
Catalogue: ht-con-l-x-a-homotopy-fiber-of-the-inclusion-a-into-x. -/
def proj : C(A.InclusionHomotopyFiber x₀, A) :=
  ⟨fun α ↦ ⟨FreePathSpace.evalZero X α.1, α.2.1⟩,
    ((FreePathSpace.evalZero X).continuous.comp continuous_subtype_val).subtype_mk _⟩

end InclusionHomotopyFiber

end Set

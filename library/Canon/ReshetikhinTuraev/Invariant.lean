import Canon.BraidRep.Basic
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.LinearAlgebra.Matrix.Inertia
import Canon.QuantumInvariant.ClosureSurgery
import Canon.ReshetikhinTuraev.LinkingMatrix
import Canon.TensorCat.Modular
import Canon.TensorCat.SemisimpleSpherical
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# The Reshetikhin–Turaev invariant of a closed oriented 3-manifold

A closed connected oriented 3-manifold is obtained from the 3-sphere by surgery along a framed
link, and every framed link is the closure of a braid word with its blackboard framing.  Let
`C` be a modular category with twist `θ` over a field `k`, in the sense of Turaev: its simple
objects have only the scalars as endomorphisms, as all simple objects do when `k` is
algebraically closed.  Let `V` be a family of representatives of the isomorphism classes of its
simple objects, and let `D` be a square root of the dimension `∑_i (dim V_i)²` of `C`.  The
Reshetikhin–Turaev construction attaches to a braid word `w` the scalar

`Δ ^ σ(L) * D ^ (-σ(L) - m - 1) * ∑_λ (∏_c dim V_(λ c)) * F(L, λ)`,

where `L` is the framed closure of `w`, with `m` components and linking matrix of signature
`σ(L)`, the sum is over the colourings `λ` of the components of `L` by members of the family,
`F(L, λ)` is the invariant of the coloured framed link `L`, and `Δ = ∑_i θ_i⁻¹ (dim V_i)²` with
`θ_i` the scalar of the twist on `V_i`.  This scalar depends only on the manifold presented by
`w`.  The invariant of a closed oriented 3-manifold with several components is the product of
the invariants of its components.  The invariant is given here as a relation between an oriented
manifold and a scalar: the scalar is the product, over the components of the manifold, of the
values of some surgery presentations of the components.

The invariant `F(L, λ)` of the coloured closed braid is computed in the direct sum `⨁ V`: the
braid group on `n` strands acts on the `n`-th tensor power of `⨁ V`, and `F(L, λ)` is the trace
of the braid of `w` on the summand of the tensor power picked out by the colours.

## Main definitions

* `ReshetikhinTuraev.braidClosureValue.colouredTrace θ V w col`: the invariant of the closure
  of `w` whose components are coloured by `col`, an endomorphism of the unit object.
* `ReshetikhinTuraev.braidClosureValue.kirbySum k θ V w`: the sum over all colourings of the
  invariants weighted by the dimensions of the colours; this is the invariant of the closure
  of `w` with every component coloured by the Kirby colour `∑_i (dim V_i) V_i` of the family.
* `ReshetikhinTuraev.braidClosureValue.ofFamily k θ V D w`: the normalised sum over the
  colourings of the closure of `w` by members of a family `V`.
* `ReshetikhinTuraev.braidClosureValue k θ D w`: the value of the surgery presentation given
  by the braid word `w`, the normalised sum over the colourings of the closure of `w` by
  simple objects.
* `ReshetikhinTuraev.IsInvariant.IsSurgeryValue k θ D M o z`: the scalar `z` is the value of a
  surgery presentation of the oriented manifold `(M, o)`.
* `ReshetikhinTuraev.IsInvariant k θ D M o z`: the scalar `z` is the Reshetikhin–Turaev
  invariant of the closed oriented 3-manifold `(M, o)`, connected or not, for the modular
  category with twist `θ`, whose simple objects have only scalar endomorphisms, and the square
  root `D` of its dimension.
-/

universe w v u

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory Limits
open scoped Manifold

/-- The signature of the linking matrix of the closure of a braid word with its blackboard
framing: the number of its positive eigenvalues minus the number of its negative ones. -/
noncomputable def braidClosureValue.signature {n : ℕ} (w : List (Fin (n - 1) × Bool)) : ℤ :=
  ((linkingMatrix w).map (Int.cast : ℤ → ℝ)).signature

section Coloured

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor product `f 0 ⊗ f 1 ⊗ ⋯ ⊗ f (n - 1)` of a family of morphisms `X ⟶ Y`, as a
morphism between the `n`-th tensor powers of `X` and of `Y`. -/
def braidClosureValue.tensorPowMap {X Y : C} : (n : ℕ) → (Fin n → (X ⟶ Y)) →
    (BraidRep.tensorPow X n ⟶ BraidRep.tensorPow Y n)
  | 0, _ => 𝟙 (𝟙_ C)
  | n + 1, f => f 0 ⊗ₘ braidClosureValue.tensorPowMap n fun j => f j.succ

variable [BraidedCategory C] [RightRigidCategory C] [Preadditive C]

/-- The invariant `F(L, λ)` of the closure `L` of the braid word `w` with its blackboard framing
and with its components coloured by members of the family `V` according to `λ`, as an
endomorphism of the unit object: the trace with respect to `θ` of the braid of `w` acting on the
`n`-th tensor power of `⨁ V`, cut down in each position to the summand that colours the
component through this position. -/
noncomputable def braidClosureValue.colouredTrace {I : Type*} (θ : 𝟭 C ≅ 𝟭 C) (V : I → C)
    [HasBiproduct V] {n : ℕ} (w : List (Fin (n - 1) × Bool)) (col : Component w → I) :
    End (𝟙_ C) :=
  TensorCat.ribbonTrace θ
    (braidClosureValue.tensorPowMap n (fun a => biproduct.π V (col (Component.mk w a)) ≫
        biproduct.ι V (col (Component.mk w a))) ≫
      (BraidRep.rep (⨁ V) n (Braid.BraidGroup.mk n (FreeGroup.mk w))).hom)

/-- The invariant of the closure `L` of the braid word `w` with its blackboard framing, each
component coloured by the Kirby colour of the family `V`: the sum over all colourings `λ` of
the components of `L` by members of the family of `(∏_c dim V_(λ c)) * F(L, λ)`, the dimensions
and the invariant `F(L, λ)` being read as scalars. -/
noncomputable def braidClosureValue.kirbySum (k : Type w) [Field k] [Linear k C] {I : Type*}
    [Fintype I] (θ : 𝟭 C ≅ 𝟭 C) (V : I → C) [HasBiproduct V] {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) : k :=
  ∑ col : Component w → I,
    (∏ c, TensorCat.ribbonScalarDim k θ (V (col c))) *
      TensorCat.endScalar k (braidClosureValue.colouredTrace θ V w col)

end Coloured

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]

/-- The sum `Δ = ∑_i θ_i⁻¹ (dim V_i)²` over a finite family of objects: for a family of
representatives of the simple objects of a modular category, the invariant of the unknot with
framing `-1` coloured by the Kirby colour. -/
noncomputable def braidClosureValue.gaussSumInv {J : Type*} [Fintype J] (θ : 𝟭 C ≅ 𝟭 C)
    (V : J → C) : k :=
  ∑ i, (TensorCat.twistScalar k θ (V i))⁻¹ * TensorCat.ribbonScalarDim k θ (V i) ^ 2

/-- The normalised sum of the invariants of a closed braid, computed with a finite family `V` of
objects that has a direct sum and a scalar `D`: for the framed link `L` that is the closure of
the braid word `w` with its blackboard framing, with `m` components and linking matrix of
signature `σ`, the scalar `Δ ^ σ * D ^ (-σ - m - 1) * ∑_λ (∏_c dim V_(λ c)) * F(L, λ)`.  Here
the sum is over the colourings `λ` of the components of `L` by members of the family,
`F(L, λ)` is the invariant of the coloured framed link, and `Δ = ∑_i θ_i⁻¹ (dim V_i)²`. -/
noncomputable def braidClosureValue.ofFamily {J : Type*} [Fintype J] (θ : 𝟭 C ≅ 𝟭 C) (V : J → C)
    [HasBiproduct V] (D : k) {n : ℕ} (w : List (Fin (n - 1) × Bool)) : k :=
  braidClosureValue.gaussSumInv k θ V ^ braidClosureValue.signature w *
    D ^ (-braidClosureValue.signature w - (Fintype.card (Component w) : ℤ) - 1) *
    braidClosureValue.kirbySum k θ V w

/-- The value of the surgery presentation given by a braid word `w`: the normalised sum, over
the colourings by simple objects, of the invariants of the framed link `L` that is the closure
of `w` with its blackboard framing.  If `L` has `m` components and linking matrix of signature
`σ`, this is the scalar `Δ ^ σ * D ^ (-σ - m - 1) * ∑_λ (∏_c dim X_(λ c)) * F(L, λ)`.  Here the
sum is over the colourings `λ` of the components of `L` by isomorphism classes of simple
objects of `C`, of which there are finitely many, `X_a` is the chosen representative of the
class `a`, the invariant `F(L, λ)` of the coloured framed link is computed in the direct sum of
the objects `X_a`, which is assumed to exist, and `Δ = ∑_a θ_a⁻¹ (dim X_a)²`, with `θ_a` the
scalar of the twist on `X_a`.  The generators of the braid group act by the braiding, so that a
positive kink contributes the twist; a trace, a dimension or a twist that is not a scalar
counts as `0`, and so does the inverse of `0`. -/
noncomputable def braidClosureValue (θ : 𝟭 C ≅ 𝟭 C) [Fintype (TensorCat.SimpleClass C)]
    [HasBiproduct fun a : TensorCat.SimpleClass C => a.out] (D : k) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) : k :=
  braidClosureValue.ofFamily k θ (fun a : TensorCat.SimpleClass C => a.out) D w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The scalar `z` is the value of a surgery presentation of the oriented manifold `(M, o)`:
`(M, o)` is obtained from the 3-sphere by surgery along the closure of some braid word `w` with
its blackboard framing, the isomorphism classes of simple objects are finitely many, their
chosen representatives have a direct sum, and `z` is the value of `w` computed with these
representatives and the scalar `D`. -/
def IsInvariant.IsSurgeryValue (θ : 𝟭 C ≅ 𝟭 C) (D : k) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M) (z : k) : Prop :=
  ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)), Braid.IsClosureSurgery w M o ∧
    ∃ (_ : Fintype (TensorCat.SimpleClass C))
      (_ : HasBiproduct fun a : TensorCat.SimpleClass C => a.out),
      z = braidClosureValue k θ D w

/-- The scalar `z` is the Reshetikhin–Turaev invariant `τ(M)` of the closed oriented 3-manifold
`(M, o)`, connected or not, for the modular category `C` with twist `θ` and the square root `D`
of its dimension.

This means: `C` with `θ` is a modular category over `k` and every simple object of `C` has only
the scalars as endomorphisms (`End X = k`), so that the twist of a simple object is a scalar;
`D ^ 2` is the dimension of `C`, the sum of the squares of the dimensions of its simple objects,
one from each isomorphism class; `M` is compact, of dimension 3; and `z` is the product, over
the connected components of `M`, of scalars `τ c` such that the component `c`, an open
submanifold of `M` with the restricted orientation, is obtained from the 3-sphere by surgery
along the closure of some braid word `w` with its blackboard framing, and `τ c` is the value
`Δ ^ σ * D ^ (-σ - m - 1) * ∑_λ (∏_c dim V_(λ c)) * F(L, λ)` of the word, computed with the
family `V` of the chosen representatives of the isomorphism classes of simple objects, which are
finitely many and have a direct sum.  Here `L` is the framed closure of `w`, with `m` components
and linking matrix of signature `σ`, the sum is over the colourings `λ` of the components by
simple objects, `F(L, λ)` is the invariant of the coloured framed link, and
`Δ = ∑_i θ_i⁻¹ (dim V_i)²`.

A connected manifold has one component, and its invariant is the value of a surgery
presentation; the empty manifold has the invariant `1`.  A compact manifold whose components
are open has finitely many of them, so the product is a finite product.

See more: egno-tensor-categories p.287
See more: ohtsuki-problems-invariants p.139
Convention: Turaev's normalisation `Δ ^ σ * D ^ (-σ - m - 1)`, `Δ = ∑ θ⁻¹ dim²`, so `D⁻¹` for the 3-sphere; any central charge; a positive kink is `θ`. A relation: uniqueness is the theorem. Any field; none unless simples have `End X = k`, as over closed fields. Empty `M`: `1`; none unless compact.
-/
def IsInvariant (θ : 𝟭 C ≅ 𝟭 C) (D : k) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (o : Manifold.Orientation I M) (z : k) : Prop :=
  (TensorCat.IsModular k θ ∧ ∀ X : C, Simple X → IsSimpleObject k X) ∧
    D ^ 2 = TensorCat.premodularDim k θ ∧ Module.finrank ℝ E = 3 ∧
    CompactSpace M ∧ ∃ τ : ConnectedComponents M → k,
      (∀ c : ConnectedComponents M, ∃ U : TopologicalSpace.Opens M,
        (U : Set M) = ConnectedComponents.mk ⁻¹' {c} ∧
          IsInvariant.IsSurgeryValue k θ D U (o.restrictOpens U) (τ c)) ∧
        z = ∏ᶠ c, τ c

end ReshetikhinTuraev

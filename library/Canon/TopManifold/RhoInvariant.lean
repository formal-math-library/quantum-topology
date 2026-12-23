/-
The von Neumann rho invariant of a 3-manifold over a group, through a bounding 4-manifold.
-/
import Canon.AlgebraicTopology.CochainCup
import Canon.AlgebraicTopology.RelativeCohomology
import Canon.AlgebraicTopology.SingularChain
import Canon.GroupTheory.PolyTorsionFreeAbelian
import Canon.Manifold.FundamentalCycle
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

/-!
# The von Neumann rho invariant

Let `V` be a compact oriented 4-manifold over a group `Γ`, that is with a `1`-cocycle with values
in `Γ`.  Its equivariant intersection form has values in the group algebra `ℂ[Γ]`.  A hermitian
matrix over `ℂ[Γ]` acts on `ℓ²(Γ)^k`, and its spectral measure for the von Neumann trace has as
moments the traces of its powers; the mass of the positive reals minus that of the negative reals
is its `L²`-signature.  The rho invariant of a 3-manifold `M` over `Γ` that bounds `V` over `Γ` is
the `L²`-signature of `V` minus its ordinary signature.

## Main definitions

* `GroupRing.IsL2Signature A s`: `s` is the `L²`-signature of the matrix `A` over `ℂ[Γ]`.
* `TopManifold.IsEquivariantL2Signature a z s`: `s` is the `L²`-signature of the equivariant
  intersection form, for a cocycle `a` and a fundamental cycle `z` that of a 4-manifold.
* `TopManifold.IsRhoInvariant o φ ρ`: `ρ` is the rho invariant `ρ(M, φ)`.
-/

open scoped Manifold ContDiff
open CategoryTheory Simplicial Opposite AlgebraicTopology MeasureTheory Set

noncomputable section

namespace GroupRing

/-- The involution of the group algebra: the coefficient of `g` in the conjugate of `r` is the
complex conjugate of the coefficient of `g⁻¹` in `r`. -/
def adjointElement {Γ : Type*} [Group Γ] (r : MonoidAlgebra ℂ Γ) : MonoidAlgebra ℂ Γ :=
  r.coeff.sum fun g c => MonoidAlgebra.single g⁻¹ (starRingEnd ℂ c)

/-- The von Neumann trace of the `n`-th power of a matrix over the group algebra: the sum over the
diagonal entries of their coefficient at the identity. -/
def powerTrace {Γ : Type*} [Group Γ] {k : ℕ} (A : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ))
    (n : ℕ) : ℂ :=
  ∑ i, (A ^ n) i i |>.coeff 1

/-- The real number `s` is the **`L²`-signature** `tr_Γ (p₊(A)) - tr_Γ (p₋(A))` of the hermitian
matrix `A` over the group algebra `ℂ[Γ]`, by
`TopologicalFour.LTwo.isL2Signature_iff_exists_isPositive`. It is stated with the spectral measure
of `A` acting on `ℓ²(Γ)^k`: the matrix equals its conjugate transpose, and there is a finite measure
`μ` on the reals, with compact support, whose `n`-th moment is the von Neumann trace of `A ^ n` for
every `n`, such that `s = μ (0, ∞) - μ (-∞, 0)`, the von Neumann dimension of the positive part
minus that of the negative part.

See more: cot-knot-concordance-whitney p.32
Convention: the spectral measure is given by its moments, which determine a compactly supported measure. -/
def IsL2Signature {Γ : Type*} [Group Γ] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)) (s : ℝ) : Prop :=
  (∀ i j, A i j = adjointElement (A j i)) ∧
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∃ R : ℝ, μ (Icc (-R) R)ᶜ = 0) ∧
      (∀ n : ℕ, ((∫ x, x ^ n ∂μ : ℝ) : ℂ) = powerTrace A n) ∧
      s = (μ (Ioi 0)).toReal - (μ (Iio 0)).toReal

end GroupRing

namespace TopManifold

namespace IsEquivariantL2Signature

variable {V : Type} [TopologicalSpace V] {Γ : Type} [Group Γ]

/-- The group element of the edge from the vertex `i` to the vertex `j` of a singular simplex. -/
def edgeValue (a : singularCochain V Γ 1) {n : ℕ} (i j : Fin (n + 1)) (h : i ≤ j)
    (σ : (TopCat.toSSet.obj (TopCat.of V)) _⦋n⦌) : Γ :=
  a ((TopCat.toSSet.obj (TopCat.of V)).map
    (SimplexCategory.mkOfLe i j h).op σ)

/-- The `1`-cochain `a` with values in the group `Γ` is a cocycle: on every triangle the element
of the long edge is the product of those of the two short ones. -/
def IsGroupCocycle (a : singularCochain V Γ 1) : Prop :=
  ∀ σ : (TopCat.toSSet.obj (TopCat.of V)) _⦋2⦌,
    edgeValue a 0 1 (by decide) σ * edgeValue a 1 2 (by decide) σ =
      edgeValue a 0 2 (by decide) σ

/-- The cochains with values in the group algebra that vanish on the simplices in `S`. -/
def vanishingCochains (S : Set V) (n : ℕ) : Set (singularCochain V (MonoidAlgebra ℂ Γ) n) :=
  {φ | φ ∈ relativeCochains ℤ V (MonoidAlgebra ℂ Γ) S n}

/-- The coboundary of twisted cochains: on a simplex the face opposite the vertex `0` is carried
back along the edge from `0` to `1`. -/
def equivariantCoboundary (a : singularCochain V Γ 1) {n : ℕ}
    (φ : singularCochain V (MonoidAlgebra ℂ Γ) n) :
    singularCochain V (MonoidAlgebra ℂ Γ) (n + 1) := fun σ =>
  MonoidAlgebra.single (edgeValue a 0 1 (Fin.zero_le _) σ) (1 : ℂ) *
      φ ((TopCat.toSSet.obj (TopCat.of V)).δ 0 σ) +
    ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i.succ : ℕ)) • φ ((TopCat.toSSet.obj (TopCat.of V)).δ i.succ σ)

/-- The relative twisted `2`-cocycles. -/
def equivariantCocycles (a : singularCochain V Γ 1) (S : Set V) :
    Set (singularCochain V (MonoidAlgebra ℂ Γ) 2) :=
  {φ | φ ∈ vanishingCochains S 2 ∧ equivariantCoboundary a φ = 0}

/-- The equivariant intersection number of two `2`-cochains on a `4`-chain: the conjugate of the
value on the front face, times the value on the back face carried along the edge from the vertex
`0` to the vertex `2`.  It is conjugate linear in the first argument, for scalars on the right. -/
def equivariantPairing (a : singularCochain V Γ 1) (z : singularChain V 4)
    (φ ψ : singularCochain V (MonoidAlgebra ℂ Γ) 2) : MonoidAlgebra ℂ Γ :=
  Finsupp.linearCombination ℤ (fun σ =>
    GroupRing.adjointElement (φ ((TopCat.toSSet.obj (TopCat.of V)).map (frontFace 2 4).op σ)) *
      (MonoidAlgebra.single (edgeValue a 0 2 (by decide) σ) (1 : ℂ) *
        ψ ((TopCat.toSSet.obj (TopCat.of V)).map (backFace 2 4).op σ))) z

end IsEquivariantL2Signature

open IsEquivariantL2Signature

/-- Let `V` be a space, `a` a function on its singular edges with values in a group `Γ`, and `z` a
4-chain.  The real number `s` is the **`L²`-signature of the equivariant intersection form** that
`a` and `z` give if `Γ` is PTFA and some finite family of twisted 2-cocycles relative to the
boundary of `V` is so large that the matrix of intersection numbers of every family beginning with
it has `L²`-signature `s`.

For a compact oriented 4-manifold, a cocycle `a` inducing `ψ : π₁(V) → Γ` and a relative fundamental
cycle `z`, it is the source's `tr_Γ (p₊(h)) - tr_Γ (p₋(h))`, where `h` is the matrix of the
equivariant intersection form on classes of `H₂(V; ℤΓ)` that generate the homology over the skew
field of fractions: this is `TopManifold.isEquivariantL2Signature_iff_intersectionForm`.  The same
for the Wall form of a covering space is `TopManifold.isEquivariantL2Signature_iff_wallForm`, and
`TopManifold.isEquivariantL2Signature_iff_exists_cycles` has cycles and projections written out.
Only this case has the geometric meaning, and `TopManifold.IsRhoInvariant` asks for it.

See more: chl-knot-concordance-higher p.9
See more: cot-knot-concordance-whitney p.32
Convention: any `V`, `a`, `z`; the source's are a compact 4-manifold, a cocycle and a relative fundamental cycle, with one value. PTFA `Γ` only, no value otherwise. Relative cohomology of the cover, dual to homology. Large finite families for scalars in the von Neumann algebra, the same as `Γ` is amenable. -/
def IsEquivariantL2Signature {V : Type} [TopologicalSpace V] {Γ : Type} [Group Γ]
    (a : singularCochain V Γ 1) (z : singularChain V 4) (s : ℝ) : Prop :=
  Group.IsPolyTorsionFreeAbelian Γ ∧
  ∃ (k : ℕ) (φ : Fin k → singularCochain V (MonoidAlgebra ℂ Γ) 2),
    (∀ i, φ i ∈ equivariantCocycles a (boundary 4 V)) ∧
      ∀ (l : ℕ) (ψ : Fin l → singularCochain V (MonoidAlgebra ℂ Γ) 2),
        (∀ i, ψ i ∈ equivariantCocycles a (boundary 4 V)) →
          GroupRing.IsL2Signature
            (fun i j => equivariantPairing a z (Fin.append φ ψ i) (Fin.append φ ψ j)) s

namespace IsRhoInvariant

variable {X : Type} [TopologicalSpace X]

/-- The `4`-chain `z` is a fundamental cycle of the 4-manifold `X` relative to its boundary. -/
def IsRelativeFundamentalCycle (z : singularChain X 4) : Prop :=
  singularChainBoundary X 4 z ∈ singularChainsIn X (boundary 4 X) 3 ∧
    ∀ x ∉ boundary 4 X, ∀ c : singularChain X 4,
      singularChainBoundary X 4 c ∈ singularChainsIn X {x}ᶜ 3 →
        ∃ (m : ℤ) (w : singularChain X 5) (u : singularChain X 4),
          u ∈ singularChainsIn X {x}ᶜ 4 ∧ singularChainBoundary X 5 w = c - m • z - u

/-- The singular `1`-simplex of a path. -/
def pathSimplex {x y : X} (γ : Path x y) : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ :=
  TopCat.toSSetObj₁Equiv.symm (TopCat.ofHom ⟨fun t : TopCat.I => γ t.down, by fun_prop⟩)

/-- The cocycle `a` induces the homomorphism `φ` on the fundamental group at `x`: on a loop it is
the inverse of the image of its class, the inverse coming from the order of composition in the
fundamental group. -/
def InducesHom {Γ : Type} [Group Γ] (a : singularCochain X Γ 1) (x : X)
    (φ : FundamentalGroup X x →* Γ) : Prop :=
  ∀ γ : Path x x, a (pathSimplex γ) = (φ (FundamentalGroup.fromPath ⟦γ⟧))⁻¹

/-- The number `r` is the reduced `L²`-signature of the chain `z` over `Γ`: its `L²`-signature
minus its ordinary signature, the one over the trivial group. -/
def IsReducedSignature {Γ : Type} [Group Γ] (a : singularCochain X Γ 1) (z : singularChain X 4)
    (r : ℝ) : Prop :=
  ∃ s s₀ : ℝ, IsEquivariantL2Signature a z s ∧
    IsEquivariantL2Signature (fun _ => (1 : Unit)) z s₀ ∧ r = s - s₀

end IsRhoInvariant

open IsRhoInvariant

/-- The real number `ρ` is the **von Neumann rho invariant** `ρ(M, φ)` of the closed connected
3-manifold `M` with orientation `o` and the homomorphism `φ : π₁(M, x) → Γ` to a PTFA group, where
`(M, φ)` bounds over `Γ`: `(M, φ)` is the boundary of some `(W, ψ)`, for a compact connected
oriented 4-manifold `W` and `ψ : π₁(W) → Γ`, and `ρ = σ⁽²⁾(W, ψ) - σ(W)`, by
`TopManifold.isRhoInvariant_iff_sub_signature`.

It is stated with a cocycle in place of `ψ`: there are a compact 4-manifold `V` with boundary `M`, a
relative fundamental cycle `z` of `V` whose boundary is a fundamental cycle of `o` up to a boundary
in `∂V`, and a cocycle `a` on `V` with values in `Γ` inducing `φ`, such that `ρ` is the reduced
signature of `V`, the `L²`-signature of its intersection form over `Γ` minus the one over the
trivial group, the ordinary signature.

These are the `(M, φ)` for which the first source defines the invariant.  The number does not
depend on `V`, it is the same over every PTFA group that contains `Γ`, and `φ` enters only through
its kernel if it is onto.

See more: cot-knot-concordance-whitney p.24
See more: chl-knot-concordance-higher p.9
See more: chl-knot-concordance-higher p.10
Convention: COT's definition, reduced `L²`-signature of a bounding `V`; PTFA `Γ` only: no value if not PTFA or `(M, φ)` bounds nothing over `Γ`. Being eta-invariant difference and independent of `V` are theorems. Sign `L²` minus ordinary. `M` smooth, connected as `π₁(M)` is for all of it; no value otherwise. -/
def IsRhoInvariant {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) {x : M}
    {Γ : Type} [Group Γ] (φ : FundamentalGroup M x →* Γ) (ρ : ℝ) : Prop :=
  ConnectedSpace M ∧
  ∃ (V : Type) (_ : TopologicalSpace V) (i : C(M, V)) (zM : singularChain M 3)
    (z : singularChain V 4) (b : singularChain V 4) (a : singularCochain V Γ 1),
    IsTopologicalManifold 4 V ∧ CompactSpace V ∧
      Topology.IsEmbedding i ∧ Set.range i = boundary 4 V ∧
      Manifold.IsFundamentalCycle o zM ∧ IsRelativeFundamentalCycle z ∧
      b ∈ singularChainsIn V (boundary 4 V) 4 ∧
      singularChainBoundary V 4 z =
        Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom i)).app (op ⦋3⦌)) zM +
          singularChainBoundary V 4 b ∧
      IsGroupCocycle a ∧
      InducesHom (fun σ => a ((TopCat.toSSet.map (TopCat.ofHom i)).app (op ⦋1⦌) σ)) x φ ∧
      IsReducedSignature a z ρ

end TopManifold

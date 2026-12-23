/-
The principal graph of a planar algebra, after V. F. R. Jones, Planar algebras I, section 3.
-/
import Canon.PlanarAlgebra.RightTrace
import Canon.PrincipalGraph.Pointed
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The principal graph of a planar algebra

In each level `P k` of a planar algebra the elements `x e y`, with `x` and `y` in the level below
and `e` the last Jones idempotent, span an ideal.  A principal family chooses, on every level,
minimal idempotents of non-zero trace that are orthogonal to this ideal and to each other and
that detect every element outside the ideal.  The principal graph has these idempotents as
vertices, the unit of `P 0` as distinguished vertex, and joins an idempotent `p` of one level to
an idempotent `q` of the next by as many edges as the dimension of `p P (k + 1) q`.

## Main definitions

* `PlanarAlgebraB.Presentation.principalGraph`: the principal graph of a planar algebra, on the
  disjoint union of a principal family.  The notions that it is made of carry its name:
  `principalGraph.IsPrincipalFamily` is the condition on the families of minimal idempotents
  that give its vertices, and `principalGraph.upwardEdges` counts its edges.

## Main results

* `PlanarAlgebraB.Presentation.principalGraph.IsPrincipalFamily.one_mem`: in a planar algebra
  the unit of the level of closed networks belongs to every principal family.
-/

universe u v w

namespace PlanarAlgebraB

variable {K : Type w} [Field K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {L : ℕ → Type u} {incl : ∀ k, P k →ₐ[K] P (k + 1)}

namespace Presentation

namespace principalGraph

/-- A minimal idempotent of a ring: an idempotent `p` that is not zero and such that the only
idempotents `q` below it, those with `p * q = q` and `q * p = q`, are zero and `p` itself. -/
def IsMinimalIdempotent {A : Type*} [Ring A] (p : A) : Prop :=
  IsIdempotentElem p ∧ p ≠ 0 ∧
    ∀ q : A, IsIdempotentElem q → p * q = q → q * p = q → q = 0 ∨ q = p

/-- The number of edges that a principal graph puts between an element `p = a.2` of the level
`k = a.1` and an element `q = b.2` of the next level: the dimension of the space `p P (k + 1) q`
of the products `p * x * q`, where `p` is moved to the level `k + 1` by the inclusion.  It is
zero when the level of `b` is not the one after the level of `a`. -/
noncomputable def upwardEdges (incl : ∀ k, P k →ₐ[K] P (k + 1)) (a b : Σ k, P k) : ℕ :=
  if h : b.1 = a.1 + 1 then
    Module.finrank K (LinearMap.range
      (LinearMap.mulLeft K (incl a.1 a.2) ∘ₗ LinearMap.mulRight K (h ▸ b.2)))
  else 0

/-- The last Jones idempotent of the level `P (k + 2)`: the image of the tangle of Temperley and
Lieb with a cup above a cap at the last two of `k + 2` strings, divided by the loop
parameter. -/
noncomputable def jonesIdempotent (Φ : Presentation K L P incl) (k : ℕ) : P (k + 2) :=
  (Φ.loopParameter false)⁻¹ •
    Φ.toFun (k + 2) (MonoidAlgebra.of K _ (TangleB.jonesE (k + 2) (k + 1)))

/-- The ideal `I k` of the level `P k`: it is spanned by the products `x * e * y` with `x` and
`y` in the level below, moved up by the inclusion, and `e` the last Jones idempotent of `P k`;
on the levels `0` and `1`, which have no Jones idempotent, it is zero. -/
noncomputable def basicIdeal (Φ : Presentation K L P incl) : (k : ℕ) → Submodule K (P k)
  | 0 => ⊥
  | 1 => ⊥
  | k + 2 => Submodule.span K
      {z | ∃ x y : P (k + 1), incl (k + 1) x * jonesIdempotent Φ k * incl (k + 1) y = z}

/-- A principal family of a planar algebra, given by its presenting map `Φ`: for every level
`k` a set `N k` of minimal idempotents of `P k` such that

* (i) `p P k e = 0` for `p` in `N k`, when `k ≥ 2` and `e` is the last Jones idempotent of
  `P k`;
* (ii) `p P k q = 0` for different `p` and `q` in `N k`;
* (iii) for every `x` in `P k` outside the ideal `I k = P (k - 1) e P (k - 1)`, which is zero
  for `k ≤ 1`, some `p` in `N k` has `x P k p ≠ 0`;
* (iv) the normalised trace of every `p` in `N k` is not zero.

The condition is stated for every presentation of a filtered algebra over a field, and the level
`k ≥ 2` is written `k + 2`.  When the loop parameter is zero, which no planar algebra allows, its
inverse is zero and so are the Jones idempotents. -/
def IsPrincipalFamily (Φ : Presentation K L P incl) (N : ∀ k, Set (P k)) : Prop :=
  (∀ k, ∀ p ∈ N k, IsMinimalIdempotent p) ∧
    (∀ k, ∀ p ∈ N (k + 2), ∀ x : P (k + 2), p * x * jonesIdempotent Φ k = 0) ∧
    (∀ k, ∀ p ∈ N k, ∀ q ∈ N k, p ≠ q → ∀ x : P k, p * x * q = 0) ∧
    (∀ k, ∀ x : P k, x ∉ basicIdeal Φ k → ∃ p ∈ N k, ∃ y : P k, x * y * p ≠ 0) ∧
    ∀ k, ∀ p ∈ N k, Φ.normalizedTrace k p ≠ 0

/-- In a planar algebra the unit of the level of closed networks, which is the field of scalars,
belongs to every principal family: it is the only minimal idempotent of that level, and the
family has a member there because the unit lies outside the zero ideal. -/
theorem IsPrincipalFamily.one_mem {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    {N : ∀ k, Set (P k)} (hN : IsPrincipalFamily Φ N) : (1 : P 0) ∈ N 0 := by
  have h1 : (1 : P 0) ≠ 0 := by
    have : Nontrivial (P 0) :=
      Module.nontrivial_of_finrank_pos (R := K) (by rw [hΦ.1]; exact Nat.one_pos)
    exact one_ne_zero
  obtain ⟨p, hp, -, -⟩ := hN.2.2.2.1 0 1 (fun h => h1 ((Submodule.mem_bot K).mp h))
  obtain ⟨hidem, hp0, -⟩ := hN.1 0 p hp
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (1 : P 0) h1).mp hΦ.1 p
  have hc : IsIdempotentElem c := by
    have h2 : (c • (1 : P 0)) * (c • (1 : P 0)) = c • (1 : P 0) := hidem
    rw [smul_mul_smul_comm, mul_one] at h2
    exact smul_left_injective K h1 h2
  have hc1 : c = 1 := by
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp hc with h | h
    · exact absurd (by rw [h, zero_smul]) hp0
    · exact h
  rwa [hc1, one_smul] at hp

end principalGraph

open principalGraph

/-- The principal graph of a planar algebra, given by its presenting map `Φ`, with a principal
family `N`: for every level `k` a set `N k` of minimal idempotents of `P k` that are orthogonal
to the last Jones idempotent and to each other, detect every element outside the ideal of the
Jones idempotent and have non-zero trace (`IsPrincipalFamily`).  Its vertices are the members of
the sets `N k` for all levels `k`, taken as a disjoint union: a vertex is a level together with
a member of the family on that level.  The distinguished vertex is the unit of the level `0`.
A vertex `p` of the level `k` and a vertex `q` of the level `k + 1` are joined by
`dim (p P (k + 1) q)` edges, where `p` is moved to the level `k + 1` by the inclusion, and
there are no other edges.

See more: jones-planar-algebras-i p.68
See more: jones-planar-algebras-i p.69
See more: jones-planar-algebras-i p.68
Convention: stated for every planar algebra with a principal family, the source's being finite-dimensional, spherical, non-degenerate over an algebraically closed field; the graph is built from the chosen family; an infinite-dimensional `p P (k + 1) q` counts as no edge; `δ ≠ 0` by `IsPlanar`. -/
noncomputable def principalGraph {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    {N : ∀ k, Set (P k)} (hN : IsPrincipalFamily Φ N) : PointedGraph (Σ k, N k) where
  adj a b := upwardEdges incl ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ + upwardEdges incl ⟨b.1, b.2⟩ ⟨a.1, a.2⟩
  adj_comm _ _ := add_comm _ _
  base := ⟨0, 1, hN.one_mem hΦ⟩

end Presentation

end PlanarAlgebraB

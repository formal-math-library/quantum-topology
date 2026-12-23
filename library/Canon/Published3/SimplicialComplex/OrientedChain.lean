/-
Oriented simplicial chains, their cycles and their stellar subdivision.
-/
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Oriented simplicial chains

An oriented simplicial chain of a complex `K` gives an integer to every ordering of the vertices of
a simplex, in such a way that an odd permutation of the vertices changes the sign.  No order of the
vertices of `K` has to be chosen.

* `Published3.orientedChains K p`: the group `C_p(K)` of the oriented `p`-chains of `K`.
* `Published3.orientedBoundary p`: the boundary of a `p`-chain.
* `Published3.IsOrientedCycle K p c`: the chain `c` is a `p`-cycle of `K`.
* `Published3.IsFundamentalCycle K P c`: the cycle `c` is the sum of all `n`-simplices of `K`, with
  the orientation in which the orderings in `P` are positive.
* `Published3.stellarChain s a p`: the map of `p`-chains that belongs to the stellar subdivision on
  the simplex `s` with the new vertex `a`.
-/

namespace Published3

variable {V : Type*}

/-- The sequence `v` lists the vertices of a `p`-simplex of the complex `K`, each of them once. -/
def IsSimplexOrdering [DecidableEq V] (K : PreAbstractSimplicialComplex V) {p : ℕ}
    (v : Fin (p + 1) → V) : Prop :=
  Function.Injective v ∧ Finset.univ.image v ∈ K

/-- The group `C_p(K)` of the **oriented simplicial `p`-chains** of a simplicial complex `K`, with
integer coefficients.  A chain `c` gives an integer `c v` to every ordering `v = (v₀, …, v_p)` of
the vertices of a `p`-simplex of `K`, and `0` to every other sequence of vertices; only finitely
many of these integers are not `0`; and a permutation `π` of the vertices multiplies the
coefficient by the sign of `π`.  So the coefficient depends only on the orientation of the simplex,
and opposite orientations have opposite coefficients.

See more: standard textbooks -/
def orientedChains [DecidableEq V] (K : PreAbstractSimplicialComplex V) (p : ℕ) :
    Submodule ℤ ((Fin (p + 1) → V) →₀ ℤ) where
  carrier := {c | (∀ v, c v ≠ 0 → IsSimplexOrdering K v) ∧
    ∀ v, ∀ π : Equiv.Perm (Fin (p + 1)), c (v ∘ π) = Equiv.Perm.sign π * c v}
  add_mem' {c d} hc hd := ⟨fun v h => by
    by_cases h' : c v = 0
    · exact hd.1 v fun h'' => h (by rw [Finsupp.add_apply, h', h'', add_zero])
    · exact hc.1 v h', fun v π => by
    rw [Finsupp.add_apply, Finsupp.add_apply, hc.2, hd.2, mul_add]⟩
  zero_mem' := ⟨fun _ h => absurd rfl h, fun _ _ => (mul_zero _).symm⟩
  smul_mem' r c hc := ⟨fun v h => hc.1 v (right_ne_zero_of_mul h), fun v π => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, hc.2, smul_eq_mul, smul_eq_mul, mul_left_comm]⟩

/-- The **boundary** `∂c` of an oriented `p`-chain `c`: the `(p - 1)`-chain whose coefficient at
`(w₁, …, w_p)` is the sum of the coefficients of `c` at `(x, w₁, …, w_p)`, over all vertices `x`;
for `p = 0` it is zero.  In other words `∂[v₀, …, v_p] = ∑ i, (-1) ^ i • [v₀, …, v̂ᵢ, …, v_p]`,
where `[v₀, …, v_p]` is the chain of an oriented simplex, with the coefficient `1` at
`(v₀, …, v_p)`.

See more: standard textbooks -/
noncomputable def orientedBoundary (p : ℕ) :
    ((Fin (p + 1) → V) →₀ ℤ) →ₗ[ℤ] ((Fin p → V) →₀ ℤ) :=
  if p = 0 then 0 else Finsupp.lmapDomain ℤ ℤ Fin.tail

variable [DecidableEq V]

/-- The chain `c` is a **simplicial `p`-cycle** of the complex `K`: an oriented `p`-chain of `K`
with boundary zero.

See more: standard textbooks -/
def IsOrientedCycle (K : PreAbstractSimplicialComplex V) (p : ℕ) (c : (Fin (p + 1) → V) →₀ ℤ) :
    Prop :=
  c ∈ orientedChains K p ∧ orientedBoundary p c = 0

open Classical in
/-- The chain `c` is the **fundamental cycle** of the complex `K`, a triangulated closed manifold
of dimension `n`, for the orientation in which the orderings in `P` of the vertices of the
`n`-simplices are the positive ones: `c` is a cycle, its coefficient is `1` at the positive
orderings of the `n`-simplices of `K`, and `-1` at the others.  So `c` is the sum of all
`n`-simplices of `K`, each with its orientation.

Convention: stated for every complex `K`; such a cycle exists only when `K` has finitely many `n`-simplices and `P` orients them so that the sum of their boundaries vanishes.

See more: standard textbooks -/
def IsFundamentalCycle (K : PreAbstractSimplicialComplex V) {n : ℕ} (P : Set (Fin (n + 1) → V))
    (c : (Fin (n + 1) → V) →₀ ℤ) : Prop :=
  IsOrientedCycle K n c ∧ ∀ v, IsSimplexOrdering K v → c v = if v ∈ P then 1 else -1

/-- The **subdivision map** on `p`-chains of the stellar subdivision on a simplex `s` with the new
vertex `a`.  An oriented simplex `[v₀, …, v_p]` that has `s` as a face goes to the sum, over the
vertices `vᵢ` in `s`, of the oriented simplices in which `vᵢ` is replaced by `a`; other simplices
are kept.  For an edge `s = {u, v}` this cuts every simplex on the edge into its two halves,
`[u, v, …] ↦ [a, v, …] + [u, a, …]`.

See more: standard textbooks -/
noncomputable def stellarChain (s : Finset V) (a : V) (p : ℕ) :
    ((Fin (p + 1) → V) →₀ ℤ) →ₗ[ℤ] ((Fin (p + 1) → V) →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun v =>
    if s ⊆ Finset.univ.image v then ∑ i with v i ∈ s, Finsupp.single (Function.update v i a) 1
    else Finsupp.single v 1

end Published3

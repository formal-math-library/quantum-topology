import Canon.Algebra.Homology.MatrixFactorization.Basic
import Canon.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.Order.Circular.ZMod
import Mathlib.RepresentationTheory.Basic

/-!
# MOY graphs

Khovanov and Rozansky generalise their factorizations from the graphs with thin and wide edges to
the trivalent planar graphs of Murakami, Ohtsuki and Yamada, whose oriented edges carry labels
`1, …, n - 1`. This file has such graphs, the three darts and the type of a vertex, and the ring
`R_v` of symmetric polynomials in the variables of the edges at a vertex.

## Main definitions

* `MOYGraph`: a planar MOY graph for `sl_n`, given by a rotation system of genus zero.
* `MOYGraph.DartsAt`: the three ends of edges at a vertex.
* `MOYGraph.inDegree`: the number of edges that point into a vertex, which is its type.
* `MOYGraph.vertexRing`: the ring `R_v` of a vertex.
* `MvPolynomial.blockSymmetric`, `MvPolynomial.evenGrading`,
  `MvPolynomial.grassmannianCohomology`: the polynomials symmetric in each block of variables,
  their grading with every variable in degree `2`, and the cohomology ring of a Grassmannian.
-/

universe u

open MvPolynomial

/-- A **MOY graph** for `sl_n` in the plane. It has finitely many vertices `V`, every one of
valency three, and edges `E`; the edge `e` runs from `src e` to `tgt e` and carries a label in
`1, …, n - 1`. At each vertex the total of the labels coming in minus the total of those going
out is divisible by `n`. The embedding is recorded by the counterclockwise rotation `rot` of the
darts `(e, true)` (the head of `e`) and `(e, false)` (its tail): a 3-cycle at each vertex, whose
faces satisfy Euler's formula of genus zero on every component. A graph may also contain loops
`O`, oriented circles without vertices, each with a label of the same range.

See more: khovanov-rozansky-matrix-factorizations-i p.102
See more: khovanov-rozansky-matrix-factorizations-i p.102
See more: khovanov-rozansky-matrix-factorizations-i p.104
Convention: the plane embedding is a rotation system of genus 0, which forgets how components and circles are nested; besides the trivalent vertices the graph may have the loops without vertices of the source's p.104, and a graph of trivalent vertices alone is the case that O is empty; n is any natural number, and for n ≤ 1 only the empty graph is left. -/
structure MOYGraph (n : ℕ) where
  /-- Vertices, edges and loops. -/
  (V E O : Type)
  [fintypeV : Fintype V] [fintypeE : Fintype E] [fintypeO : Fintype O]
  [decEqV : DecidableEq V] [decEqE : DecidableEq E]
  /-- Tail and head of each edge. -/
  (src tgt : E → V)
  /-- Labels of edges and loops. -/
  label : E → ℕ
  loopLabel : O → ℕ
  /-- The counterclockwise rotation of the darts around their endpoint. -/
  rot : Equiv.Perm (E × Bool)
  label_mem : ∀ e, 0 < label e ∧ label e < n
  loopLabel_mem : ∀ o, 0 < loopLabel o ∧ loopLabel o < n
  trivalent : ∀ v, Fintype.card {d : E × Bool // cond d.2 (tgt d.1) (src d.1) = v} = 3
  flow : ∀ v, (n : ℤ) ∣ ∑ d : {d : E × Bool // cond d.2 (tgt d.1) (src d.1) = v},
    cond d.1.2 (label d.1.1 : ℤ) (-label d.1.1)
  rot_end : ∀ d, cond (rot d).2 (tgt (rot d).1) (src (rot d).1) = cond d.2 (tgt d.1) (src d.1)
  rot_cycle : ∀ d, rot d ≠ d ∧ rot (rot (rot d)) = d
  planar : Fintype.card V + Nat.card (Quot fun a b : E × Bool => b = rot (a.1, !a.2)) =
    Fintype.card E + 2 * Nat.card (Quot fun a b : E × Bool => b = rot a ∨ b = (a.1, !a.2))

namespace MOYGraph

instance {n : ℕ} (Γ : MOYGraph n) : Fintype Γ.V := Γ.fintypeV

instance {n : ℕ} (Γ : MOYGraph n) : Fintype Γ.E := Γ.fintypeE

instance {n : ℕ} (Γ : MOYGraph n) : Fintype Γ.O := Γ.fintypeO

instance {n : ℕ} (Γ : MOYGraph n) : DecidableEq Γ.V := Γ.decEqV

instance {n : ℕ} (Γ : MOYGraph n) : DecidableEq Γ.E := Γ.decEqE

end MOYGraph

namespace MvPolynomial

/-- The polynomials in blocks of variables `Σ i, Fin (m i)` that are symmetric within each block:
for finitely many blocks, the tensor product of the rings of symmetric polynomials of the
blocks. -/
noncomputable def blockSymmetric (k : Type u) [CommRing k] {ι : Type} (m : ι → ℕ) :
    Subalgebra k (MvPolynomial (Σ i, Fin (m i)) k) :=
  ⨅ g : ∀ i, Equiv.Perm (Fin (m i)),
    AlgHom.equalizer (rename (Equiv.sigmaCongrRight g)) (AlgHom.id k _)

/-- A polynomial fixed by every permutation of the variables inside the blocks is block
symmetric. -/
theorem mem_blockSymmetric_of_rename_eq {k : Type u} [CommRing k] {ι : Type} {m : ι → ℕ}
    {p : MvPolynomial (Σ i, Fin (m i)) k}
    (h : ∀ g : ∀ i, Equiv.Perm (Fin (m i)), rename (Equiv.sigmaCongrRight g) p = p) :
    p ∈ blockSymmetric k m := by
  simp only [blockSymmetric, Algebra.mem_iInf, AlgHom.mem_equalizer, AlgHom.id_apply]
  exact h

/-- The grading `deg xᵢ = 2` on a subalgebra `S` of `k[xᵢ]`: the elements of `S` homogeneous of
degree `j`. -/
noncomputable def evenGrading {k : Type u} [CommRing k] {ι : Type*}
    (S : Subalgebra k (MvPolynomial ι k)) (j : ℤ) : Submodule k S :=
  (weightedHomogeneousSubmodule k (fun _ => (2 : ℤ)) j).comap S.val.toLinearMap

/-- The cohomology ring of the Grassmannian `Gr(i, n)` in the presentation of Borel,
`Sym(x₁, …, x_i) / (h_{n-i+1}, …, h_n)`, for `i ≤ n`; for `n < i`, where `Gr(i, n)` is empty, the
zero ring. -/
abbrev grassmannianCohomology (k : Type u) [CommRing k] (i n : ℕ) : Type u :=
  symmetricSubalgebra (Fin i) k ⧸ if n < i then ⊤ else Ideal.span (Set.range fun j : Fin i =>
    (⟨hsymm (Fin i) k (n - i + 1 + j), (mem_symmetricSubalgebra _).2 (hsymm_isSymmetric _ _ _)⟩ :
      symmetricSubalgebra (Fin i) k))

end MvPolynomial

namespace MOYGraph

variable {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]

/-- The endpoint of a dart: the head of `e` for `(e, true)`, the tail for `(e, false)`. -/
def dartEnd (d : Γ.E × Bool) : Γ.V := cond d.2 (Γ.tgt d.1) (Γ.src d.1)

/-- The **darts at a vertex** `v` of a MOY graph, three in number: the heads of the edges that
point into `v` and the tails of the edges that point away from it.

See more: khovanov-rozansky-matrix-factorizations-i p.102
See more: khovanov-rozansky-matrix-factorizations-i p.102 -/
abbrev DartsAt (v : Γ.V) : Type := {d : Γ.E × Bool // Γ.dartEnd d = v}

/-- The **type of a vertex** `v`: the number, from `0` to `3`, of the edges at `v` that are
oriented towards it.

See more: khovanov-rozansky-matrix-factorizations-i p.102
See more: khovanov-rozansky-matrix-factorizations-i p.102
Convention: defined for every MOY graph; the source first reduces the labels to at most n/2 and speaks of types for such graphs. -/
def inDegree (v : Γ.V) : ℕ := Fintype.card {d : Γ.DartsAt v // d.1.2 = true}

/-- The **ring of a vertex**, `R_v = S(e₁) ⊗ S(e₂) ⊗ S(e₃)`, where `S(e)` is the ring of symmetric
polynomials in the `i(e)` variables of the edge `e`: the polynomials in the variables of the
three darts at `v` that are symmetric in the variables of each dart.

See more: khovanov-rozansky-matrix-factorizations-i p.102
See more: khovanov-rozansky-matrix-factorizations-i p.103
See more: khovanov-rozansky-matrix-factorizations-i p.103
Convention: coefficients in any commutative ring k, the source's being ℚ; R_v is realised inside the polynomial ring in all the variables at v. No edge has both ends at v, as trivalence and the condition on the labels show, so the three darts are three different edges. -/
noncomputable abbrev vertexRing (v : Γ.V) :
    Subalgebra k (MvPolynomial (Σ d : Γ.DartsAt v, Fin (Γ.label d.1.1)) k) :=
  blockSymmetric k fun d : Γ.DartsAt v => Γ.label d.1.1

end MOYGraph

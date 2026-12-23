/-
Simplicial cochains as alternating functions of lists of vertices.
-/
import Canon.AlgebraicTopology.SimplicialComplex.ChainComplex
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Sign

/-!
# Simplicial cochains as alternating functions

A simplicial cochain of a complex with totally ordered vertices is given by its values on the
simplices, each listed with increasing vertices.  It extends to all lists of vertices as an
alternating function, its value on an oriented simplex.

## Main definition

* `Published2.SimplicialCup.alternate φ v`: the value of the cochain `φ` on the oriented simplex
  `[v_0, …, v_n]`.
-/

universe u v w

noncomputable section

namespace Published2.SimplicialCup

variable {V : Type u} [LinearOrder V] {K : AbstractSimplicialComplex V}
  {R : Type w} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

open Classical in
/-- The value `φ [v_0, …, v_n]` of a simplicial `n`-cochain `φ` on the oriented simplex with the
vertices `v_0, …, v_n` in this order: the value of `φ` on the simplex, up to the sign of the
permutation that sorts the list.  It is zero when a vertex is repeated and when the vertices span no
simplex.  As a function of the list it is the **alternating cochain** of `φ`.

Original citation: Munkres, Elements of Algebraic Topology.
See more: standard notion (Berwick-Evans, Hirani, Schubel, Discrete vector bundles with connection,
arXiv:2104.10277, Section 2.1; Frigerio, Moraschini, Gromov's theory of multicomplexes,
arXiv:1808.07307) -/
def alternate {n : ℕ} (φ : (K.simplicialChainComplex R).X n →ₗ[R] A) (v : Fin (n + 1) → V) : A :=
  if h : Function.Injective v ∧ Finset.univ.image v ∈ K then
    Equiv.Perm.sign (Tuple.sort v) • φ (Finsupp.single (⟨Finset.univ.image v, h.2, by
      rw [Finset.card_image_of_injective _ h.1, Finset.card_fin]⟩ : K.Simplex n) 1)
  else 0

end Published2.SimplicialCup

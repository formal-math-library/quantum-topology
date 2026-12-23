/-
Maps on the spaces of uni-trivalent graphs, and the disjoint union of a family of classes.
-/
import Canon.Lemmas.Links2.Algebra.MultilinearQuotient
import Canon.Lemmas.Links2.UniTrivalent.FamilyUnion

/-!
# Disjoint unions of classes of uni-trivalent graphs

A function of uni-trivalent graphs that respects the relations AS and IHX extends to the space of
uni-trivalent graphs modulo these relations.  The disjoint union is such a function of each of the
graphs of a family.

## Main definitions

* `Published2.UniTrivalent.extend f`: the linear map given by a function of graphs.
* `Published2.UniTrivalent.familyClass R`: the disjoint union of a finite family of classes.
-/

namespace Published2.UniTrivalent

open Jacobi

noncomputable section

variable {R : Type*} [CommRing R]

/-- The linear map on the space of uni-trivalent graphs with the legs `L`, modulo AS and IHX, that
is given by a function `f` of these graphs.  The function may not depend on the names of the
trivalent vertices, has to change its sign if two half-edges at one vertex are exchanged, and has to
satisfy the relation IHX.

See more: standard textbooks
Convention: a function of the graphs whose trivalent vertices are named by `0, …, n - 1`; IHX is asked for the edges that join the first half-edges of two vertices `v` and `w`. -/
def extend {L : Type*} [DecidableEq L] {N : Type*} [AddCommGroup N] [Module R N]
    (f : ∀ n, Diagram (Fin n) L → N)
    (relabel : ∀ n D (e : Equiv.Perm (Fin n)), f n (D.relabel e) = f n D)
    (antisymm : ∀ n D (v : Fin n) (i j : Fin 3), i ≠ j →
      f n (D.conj (Equiv.swap (.inl (v, i)) (.inl (v, j)))) = -f n D)
    (ihx : ∀ n D (v w : Fin n), v ≠ w → D.pair (.inl (v, 0)) = .inl (w, 0) →
      f n D = f n (D.conj (Equiv.swap (.inl (v, 2)) (.inl (w, 1)))) +
        f n (D.conj (Equiv.swap (.inl (v, 2)) (.inl (w, 2))))) :
    Space R L →ₗ[R] N :=
  Space.lift f relabel antisymm ihx

variable (R)

/-- The disjoint union of a finite family of classes of uni-trivalent graphs modulo AS and IHX.  It
is linear in each class, and for a family of graphs the union of their classes is the class of the
disjoint union of the graphs.

See more: standard textbooks
Convention: of graphs with named legs; the legs of the graph number `i` are named by pairs with first entry `i`. -/
def familyClass {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ι → Type*} [∀ i, DecidableEq (L i)] :
    MultilinearMap R (fun i => Space R (L i)) (Space R (Σ i, L i)) :=
  (MultilinearMap.ofBasis R fun g : ∀ i, Gen (L i) =>
    (familyUnion fun i => (g i).2).cls R).descend (fun i => Space.mk R (L := L i))
      (fun _ => Space.mk_surjective R) (ofBasis_familyUnion_eq_zero R)

end

end Published2.UniTrivalent

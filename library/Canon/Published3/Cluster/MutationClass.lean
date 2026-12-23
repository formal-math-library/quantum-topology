/-
The quivers of a mutation class up to isomorphism.
-/
import Canon.Cluster.MutationFinite

/-!
# The quivers of a mutation class

The mutation class `Cluster.mutationClass B` of a matrix consists of matrices with named rows and
columns.  The quivers in a mutation class are usually listed and counted up to isomorphism, that is
up to simultaneous permutations of the rows and columns.

## Main definitions

* `Published3.quiverIso V`: the equivalence of square matrices that differ by a permutation of the
  index set `V`.
* `Published3.mutationQuivers B`: the isomorphism classes of the quivers in the mutation class of
  `B`.
-/

namespace Published3

/-- Isomorphism of quivers with vertex set `V`, given by integer matrices: two matrices are
equivalent when a simultaneous permutation of the rows and columns carries one to the other.

See more: fomin-shapiro-thurston-triangulated-surfaces p.45 -/
def quiverIso (V : Type*) : Setoid (Matrix V V ℤ) where
  r B B' := ∃ e : Equiv.Perm V, Matrix.reindex e e B = B'
  iseqv :=
    { refl := fun _ => ⟨Equiv.refl _, rfl⟩
      symm := by
        rintro B _ ⟨e, rfl⟩
        exact ⟨e.symm, by ext; simp⟩
      trans := by
        rintro B _ _ ⟨e, rfl⟩ ⟨f, rfl⟩
        exact ⟨e.trans f, rfl⟩ }

/-- The quivers of the mutation class of `B` up to isomorphism: the isomorphism classes of all the
quivers that finitely many mutations, possibly none, produce from the quiver of the square integer
matrix `B`.  Their number is the number of quivers of which the mutation class is said to consist.

See more: fst-skew-symmetric-cluster p.37
See more: fst-skew-symmetric-cluster p.6
Convention: quivers are counted up to isomorphism and not up to reversal of all arrows; stated for every square integer matrix, the source's matrices being skew-symmetric. -/
def mutationQuivers {V : Type*} [DecidableEq V] (B : Matrix V V ℤ) : Set (Quotient (quiverIso V)) :=
  Quotient.mk (quiverIso V) '' Cluster.mutationClass B

end Published3

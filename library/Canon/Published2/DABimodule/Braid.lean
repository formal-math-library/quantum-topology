/-
The type DA bimodule of a braid.
-/
import Canon.BorderedKnot.Crossing
import Canon.Published2.DABimodule.Identity

/-!
# The bimodule of a braid

A crossing of two neighbouring strands has a type DA bimodule over the algebras of the lines below
and above it. A braid is a stack of crossings, and its bimodule is the box tensor product of theirs.

## Main definitions

* `Published2.DABimodule.braidBimodule m k S w`: the bimodule of the braid given by the word `w`.
-/

namespace Published2.DABimodule

open BorderedKnot

/-- The upward points of the line below a braid: those of the line above it, where each crossing of
the strands `i` and `i + 1` exchanges the points `i` and `i + 1`. -/
def upwardPoints (S : Finset ℕ) (w : List (Bool × ℕ)) : Finset ℕ :=
  w.foldr (fun x T => T.image (Equiv.swap x.2 (x.2 + 1))) S

/-- The type DA bimodule of a **braid** which is given by the word `w` of its crossings, from the
lowest to the highest: the box tensor product `P_1 ⊠ ⋯ ⊠ P_r` of the bimodules of the crossings,
where `P_j` is `Pos^i` or `Neg^i` if the strands `i` and `i + 1` cross positively or negatively
there. The incoming algebra is that of the line above the braid and the outgoing one that of the
line below it. The braid without crossings has the identity bimodule.

See more: ozsvath-szabo-kauffman-states-bordered p.68
Convention: a letter is `(true, i)` for a positive and `(false, i)` for a negative crossing; the source has the words that occur in the braid relations; the products are formed from the top down, starting with the identity bimodule. -/
noncomputable def braidBimodule (m k : ℕ) (S : Finset ℕ) :
    (w : List (Bool × ℕ)) → DAOperations m k (upwardPoints S w) m k S
  | [] => identityBimodule m k S
  | (true, i) :: w => (positiveCrossing m k (upwardPoints S w) i).box (braidBimodule m k S w)
  | (false, i) :: w => (negativeCrossing m k (upwardPoints S w) i).box (braidBimodule m k S w)

end Published2.DABimodule

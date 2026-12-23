import Canon.Other.Proofs.QuantumGroup.RootDatum

/-!
# Signed sequences

Finite sequences of simple indices with signs label the monomials in the generators `E_i`, `F_i`
of an idempotented quantum group and the generating 1-morphisms of its categorification.
-/

noncomputable section

namespace Canon

/-- A simple index with a sign: `pos i` stands for `E_i` and `neg i` for `F_i`.

-/
inductive SignedIndex (I : Type*) where
  /-- The positive copy of an index, for `E_i`. -/
  | pos (i : I)
  /-- The negative copy of an index, for `F_i`. -/
  | neg (i : I)
  deriving DecidableEq

/-- A signed sequence is a finite list of signed indices.


-/
abbrev SignedSequence (I : Type*) := List (SignedIndex I)

/-- The underlying index of a signed index, forgetting the sign. -/
def SignedIndex.index {I : Type*} : SignedIndex I → I
  | .pos i => i
  | .neg i => i

/-- The signed sequence of a sequence of powers: each letter repeated as often as its exponent
says.


-/
def expandDivided {I : Type*} (s : List (SignedIndex I × ℕ)) : SignedSequence I :=
  s.flatMap fun p => List.replicate p.2 p.1

@[simp] lemma expandDivided_nil {I : Type*} :
    expandDivided ([] : List (SignedIndex I × ℕ)) = [] := rfl

@[simp] lemma expandDivided_cons {I : Type*} (p : SignedIndex I × ℕ)
    (s : List (SignedIndex I × ℕ)) :
    expandDivided (p :: s) = List.replicate p.2 p.1 ++ expandDivided s := rfl

@[simp] lemma expandDivided_append {I : Type*} (s t : List (SignedIndex I × ℕ)) :
    expandDivided (s ++ t) = expandDivided s ++ expandDivided t := by
  simp [expandDivided]

namespace RootDatum

variable {I X : Type*} [AddCommGroup X] {D : CartanDatum I} (R : RootDatum D X)

/-- The element `± i_X` of the lattice of a signed index. -/
def signedRoot : SignedIndex I → X
  | .pos i => R.root i
  | s => -R.root s.index

@[simp] lemma signedRoot_pos (i : I) : R.signedRoot (.pos i) = R.root i := rfl

@[simp] lemma signedRoot_neg (i : I) : R.signedRoot (.neg i) = -R.root i := rfl

/-- The weight of a signed sequence, the sum of its signed simple roots.

-/
def seqWeight (w : SignedSequence I) : X := (w.map R.signedRoot).sum

@[simp] lemma seqWeight_nil : R.seqWeight [] = 0 := rfl

@[simp] lemma seqWeight_cons (s : SignedIndex I) (w : SignedSequence I) :
    R.seqWeight (s :: w) = R.signedRoot s + R.seqWeight w := rfl

@[simp] lemma seqWeight_append (v w : SignedSequence I) :
    R.seqWeight (v ++ w) = R.seqWeight v + R.seqWeight w := by
  simp [seqWeight]

@[simp] lemma seqWeight_replicate (n : ℕ) (s : SignedIndex I) :
    R.seqWeight (List.replicate n s) = n • R.signedRoot s := by
  simp [seqWeight]

end RootDatum

end Canon

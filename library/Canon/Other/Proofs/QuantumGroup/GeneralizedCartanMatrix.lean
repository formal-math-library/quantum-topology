import Canon.Other.Proofs.QuantumGroup.SignedSequence
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# Generalised Cartan matrices and their root data

Cartan matrices without a symmetriser, for constructions that need none. A symmetrisable one with
a choice of symmetriser is a `CartanDatum`.
-/

noncomputable section

namespace Canon

variable {I : Type*}

/-- A generalised Cartan matrix on `I`: integers `a i j` with `a i i = 2`, non-positive off the
diagonal, and zero at `(i, j)` exactly when zero at `(j, i)`.


-/
structure GeneralizedCartanMatrix (I : Type*) where
  /-- The entry `⟨h_i, α_j⟩`. -/
  a : I → I → ℤ
  a_self : ∀ i, a i i = 2
  a_nonpos : ∀ ⦃i j⦄, i ≠ j → a i j ≤ 0
  a_eq_zero_iff : ∀ i j, a i j = 0 ↔ a j i = 0

/-- The Cartan matrix of a Cartan datum, forgetting the symmetriser. -/
def CartanDatum.toGeneralizedCartanMatrix (D : CartanDatum I) : GeneralizedCartanMatrix I where
  a := D.a
  a_self := D.a_self
  a_nonpos := D.a_nonpos
  a_eq_zero_iff _ _ := ⟨D.a_eq_zero_symm, D.a_eq_zero_symm⟩

/-- A root datum of a generalised Cartan matrix with weight lattice `X`, a free abelian group of
finite rank: simple roots in `X` and simple coroots as functionals on `X`, pairing to the Cartan
matrix. The roots are then pairwise distinct, and so are the coroots.


-/
structure GeneralizedRootDatum (C : GeneralizedCartanMatrix I) (X : Type*) [AddCommGroup X] where
  /-- The simple root. -/
  root : I → X
  /-- The simple coroot as a functional. -/
  coroot : I → (X →ₗ[ℤ] ℤ)
  coroot_root : ∀ i j, coroot i (root j) = C.a i j
  [free : Module.Free ℤ X]
  [finite : Module.Finite ℤ X]

variable {X : Type*} [AddCommGroup X]

/-- A root datum of a Cartan datum on a lattice free of finite rank, forgetting the symmetriser. -/
def RootDatum.toGeneralized [Module.Free ℤ X] [Module.Finite ℤ X] {D : CartanDatum I}
    (R : RootDatum D X) :
    GeneralizedRootDatum D.toGeneralizedCartanMatrix X :=
  ⟨R.root, R.coroot, R.coroot_root⟩

namespace GeneralizedRootDatum

variable {C : GeneralizedCartanMatrix I} (R : GeneralizedRootDatum C X)

/-- The displacement `± α_i` of a signed index. -/
def signedRoot : SignedIndex I → X
  | .pos i => R.root i
  | .neg i => -R.root i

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

end GeneralizedRootDatum

variable [Module.Free ℤ X] [Module.Finite ℤ X]

lemma RootDatum.toGeneralized_signedRoot {D : CartanDatum I} (R : RootDatum D X) :
    R.toGeneralized.signedRoot = R.signedRoot := by
  funext s
  cases s <;> rfl

lemma RootDatum.toGeneralized_seqWeight {D : CartanDatum I} (R : RootDatum D X)
    (w : SignedSequence I) : R.toGeneralized.seqWeight w = R.seqWeight w := by
  rw [GeneralizedRootDatum.seqWeight, R.toGeneralized_signedRoot]
  rfl

end Canon

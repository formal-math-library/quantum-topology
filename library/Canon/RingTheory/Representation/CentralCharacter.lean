/-
Matrix representations of an algebra over a field, their equivalence, the set of classes of
irreducible ones and the central character map.
-/
import Canon.RepresentationTheory.Irreducible
import Canon.RingTheory.CharacterZariski
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Matrix representations and central characters

Let `R` be an algebra over a field `k`.

* `Algebra.MatrixRepresentation k R` is the type of matrix representations of `R`: a dimension
  `n > 0` with an algebra homomorphism `R →ₐ[k] Matrix (Fin n) (Fin n) k`.
* `AlgHom.MatrixEquivalent` and `Algebra.MatrixRepresentation.Equivalent` are equivalence of
  representations, that is conjugacy by an invertible matrix, for two homomorphisms into the same
  matrix algebra and for two matrix representations.
* `Algebra.Irrep k R` is the set of classes, under equivalence, of the matrix representations that
  are irreducible in the sense of `AlgHom.IsIrreducibleMatrix`.
* `AlgHom.centralCharacter` is the central character of an irreducible matrix representation over
  an algebraically closed field, and `Algebra.centralCharacterMap` sends a class to the central
  character of its representations.
* `AlgHom.toMaximalSpectrum` sends an algebra homomorphism `A →ₐ[k] k` to its kernel.

The only facts proved here are those that the definitions need: irreducibility in terms of
invariant subspaces of column vectors, and Schur's lemma for central elements.
-/

open Matrix

namespace Algebra

/-- A matrix representation of the `k`-algebra `R`: a positive natural number `dim`, its
dimension, together with an algebra homomorphism from `R` to the square matrices of size `dim`
with entries in the field `k`.

See more: fkl-unicity p.5
See more: fkl-unicity p.5 -/
structure MatrixRepresentation (k : Type*) (R : Type*) [Field k] [Ring R] [Algebra k R] where
  /-- The dimension of the representation. -/
  dim : ℕ
  /-- The dimension is not zero. -/
  dim_pos : 0 < dim
  /-- The homomorphism to the algebra of square matrices. -/
  toAlgHom : R →ₐ[k] Matrix (Fin dim) (Fin dim) k

end Algebra

namespace AlgHom

variable {k : Type*} {R : Type*} [Field k] [Ring R] [Algebra k R]

/-- Two algebra homomorphisms `ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k`, representations of the
same dimension `n`, are equivalent if an invertible matrix `x` conjugates one into the other:
`ρ₁ r = x * ρ₂ r * x⁻¹` for all `r`.

See more: fkl-unicity p.5
See more: fkl-unicity p.5 -/
def MatrixEquivalent {n : ℕ} (ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k) : Prop :=
  ∃ x : GL (Fin n) k, ∀ r : R,
    ρ₁ r = (x : Matrix (Fin n) (Fin n) k) * ρ₂ r * ((x⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)

/-- A homomorphism to the `n × n` matrices is irreducible exactly when `n` is positive and no
subspace of the space of column vectors, other than zero and the whole space, is mapped into
itself by all the matrices `ρ r`. -/
theorem isIrreducibleMatrix_iff {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) :
    ρ.IsIrreducibleMatrix ↔ 0 < n ∧ ∀ W : Submodule k (Fin n → k),
      (∀ r : R, ∀ v ∈ W, ρ r *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤ := by
  unfold IsIrreducibleMatrix
  rw [isIrreducible_iff]
  refine and_congr ⟨fun h => ?_, fun h => ?_⟩ (forall_congr' fun W => imp_congr ?_ Iff.rfl)
  · by_contra h0
    obtain rfl : n = 0 := by omega
    exact not_subsingleton (Fin 0 → k) inferInstance
  · have : Nonempty (Fin n) := ⟨⟨0, h⟩⟩
    exact Function.nontrivial
  · rw [isInvariantSubmodule_iff]
    exact forall_congr' fun r => Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _

/-- **Schur's lemma.**  Over an algebraically closed field, an irreducible matrix representation
sends every central element to a scalar matrix. -/
theorem IsIrreducibleMatrix.exists_eq_smul_one [IsAlgClosed k] {n : ℕ}
    {ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k} (hρ : ρ.IsIrreducibleMatrix) {z : R}
    (hz : z ∈ Subalgebra.center k R) : ∃ c : k, ρ z = c • (1 : Matrix (Fin n) (Fin n) k) := by
  obtain ⟨hn, hW⟩ := (isIrreducibleMatrix_iff ρ).mp hρ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' (ρ z))
  refine ⟨c, ?_⟩
  have hinv : ∀ r : R, ∀ v ∈ Module.End.eigenspace (Matrix.toLin' (ρ z)) c,
      ρ r *ᵥ v ∈ Module.End.eigenspace (Matrix.toLin' (ρ z)) c := by
    intro r v hv
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, ← map_mul, (Subalgebra.mem_center_iff.mp hz r).symm, map_mul,
      ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  have htop := (hW _ hinv).resolve_left (Module.End.hasEigenvalue_iff.mp hc)
  refine Matrix.ext_of_mulVec_single fun i => ?_
  have hi : Pi.single i (1 : k) ∈ Module.End.eigenspace (Matrix.toLin' (ρ z)) c :=
    htop ▸ Submodule.mem_top
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hi
  rw [hi, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Over an algebraically closed field, the scalars by which the central elements act in an
irreducible matrix representation form an algebra homomorphism from the centre to the field. -/
theorem IsIrreducibleMatrix.exists_algHom_center [IsAlgClosed k] {n : ℕ}
    {ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k} (hρ : ρ.IsIrreducibleMatrix) :
    ∃ χ : Subalgebra.center k R →ₐ[k] k,
      ∀ z : Subalgebra.center k R, ρ z = χ z • (1 : Matrix (Fin n) (Fin n) k) := by
  have : Nonempty (Fin n) := ⟨⟨0, ((isIrreducibleMatrix_iff ρ).mp hρ).1⟩⟩
  have hmem : ∀ z : Subalgebra.center k R, ρ.comp (Subalgebra.center k R).val z ∈
      (⊥ : Subalgebra k (Matrix (Fin n) (Fin n) k)) := fun z => by
    obtain ⟨c, hc⟩ := hρ.exists_eq_smul_one z.2
    exact Algebra.mem_bot.mpr ⟨c, by rw [Algebra.algebraMap_eq_smul_one]; exact hc.symm⟩
  refine ⟨(Algebra.botEquiv k (Matrix (Fin n) (Fin n) k)).toAlgHom.comp
    ((ρ.comp (Subalgebra.center k R).val).codRestrict ⊥ hmem), fun z => ?_⟩
  have h := congrArg Subtype.val ((Algebra.botEquiv k (Matrix (Fin n) (Fin n) k)).symm_apply_apply
    ((ρ.comp (Subalgebra.center k R).val).codRestrict ⊥ hmem z))
  rw [← Algebra.algebraMap_eq_smul_one]
  exact h.symm

/-- The central character of an irreducible matrix representation `ρ` of dimension `n` over an
algebraically closed field: the algebra homomorphism `χ` from the centre of `R` to `k` such that
`ρ z` is the scalar matrix `χ z • 1` for every central element `z`.  It exists by Schur's lemma,
and it is the only such homomorphism, as `n` is positive.

See more: fkl-unicity p.6
See more: fkl-unicity p.5
See more: fkl-unicity p.6 -/
noncomputable def centralCharacter [IsAlgClosed k] {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (hρ : ρ.IsIrreducibleMatrix) : Subalgebra.center k R →ₐ[k] k :=
  Classical.choose
    (show ∃ χ : Subalgebra.center k R →ₐ[k] k,
        ∀ z : Subalgebra.center k R, ρ z = χ z • (1 : Matrix (Fin n) (Fin n) k) from
      hρ.exists_algHom_center)

end AlgHom

namespace Algebra

namespace MatrixRepresentation

variable {k : Type*} {R : Type*} [Field k] [Ring R] [Algebra k R]

/-- Two matrix representations `ρ` and `σ` are equivalent if there are matrices `x`, with
`ρ.dim` rows and `σ.dim` columns, and `y`, with `σ.dim` rows and `ρ.dim` columns, inverse to each
other, such that `ρ r = x * σ r * y` for all `r`.  Then `ρ` and `σ` have the same dimension `n`,
and `x` is an invertible `n × n` matrix with inverse `y`.

See more: fkl-unicity p.5
See more: fkl-unicity p.5
Convention: the relation is stated for two representations of any dimensions; those of different dimensions are never equivalent. -/
def Equivalent (ρ σ : MatrixRepresentation k R) : Prop :=
  ∃ (x : Matrix (Fin ρ.dim) (Fin σ.dim) k) (y : Matrix (Fin σ.dim) (Fin ρ.dim) k),
    x * y = 1 ∧ y * x = 1 ∧ ∀ r : R, ρ.toAlgHom r = x * σ.toAlgHom r * y

end MatrixRepresentation

variable (k : Type*) (R : Type*) [Field k] [Ring R] [Algebra k R]

/-- The set `Irrep_k(R)` of equivalence classes of irreducible matrix representations of the
`k`-algebra `R`, of all positive dimensions: the quotient of the type of irreducible matrix
representations by the relation generated by `Algebra.MatrixRepresentation.Equivalent`, which is
an equivalence relation.

See more: fkl-unicity p.5
See more: fkl-unicity p.5 -/
def Irrep : Type _ :=
  Quot fun ρ σ : {ρ : MatrixRepresentation k R // ρ.toAlgHom.IsIrreducibleMatrix} =>
    ρ.1.Equivalent σ.1

variable {k R}

/-- The class of an irreducible matrix representation. -/
def Irrep.mk (ρ : MatrixRepresentation k R) (hρ : ρ.toAlgHom.IsIrreducibleMatrix) : Irrep k R :=
  Quot.mk _ ⟨ρ, hρ⟩

variable (k R)

/-- The central character map `χ` of an algebra `R` over an algebraically closed field `k`, from
the classes of irreducible matrix representations to the algebra homomorphisms from the centre of
`R` to `k`: the value at a class is the central character of a representation of the class.  All
representations of a class have the same central character.

See more: fkl-unicity p.5
See more: fkl-unicity p.6
See more: fkl-unicity p.6 -/
noncomputable def centralCharacterMap [IsAlgClosed k] (x : Irrep k R) :
    Subalgebra.center k R →ₐ[k] k :=
  Classical.choose
    (show ∃ χ : Subalgebra.center k R →ₐ[k] k,
        ∃ (ρ : MatrixRepresentation k R) (hρ : ρ.toAlgHom.IsIrreducibleMatrix),
          Irrep.mk ρ hρ = x ∧ ρ.toAlgHom.centralCharacter hρ = χ from
      Quot.inductionOn x fun ρ => ⟨_, ρ.1, ρ.2, rfl, rfl⟩)

end Algebra

namespace AlgHom

variable (k : Type*) {A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- The point of the maximal spectrum of a commutative `k`-algebra `A` given by an algebra
homomorphism `f : A →ₐ[k] k`: its kernel, a maximal ideal.  This is the map along which the
Zariski topology of the maximal spectrum is pulled back to `AlgHom.zariskiTopology`.

See more: standard textbooks -/
def toMaximalSpectrum (f : A →ₐ[k] k) : MaximalSpectrum A :=
  AlgHom.kerMaximal k A f

end AlgHom

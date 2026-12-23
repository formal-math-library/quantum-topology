import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.RingTheory.Nilpotent.Lemmas

open MvPolynomial
open scoped MatrixGroups

noncomputable section

namespace Skein

variable (R : Type*) [CommRing R] (α : Type*)

def sl2TupleIdeal : Ideal (MvPolynomial (α × Fin 2 × Fin 2) R) :=
  Ideal.span (Set.range fun a : α =>
    (Matrix.of fun i j => (X (a, i, j) : MvPolynomial (α × Fin 2 × Fin 2) R)).det - 1)

def SL2TupleRing : Type _ := MvPolynomial (α × Fin 2 × Fin 2) R ⧸ sl2TupleIdeal R α

instance : CommRing (SL2TupleRing R α) :=
  inferInstanceAs (CommRing (MvPolynomial (α × Fin 2 × Fin 2) R ⧸ sl2TupleIdeal R α))

instance : Algebra R (SL2TupleRing R α) :=
  inferInstanceAs (Algebra R (MvPolynomial (α × Fin 2 × Fin 2) R ⧸ sl2TupleIdeal R α))

def SL2TupleRing.mk : MvPolynomial (α × Fin 2 × Fin 2) R →ₐ[R] SL2TupleRing R α :=
  Ideal.Quotient.mkₐ R (sl2TupleIdeal R α)

variable {R α}

def SL2TupleRing.matrix (a : α) : SL(2, SL2TupleRing R α) :=
  ⟨Matrix.of fun i j => SL2TupleRing.mk R α (X (a, i, j)), by
    change ((Ideal.Quotient.mk (sl2TupleIdeal R α)).mapMatrix
      (Matrix.of fun i j => X (a, i, j))).det = 1
    rw [← RingHom.map_det, ← map_one (Ideal.Quotient.mk (sl2TupleIdeal R α)),
      Ideal.Quotient.eq]
    exact Ideal.subset_span ⟨a, rfl⟩⟩

def SL2TupleRing.lift {S : Type*} [CommRing S] [Algebra R S] (ρ : α → SL(2, S)) :
    SL2TupleRing R α →ₐ[R] S :=
  Ideal.Quotient.liftₐ (sl2TupleIdeal R α)
    (aeval fun x => (ρ x.1 : Matrix (Fin 2) (Fin 2) S) x.2.1 x.2.2)
    fun p hp => by
      refine (Ideal.span_le (I := RingHom.ker (aeval fun x : α × Fin 2 × Fin 2 =>
        (ρ x.1 : Matrix (Fin 2) (Fin 2) S) x.2.1 x.2.2))).2 ?_ hp
      rintro p ⟨a, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, AlgHom.map_det, sub_eq_zero]
      convert Matrix.SpecialLinearGroup.det_coe (ρ a) using 2
      ext i j; simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]

variable (R) in
def presentationRepIdeal (rels : Set (FreeGroup α)) : Ideal (SL2TupleRing R α) :=
  Ideal.span {p | ∃ r ∈ rels, ∃ i j, p =
    (↑(FreeGroup.lift (SL2TupleRing.matrix (R := R)) r) - 1 :
      Matrix (Fin 2) (Fin 2) (SL2TupleRing R α)) i j}

variable (R) in
def AffineRepRing (rels : Set (FreeGroup α)) : Type _ :=
  SL2TupleRing R α ⧸ presentationRepIdeal R rels

instance (rels : Set (FreeGroup α)) : CommRing (AffineRepRing R rels) :=
  Ideal.Quotient.commRing _

instance (rels : Set (FreeGroup α)) : Algebra R (AffineRepRing R rels) :=
  Ideal.Quotient.algebra R

variable (R) in
def AffineRepRing.mk (rels : Set (FreeGroup α)) :
    SL2TupleRing R α →ₐ[R] AffineRepRing R rels :=
  Ideal.Quotient.mkₐ R _

variable (R) in
abbrev ReducedRepRing (rels : Set (FreeGroup α)) : Type _ :=
  AffineRepRing R rels ⧸ nilradical (AffineRepRing R rels)

def SL2TupleRing.conj (A : SL(2, R)) : SL2TupleRing R α →ₐ[R] SL2TupleRing R α :=
  SL2TupleRing.lift fun a =>
    MulAut.conj (Matrix.SpecialLinearGroup.map (algebraMap R _) A) (SL2TupleRing.matrix a)

variable (rels : Set (FreeGroup α))

def AffineRepRing.conj (A : SL(2, R)) : AffineRepRing R rels →ₐ[R] AffineRepRing R rels :=
  Ideal.Quotient.liftₐ _ ((AffineRepRing.mk R rels).comp (SL2TupleRing.conj A)) fun p hp => by
    let φ : SL2TupleRing R α →+* SL2TupleRing R α := SL2TupleRing.conj (α := α) A
    have hlift : ∀ (σ : α → SL(2, SL2TupleRing R α)) a, Matrix.SpecialLinearGroup.map
        (SL2TupleRing.lift (R := R) σ : SL2TupleRing R α →+* _) (SL2TupleRing.matrix a) =
          σ a :=
      fun σ a => Subtype.ext (Matrix.ext fun i j => by
        change SL2TupleRing.lift σ (SL2TupleRing.mk R α (X (a, i, j))) = _
        exact aeval_X (R := R) (fun x : α × Fin 2 × Fin 2 =>
          (σ x.1 : Matrix (Fin 2) (Fin 2) (SL2TupleRing R α)) x.2.1 x.2.2) (a, i, j))
    obtain ⟨P, hP⟩ : ∃ P : SL(2, SL2TupleRing R α), ∀ a, Matrix.SpecialLinearGroup.map φ
        (SL2TupleRing.matrix a) = MulAut.conj P (SL2TupleRing.matrix a) := ⟨_, hlift _⟩
    have hr : ∀ r, (Matrix.SpecialLinearGroup.map φ).comp
        (FreeGroup.lift SL2TupleRing.matrix) r =
        (MulAut.conj P).toMonoidHom.comp (FreeGroup.lift SL2TupleRing.matrix) r := fun r =>
      DFunLike.congr_fun (FreeGroup.ext_hom _ _ fun a => by
        simpa only [MonoidHom.coe_comp, Function.comp_apply, FreeGroup.lift_apply_of,
          MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply] using hP a) r
    have hPP : (P : Matrix (Fin 2) (Fin 2) (SL2TupleRing R α)) *
        ((P⁻¹ : SL(2, SL2TupleRing R α)) : Matrix (Fin 2) (Fin 2) (SL2TupleRing R α)) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one]
    change Ideal.Quotient.mk _ (φ p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    rw [presentationRepIdeal] at hp ⊢
    rw [← Ideal.mem_comap]
    refine Ideal.span_le.2 ?_ hp
    rintro _ ⟨r, hr', i, j, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    have hK : φ.mapMatrix (FreeGroup.lift (SL2TupleRing.matrix (R := R)) r :
          Matrix (Fin 2) (Fin 2) (SL2TupleRing R α)) =
        (P : Matrix (Fin 2) (Fin 2) (SL2TupleRing R α)) *
          (FreeGroup.lift (SL2TupleRing.matrix (R := R)) r :
            Matrix (Fin 2) (Fin 2) (SL2TupleRing R α)) *
          ((P⁻¹ : SL(2, SL2TupleRing R α)) : Matrix (Fin 2) (Fin 2) (SL2TupleRing R α)) := by
      simpa only [RingHom.mapMatrix_apply, Matrix.SpecialLinearGroup.coe_inv,
        MonoidHom.coe_comp, Function.comp_apply, Matrix.SpecialLinearGroup.map_apply_coe,
        MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply,
        Matrix.SpecialLinearGroup.coe_mul] using congrArg
        (fun B : SL(2, SL2TupleRing R α) => (B : Matrix (Fin 2) (Fin 2) (SL2TupleRing R α)))
        (hr r)
    have hE : ∀ (J : Ideal (SL2TupleRing R α)) (K : Matrix (Fin 2) (Fin 2) (SL2TupleRing R α)),
        (∀ k l, K k l ∈ J) →
        φ.mapMatrix K = (P : Matrix (Fin 2) (Fin 2) (SL2TupleRing R α)) * K *
          ((P⁻¹ : SL(2, SL2TupleRing R α)) : Matrix (Fin 2) (Fin 2) (SL2TupleRing R α)) →
          φ.mapMatrix K i j ∈ J := by
      intro J K hK he
      rw [he]; simp only [Matrix.mul_apply]
      exact sum_mem fun l _ => Ideal.mul_mem_right _ _ (sum_mem fun k _ =>
        Ideal.mul_mem_left _ _ (hK k l))
    refine hE _ _ (fun k l => Ideal.subset_span ⟨r, hr', k, l, rfl⟩) ?_
    simp only [map_sub, map_one, hK, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPP]

def affineCharacterRing : Subalgebra ℂ (AffineRepRing ℂ rels) :=
  ⨅ A : SL(2, ℂ), AlgHom.equalizer (AffineRepRing.conj rels A) (AlgHom.id ℂ _)

abbrev ReducedAffineCharacterRing : Type _ :=
  affineCharacterRing rels ⧸ nilradical (affineCharacterRing rels)

variable {k A' A : Type*} [CommRing k] [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A]

def IsFiniteRegularMap (φ : A' →ₐ[k] A) : Prop :=
  Function.Injective φ ∧ (φ : A' →+* A).IsIntegral

def regularMapDegree (φ : A' →ₐ[k] A) : ℕ :=
  letI := (φ : A' →+* A).toAlgebra
  Module.finrank A' A

end Skein

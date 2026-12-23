import Canon.RingTheory.NilHecke.Affine
import Canon.RepresentationTheory.Categorification.TwoKacMoody.DegenerateAffineHecke
import Mathlib.Algebra.SkewMonoidAlgebra.Basic


noncomputable section

open Equiv MvPolynomial

namespace MvPolynomial

abbrev instMulSemiringActionPerm {σ R : Type*} [CommSemiring R] :
    MulSemiringAction (Perm σ) (MvPolynomial σ R) where
  smul w P := rename w P
  one_smul P := rename_id_apply P
  mul_smul w v P := (rename_rename v w P).symm
  smul_zero w := map_zero (rename w)
  smul_add w := map_add (rename w)
  smul_one w := map_one (rename w)
  smul_mul w := map_mul (rename w)

scoped[MvPolynomial.PermAction] attribute [instance] MvPolynomial.instMulSemiringActionPerm

open scoped MvPolynomial.PermAction

variable (R : Type*) [CommRing R] (n : ℕ)

abbrev PermSmash : Type _ := SkewMonoidAlgebra (MvPolynomial (Fin (n + 1)) R) (Perm (Fin (n + 1)))

def PermSmash.topForm :
    PermSmash R n →ₗ[MvPolynomial (Fin (n + 1)) R] MvPolynomial (Fin (n + 1)) R where
  toFun f := f.coeff (Perm.longestElement n)⁻¹
  map_add' f g := by simp only [SkewMonoidAlgebra.coeff_add, Finsupp.add_apply]
  map_smul' c f := by
    simp only [SkewMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]

variable [IsDomain R]

def PermSmash.invariantForm : PermSmash R n →ₗ[R] MvPolynomial (Fin (n + 1)) R :=
  demazureOfPerm R (Perm.longestElement n) ∘ₗ (PermSmash.topForm R n).restrictScalars R

end MvPolynomial

namespace Equiv.Perm

variable {n : ℕ} {S B A : Type*} [CommRing S] [CommRing B] [Ring A] [Module S A] [Module S B]

def IsLongestDeltaForm (D : B → B) (ι : B →+* A) (T : Perm (Fin (n + 1)) → A)
    (t : A →ₗ[S] B) : Prop :=
  ∀ (P : B) (w : Perm (Fin (n + 1))),
    t (ι P * T w) = D P * kroneckerDeltaOne n B (w * longestElement n)

variable (S) in
def longestDeltaForm (D : B → B) (ι : B →+* A) (T : Perm (Fin (n + 1)) → A) : A →ₗ[S] B :=
  Classical.epsilon (IsLongestDeltaForm D ι T)

end Equiv.Perm

namespace DegenerateAffineHecke

variable (k : Type*) [CommRing k]

open scoped IsMulCommutative in
def poly {n : ℕ} : MvPolynomial (Fin n) k →ₐ[k] DegenerateAffineHecke k n :=
  haveI : IsMulCommutative (polynomials k n) :=
    Algebra.isMulCommutative_adjoin k <| by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      simpa only [X, ← map_mul] using RingQuot.mkAlgHom_rel k (Rel.comm a b)
  (polynomials k n).val.comp (aeval fun a => ⟨X k a, Algebra.subset_adjoin ⟨a, rfl⟩⟩)

def Tw {n : ℕ} (w : Perm (Fin (n + 1))) : DegenerateAffineHecke k (n + 1) :=
  ((Perm.reducedWord n w).map fun i => T k (n := n + 1) i).prod

def topForm (n : ℕ) : DegenerateAffineHecke k (n + 1) →ₗ[k] MvPolynomial (Fin (n + 1)) k :=
  Perm.longestDeltaForm k id (poly k).toRingHom (Tw k)

variable [IsDomain k]

def invariantForm (n : ℕ) : DegenerateAffineHecke k (n + 1) →ₗ[k] MvPolynomial (Fin (n + 1)) k :=
  demazureOfPerm k (Perm.longestElement n) ∘ₗ topForm k n

end DegenerateAffineHecke

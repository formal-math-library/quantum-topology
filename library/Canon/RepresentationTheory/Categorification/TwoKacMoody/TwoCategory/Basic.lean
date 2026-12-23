import Canon.RepresentationTheory.Categorification.KLR.TwoCategory
import Canon.RepresentationTheory.Categorification.TwoKacMoody.QuiverHecke
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic


noncomputable section

open CategoryTheory KLR

namespace Matrix.RootDatum

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {C : Matrix I I ℤ}

def weightHom (D : C.RootDatum X Y) : FreeMonoid (I × ℤˣ) →* Multiplicative X :=
  FreeMonoid.lift fun a => Multiplicative.ofAdd (D.signedRoot a)

end Matrix.RootDatum

namespace TwoKacMoody

/-- A matrix `Q i j (u, v)` of parameters for quiver Hecke relations of shape `C`: zero on the
diagonal, symmetric under exchanging `(i, u)` with `(j, v)`, and off the diagonal with a unit
coefficient `t_ij` at `u ^ m_ij`, `m_ij = -C i j`, and every other monomial either `v ^ m_ji` or
`u ^ r v ^ s` with `r < m_ij` and `s < m_ji`. For a Cartan matrix these are the images of
Rouquier's universal matrix over `k_C` under the ring morphisms to `k`, so that a constant term
is allowed. The graded parameters of a Cartan datum, homogeneous for its symmetrisers, are the
separate notion `KLR.IsParameterPolynomials`.

See more: rouquier-2-kac-moody p.27
Convention: the ungraded parameters: no symmetriser and no homogeneity is asked; `C` may be any integer matrix, and for a Cartan matrix the notion is the specialisation of the universal matrix. -/
structure ParameterMatrix {I : Type*} (C : Matrix I I ℤ) (k : Type*) [CommRing k] where
  /-- The polynomials. -/
  toMatrix : Matrix I I (MvPolynomial (Fin 2) k)
  self_eq_zero : ∀ i, toMatrix i i = 0
  swap_eq : ∀ i j, toMatrix i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (toMatrix j i)
  leading_isUnit : ∀ i j, i ≠ j →
    IsUnit ((toMatrix i j).coeff (Finsupp.single 0 (-C i j).toNat))
  support_degree : ∀ i j, i ≠ j → ∀ e, (toMatrix i j).coeff e ≠ 0 →
    e = Finsupp.single 0 (-C i j).toNat ∨ e = Finsupp.single 1 (-C j i).toNat ∨
      e 0 < (-C i j).toNat ∧ e 1 < (-C j i).toNat

instance {I k : Type*} [CommRing k] {C : Matrix I I ℤ} :
    CoeFun (ParameterMatrix C k) fun _ => Matrix I I (MvPolynomial (Fin 2) k) :=
  ⟨ParameterMatrix.toMatrix⟩

end TwoKacMoody

import Mathlib.Algebra.Homology.TotalComplex

namespace Khovanov.TotalComplexAgreement

open CategoryTheory Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The object of degree `n` of the total complex of a bicomplex `K` over `ComplexShape.up ℤ`
in both directions is the coproduct `⨁_{p + q = n} K^{p,q}`: the cofan whose legs are the maps
`K.ιTotal (up ℤ) p q n h`, indexed by the pairs `(p, q)` with `p + q = n`, is a colimit.
Width: the base library works in any preadditive category and asks only that these coproducts
exist (`K.HasTotal`); in an additive category with finitely many nonzero `K^{p,q}` on each
diagonal the coproduct is the direct sum of the flattening.
Module: `Canon.Topology.Knot.Khovanov.CubeComplex`.
Catalogue: qt-def-totalization-of-a-double-complex. -/
theorem total_X_isCoproduct
    (K : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [K.HasTotal (ComplexShape.up ℤ)] (n : ℤ) :
    Nonempty (IsColimit (Cofan.mk ((K.total (ComplexShape.up ℤ)).X n)
      (fun (i : {x : ℤ × ℤ // x.1 + x.2 = n}) =>
        K.ιTotal (ComplexShape.up ℤ) i.1.1 i.1.2 n i.2))) :=
  ⟨K.toGradedObject.isColimitCofanMapObj _ n⟩

/-- The differential of the total complex of a bicomplex `K` over `ComplexShape.up ℤ` in both
directions, on the summand `K^{p,q}` of degree `n = p + q`: it is the horizontal differential
`d_h : K^{p,q} → K^{p+1,q}` plus `(-1)^p` times the vertical differential
`d_v : K^{p,q} → K^{p,q+1}`, each followed by the inclusion of its target summand in degree
`n + 1`. This fixes the diagonal sum and the sign convention of the flattening: the sign sits on
the vertical differential and depends on the first index `p` alone.
Choice: the source describes the flattening only as direct sums along diagonals and fixes no
sign; the sign `(-1)^p` on the vertical differential (none on the horizontal one) is the base
library's choice, and another placement of the sign gives an isomorphic, not an equal, complex.
Module: `Canon.Topology.Knot.Khovanov.CubeComplex`.
Catalogue: qt-def-totalization-of-a-double-complex. -/
theorem ιTotal_d_up
    (K : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [K.HasTotal (ComplexShape.up ℤ)] (p q n : ℤ) (h : p + q = n) :
    K.ιTotal (ComplexShape.up ℤ) p q n h ≫ (K.total (ComplexShape.up ℤ)).d n (n + 1) =
      (K.d p (p + 1)).f q ≫ K.ιTotal (ComplexShape.up ℤ) (p + 1) q (n + 1)
          (show p + 1 + q = n + 1 by omega) +
        ((-1 : ℤˣ) ^ p) • ((K.X p).d q (q + 1) ≫ K.ιTotal (ComplexShape.up ℤ) p (q + 1)
          (n + 1) (show p + (q + 1) = n + 1 by omega)) := by
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂,
    K.d₁_eq (ComplexShape.up ℤ) (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl) q (n + 1)
      (show p + 1 + q = n + 1 by omega),
    K.d₂_eq (ComplexShape.up ℤ) p (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl) (n + 1)
      (show p + (q + 1) = n + 1 by omega)]
  have h₁ : ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (p, q) = 1 := rfl
  have h₂ : ComplexShape.ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (p, q) = (-1 : ℤˣ) ^ p := rfl
  rw [h₁, h₂, one_smul]

end Khovanov.TotalComplexAgreement

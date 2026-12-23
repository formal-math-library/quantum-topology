import Canon.StandardForms.AnySize.Algebras.Proofs.DualWord
import Canon.StandardForms.AnySize.Algebras.Proofs.WhiskeredZigzag

/-!
# Coordinates on the triangles of the word of an algebra and its opposite

The algebra of a side of a triangle of the word is that of its labels, and products of sides are
the products of the family.  An isomorphism of triangles respects these products.

## Main definitions and results

* `StandardForms.AnySize.Algebras.sideProduct`: the product of the two short sides in the long one.
* `StandardForms.AnySize.Algebras.sidesEquiv`, `sepVec_sideProduct`: the products in coordinates.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat MulOpposite Morita
open scoped TensorProduct

noncomputable section

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

variable {k : Type u} [Field k]

/-- The image of a framed edge between triangles on a side. -/
def sideEdge {x y : (barObjects (separableFunctor k)).obj (op ⦋2⦌)}
    (F : FramedEdge ((separableFunctor k).obj (2 : ℕ)) x y) (i : Fin 3) :
    SepEdge (sidePoint x i) (sidePoint y i) :=
  F.map (barMap (separableFunctor k) (SimplexCategory.δ (n := 1) i))

/-- The product of the algebras of the two short sides in that of the long one. -/
abbrev sideProduct (x : (barObjects (separableFunctor k)).obj (op ⦋2⦌)) :
    (sepAlg (sidePoint x 2)).carrier →ₗ[k] (sepAlg (sidePoint x 0)).carrier →ₗ[k]
      (sepAlg (sidePoint x 1)).carrier :=
  SepEdge.pairProduct x isPartition_sides

/-- The product with the short sides in the other order. -/
theorem pairProduct_sides_symm (x : (barObjects (separableFunctor k)).obj (op ⦋2⦌))
    (a : (sepAlg (sidePoint x 0)).carrier) (b : (sepAlg (sidePoint x 2)).carrier) :
    SepEdge.pairProduct x isPartition_sides.symm a b = sideProduct x b a :=
  ((ObjectProperty.FullSubcategory.obj x).mul_comm isPartition_sides (le_refl (0 : Fin 1)) b a).symm

/-- An isomorphism of triangles respects the products of sides. -/
theorem sepAlgEquiv_sideProduct {x y : (barObjects (separableFunctor k)).obj (op ⦋2⦌)} (φ : x ≅ y)
    (a : (sepAlg (sidePoint x 2)).carrier) (b : (sepAlg (sidePoint x 0)).carrier) :
    sepAlgEquiv (sideIso φ 1) (sideProduct x a b) =
      sideProduct y (sepAlgEquiv (sideIso φ 2) a) (sepAlgEquiv (sideIso φ 0) b) :=
  (InducedCategory.Hom.hom φ.hom).map_mul isPartition_sides (le_refl (0 : Fin 1)) a b

/-- Framed edges between the two short sides are the sides of one between the triangles. -/
theorem exists_framedEdge_sides (hG : IsSegalCategories (separableFunctor k))
    {x y : (barObjects (separableFunctor k)).obj (op ⦋2⦌)}
    (E₂ : SepEdge (sidePoint x 2) (sidePoint y 2)) (E₀ : SepEdge (sidePoint x 0) (sidePoint y 0)) :
    ∃ F : FramedEdge ((separableFunctor k).obj (2 : ℕ)) x y,
      (sideEdge F 2).Rel E₂ ∧ (sideEdge F 0).Rel E₀ :=
  hG.exists_framedEdge_two (G := separableFunctor k) (SegalGamma.hom_ext (by decide))
    (SegalGamma.hom_ext (by decide)) E₂ E₀

section Word

variable {A : Alg2.{u} k} [Module.Finite k A.carrier]
  (hA : Frobenius.IsSeparableAlgebra k A.carrier) {a b c : Fin 5}

/-- The sets of labels of the short sides partition those of the long one. -/
theorem isPartition_of_sides {S T : Labels 4} (hS : sideLabels a b c 2 = S)
    (hT : sideLabels a b c 0 = T) : Labels.IsPartition S T (sideLabels a b c 1) :=
  hS ▸ hT ▸ isPartition_sideLabels a b c

/-- The algebra of the long side from identifications of those of the short ones. -/
def sidesEquiv {S T : Labels 4} (hS : sideLabels a b c 2 = S) (hT : sideLabels a b c 0 = T)
    {P Q : Type u} [Ring P] [Algebra k P] [Ring Q] [Algebra k Q]
    (eS : P ≃ₐ[k] ((dualFamily A).algAt S).carrier)
    (eT : Q ≃ₐ[k] ((dualFamily A).algAt T).carrier) :
    P ⊗[k] Q ≃ₐ[k] ((dualFamily A).algAt (sideLabels a b c 1)).carrier :=
  (dualFamily A).pairEquiv (isPartition_of_sides hS hT) eS eT

/-- The unit of the algebra of a side has the vector of that of its labels. -/
theorem sepVec_one {i : Fin 3} {S : Labels 4} (h : sideLabels a b c i = S) :
    sepVec (1 : (sepAlg (wordSide hA a b c i)).carrier) =
      (dualFamily A).vec (1 : ((dualFamily A).algAt S).carrier) := by
  rw [← map_one (sideLetter hA h AlgEquiv.refl)]
  exact sepVec_sideLetter hA h AlgEquiv.refl 1

/-- The product of two sides in coordinates. -/
theorem sepVec_sideProduct {S T : Labels 4} (hS : sideLabels a b c 2 = S)
    (hT : sideLabels a b c 0 = T) {x : (sepAlg (wordSide hA a b c 2)).carrier}
    {y : (sepAlg (wordSide hA a b c 0)).carrier} {x' : ((dualFamily A).algAt S).carrier}
    {y' : ((dualFamily A).algAt T).carrier} (hx : sepVec x = (dualFamily A).vec x')
    (hy : sepVec y = (dualFamily A).vec y') :
    sepVec (sideProduct (wordTriangle hA a b c) x y) =
      (dualFamily A).vec ((dualFamily A).algMul (isPartition_of_sides hS hT) x' y') := by
  subst hS hT
  obtain rfl : x = sideEquiv hA a b c 2 x' :=
    sepVec_injective (hx.trans (sepVec_sideEquiv hA a b c 2 x').symm)
  obtain rfl : y = sideEquiv hA a b c 0 y' :=
    sepVec_injective (hy.trans (sepVec_sideEquiv hA a b c 0 y').symm)
  rfl

omit [Module.Finite k A.carrier] in
/-- The identification of a long side on pure tensors is the product. -/
theorem vec_sidesEquiv_tmul {S T : Labels 4} (hS : sideLabels a b c 2 = S)
    (hT : sideLabels a b c 0 = T) {P Q : Type u} [Ring P] [Algebra k P] [Ring Q] [Algebra k Q]
    (eS : P ≃ₐ[k] ((dualFamily A).algAt S).carrier)
    (eT : Q ≃ₐ[k] ((dualFamily A).algAt T).carrier) (p : P) (q : Q) :
    (dualFamily A).vec (sidesEquiv hS hT eS eT (p ⊗ₜ q)) =
      (dualFamily A).vec ((dualFamily A).algMul (isPartition_of_sides hS hT) (eS p) (eT q)) :=
  congrArg (dualFamily A).vec (Family.pairEquiv_tmul _ eS eT p q)

variable {P : Type u} [Ring P] [Algebra k P]

/-- Sides with the same labels read a letter as the same vector. -/
theorem sepVec_sideLetter_eq {a' b' c' : Fin 5} {i i' : Fin 3} {S : Labels 4}
    (h : sideLabels a b c i = S) (h' : sideLabels a' b' c' i' = S)
    (f : P ≃ₐ[k] ((dualFamily A).algAt S).carrier) (r : P) :
    sepVec (sideLetter hA h f r) = sepVec (sideLetter hA h' f r) :=
  (sepVec_sideLetter hA h f r).trans (sepVec_sideLetter hA h' f r).symm

/-- The long side of a triangle with an empty first side. -/
theorem sepVec_one_sideProduct {S : Labels 4} (h₂ : sideLabels a b c 2 = Labels.empty 4)
    (h₀ : sideLabels a b c 0 = S) (h₁ : sideLabels a b c 1 = S)
    (f : P ≃ₐ[k] ((dualFamily A).algAt S).carrier) (r : P) :
    sepVec (sideLetter hA h₁ f r) =
      sepVec (sideProduct (wordTriangle hA a b c) 1 (sideLetter hA h₀ f r)) :=
  (sepVec_sideLetter hA h₁ f r).trans
    ((Family.vec_one_mul (isPartition_of_sides h₂ h₀) rfl (f r)).symm.trans
      (sepVec_sideProduct hA h₂ h₀ (sepVec_one hA h₂) (sepVec_sideLetter hA h₀ f r)).symm)

/-- The long side of a triangle with an empty last side. -/
theorem sepVec_sideProduct_one {S : Labels 4} (h₂ : sideLabels a b c 2 = S)
    (h₀ : sideLabels a b c 0 = Labels.empty 4) (h₁ : sideLabels a b c 1 = S)
    (f : P ≃ₐ[k] ((dualFamily A).algAt S).carrier) (r : P) :
    sepVec (sideLetter hA h₁ f r) =
      sepVec (sideProduct (wordTriangle hA a b c) (sideLetter hA h₂ f r) 1) :=
  (sepVec_sideLetter hA h₁ f r).trans
    ((Family.vec_mul_one (isPartition_of_sides h₂ h₀) rfl (f r)).symm.trans
      (sepVec_sideProduct hA h₂ h₀ (sepVec_sideLetter hA h₂ f r) (sepVec_one hA h₀)).symm)

/-- Three neighbouring letters multiply the same in both bracketings. -/
theorem sepVec_sideProduct_assoc {a' b' c' u v w u' v' w' : Fin 5} {S T R : Labels 4}
    {Q N : Type u} [Ring Q] [Algebra k Q] [Ring N] [Algebra k N]
    (eS : P ≃ₐ[k] ((dualFamily A).algAt S).carrier) (eT : Q ≃ₐ[k] ((dualFamily A).algAt T).carrier)
    (eR : N ≃ₐ[k] ((dualFamily A).algAt R).carrier)
    (hS : sideLabels u v w 2 = S) (hT : sideLabels u v w 0 = T)
    (hT' : sideLabels u' v' w' 2 = T) (hR' : sideLabels u' v' w' 0 = R)
    (h₂ : sideLabels a b c 2 = sideLabels u v w 1) (h₀ : sideLabels a b c 0 = R)
    (h₂' : sideLabels a' b' c' 2 = S) (h₀' : sideLabels a' b' c' 0 = sideLabels u' v' w' 1)
    (p : P) (q : Q) (t : N) :
    sepVec (sideProduct (wordTriangle hA a b c)
        (sideLetter hA h₂ (sidesEquiv hS hT eS eT) (p ⊗ₜ q)) (sideLetter hA h₀ eR t)) =
      sepVec (sideProduct (wordTriangle hA a' b' c') (sideLetter hA h₂' eS p)
        (sideLetter hA h₀' (sidesEquiv hT' hR' eT eR) (q ⊗ₜ t))) := by
  rw [sepVec_sideProduct hA h₂ h₀ (x' := (dualFamily A).algMul (isPartition_of_sides hS hT)
      (eS p) (eT q)) ((sepVec_sideLetter hA h₂ _ _).trans (vec_sidesEquiv_tmul hS hT eS eT p q))
      (sepVec_sideLetter hA h₀ eR t),
    sepVec_sideProduct hA h₂' h₀' (y' := (dualFamily A).algMul (isPartition_of_sides hT' hR')
      (eT q) (eR t)) (sepVec_sideLetter hA h₂' eS p)
      ((sepVec_sideLetter hA h₀' _ _).trans (vec_sidesEquiv_tmul hT' hR' eT eR q t))]
  exact Family.vec_mul_assoc _ _ _ _ _ _ _

end Word

end StandardForms.AnySize.Algebras

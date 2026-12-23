import Canon.StandardForms.AnySize.Algebras.Proofs.DualCoordinates

/-!
# The unit and the counit on the word of an algebra and its opposite

The letters and pairs of neighbouring letters of the word give coordinates on its sides, and the
unit and the counit of the duality are framed edges between sides.  Whiskered by the algebra,
respectively by its opposite, the unit followed by the counit is the degenerate edge of an
isomorphism, stated for arbitrary triangles with such sides.

## Main definitions and results

* `StandardForms.AnySize.Algebras.pair₁₂`, `pair₂₃`, `pair₃₄`: pairs of neighbouring letters.
* `StandardForms.AnySize.Algebras.exists_unit`, `exists_counit`: the two edges.
* `StandardForms.AnySize.Algebras.isComposite_whiskered_left`, `isComposite_whiskered_right`: the
  two composites on triangles.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat MulOpposite Morita
open scoped TensorProduct

noncomputable section

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

variable {k : Type u} [Field k]

/-- A bilinear map into an algebra known as a tensor product. -/
def pairingOfEquiv {R P Q S : Type u} [AddCommGroup R] [Module k R] [Ring P] [Algebra k P] [Ring Q]
    [Algebra k Q] [Ring S] [Algebra k S] (b : P ⊗[k] Q ≃ₐ[k] S) (α : R ≃ₗ[k] P) (β : R ≃ₗ[k] Q) :
    R →ₗ[k] R →ₗ[k] S :=
  TensorProduct.curry (b.toLinearMap ∘ₗ (TensorProduct.congr α β).toLinearMap)

/-- The bilinear map is surjective on tensors. -/
theorem surjective_lift_pairingOfEquiv {R P Q S : Type u} [AddCommGroup R] [Module k R] [Ring P]
    [Algebra k P] [Ring Q] [Algebra k Q] [Ring S] [Algebra k S] (b : P ⊗[k] Q ≃ₐ[k] S)
    (α : R ≃ₗ[k] P) (β : R ≃ₗ[k] Q) :
    Function.Surjective (TensorProduct.lift (pairingOfEquiv b α β)) := by
  rw [show TensorProduct.lift (pairingOfEquiv b α β) =
      b.toLinearMap ∘ₗ (TensorProduct.congr α β).toLinearMap from TensorProduct.ext' fun _ _ => rfl]
  exact b.surjective.comp (TensorProduct.congr α β).surjective

/-- Identifications of equal objects around an isomorphism act on vectors as the isomorphism. -/
theorem sepVec_conj {a a' b b' : SepPoint k} (p : a = a') (e : a' ≅ b') (q : b' = b)
    {x : (sepAlg a).carrier} {x' : (sepAlg a').carrier} (hx : sepVec x = sepVec x') :
    sepVec (sepAlgEquiv (eqToIso p ≪≫ e ≪≫ eqToIso q) x) = sepVec (sepAlgEquiv e x') := by
  subst p q
  obtain rfl := sepVec_injective hx
  simp

/-- The inverse isomorphism on vectors. -/
theorem sepVec_sepAlgEquiv_symm {a b : SepPoint k} (e : a ≅ b) {z : (sepAlg b).carrier}
    {z₀ : (sepAlg a).carrier} (h : sepVec (sepAlgEquiv e z₀) = sepVec z) :
    sepVec (sepAlgEquiv e.symm z) = sepVec z₀ := by
  obtain rfl := sepVec_injective h
  rw [← sepAlgEquiv_symm_apply, AlgEquiv.symm_apply_apply]

/-- The degenerate edge of an isomorphism between identifications has its arrow. -/
theorem arrow_const_conj {a a' b b' : SepPoint k}
    (hS : LiftsVertices ((separableFunctor k).obj (1 : ℕ)) 1) (p : a = a') (e : a' ≅ b')
    (q : b' = b) :
    (FramedEdge.const (eqToIso p ≪≫ e ≪≫ eqToIso q)).arrow hS =
      (FramedEdge.const e).arrow hS := by
  subst p q
  simp

/-- The whiskered zigzag on triangles, the unit on a first side and the counit on a last one. -/
theorem isComposite_whiskered_left (hG : IsSegalCategories (separableFunctor k))
    (hS : LiftsVertices ((separableFunctor k).obj (1 : ℕ)) 1)
    (hS₂ : LiftsVertices ((separableFunctor k).obj (1 : ℕ)) 2)
    {x₁ y₁ x₂ y₂ : (barObjects (separableFunctor k)).obj (op ⦋2⦌)}
    (F₁ : FramedEdge ((separableFunctor k).obj (2 : ℕ)) x₁ y₁)
    {H : SepEdge (sidePoint x₁ 2) (sidePoint y₁ 2)} (p₁ : sidePoint x₁ 0 = sidePoint y₁ 0)
    (h₁X : (sideEdge F₁ 2).Rel H)
    (h₁R : (sideEdge F₁ 0).Rel
      (FramedEdge.const (eqToIso p₁)))
    (F₂ : FramedEdge ((separableFunctor k).obj (2 : ℕ)) x₂ y₂)
    {E : SepEdge (sidePoint x₂ 0) (sidePoint y₂ 0)} (p₂ : sidePoint x₂ 2 = sidePoint y₂ 2)
    (h₂X : (sideEdge F₂ 0).Rel E)
    (h₂R : (sideEdge F₂ 2).Rel
      (FramedEdge.const (eqToIso p₂)))
    (hmid : sidePoint y₁ 1 = sidePoint x₂ 1)
    {R : Type u} [Ring R] [Algebra k R] (f : R ≃ₗ[k] H.car)
    (eb : R ⊗[k] Rᵐᵒᵖ ≃ₐ[k] (sepAlg (sidePoint y₁ 2)).carrier)
    (hH : ∀ x p q, H.ract (f x) (eb (p ⊗ₜ op q)) = f (q * x * p))
    (f' : R ≃ₗ[k] E.car) (ea : Rᵐᵒᵖ ⊗[k] R ≃ₐ[k] (sepAlg (sidePoint x₂ 0)).carrier)
    (hE : ∀ q t y, E.lact (ea (op q ⊗ₜ t)) (f' y) = f' (t * y * q))
    (c₁ : R ≃ₐ[k] (sepAlg (sidePoint x₁ 0)).carrier)
    (d₁ : R ≃ₐ[k] (sepAlg (sidePoint y₁ 0)).carrier)
    (hφ₁ : ∀ r, sepVec (c₁ r) = sepVec (d₁ r))
    (c₂ : R ≃ₐ[k] (sepAlg (sidePoint x₂ 2)).carrier)
    (d₂ : R ≃ₐ[k] (sepAlg (sidePoint y₂ 2)).carrier)
    (hφ₂ : ∀ r, sepVec (c₂ r) = sepVec (d₂ r))
    (aa : R ≃ₐ[k] (sepAlg (sidePoint x₁ 1)).carrier)
    (ac : R ≃ₐ[k] (sepAlg (sidePoint y₂ 1)).carrier) {a b : SepPoint k} (e : b ≅ a)
    (qa : sidePoint x₁ 1 = a) (qc : b = sidePoint y₂ 1)
    (hψ : ∀ r z, sepVec z = sepVec (ac r) → sepVec (sepAlgEquiv e z) = sepVec (aa r))
    (haa : ∀ r, sepVec (aa r) = sepVec (sideProduct x₁ 1 (c₁ r)))
    (hac : ∀ r, sepVec (ac r) = sepVec (sideProduct y₂ (d₂ r) 1))
    (hmul : ∀ p q t, sepVec (sideProduct y₁ (eb (p ⊗ₜ op q)) (d₁ t)) =
      sepVec (sideProduct x₂ (c₂ p) (ea (op q ⊗ₜ t)))) :
    HoArrow.IsComposite
      ((sideEdge F₁ 1).arrow hS)
      ((sideEdge F₂ 1).arrow hS)
      ((FramedEdge.const e.symm).arrow hS) := by
  refine (congrArg (HoArrow.IsComposite _ _) (arrow_const_conj hS qa e.symm qc)).mp ?_
  refine SepEdge.isComposite_whiskered hG hS hS₂ isPartition_sides isPartition_sides.symm F₁
    (eqToIso p₁) h₁X h₁R F₂ (eqToIso p₂) h₂X h₂R hmid f
    (pairingOfEquiv eb (LinearEquiv.refl k _) (opLinearEquiv k))
    (surjective_lift_pairingOfEquiv _ _ _) hH
    f' (pairingOfEquiv ea (opLinearEquiv k) (LinearEquiv.refl k _)) hE
    c₁ d₁ (fun r => sepVec_injective ((sepVec_eqToIso p₁ _).trans (hφ₁ r)))
    c₂ d₂ (fun r => sepVec_injective ((sepVec_eqToIso p₂ _).trans (hφ₂ r))) aa ac _
    (fun r => sepVec_injective ?_) (fun r => sepVec_injective (haa r))
    (fun r => sepVec_injective ((hac r).trans
      (congrArg sepVec (pairProduct_sides_symm y₂ 1 (d₂ r)).symm)))
    fun p q t => sepVec_injective (((sepVec_eqToIso hmid _).trans (hmul p q t)).trans
      (congrArg sepVec (pairProduct_sides_symm x₂ _ (c₂ p)).symm))
  let z := sepAlgEquiv (eqToIso qc.symm) (ac r)
  exact (sepVec_conj qa e.symm qc (x' := sepAlgEquiv e z) (hψ r z (sepVec_eqToIso _ _)).symm).trans
    ((sepVec_sepAlgEquiv_symm e rfl).trans (sepVec_eqToIso qc.symm _))

/-- The whiskered zigzag on triangles, the unit on a last side and the counit on a first one, for
the opposite algebra. -/
theorem isComposite_whiskered_right (hG : IsSegalCategories (separableFunctor k))
    (hS : LiftsVertices ((separableFunctor k).obj (1 : ℕ)) 1)
    (hS₂ : LiftsVertices ((separableFunctor k).obj (1 : ℕ)) 2)
    {x₁ y₁ x₂ y₂ : (barObjects (separableFunctor k)).obj (op ⦋2⦌)}
    (F₁ : FramedEdge ((separableFunctor k).obj (2 : ℕ)) x₁ y₁)
    {H : SepEdge (sidePoint x₁ 0) (sidePoint y₁ 0)} (p₁ : sidePoint x₁ 2 = sidePoint y₁ 2)
    (h₁X : (sideEdge F₁ 0).Rel H) (h₁R : (sideEdge F₁ 2).Rel (FramedEdge.const (eqToIso p₁)))
    (F₂ : FramedEdge ((separableFunctor k).obj (2 : ℕ)) x₂ y₂)
    {E : SepEdge (sidePoint x₂ 2) (sidePoint y₂ 2)} (p₂ : sidePoint x₂ 0 = sidePoint y₂ 0)
    (h₂X : (sideEdge F₂ 2).Rel E) (h₂R : (sideEdge F₂ 0).Rel (FramedEdge.const (eqToIso p₂)))
    (hmid : sidePoint y₁ 1 = sidePoint x₂ 1)
    {R : Type u} [Ring R] [Algebra k R] (f : R ≃ₗ[k] H.car)
    (eb : R ⊗[k] Rᵐᵒᵖ ≃ₐ[k] (sepAlg (sidePoint y₁ 0)).carrier)
    (hH : ∀ x p q, H.ract (f x) (eb (p ⊗ₜ op q)) = f (q * x * p))
    (f' : R ≃ₗ[k] E.car) (ea : Rᵐᵒᵖ ⊗[k] R ≃ₐ[k] (sepAlg (sidePoint x₂ 2)).carrier)
    (hE : ∀ q t y, E.lact (ea (op q ⊗ₜ t)) (f' y) = f' (t * y * q))
    (c₁ : Rᵐᵒᵖ ≃ₐ[k] (sepAlg (sidePoint x₁ 2)).carrier)
    (d₁ : Rᵐᵒᵖ ≃ₐ[k] (sepAlg (sidePoint y₁ 2)).carrier)
    (hφ₁ : ∀ r, sepVec (c₁ r) = sepVec (d₁ r))
    (c₂ : Rᵐᵒᵖ ≃ₐ[k] (sepAlg (sidePoint x₂ 0)).carrier)
    (d₂ : Rᵐᵒᵖ ≃ₐ[k] (sepAlg (sidePoint y₂ 0)).carrier)
    (hφ₂ : ∀ r, sepVec (c₂ r) = sepVec (d₂ r))
    (aa : Rᵐᵒᵖ ≃ₐ[k] (sepAlg (sidePoint x₁ 1)).carrier)
    (ac : Rᵐᵒᵖ ≃ₐ[k] (sepAlg (sidePoint y₂ 1)).carrier) {a b : SepPoint k} (e : a ≅ b)
    (qa : sidePoint x₁ 1 = a) (qc : b = sidePoint y₂ 1)
    (hψ : ∀ r z, sepVec z = sepVec (aa r) → sepVec (sepAlgEquiv e z) = sepVec (ac r))
    (haa : ∀ r, sepVec (aa r) = sepVec (sideProduct x₁ (c₁ r) 1))
    (hac : ∀ r, sepVec (ac r) = sepVec (sideProduct y₂ 1 (d₂ r)))
    (hmul : ∀ p q t, sepVec (sideProduct y₁ (d₁ t) (eb (q ⊗ₜ p))) =
      sepVec (sideProduct x₂ (ea (t ⊗ₜ q)) (c₂ p))) :
    HoArrow.IsComposite ((sideEdge F₁ 1).arrow hS) ((sideEdge F₂ 1).arrow hS)
      ((FramedEdge.const e).arrow hS) := by
  refine (congrArg (HoArrow.IsComposite _ _) (arrow_const_conj hS qa e qc)).mp ?_
  refine SepEdge.isComposite_whiskered hG hS hS₂ isPartition_sides.symm isPartition_sides F₁
    (eqToIso p₁) h₁X h₁R F₂ (eqToIso p₂) h₂X h₂R hmid ((opLinearEquiv k).symm.trans f)
    (pairingOfEquiv ((Algebra.TensorProduct.comm k Rᵐᵒᵖ R).trans eb) (LinearEquiv.refl k _)
      (opLinearEquiv k).symm)
    (surjective_lift_pairingOfEquiv _ _ _)
    (fun x p q => (hH x.unop q.unop p.unop).trans (congrArg f (mul_assoc _ _ _)))
    ((opLinearEquiv k).symm.trans f')
    (pairingOfEquiv ea (LinearEquiv.refl k _) (opLinearEquiv k).symm).flip
    (fun q t y => (hE t.unop q.unop y.unop).trans (congrArg f' (mul_assoc _ _ _)))
    c₁ d₁ (fun r => sepVec_injective ((sepVec_eqToIso p₁ _).trans (hφ₁ r)))
    c₂ d₂ (fun r => sepVec_injective ((sepVec_eqToIso p₂ _).trans (hφ₂ r))) aa ac _
    (fun r => sepVec_injective ?_)
    (fun r => sepVec_injective ((haa r).trans
      (congrArg sepVec (pairProduct_sides_symm x₁ 1 (c₁ r)).symm)))
    (fun r => sepVec_injective (hac r))
    fun p q t => sepVec_injective (((sepVec_eqToIso hmid _).trans
      (congrArg sepVec (pairProduct_sides_symm y₁ _ (d₁ t)))).trans (hmul p q.unop t))
  let z := sepAlgEquiv (eqToIso qa) (aa r)
  exact (sepVec_conj qa e qc (x' := z) (sepVec_eqToIso qa _).symm).trans
    (hψ r z (sepVec_eqToIso qa _))

variable (A : Alg2.{u} k) [Module.Finite k A.carrier]

/-- The first letter. -/
abbrev letter₁ := oddEquiv A 0 (Or.inl rfl)

/-- The second letter. -/
abbrev letter₂ := evenEquiv A 1 (Or.inl rfl)

/-- The third letter. -/
abbrev letter₃ := oddEquiv A 2 (Or.inr rfl)

/-- The fourth letter. -/
abbrev letter₄ := evenEquiv A 3 (Or.inr rfl)

/-- The first two letters. -/
def pair₁₂ : A.carrierᵐᵒᵖ ⊗[k] A.carrier ≃ₐ[k]
    ((dualFamily A).algAt (sideLabels 0 1 2 1)).carrier :=
  sidesEquiv (sideLabels_eq_single (a := 0) (b := 1) (c := 2) (i := 2) 0 (by decide))
    (sideLabels_eq_single (a := 0) (b := 1) (c := 2) (i := 0) 1 (by decide)) (letter₁ A) (letter₂ A)

/-- The two middle letters. -/
def pair₂₃ : A.carrier ⊗[k] A.carrierᵐᵒᵖ ≃ₐ[k]
    ((dualFamily A).algAt (sideLabels 1 2 3 1)).carrier :=
  sidesEquiv (sideLabels_eq_single (a := 1) (b := 2) (c := 3) (i := 2) 1 (by decide))
    (sideLabels_eq_single (a := 1) (b := 2) (c := 3) (i := 0) 2 (by decide)) (letter₂ A) (letter₃ A)

/-- The last two letters. -/
def pair₃₄ : A.carrierᵐᵒᵖ ⊗[k] A.carrier ≃ₐ[k]
    ((dualFamily A).algAt (sideLabels 2 3 4 1)).carrier :=
  sidesEquiv (sideLabels_eq_single (a := 2) (b := 3) (c := 4) (i := 2) 2 (by decide))
    (sideLabels_eq_single (a := 2) (b := 3) (c := 4) (i := 0) 3 (by decide)) (letter₃ A) (letter₄ A)

variable {A} (hA : Frobenius.IsSeparableAlgebra k A.carrier)

/-- The two middle letters on the side from `1` to `3`. -/
abbrev unitCoord :
    A.carrier ⊗[k] A.carrierᵐᵒᵖ ≃ₐ[k] (sepAlg (wordSide hA 1 3 4 2)).carrier :=
  sideLetter hA (sideLabels_congr (a' := 1) (b' := 2) (c' := 3) (i' := 1) (by decide)) (pair₂₃ A)

/-- The last two letters on the side from `2` to `4`. -/
abbrev counitCoord :
    A.carrierᵐᵒᵖ ⊗[k] A.carrier ≃ₐ[k] (sepAlg (wordSide hA 1 2 4 0)).carrier :=
  sideLetter hA (sideLabels_congr (a' := 2) (b' := 3) (c' := 4) (i' := 1) (by decide)) (pair₃₄ A)

/-- The unit edge. -/
theorem exists_unit :
    ∃ (H : SepEdge (wordSide hA 3 3 4 2) (wordSide hA 1 3 4 2)) (f : A.carrier ≃ₗ[k] H.car),
      ∀ x p q, H.ract (f x) (unitCoord hA (p ⊗ₜ op q)) = f (q * x * p) :=
  SepEdge.exists_unitEdge (R := A.carrier) (wordSide hA 3 3 4 2) (wordSide hA 1 3 4 2)
    (sideLetter hA (sideLabels_eq_empty (a := 3) (b := 3) (c := 4) (i := 2) (by decide))
      ((dualFamily A).emptyVertexEquiv 0)).symm
    (unitCoord hA)

/-- The counit edge. -/
theorem exists_counit :
    ∃ (E : SepEdge (wordSide hA 1 2 4 0) (wordSide hA 1 2 2 0)) (f : A.carrier ≃ₗ[k] E.car),
      ∀ q t y, E.lact (counitCoord hA (op q ⊗ₜ t)) (f y) = f (t * y * q) :=
  SepEdge.exists_counitEdge (R := A.carrier) (wordSide hA 1 2 4 0) (wordSide hA 1 2 2 0)
    (counitCoord hA)
    (sideLetter hA (sideLabels_eq_empty (a := 1) (b := 2) (c := 2) (i := 0) (by decide))
      ((dualFamily A).emptyVertexEquiv 0)).symm

end StandardForms.AnySize.Algebras

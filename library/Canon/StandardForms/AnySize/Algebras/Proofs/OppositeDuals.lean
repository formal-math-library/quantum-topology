import Canon.StandardForms.AnySize.Algebras.Proofs.DualComposites
import Canon.StandardForms.AnySize.Algebras.Proofs.OppositeAdjoints

/-!
# The word of an algebra and its opposite is an adjunction cell

The unit, the counit, the shift of the first two letters onto the last two and the two zigzag
composites make the word an adjunction cell, so the bar construction of the finite separable
strings has adjoints for 1-morphisms.

## Main results

* `StandardForms.AnySize.Algebras.isAdjunctionCell_dualWord`
* `StandardForms.AnySize.Algebras.admitsAdjoints_deloopingSpace_finiteSeparable`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat MulOpposite Morita
open scoped TensorProduct

noncomputable section

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

variable {k : Type u} [Field k]

/-- The right action through a change of frame by identifications, on vectors. -/
theorem ract_reframe_eqToIso {a a' b b' : SepPoint k} (E : SepEdge a b) (p : a = a') (q : b = b')
    {y : (sepAlg b).carrier} {y' : (sepAlg b').carrier} (h : sepVec y = sepVec y') (m : E.car) :
    SepEdge.ract (E.reframe (eqToIso p) (eqToIso q)) m y' = E.ract m y := by
  subst p q
  obtain rfl := sepVec_injective h
  refine Eq.trans ?_ (SepEdge.ract_reframe E (eqToIso rfl) (eqToIso rfl) y m)
  exact congrArg (SepEdge.ract (E.reframe _ _) m) (sepVec_injective (sepVec_eqToIso rfl y).symm)

/-- The left action through a change of frame around an isomorphism, on vectors. -/
theorem lact_reframe_conj {a a' b b' c d : SepPoint k} (E : SepEdge a b) (q : a' = c) (e : c ≅ d)
    (r : d = a) (β : b ≅ b') {x' : (sepAlg a').carrier} {w : (sepAlg c).carrier}
    {x : (sepAlg a).carrier} (hw : sepVec x' = sepVec w)
    (he : sepVec (sepAlgEquiv e w) = sepVec x) (m : E.car) :
    SepEdge.lact (E.reframe ((eqToIso q ≪≫ e) ≪≫ eqToIso r).symm β) x' m = E.lact x m := by
  subst q r
  obtain rfl := sepVec_injective hw
  obtain rfl := sepVec_injective he
  refine Eq.trans ?_ (SepEdge.lact_reframe E ((eqToIso rfl ≪≫ e) ≪≫ eqToIso rfl).symm β
    (sepAlgEquiv e x') m)
  refine congrArg (fun t => SepEdge.lact (E.reframe _ _) t m) (sepVec_injective ?_)
  simp [← sepAlgEquiv_symm_apply]

/-- Reframing back around an isomorphism keeps the arrow. -/
theorem arrow_reframe_conj {a a' b b' c d : SepPoint k}
    (hS : LiftsVertices ((separableFunctor k).obj (1 : ℕ)) 1) (E : SepEdge a b) (q : a' = c)
    (e : c ≅ d) (r : d = a) (s : b = b') :
    ((E.reframe ((eqToIso q ≪≫ e) ≪≫ eqToIso r).symm (eqToIso s)).reframe (eqToIso q ≪≫ e)
      (Iso.refl b')).arrow hS = E.arrow hS := by
  subst q r s
  exact FramedEdge.arrow_eq_of_rel hS ⟨Iso.refl _, by simp, by simp⟩

/-- A side that is a degenerate edge of an identification has an identity as its arrow. -/
theorem arrow_sideEdge_of_rel_const (hS : LiftsVertices ((separableFunctor k).obj (1 : ℕ)) 1)
    {x y : (barObjects (separableFunctor k)).obj (op ⦋2⦌)}
    {F : FramedEdge ((separableFunctor k).obj (2 : ℕ)) x y} {i : Fin 3} {b : SepPoint k}
    {p : sidePoint x i = sidePoint y i} (h : (sideEdge F i).Rel (FramedEdge.const (eqToIso p)))
    (q : sidePoint y i = b) :
    (sideEdge F i).arrow hS =
      HoArrow.id (X := column ((separableFunctor k).obj (1 : ℕ))) (isoNervePoint b) :=
  (FramedEdge.arrow_eq_of_rel hS h).trans ((arrow_const_eqToIso hS p).trans
    (congrArg (fun t => HoArrow.id (X := column ((separableFunctor k).obj (1 : ℕ)))
      (isoNervePoint t)) q))

/-- A triangle of a string of four steps of the bar construction. -/
abbrev cellTriangle (W : (barObjects (separableFunctor k)).obj (op ⦋4⦌)) (a b c : Fin 5) :
    (barObjects (separableFunctor k)).obj (op ⦋2⦌) :=
  chainTriangle (barObjects (separableFunctor k)) W a b c

/-- The degenerate sides on the vertices `3` and `1` are the same. -/
theorem sidePoint_degenerate_eq (W : (barObjects (separableFunctor k)).obj (op ⦋4⦌)) :
    sidePoint (cellTriangle W 3 3 4) 2 = sidePoint (cellTriangle W 0 1 1) 0 := by
  refine (chainPull_obj_obj _ _ _ _).trans (Eq.trans ?_ (chainPull_obj_obj _ _ _ _).symm)
  exact congrArg (fun g => (((separableFunctor k).map g).app (op ⦋0⦌)).toFunctor.obj W)
    (SegalGamma.hom_ext (by decide))

/-- The adjunction cell from edges with the sides of a unit and a counit. -/
theorem isAdjunctionCell_of_sides (hL : LiftsAllVertices (separableFunctor k))
    (hG : IsSegalCategories (separableFunctor k))
    {W : (barObjects (separableFunctor k)).obj (op ⦋4⦌)}
    (φ : cellTriangle W 0 1 2 ≅
      cellTriangle W 2 3 4)
    (FA : FramedEdge ((separableFunctor k).obj (2 : ℕ))
      (cellTriangle W 3 3 4)
      (cellTriangle W 1 3 4))
    (FB : FramedEdge ((separableFunctor k).obj (2 : ℕ))
      (cellTriangle W 1 2 4)
      (cellTriangle W 1 2 2))
    (FC : FramedEdge ((separableFunctor k).obj (2 : ℕ))
      (cellTriangle W 0 1 1)
      (cellTriangle W 0 1 3))
    (FD : FramedEdge ((separableFunctor k).obj (2 : ℕ))
      (cellTriangle W 0 2 3)
      (cellTriangle W 2 2 3))
    {pA pB pC pD} (hA : (sideEdge FA 0).Rel (FramedEdge.const (eqToIso pA)))
    (hB : (sideEdge FB 2).Rel (FramedEdge.const (eqToIso pB)))
    (hC : (sideEdge FC 2).Rel (FramedEdge.const (eqToIso pC)))
    (hD : (sideEdge FD 0).Rel (FramedEdge.const (eqToIso pD)))
    (H : SepEdge (sidePoint (cellTriangle W 3 3 4) 2)
      (sidePoint (cellTriangle W 1 3 4) 2))
    {p q} (hHA : (sideEdge FA 2).Rel H)
    (hHC : (sideEdge FC 0).Rel (H.reframe (eqToIso p) (eqToIso q)))
    (E : SepEdge (sidePoint (cellTriangle W 1 2 4) 0)
      (sidePoint (cellTriangle W 1 2 2) 0))
    (u : sidePoint (cellTriangle W 0 2 3) 2 =
      sidePoint (cellTriangle W 0 1 2) 1) {r s}
    (hEB : (sideEdge FB 0).Rel E)
    (hED : (sideEdge FD 2).Rel
      (E.reframe ((eqToIso u ≪≫ sideIso φ 1) ≪≫ eqToIso r).symm (eqToIso s)))
    (hleft : HoArrow.IsComposite ((sideEdge FA 1).arrow (hL 1 1))
      ((sideEdge FB 1).arrow (hL 1 1)) ((FramedEdge.const (sideIso φ 0).symm).arrow (hL 1 1)))
    (hright : HoArrow.IsComposite ((sideEdge FC 1).arrow (hL 1 1))
      ((sideEdge FD 1).arrow (hL 1 1)) ((FramedEdge.const (sideIso φ 2)).arrow (hL 1 1))) :
    AdmitsAdjoints.IsAdjunctionCell (barColumns (separableFunctor k)) (isoNervePoint W) :=
  isAdjunctionCell_barColumns hL hG φ FA FB FC FD
    (arrow_sideEdge_of_rel_const (hL 1 1) hA
      (face_eq_edge (barObjects (separableFunctor k)) W 0 1 3 4 3 4 (by decide)))
    (arrow_sideEdge_of_rel_const (hL 1 1) hB
      (face_eq_edge (barObjects (separableFunctor k)) W 2 1 2 2 1 2 (by decide)))
    (arrow_sideEdge_of_rel_const (hL 1 1) hC
      (face_eq_edge (barObjects (separableFunctor k)) W 2 0 1 3 0 1 (by decide)))
    (arrow_sideEdge_of_rel_const (hL 1 1) hD
      (face_eq_edge (barObjects (separableFunctor k)) W 0 2 2 3 2 3 (by decide)))
    ((FramedEdge.arrow_eq_of_rel (hL 1 1) hHA).trans
      ((FramedEdge.arrow_eq_of_rel (hL 1 1) hHC).trans
        (FramedEdge.arrow_reframe_eqToIso (hL 1 1) H p q)).symm)
    ((FramedEdge.arrow_eq_of_rel (hL 1 1) hEB).trans
      ((FramedEdge.arrow_eq_of_rel (hL 1 1)
        (hED.reframe (eqToIso u ≪≫ sideIso φ 1) (Iso.refl _))).trans
          (arrow_reframe_conj (hL 1 1) E u (sideIso φ 1) r s)).symm)
    hleft hright

variable {A : Alg2.{u} k} [Module.Finite k A.carrier]
  (hA : Frobenius.IsSeparableAlgebra k A.carrier)

/-- The shift carries the pair of the first two letters to that of the last two. -/
theorem sepVec_shift_pair (φ : wordTriangle hA 0 1 2 ≅ wordTriangle hA 2 3 4)
    (hφ₂ : ∀ r (x : (sepAlg (wordSide hA 0 1 2 2)).carrier),
      sepVec x = (dualFamily A).vec (letter₁ A r) →
        sepVec (sepAlgEquiv (sideIso φ 2) x) = (dualFamily A).vec (letter₃ A r))
    (hφ₀ : ∀ r (x : (sepAlg (wordSide hA 0 1 2 0)).carrier),
      sepVec x = (dualFamily A).vec (letter₂ A r) →
        sepVec (sepAlgEquiv (sideIso φ 0) x) = (dualFamily A).vec (letter₄ A r))
    (p : A.carrierᵐᵒᵖ) (q : A.carrier) :
    ∃ w : (sepAlg (wordSide hA 0 1 2 1)).carrier,
      sepVec w = (dualFamily A).vec (pair₁₂ A (p ⊗ₜ q)) ∧
        sepVec (sepAlgEquiv (sideIso φ 1) w) = (dualFamily A).vec (pair₃₄ A (p ⊗ₜ q)) := by
  have l₁ := sideLabels_eq_single (a := 0) (b := 1) (c := 2) (i := 2) 0 (by decide)
  have l₂ := sideLabels_eq_single (a := 0) (b := 1) (c := 2) (i := 0) 1 (by decide)
  have l₃ := sideLabels_eq_single (a := 2) (b := 3) (c := 4) (i := 2) 2 (by decide)
  have l₄ := sideLabels_eq_single (a := 2) (b := 3) (c := 4) (i := 0) 3 (by decide)
  refine ⟨sideProduct (wordTriangle hA 0 1 2) (sideLetter hA l₁ (letter₁ A) p)
    (sideLetter hA l₂ (letter₂ A) q), ?_, ?_⟩
  · exact (sepVec_sideProduct hA l₁ l₂ (sepVec_sideLetter hA l₁ (letter₁ A) p)
      (sepVec_sideLetter hA l₂ (letter₂ A) q)).trans
        (vec_sidesEquiv_tmul l₁ l₂ (letter₁ A) (letter₂ A) p q).symm
  · exact (congrArg sepVec (sepAlgEquiv_sideProduct φ _ _)).trans
      ((sepVec_sideProduct hA l₃ l₄ (hφ₂ p _ (sepVec_sideLetter hA l₁ (letter₁ A) p))
        (hφ₀ q _ (sepVec_sideLetter hA l₂ (letter₂ A) q))).trans
          (vec_sidesEquiv_tmul l₃ l₄ (letter₃ A) (letter₄ A) p q).symm)

/-- **The word of an algebra and its opposite is an adjunction cell.** -/
theorem isAdjunctionCell_dualWord :
    AdmitsAdjoints.IsAdjunctionCell (barColumns (separableFunctor k))
      (isoNervePoint (dualWord hA)) := by
  have hG := isSegalCategories_separableFunctor k
  have hL := liftsAllVertices_separableFunctor k
  let B := barObjects (separableFunctor k)
  obtain ⟨φ, hφ₂, hφ₀⟩ := exists_dualWord_shift hA hG
  obtain ⟨H, f, hH⟩ := exists_unit hA
  obtain ⟨E, f', hE⟩ := exists_counit hA
  have pA : wordSide hA 3 3 4 0 = wordSide hA 1 3 4 0 :=
    face_eq_face B (dualWord hA) 0 0 3 3 4 1 3 4 (by decide)
  have pB : wordSide hA 1 2 4 2 = wordSide hA 1 2 2 2 :=
    face_eq_face B (dualWord hA) 2 2 1 2 4 1 2 2 (by decide)
  have pC : wordSide hA 0 1 1 2 = wordSide hA 0 1 3 2 :=
    face_eq_face B (dualWord hA) 2 2 0 1 1 0 1 3 (by decide)
  have pD : wordSide hA 0 2 3 0 = wordSide hA 2 2 3 0 :=
    face_eq_face B (dualWord hA) 0 0 0 2 3 2 2 3 (by decide)
  have p : wordSide hA 3 3 4 2 = wordSide hA 0 1 1 0 := sidePoint_degenerate_eq (dualWord hA)
  have q : wordSide hA 1 3 4 2 = wordSide hA 0 1 3 0 :=
    face_eq_face B (dualWord hA) 2 0 1 3 4 0 1 3 (by decide)
  have u : wordSide hA 0 2 3 2 = wordSide hA 0 1 2 1 :=
    face_eq_face B (dualWord hA) 2 1 0 2 3 0 1 2 (by decide)
  have r : wordSide hA 2 3 4 1 = wordSide hA 1 2 4 0 :=
    face_eq_face B (dualWord hA) 1 0 2 3 4 1 2 4 (by decide)
  have s : wordSide hA 1 2 2 0 = wordSide hA 2 2 3 2 :=
    face_eq_face B (dualWord hA) 0 2 1 2 2 2 2 3 (by decide)
  let H' : SepEdge (wordSide hA 0 1 1 0) (wordSide hA 0 1 3 0) :=
    H.reframe (eqToIso p) (eqToIso q)
  let E' : SepEdge (wordSide hA 0 2 3 2) (wordSide hA 2 2 3 2) :=
    E.reframe ((eqToIso u ≪≫ sideIso φ 1) ≪≫ eqToIso r).symm (eqToIso s)
  obtain ⟨FA, hAX, hAR⟩ := exists_framedEdge_sides hG (x := wordTriangle hA 3 3 4)
    (y := wordTriangle hA 1 3 4) H (FramedEdge.const (eqToIso pA))
  obtain ⟨FB, hBR, hBX⟩ := exists_framedEdge_sides hG (x := wordTriangle hA 1 2 4)
    (y := wordTriangle hA 1 2 2) (FramedEdge.const (eqToIso pB)) E
  obtain ⟨FC, hCR, hCX⟩ := exists_framedEdge_sides hG (x := wordTriangle hA 0 1 1)
    (y := wordTriangle hA 0 1 3) (FramedEdge.const (eqToIso pC)) H'
  obtain ⟨FD, hDX, hDR⟩ := exists_framedEdge_sides hG (x := wordTriangle hA 0 2 3)
    (y := wordTriangle hA 2 2 3) E' (FramedEdge.const (eqToIso pD))
  have hleft := isComposite_left hA hL hG φ hφ₀ f hH f' hE pA FA hAX hAR pB FB hBX hBR
  have hright := isComposite_right hA hL hG φ hφ₂ (H := H') f
    (fun x p' q' => (ract_reframe_eqToIso H p q
      (sepVec_sideLetter_eq hA _ _ (pair₂₃ A) (p' ⊗ₜ MulOpposite.op q')) (f x)).trans
        (hH x p' q'))
    (E := E') f'
    (fun q' t y => by
      obtain ⟨w, hw, hw'⟩ := sepVec_shift_pair hA φ hφ₂ hφ₀ (MulOpposite.op q') t
      exact (lact_reframe_conj E u (sideIso φ 1) r (eqToIso s)
        (x := counitCoord hA (MulOpposite.op q' ⊗ₜ t))
        ((sepVec_sideLetter hA _ (pair₁₂ A) _).trans hw.symm)
        (hw'.trans (sepVec_sideLetter hA _ (pair₃₄ A) _).symm) (f' y)).trans (hE q' t y))
    pC FC hCX hCR pD FD hDX hDR
  exact isAdjunctionCell_of_sides hL hG φ FA FB FC FD hAR hBR hCR hDR H hAX hCX E u hBX hDX
    hleft hright

/-- **The bar construction of the finite separable strings has adjoints for 1-morphisms.** -/
theorem admitsAdjoints_deloopingSpace_finiteSeparable :
    AdmitsAdjoints 1 (deloopingSpace (gammaDoubleNerve (separableFunctor k))) :=
  admitsAdjoints_of_forall_dualWord fun _ _ hA => isAdjunctionCell_dualWord hA

end StandardForms.AnySize.Algebras

/-
Values of points, valid pointings and good 2-morphisms.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Closure
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.TwoCellValues

/-!
# Values of pointed cells

Read by a comparison that reaches every 1-morphism, an object with a point over `R` is equivalent
to a label of an object of `R`, and, when the closure laws hold, an arrow with a valid pointing to
a label of a 1-morphism and an arrow between arrows that is good to a label of a 2-morphism, in
the spaces of all arrows.

* `BraidedDualizability.RigidField.IsPoint.exists_value`: objects.
* `BraidedDualizability.RigidField.Closed.exists_value_one`: arrows.
* `BraidedDualizability.RigidField.Closed.exists_value_two`: arrows between arrows.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Simplicial Opposite Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)
open PrTensor.BrTensPresentation (arrowsOver)

namespace BraidedDualizability.RigidField

open Reading LevelOne

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k} [∀ x y, (C₀.hom x y).EssSurj]

/-- An object with a point over `R` is equivalent to a label of `R`. -/
theorem IsPoint.exists_value {x : (A.obj (1 : ℕ)).Obj}
    {q : labelObj P C₀ (vectObj P C₀) ⟶ C₀.obj x} (h : IsPoint P C₀ R q) :
    ∃ X : (⊤ : SubBrTens k).Obj, R.obj X.1 ∧ IsEquivalentObj (A.obj (1 : ℕ)) x (P.obj X) := by
  obtain ⟨b⟩ := h
  obtain ⟨-, r, hr, -⟩ := FFT.exists_isIso_arrow C₀ (x := P.obj b.obj.val) (y := x) b.equiv
  exact ⟨b.obj.val, b.mem, isEquivalentObj_of_hoCat_iso P.complete (@asIso _ _ _ _ _ hr)⟩

variable {x y : (A.obj (1 : ℕ)).Obj} {g g' : ((A.obj (1 : ℕ)).homSpace x y).Obj}
  {q : labelObj P C₀ (vectObj P C₀) ⟶ C₀.obj x} {r : labelObj P C₀ (vectObj P C₀) ⟶ C₀.obj y}
  {σ : r ⟶ q ≫ (C₀.hom x y).obj (hoCat.mk g)} {σ' : r ⟶ q ≫ (C₀.hom x y).obj (hoCat.mk g')}

/-- A 1-morphism presented after an equivalence of sources, between the two equivalences. -/
def frameIso {a d x y : B} (u : Bicategory.Equivalence a x) {v : d ⟶ y} {L : a ⟶ d} {G : x ⟶ y}
    (i : L ≫ v ≅ u.hom ≫ G) : G ≅ u.inv ≫ L ≫ v :=
  (λ_ _).symm ≪≫ whiskerRightIso u.counit.symm _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ i.symm

/-- The presentation is natural. -/
theorem frameIso_naturality {a d x y : B} (u : Bicategory.Equivalence a x) {v : d ⟶ y}
    {L L' : a ⟶ d} {G G' : x ⟶ y} (i : L ≫ v ≅ u.hom ≫ G) (i' : L' ≫ v ≅ u.hom ≫ G')
    (m : L ⟶ L') (n : G ⟶ G') (h : i.hom ≫ u.hom ◁ n = m ▷ v ≫ i'.hom) :
    n = (frameIso u i).hom ≫ u.inv ◁ (m ▷ v) ≫ (frameIso u i').inv := by
  have e : u.inv ◁ (m ▷ v) = u.inv ◁ (i.hom ≫ u.hom ◁ n ≫ i'.inv) := by
    rw [reassoc_of% h, i'.hom_inv_id, Category.comp_id]
  rw [e]
  simp only [frameIso, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc,
    Bicategory.whiskerLeft_comp, whiskerLeft_inv_hom_assoc]
  rw [associator_inv_naturality_right_assoc, Iso.hom_inv_id_assoc, ← whisker_exchange_assoc,
    inv_hom_whiskerRight_assoc]
  simp

variable (hC : Closed P C₀ R)

include hC

/-- An arrow with a valid pointing between points is equivalent to a label of `R`. -/
theorem Closed.exists_value_one (hq : IsPoint P C₀ R q) (hσ : IsValid P C₀ R σ) :
    ∃ (X Y : (⊤ : SubBrTens k).Obj) (C : (⊤ : SubBrTens k).One X Y), R.one C.1 ∧
      IsEquivalentObj ((arrowsFunctor 3).obj (A.obj (1 : ℕ)))
        (objMap (homSpaceArrow (A.obj (1 : ℕ)) x y) g)
        (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one C)) := by
  obtain ⟨b⟩ := hq
  obtain ⟨b'⟩ := hσ.isPoint
  obtain ⟨c⟩ := hC.labelled hσ b b'
  exact ⟨_, _, (oneLabels P).label C₀ c.one, c.mem,
    FFT.isEquivalentObj_homSpaceArrow_of_iso C₀ g (P.one ((oneLabels P).label C₀ c.one))
      b.equiv b'.equiv (frameIso b.equiv c.iso)⟩

/-- A good arrow between arrows with valid pointings is equivalent to a label of `R`. -/
theorem Closed.exists_value_two (hq : IsPoint P C₀ R q)
    (s : (((A.obj (1 : ℕ)).homSpace x y).homSpace g g').Obj)
    (h : IsGood P C₀ R σ σ'
      (q ◁ (C₀.hom x y).map (hoCat.homMk (X := (A.obj (1 : ℕ)).homSpace x y) s))) :
    ∃ (X Y : (⊤ : SubBrTens k).Obj) (C C' : (⊤ : SubBrTens k).One X Y)
      (M : (⊤ : SubBrTens k).Two C C'), R.two M.1 ∧
      IsEquivalentObj ((arrowsFunctor 3 ⋙ arrowsFunctor 2).obj (A.obj (1 : ℕ)))
        (objMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) x y) g g') s)
        (objMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) (P.two M)) := by
  obtain ⟨b⟩ := hq
  obtain ⟨b'⟩ := h.source.isPoint
  obtain ⟨c⟩ := hC.labelled h.source b b'
  obtain ⟨c'⟩ := hC.labelled h.target b b'
  obtain ⟨θ, ⟨M, hM, hMR⟩, e⟩ := hC.exists_isTwoIn_label h c c'
  subst hM
  exact ⟨_, _, (oneLabels P).label C₀ c.one, (oneLabels P).label C₀ c'.one, M, hMR,
    FFT.isEquivalentObj_arrowsOver_of_eq C₀ b.equiv b'.equiv (frameIso b.equiv c.iso)
      (frameIso b.equiv c'.iso) s (P.two M)
      (frameIso_naturality b.equiv c.iso c'.iso _ _ e)⟩

end BraidedDualizability.RigidField

end

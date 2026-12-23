/-
Adjoints of the arrows between arrows of the part of a pointed space over BrFus.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Duals
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.ArrowGoodness
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Pointed.TwoAdjoints
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.TopDuals
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ArrowGoodPairs

/-!
# Adjoints of the arrows between arrows of the part over `BrFus`

An arrow between arrows of the part is a good 2-cell, so its image is a good 2-morphism, given in
frames by a label of `BrFus`. Its adjoints below are good as well, so they come from good cells,
which lie in the part, and their units and counits have adjointable lifts. So all arrows between
arrows of the part have adjoints in it.

* `BraidedDualizability.RigidField.exists_goodPair_of_isGoodCell`: good pairs of good cells.
* `BraidedDualizability.RigidField.admitsAdjointCells_homSpace_pointedPart`: the adjoints.
* `BraidedDualizability.RigidField.goodPairs_four`,
  `BraidedDualizability.RigidField.isWeakEquivalence_homSpaceMap_four`: good pairs and equivalences
  in dimensions `2 + 1 + 1` and `4`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.21.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink CobordismGeneral.Algebras

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

section Dimensions

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (2 + 1 + 1)}
  {C' : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} {α : C ⟶ A} {α' : C' ⟶ A} {j : SegalGamma}

/-- Good pairs above arrows of a space of dimension `2 + 1 + 1` are good pairs above arrows of the
same space of dimension `4`. -/
theorem goodPairs_four (hC : C' = C) (hα : HEq α' α) (hY : IsCompleteNFoldSegal (A.obj j))
    {a b : (C.obj j).Obj} {a' b' : (C'.obj j).Obj} (ha : HEq a' a) (hb : HEq b' b)
    {Good : (((C.obj j).obj (op (FramedPart.cellIndex 2 ⦋1⦌ ⦋1⦌))) _⦋0⦌) → Prop}
    {Good' : (((C'.obj j).obj (op (FramedPart.cellIndex 2 ⦋1⦌ ⦋1⦌))) _⦋0⦌) → Prop}
    (hG : HEq Good' Good)
    (h : ∀ {c c' : ArrowsBetween (n := 2) a b} (s : TwoBetween c c'), Good (twoUnder s) →
      (∃ s' : TwoBetween c' c, Good (twoUnder s') ∧
        FramedPart.IsGoodImagePair hY (α.app j) s s') ∧
      ∃ s' : TwoBetween c' c, Good (twoUnder s') ∧
        FramedPart.IsGoodImagePair hY (α.app j) s' s)
    {c c' : ArrowsBetween (n := 2) a' b'} (s : TwoBetween c c') (hs : Good' (twoUnder s)) :
    (∃ s' : TwoBetween c' c, Good' (twoUnder s') ∧
        FramedPart.IsGoodImagePair hY (α'.app j) s s') ∧
      ∃ s' : TwoBetween c' c, Good' (twoUnder s') ∧
        FramedPart.IsGoodImagePair hY (α'.app j) s' s := by
  subst hC
  obtain rfl := eq_of_heq hα
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq hG
  exact h s hs

/-- Equivalences on spaces of arrows of a space of dimension `2 + 1 + 1` are equivalences on
those of the same space of dimension `4`. -/
theorem isWeakEquivalence_homSpaceMap_four (hC : C' = C) (hα : HEq α' α)
    (h : ∀ x y M, IsWeakEquivalence ((homSpaceMap (n := 2 + 1) (α.app j) x y).app M)) :
    ∀ x y M, IsWeakEquivalence ((homSpaceMap (α'.app j) x y).app M) := by
  subst hC
  obtain rfl := eq_of_heq hα
  exact h

end Dimensions

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k}
  {q₀ q₁ : ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌}

/-- **Good cells are in good pairs with good cells.** -/
theorem exists_goodPair_of_isGoodCell (hR : R.IsBrFus) {c c' : PointedArrow q₀ q₁}
    (s : NewTwo c c') (h : IsGoodCell P hP R (newUnderTwo s)) :
    (∃ s' : NewTwo c' c, IsGoodCell P hP R (newUnderTwo s') ∧
      FFT.IsGoodPair (isCompleteNFoldSegal_homSpace P.complete _ _) (newClass s) (newClass s')) ∧
    ∃ s' : NewTwo c' c, IsGoodCell P hP R (newUnderTwo s') ∧
      FFT.IsGoodPair (isCompleteNFoldSegal_homSpace P.complete _ _) (newClass s') (newClass s) := by
  obtain ⟨π, σ, hG⟩ := exists_isGood_of_isGoodCell s h
  obtain ⟨b⟩ := isPoint_pointedArr q₀ (markedObj_newUnderObj q₀)
  obtain ⟨b'⟩ := isPoint_pointedArr q₁ (markedObj_newUnderObj q₁)
  have hC := closed_markedComparison (P := P) hR
  obtain ⟨l⟩ := hC.labelled hG.source b b'
  obtain ⟨l'⟩ := hC.labelled hG.target b b'
  obtain ⟨θ, hθ, he⟩ := hC.exists_isTwoIn_label hG l l'
  have := kanComplex_pointSpace P hP R P.monoidal.1 (1 : ℕ)
  obtain ⟨⟨ψ, hψ, hp⟩, ψ', hψ', hp'⟩ :=
    FFT.exists_isGood_adjoints_of_isBrFus hR l l' (newClass s) hθ he
  obtain ⟨s₁, rfl⟩ := exists_newClass_eq P.complete ψ
  obtain ⟨s₂, rfl⟩ := exists_newClass_eq P.complete ψ'
  exact ⟨⟨s₁, isGoodCell_of_isGood s₁ hψ, hp⟩, s₂, isGoodCell_of_isGood s₂ hψ', hp'⟩

/-- An object of the part lies, up to a path, over the object of a point. -/
theorem exists_part_objectPoint_π₀_eq (hR : R.IsBrFus)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} {ι : D ⟶ pointed P hP R}
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
      ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
        z ∈ cellPart partShapes (partSet P hP R (topSet A)) m K)
    (x : (D.obj (1 : ℕ)).Obj) :
    ∃ x' q, objMap (ι.app (1 : ℕ)) x' =
        FramedPart.objectPoint (n := 2) (pointSpaceTarget P hP R) (1 : ℕ) q ∧
      SSet.π₀.mk x' = SSet.π₀.mk x := by
  have := kanComplex_pointSpace P hP R P.monoidal.1 (1 : ℕ)
  obtain ⟨q, hq⟩ := exists_objectPoint_π₀_eq (g := pointSpaceTarget P hP R)
    (objMap (ι.app (1 : ℕ)) x)
  obtain ⟨x', hx'⟩ := ((hι _ _).2 _).2
    (mem_cellPart_zeroIndex P.monoidal (FFT.isOneIn_pointLabel hR)
      (FramedPart.objectPoint (n := 2) (pointSpaceTarget P hP R) (1 : ℕ) q))
  have : SSet.KanComplex (((pointed P hP R).obj (1 : ℕ)).obj (op (zeroIndex 4))) :=
    kanComplex_repointed (fun K => P.complete.1.1.kanComplex_obj 0 K.unop) _
  refine ⟨x', q, hx', injective_mapπ₀_of_componentInclusion (hι _ _).1 ?_⟩
  exact (SSet.mapπ₀_mk _ x').trans ((congrArg SSet.π₀.mk hx').trans
    (hq.trans (SSet.mapπ₀_mk _ x).symm))

/-- **All arrows between arrows of the part have adjoints in it.** -/
theorem admitsAdjointCells_homSpace_pointedPart (hR : R.IsBrFus)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} {ι : D ⟶ pointed P hP R}
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
      ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
        z ∈ cellPart partShapes (partSet P hP R (topSet A)) m K)
    (hD : IsSymmetricMonoidal D) (x y : (D.obj (1 : ℕ)).Obj) :
    AdmitsAdjointCells (((D.obj (1 : ℕ)).homSpace x y).cells 1) := by
  obtain ⟨x', q₀, hx, ex⟩ := exists_part_objectPoint_π₀_eq hR hι x
  obtain ⟨y', q₁, hy, ey⟩ := exists_part_objectPoint_π₀_eq hR hι y
  have := kanComplex_pointSpace P hP R P.monoidal.1 (1 : ℕ)
  refine admitsAdjointCells_homSpace_of_π₀_eq (hD.1 (1 : ℕ)) ex ey ?_
  refine admitsAdjointCells_homSpace_of_goodCells (φ := ι.app (1 : ℕ))
    (ρ := (pointedι P hP R).app (1 : ℕ)) (fun K => (hι _ K).1)
    (fun z hends hadj => ((hι _ _).2 z).2 (mem_cellPart_threeShape P hP R P.monoidal
      (fun i => ((hι _ _).2 _).1 (hends i)) hadj))
    x' y' (hD.1 (1 : ℕ)) (isNFoldSegal_repointed (g := pointSpaceTarget P hP R) P.complete.1)
    P.complete (@isWeakEquivalence_homSpaceMap_four A (repointed (n := 2 + 1) A
      (pointSpaceTarget P hP R)) (pointed P hP R) (repointedι (n := 2 + 1) A _) (pointedι P hP R)
      ((1 : ℕ) : SegalGamma) rfl HEq.rfl (isWeakEquivalence_homSpaceMap_repointedι (n := 2 + 1)
        fun K => P.complete.1.1.kanComplex_obj 0 K.unop))
    hx hy (IsGoodCell P hP R) (isGoodCell_of_mem_part fun m K => (hι m K).2)
    (mem_range_of_isGoodCell hι hR) ?_
  -- read the good pairs of the repointed space of dimension `2 + 1 + 1` in dimension `4`
  have h0 := @goodPairs_four A (repointed (n := 2 + 1) A (pointSpaceTarget P hP R)) (pointed P hP R)
    (repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)) (pointedι P hP R) ((1 : ℕ) : SegalGamma)
  have h1 := h0 rfl HEq.rfl P.complete (a := FramedPart.objectPoint (pointSpaceTarget P hP R)
    (1 : ℕ) q₀) (b := FramedPart.objectPoint (pointSpaceTarget P hP R) (1 : ℕ) q₁) HEq.rfl HEq.rfl
    (Good := IsGoodCell P hP R) (Good' := IsGoodCell P hP R)
  have key := @exists_goodPair_of_isGoodCell k _ A P e hP R q₀ q₁ hR
  intro c c' s hs
  with_reducible exact h1 HEq.rfl @key s hs

end BraidedDualizability.RigidField

end

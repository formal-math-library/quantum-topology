import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Cusps
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Reflect
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.SaddleFold
import Canon.Other.Proofs.TQFT.Extended.BraidedElbows

/-!
# The cusp flips

Both sides of a cusp flip are, up to sweeps, one saddle beside a strand followed by arcs which
fold, and so are conjugate to families of cubics which are exchanged by a reflection.

## Main definitions

* `Bord2.IsSaddle p`: the pair `p` is conjugate to the saddles between bands.
* `Bord2.IsTurn p p'`: the pair `p'` is conjugate to `p` between braidings.

## Main results

* `Bord2.isSaddle_saddlePair`, `Bord2.isSaddle_saddleTurn`.
* `Bord2.cuspFlip_eq`: the two cusp flips at a point.
-/

open Set CategoryTheory Bicategory

noncomputable section

namespace Canon.Bord2

open SymmetricMonoidalBicategoryData MooreBordism BordismPoints SignedSubmanifold

universe u

variable {ε : Type u} [InvolutiveNeg ε] (a : ε) {b : ε}

/-- A point and one of the opposite sign are the zeros of the function of a pair. -/
theorem isLineEnd_pair_of_eq (hb : b = -a) :
    IsLineEnd (tensorObj (BordismPoints.point a) (BordismPoints.point b)) pairFn (-a) := by
  subst hb
  exact isLineEnd_pair a

variable {e : tensorObj (BordismPoints.point a) (BordismPoints.point b) ⟶
    SymmetricMonoidalBicategoryData.unit}
  {c : SymmetricMonoidalBicategoryData.unit ⟶
    tensorObj (BordismPoints.point a) (BordismPoints.point b)}
  {e' : tensorObj (BordismPoints.point b) (BordismPoints.point a) ⟶
    SymmetricMonoidalBicategoryData.unit}
  {c' : SymmetricMonoidalBicategoryData.unit ⟶
    tensorObj (BordismPoints.point b) (BordismPoints.point a)}

/-- The pair of cells is conjugate to the saddles between bands of length two. -/
def IsSaddle (hb : b = -a)
    (p : CellPair (e ≫ c) (𝟙 (tensorObj (BordismPoints.point a) (BordismPoints.point b)))) :
    Prop :=
  TwoCell.IsConj p.hom
      (TwoCell.mk (mergeTwo.bordism (isLineEnd_pair_of_eq a hb) (isLineEnd_pair_of_eq a hb)) :
        (capCupProfile.bordism _ _ : tensorObj (BordismPoints.point a) (BordismPoints.point b) ⟶
          tensorObj (BordismPoints.point a) (BordismPoints.point b)) ⟶
          pairTwoProfile.bordism _ _) ∧
    TwoCell.IsConj p.inv
      (TwoCell.mk (splitTwo.bordism (isLineEnd_pair_of_eq a hb) (isLineEnd_pair_of_eq a hb)) :
        (pairTwoProfile.bordism _ _ : tensorObj (BordismPoints.point a) (BordismPoints.point b) ⟶
          tensorObj (BordismPoints.point a) (BordismPoints.point b)) ⟶
          capCupProfile.bordism _ _)

variable {A B : BordismPoints ε} {f : tensorObj A B ⟶ SymmetricMonoidalBicategoryData.unit}
  {g : SymmetricMonoidalBicategoryData.unit ⟶ tensorObj A B}
  {f' : tensorObj B A ⟶ SymmetricMonoidalBicategoryData.unit}
  {g' : SymmetricMonoidalBicategoryData.unit ⟶ tensorObj B A}

/-- The second pair of cells is conjugate to the first between braidings. -/
def IsTurn (p : CellPair (f ≫ g) (𝟙 (tensorObj A B)))
    (p' : CellPair (f' ≫ g') (𝟙 (tensorObj B A))) : Prop :=
  TwoCell.IsConj p'.hom (braiding B A ◁ p.hom ▷ braiding A B) ∧
    TwoCell.IsConj p'.inv (braiding B A ◁ p.inv ▷ braiding A B)

set_option synthInstance.maxHeartbeats 400000 in
-- The coherence cells of the turned saddles have to be seen to be sweeps.
theorem isTurn_saddleTurn (p : CellPair (f ≫ g) (𝟙 (tensorObj A B))) :
    IsTurn p (saddleTurn p) :=
  ⟨(TwoCell.isConj_comp_left _ _).trans
      ((TwoCell.isConj_comp_left _ _).trans ((TwoCell.isConj_comp_right _ _))),
    (TwoCell.isConj_comp_left _ _).trans
      ((TwoCell.isConj_comp_left _ _).trans ((TwoCell.isConj_comp_right _ _)))⟩

/-- A cell between braidings there and back is conjugate to itself. -/
theorem isConj_braid_braid {K L : tensorObj A B ⟶ tensorObj A B} (η : K ⟶ L) :
    TwoCell.IsConj (braiding A B ◁ (braiding B A ◁ η ▷ braiding A B) ▷ braiding B A) η :=
  ((TwoCell.isConj_flatten _ η _ _).whiskerLeft _).trans
    ((TwoCell.isConj_assoc' _ _ _).symm.trans
      ((TwoCell.isConj_whiskerLeft_of_isSweep _ (syllepsis A B).inv).trans
        ((TwoCell.isConj_id_whiskerLeft _).trans
          ((TwoCell.isConj_whiskerRight_of_isSweep _ (syllepsis A B).inv).trans
            (TwoCell.isConj_whiskerRight_id η)))))

theorem IsTurn.symm {p : CellPair (f ≫ g) (𝟙 (tensorObj A B))}
    {p' : CellPair (f' ≫ g') (𝟙 (tensorObj B A))} (h : IsTurn p p') : IsTurn p' p :=
  ⟨(((h.1.whiskerRight _).whiskerLeft _).trans (isConj_braid_braid _)).symm,
    (((h.2.whiskerRight _).whiskerLeft _).trans (isConj_braid_braid _)).symm⟩

/-- The saddles on the elbows are saddles between bands. -/
theorem isSaddle_saddlePair : IsSaddle a rfl (saddlePair a) :=
  isConj_saddlePair_two a

/-- The braiding of two opposite points is the reflection, up to a sweep, and so back and forth
is the identity. -/
theorem exists_isSweep_reflect :
    (∃ κ : BordismPoints.braidingArcs (BordismPoints.point a) (BordismPoints.point (-a)) ⟶
        reflectArcs (isLineEnd_pair a) (isLineEnd_pair_of_eq (-a) (neg_neg a).symm),
      TwoCell.IsSweep κ) ∧
    ∃ κ : BordismPoints.braidingArcs (BordismPoints.point (-a)) (BordismPoints.point a) ≫
          BordismPoints.arcsHom (reflectEquiv (isLineEnd_pair a)
            (isLineEnd_pair_of_eq (-a) (neg_neg a).symm)) ⟶
        𝟙 ((BordismPoints.point (-a)).disjUnion (BordismPoints.point a)),
      TwoCell.IsSweep κ := by
  let e : ((BordismPoints.point a).disjUnion (BordismPoints.point (-a))).DiffeoRep
      ((BordismPoints.point (-a)).disjUnion (BordismPoints.point a)) :=
    reflectEquiv (isLineEnd_pair a) (isLineEnd_pair_of_eq (-a) (neg_neg a).symm)
  have h₁ : EqOn
      (endMap (BordismPoints.braidingArcs (BordismPoints.point a) (BordismPoints.point (-a))))
      (endMap (BordismPoints.arcsHom e))
      ((BordismPoints.point a).disjUnion (BordismPoints.point (-a))).toSubmanifold.carrier := by
    rintro u (⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩) <;>
      · simp only [endMap_arcsHom]
        simp only [e, reflectEquiv, BordismPoints.DiffeoRep.braiding_toFun, pushMap,
          Tagging.braidMap, Tagging.desc_left, Tagging.desc_right]
        simp [pointTags, coordTag_apply, lineTag, reflectMove_apply, firstCoord_firstAxis]
  have h₂ : EqOn
      (endMap (BordismPoints.braidingArcs (BordismPoints.point (-a)) (BordismPoints.point a) ≫
        BordismPoints.arcsHom e))
      (endMap (𝟙 ((BordismPoints.point (-a)).disjUnion (BordismPoints.point a))))
      ((BordismPoints.point (-a)).disjUnion (BordismPoints.point a)).toSubmanifold.carrier := by
    rintro u (⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩) <;>
      · simp only [endMap_comp, endMap_id, endMap_arcsHom]
        simp only [Function.comp_apply, e, reflectEquiv,
          BordismPoints.DiffeoRep.braiding_toFun, pushMap, Tagging.braidMap, Tagging.desc_left,
          Tagging.desc_right]
        simp [pointTags, coordTag_apply, lineTag, reflectMove_apply, firstCoord_firstAxis]
  exact ⟨⟨_, TwoCell.isSweep_of_isGraphCell (TwoCell.graphIso h₁).hom⟩,
    ⟨_, TwoCell.isSweep_of_isGraphCell (TwoCell.graphIso h₂).hom⟩⟩

/-- The turned saddles are saddles between bands at the opposite sign. -/
theorem isSaddle_saddleTurn : IsSaddle (-a) (neg_neg a).symm (saddleTurn (saddlePair a)) := by
  obtain ⟨⟨κ, hr⟩, κ', hr'⟩ := exists_isSweep_reflect a
  have hsym : ∀ t y, capCupProfile.fn (t, 1 - y) = capCupProfile.fn (t, y) := fun t y ↦ by
    simp only [capCupProfile, CurveProfile.ofBand, band]
    ring
  have hsym' : ∀ t y, pairTwoProfile.fn (t, 1 - y) = pairTwoProfile.fn (t, y) := fun t y ↦ by
    simp only [pairTwoProfile, pairIdProfile, CurveProfile.id, pairFn]
    ring
  obtain ⟨h₁, h₂⟩ := isTurn_saddleTurn (saddlePair a)
  constructor
  · refine h₁.trans (((isConj_saddlePair_two a).1.whiskerRight _).whiskerLeft _ |>.trans ?_)
    refine (((@TwoCell.isConj_whiskerRight_of_isSweep _ _ _ _ _ _ _ _ _ _ _ hr).trans
      (isConj_reflect _ hsym _ _ hsym' mergeTwo fun s t y ↦ ?_)).whiskerLeft _).trans
      ((TwoCell.isConj_assoc' _ _ _).symm.trans
        ((@TwoCell.isConj_whiskerLeft_of_isSweep _ _ _ _ _ _ _ _ _ _ _ hr').trans
          (TwoCell.isConj_id_whiskerLeft _)))
    simp only [mergeTwo, splitProfile, SurfaceProfile.reverse, SurfaceProfile.ofSheet, sheet]
    ring
  · refine h₂.trans (((isConj_saddlePair_two a).2.whiskerRight _).whiskerLeft _ |>.trans ?_)
    refine (((@TwoCell.isConj_whiskerRight_of_isSweep _ _ _ _ _ _ _ _ _ _ _ hr).trans
      (isConj_reflect _ hsym' _ _ hsym splitTwo fun s t y ↦ ?_)).whiskerLeft _).trans
      ((TwoCell.isConj_assoc' _ _ _).symm.trans
        ((@TwoCell.isConj_whiskerLeft_of_isSweep _ _ _ _ _ _ _ _ _ _ _ hr').trans
          (TwoCell.isConj_id_whiskerLeft _)))
    simp only [splitTwo, splitProfile, SurfaceProfile.ofSheet, sheet]
    ring

variable {P Q P' Q' : BordismPoints ε}

/-- A cell whiskered on both sides, beside a strand, is the cell beside the strand whiskered. -/
theorem isConj_strand_whisker (X : BordismPoints ε) {K L : P ⟶ Q} (η : K ⟶ L) (k : P' ⟶ P)
    (k' : Q ⟶ Q') :
    TwoCell.IsConj (BordismPoints.sumHom₂ (𝟙 (𝟙 X)) (k ◁ η ▷ k'))
      (BordismPoints.sumHom (𝟙 X) k ◁
        BordismPoints.sumHom₂ (𝟙 (𝟙 X)) η ▷ BordismPoints.sumHom (𝟙 X) k') := by
  have h : TwoCell.IsConj (𝟙 (𝟙 X)) (𝟙 X ◁ 𝟙 (𝟙 X) ▷ 𝟙 X) :=
    ((TwoCell.isConj_id_whiskerLeft _).trans (TwoCell.isConj_whiskerRight_id _)).symm
  refine (h.sumHom₂ (.refl _)).trans ?_
  refine TwoCell.IsConj.trans ⟨_, _, TwoCell.isSweep_compDisjUnionIso _ _ _ _,
    TwoCell.isSweep_compDisjUnionIso _ _ _ _,
    BordismPoints.compDisjUnionIso_naturality_right (𝟙 X) k (𝟙 (𝟙 X) ▷ 𝟙 X) (η ▷ k')⟩
    (TwoCell.IsConj.whiskerLeft ?_ _)
  exact ⟨_, _, TwoCell.isSweep_compDisjUnionIso _ _ _ _, TwoCell.isSweep_compDisjUnionIso _ _ _ _,
    BordismPoints.compDisjUnionIso_naturality_left (𝟙 (𝟙 X)) η (𝟙 X) k'⟩

/-- A cell below a strand is the cell above it between braidings. -/
theorem isConj_strand_braid (X : BordismPoints ε) {K L : P ⟶ Q} (η : K ⟶ L) :
    TwoCell.IsConj (BordismPoints.sumHom₂ (𝟙 (𝟙 X)) η)
      (BordismPoints.braidingArcs X P ◁
        BordismPoints.sumHom₂ η (𝟙 (𝟙 X)) ▷ BordismPoints.braidingArcs Q X) := by
  have h : TwoCell.IsConj (BordismPoints.sumHom₂ (𝟙 (𝟙 X)) η ▷ BordismPoints.braidingArcs X Q)
      (BordismPoints.braidingArcs X P ◁ BordismPoints.sumHom₂ η (𝟙 (𝟙 X))) :=
    ⟨(braidingNat (𝟙 X) K).hom, (braidingNat (𝟙 X) L).hom, TwoCell.isSweep_braidingNat _ _,
      TwoCell.isSweep_braidingNat _ _,
      SymmetricMonoidalBicategory.isTransformation.braidingNat_natural (𝟙 (𝟙 X)) η⟩
  refine ((TwoCell.isConj_whiskerRight_id _).symm.trans
    (TwoCell.isConj_whiskerRight_of_isSweep _ (syllepsis X Q).hom)).trans
    ((TwoCell.isConj_assoc _ _ _).symm.trans ((h.whiskerRight _).trans ?_))
  exact TwoCell.isConj_middle _ _ _

/-- A cell between braidings below a strand is, between arcs, the cell above it. -/
theorem isConj_below {A B : BordismPoints ε} {K L : tensorObj A B ⟶ tensorObj A B} (η : K ⟶ L)
    (X : BordismPoints ε) {W Z : BordismPoints ε}
    (u : W ⟶ tensorObj X (tensorObj B A)) (v : tensorObj X (tensorObj B A) ⟶ Z) :
    TwoCell.IsConj (u ◁ BordismPoints.sumHom₂ (𝟙 (𝟙 X)) (braiding B A ◁ η ▷ braiding A B) ▷ v)
      ((u ≫ BordismPoints.sumHom (𝟙 X) (BordismPoints.braidingArcs B A) ≫
          BordismPoints.braidingArcs X (tensorObj A B)) ◁
        BordismPoints.sumHom₂ η (𝟙 (𝟙 X)) ▷
          (BordismPoints.braidingArcs (tensorObj A B) X ≫
            BordismPoints.sumHom (𝟙 X) (BordismPoints.braidingArcs A B) ≫ v)) := by
  have key : TwoCell.IsConj (BordismPoints.sumHom₂ (𝟙 (𝟙 X)) (braiding B A ◁ η ▷ braiding A B))
      (BordismPoints.sumHom (𝟙 X) (braiding B A) ◁ ((BordismPoints.braidingArcs X (tensorObj A B) ◁
        BordismPoints.sumHom₂ η (𝟙 (𝟙 X)) ▷ BordismPoints.braidingArcs (tensorObj A B) X) ▷
          BordismPoints.sumHom (𝟙 X) (braiding A B))) :=
    (isConj_strand_whisker X η _ _).trans
      (((isConj_strand_braid X η).whiskerRight _).whiskerLeft _)
  refine ((key.trans (((TwoCell.isConj_flatten _ _ _ _).whiskerLeft _).trans
    (TwoCell.isConj_assoc' _ _ _).symm)).whiskerRight v).whiskerLeft u |>.trans ?_
  refine ((TwoCell.isConj_flatten _ _ _ _).whiskerLeft u).trans
    ((TwoCell.isConj_assoc' _ _ _).symm.trans ?_)
  exact (TwoCell.isConj_whiskerRight_of_isSweep _ (α_ _ _ _).hom).whiskerLeft _

variable {a}

/-- The map exchanging the outer two of three strands. -/
abbrev outerSwap (a : ε) :
    (((BordismPoints.point a).disjUnion (BordismPoints.point (-a))).disjUnion
        (BordismPoints.point a)).DiffeoRep
      (((BordismPoints.point a).disjUnion (BordismPoints.point (-a))).disjUnion
        (BordismPoints.point a)) :=
  (BordismPoints.DiffeoRep.braiding _ (BordismPoints.point a)).trans
    (((BordismPoints.DiffeoRep.refl (BordismPoints.point a)).disjUnion
      (BordismPoints.DiffeoRep.braiding (BordismPoints.point a) (BordismPoints.point (-a)))).trans
      (BordismPoints.DiffeoRep.associator _ _ _).symm)

theorem exists_isSweep_outerSwap (a : ε) :
    (∃ κ : BordismPoints.braidingArcs
          ((BordismPoints.point a).disjUnion (BordismPoints.point (-a))) (BordismPoints.point a) ≫
        BordismPoints.sumHom (𝟙 (BordismPoints.point a))
          (BordismPoints.braidingArcs (BordismPoints.point a) (BordismPoints.point (-a))) ≫
        BordismPoints.arcsHom (BordismPoints.DiffeoRep.associator (BordismPoints.point a)
          (BordismPoints.point (-a)) (BordismPoints.point a)).symm ⟶
        BordismPoints.arcsHom (outerSwap a), TwoCell.IsSweep κ) ∧
    ∃ κ : (BordismPoints.arcsHom (BordismPoints.DiffeoRep.associator (BordismPoints.point a)
          (BordismPoints.point (-a)) (BordismPoints.point a)) ≫
        BordismPoints.sumHom (𝟙 (BordismPoints.point a))
          (BordismPoints.braidingArcs (BordismPoints.point (-a)) (BordismPoints.point a)) ≫
        BordismPoints.braidingArcs (BordismPoints.point a)
          ((BordismPoints.point a).disjUnion (BordismPoints.point (-a)))) ≫
        BordismPoints.arcsHom (strandEquiv (ρ := -1) (Or.inr rfl) a) ⟶
        BordismPoints.arcsHom (strandEquiv (ρ := 1) (Or.inl rfl) a), TwoCell.IsSweep κ := by
  constructor
  · refine ⟨_, TwoCell.isSweep_of_isGraphCell (TwoCell.graphIso ?_).hom⟩
    rintro u (⟨v, ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩, rfl⟩ | ⟨x, rfl, rfl⟩) <;>
      simp [endMap_comp, endMap_disjUnion, endMap_id, endMap_arcsHom, Tagging.braidMap,
        Tagging.assocInvMap, Tagging.desc_left, Tagging.desc_right,
        Tagging.unionMap_left, Tagging.unionMap_right]
  · refine ⟨_, TwoCell.isSweep_of_isGraphCell (TwoCell.graphIso ?_).hom⟩
    rintro u (⟨v, ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩, rfl⟩ | ⟨x, rfl, rfl⟩) <;>
    · simp only [endMap_comp, endMap_disjUnion, endMap_id, endMap_arcsHom]
      simp only [Function.comp_apply, BordismPoints.DiffeoRep.braiding_toFun,
        BordismPoints.DiffeoRep.associator_toFun, Tagging.braidMap, Tagging.assocMap,
        Tagging.desc_left, Tagging.desc_right, Tagging.unionMap_left, Tagging.unionMap_right,
        _root_.id, strandEquiv, strandMap, Tagging.desc_left, Tagging.desc_right, pushMap]
      simp [pointTags, coordTag_apply, lineTag, lineMove_apply, firstCoord_firstAxis]

/-- The left fold joins the last strand to the target. -/
theorem joins_foldLeft {e : tensorObj (BordismPoints.point a) (BordismPoints.point (-a)) ⟶
      SymmetricMonoidalBicategoryData.unit} :
    MooreBordism.Joins (ElbowCells.foldLeft e)
      (0, pointTags.right.toFun 0) (MooreBordism.length (ElbowCells.foldLeft e), 0) := by
  set A := MooreBordism.disjUnion e (MooreBordism.id (BordismPoints.point a))
  have h₂ := ((joins_id (X := BordismPoints.point a) rfl 0 A.length).disjUnion_right e).comp_left
    A.length_nonneg le_rfl (arcs (BordismPoints.DiffeoRep.leftUnitor (BordismPoints.point a)))
  have h₃ := (joins_arcs (BordismPoints.DiffeoRep.leftUnitor (BordismPoints.point a))
    (u := pointTags.right.toFun 0) (Or.inr ⟨0, rfl, rfl⟩)).comp_right le_rfl
      (MooreBordism.length_nonneg _) A
  simp only [zero_add, BordismPoints.DiffeoRep.leftUnitor_toFun, Tagging.desc_right,
    _root_.id] at h₃
  show MooreBordism.Joins (A.comp (arcs _)) _ (A.length + MooreBordism.length (arcs _), 0)
  rw [add_comm]
  exact h₂.trans h₃

/-- The two bordisms which fold three strands as arcs which fold the first with the target. -/
theorem exists_isSweep_folds {e : tensorObj (BordismPoints.point a) (BordismPoints.point (-a)) ⟶
      SymmetricMonoidalBicategoryData.unit}
    {e' : tensorObj (BordismPoints.point (-a)) (BordismPoints.point a) ⟶
      SymmetricMonoidalBicategoryData.unit}
    (he : MooreBordism.IsArcs e) (he' : MooreBordism.IsArcs e') :
    (∃ κ : ElbowCells.foldRight e' ⟶ strandArcs (Or.inl rfl) a ≫ foldHom a foldBand,
        TwoCell.IsSweep κ) ∧
      ∃ κ : BordismPoints.arcsHom (outerSwap a) ≫ ElbowCells.foldLeft e ⟶
          strandArcs (Or.inr rfl) a ≫ foldHom a foldBand.mirror, TwoCell.IsSweep κ := by
  refine ⟨exists_isSweep_fold _ a foldBand rfl (fun u ↦ (one_mul _).symm) _
      (((isArcs_id _).disjUnion he').comp_arcs _ |>.arcs_comp _) ?_,
    exists_isSweep_fold _ a foldBand.mirror rfl (fun u ↦ (neg_one_mul _).symm) _
      (((he.disjUnion (isArcs_id _)).comp_arcs _).arcs_comp _) ?_⟩
  · set A := (MooreBordism.id (BordismPoints.point a)).disjUnion e'
    set R := arcs (BordismPoints.DiffeoRep.rightUnitor (BordismPoints.point a))
    have h₁ := (joins_arcs (BordismPoints.DiffeoRep.associator (BordismPoints.point a)
      (BordismPoints.point (-a)) (BordismPoints.point a))
      (u := pointTags.left.toFun (pointTags.left.toFun 0))
      (Or.inl ⟨_, Or.inl ⟨0, rfl, rfl⟩, rfl⟩)).comp_left
        (MooreBordism.length_nonneg _) le_rfl (A.comp R)
    have h₂ := ((joins_id (X := BordismPoints.point a) rfl 0 A.length).disjUnion_left e').comp_left
      A.length_nonneg le_rfl R
    have h₃ := (joins_arcs (BordismPoints.DiffeoRep.rightUnitor (BordismPoints.point a))
      (u := pointTags.left.toFun 0) (Or.inl ⟨0, rfl, rfl⟩)).comp_right le_rfl
        (MooreBordism.length_nonneg _) A
    simp only [zero_add, BordismPoints.DiffeoRep.rightUnitor_toFun, Tagging.desc_left,
      _root_.id] at h₃
    have h₄ := (h₂.trans h₃).comp_right le_rfl
      (add_nonneg (MooreBordism.length_nonneg _) A.length_nonneg)
      (arcs (BordismPoints.DiffeoRep.associator (BordismPoints.point a)
        (BordismPoints.point (-a)) (BordismPoints.point a)))
    simp only [zero_add, BordismPoints.DiffeoRep.associator_toFun, Tagging.assocMap,
      Tagging.desc_left] at h₄ h₁
    set L := arcs (BordismPoints.DiffeoRep.associator (BordismPoints.point a)
      (BordismPoints.point (-a)) (BordismPoints.point a))
    show MooreBordism.Joins (L.comp (A.comp R)) _ (L.length + (A.length + R.length), 0)
    rw [show L.length + (A.length + R.length) = R.length + A.length + L.length by ring]
    exact h₁.trans h₄
  · set M := ElbowCells.foldLeft e
    have h₁ := (joins_arcs (outerSwap a) (u := pointTags.left.toFun (pointTags.left.toFun 0))
      (Or.inl ⟨_, Or.inl ⟨0, rfl, rfl⟩, rfl⟩)).comp_left (MooreBordism.length_nonneg _) le_rfl M
    have h₂ := (joins_foldLeft (e := e)).comp_right le_rfl (MooreBordism.length_nonneg _)
      (arcs (outerSwap a))
    have hu : (outerSwap a).toFun (pointTags.left.toFun (pointTags.left.toFun 0)) =
        pointTags.right.toFun 0 := by
      simp [Tagging.braidMap, Tagging.assocInvMap, Tagging.desc_left, Tagging.desc_right,
        Tagging.unionMap_right]
    rw [hu] at h₁
    simp only [zero_add] at h₂
    show MooreBordism.Joins ((arcs (outerSwap a)).comp M) _
      ((arcs (outerSwap a)).length + MooreBordism.length M, 0)
    rw [add_comm]
    exact h₁.trans h₂

/-- A sweep before a coherent composite does not matter. -/
theorem isConj_coherentComp_left {X Y : BordismPoints ε} {K L M N : X ⟶ Y}
    [BicategoricalCoherence L M] [TwoCell.IsSweep (⊗𝟙 : L ≅ M).hom] (σ : K ⟶ L) (θ : M ⟶ N)
    [TwoCell.IsSweep σ] : TwoCell.IsConj (σ ⊗≫ θ) θ :=
  (TwoCell.isConj_comp_left σ _).trans (TwoCell.isConj_comp_left _ θ)

/-- A sweep after a coherent composite does not matter. -/
theorem isConj_coherentComp_right {X Y : BordismPoints ε} {K L M N : X ⟶ Y}
    [BicategoricalCoherence L M] [TwoCell.IsSweep (⊗𝟙 : L ≅ M).hom] (θ : K ⟶ L) (τ : M ⟶ N)
    [TwoCell.IsSweep τ] : TwoCell.IsConj (θ ⊗≫ τ) θ :=
  TwoCell.isConj_comp_right θ _

/-- Sweeps around a cell below a strand, whiskered on both sides, do not matter. -/
theorem isConj_below_congr {X P Q W Z : BordismPoints ε} {K L K' L' : P ⟶ Q} {η : K ⟶ L}
    {η' : K' ⟶ L'} (h : TwoCell.IsConj η η') {A B : tensorObj X P ⟶ tensorObj X Q}
    (σ : A ⟶ tensorHom (𝟙 X) K) (τ : tensorHom (𝟙 X) L ⟶ B) [TwoCell.IsSweep σ]
    [TwoCell.IsSweep τ] (u : W ⟶ tensorObj X P) (v : tensorObj X Q ⟶ Z) :
    TwoCell.IsConj (u ◁ (σ ≫ tensorHom₂ (𝟙 (𝟙 X)) η ≫ τ) ▷ v)
      (u ◁ BordismPoints.sumHom₂ (𝟙 (𝟙 X)) η' ▷ v) :=
  (((TwoCell.isConj_sweep_comp σ _ τ).trans
    ((TwoCell.IsConj.refl (𝟙 (𝟙 X))).sumHom₂ h)).whiskerRight v).whiskerLeft u

/-- A sweep of a composite, followed by a sweep of the result with one more bordism. -/
theorem exists_isSweep_regroup {P Q R S T : BordismPoints ε} {f : P ⟶ Q} {g : Q ⟶ R} {h : R ⟶ S}
    {r : P ⟶ S} {k : S ⟶ T} {M : P ⟶ T} (κ : f ≫ g ≫ h ⟶ r) (hκ : TwoCell.IsSweep κ)
    (κ' : r ≫ k ⟶ M) (hκ' : TwoCell.IsSweep κ') :
    ∃ μ : f ≫ g ≫ h ≫ k ⟶ M, TwoCell.IsSweep μ :=
  ⟨(f ◁ (α_ g h k).inv ≫ (α_ f (g ≫ h) k).inv ≫ κ ▷ k) ≫ κ', inferInstance⟩

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 1000000 in
-- The flips are long pastings, each of whose parts has to be seen to be a sweep.
/-- The two cusp flips at a point. -/
theorem cuspFlip_eq (hb : b = -a) {e : tensorObj (BordismPoints.point a) (BordismPoints.point b) ⟶
      SymmetricMonoidalBicategoryData.unit}
    {c : SymmetricMonoidalBicategoryData.unit ⟶
      tensorObj (BordismPoints.point a) (BordismPoints.point b)}
    {e' : tensorObj (BordismPoints.point b) (BordismPoints.point a) ⟶
      SymmetricMonoidalBicategoryData.unit}
    {c' : SymmetricMonoidalBicategoryData.unit ⟶
      tensorObj (BordismPoints.point b) (BordismPoints.point a)}
    (d : ElbowCells (BordismPoints.point a) (BordismPoints.point b) e c e' c')
    (hs : IsSaddle a hb d.saddle) (hs' : IsTurn d.saddle d.saddle') (he : MooreBordism.IsArcs e)
    (he' : MooreBordism.IsArcs e') [TwoCell.IsSweep d.cuspFst.hom] [TwoCell.IsSweep d.cuspFst.inv]
    [TwoCell.IsSweep d.cuspFst'.hom] [TwoCell.IsSweep d.cuspFst'.inv] :
    d.flipCuspSaddle = d.flipSaddleCusp ∧ d.flipCuspSaddleRev = d.flipSaddleCuspRev := by
  subst hb
  obtain ⟨hR, hL⟩ := exists_isSweep_folds he he'
  obtain ⟨⟨κ₁, hκ₁⟩, κ₂, hκ₂⟩ := exists_isSweep_outerSwap a
  obtain ⟨κ₃, hκ₃⟩ := hL
  have hκ₄ : TwoCell.IsSweep (K := _) (K' := strandArcs (ρ := 1) (Or.inl rfl) a) κ₂ := hκ₂
  have hMR : MooreBordism.IsArcs (ElbowCells.foldRight e') :=
    ((isArcs_id _).disjUnion he').comp_arcs _ |>.arcs_comp _
  have hML : MooreBordism.IsArcs (ElbowCells.foldLeft e) :=
    (he.disjUnion (isArcs_id _)).comp_arcs _
  have hZ : ∃ κ : BordismPoints.braidingArcs
          ((BordismPoints.point a).disjUnion (BordismPoints.point (-a))) (BordismPoints.point a) ≫
        BordismPoints.sumHom (𝟙 (BordismPoints.point a))
          (BordismPoints.braidingArcs (BordismPoints.point a) (BordismPoints.point (-a))) ≫
        BordismPoints.arcsHom (BordismPoints.DiffeoRep.associator (BordismPoints.point a)
          (BordismPoints.point (-a)) (BordismPoints.point a)).symm ≫ ElbowCells.foldLeft e ⟶
        strandArcs (ρ := -1) (Or.inr rfl) a ≫ foldHom a foldBand.mirror, TwoCell.IsSweep κ :=
    exists_isSweep_regroup κ₁ hκ₁ κ₃ hκ₃
  obtain ⟨q₁, q₂⟩ := isConj_saddleFolds_mirror a hZ
  obtain ⟨p₁, p₂⟩ := isConj_saddleFolds a hR
  obtain ⟨r₁, r₂⟩ := isConj_mergeFold (isLineEnd_triple a) (isLineEnd_point_cubic a)
  have s₁ := hs.1.trans (isConj_saddlePair_two a).1.symm
  have s₂ := hs.2.trans (isConj_saddlePair_two a).2.symm
  have hZ' := TwoCell.isSweep_id (K := BordismPoints.braidingArcs
      ((BordismPoints.point a).disjUnion (BordismPoints.point (-a))) (BordismPoints.point a) ≫
    BordismPoints.sumHom (𝟙 (BordismPoints.point a))
      (BordismPoints.braidingArcs (BordismPoints.point a) (BordismPoints.point (-a))) ≫
    BordismPoints.arcsHom (BordismPoints.DiffeoRep.associator (BordismPoints.point a)
      (BordismPoints.point (-a)) (BordismPoints.point a)).symm ≫ ElbowCells.foldLeft e)
  have hR' := TwoCell.isSweep_id (K := ElbowCells.foldRight e')
  constructor
  · refine TwoCell.IsConj.eq ?_ hML hMR
    refine (((TwoCell.isConj_comp_left _ _).trans ((isConj_coherentComp_left _ _).trans
      ((isConj_coherentComp_left _ _).trans ((isConj_coherentComp_right _ _).trans
        ((TwoCell.isConj_sweep_comp _ _ _).whiskerRight _))))).trans
          ((isConj_beside s₁ (𝟙 _) hR').trans p₁)).trans ?_
    refine ((r₁.whiskerLeft _).trans
      (@TwoCell.isConj_whiskerLeft_of_isSweep _ _ _ _ _ _ _ _ _ _ κ₂ hκ₄).symm).trans ?_
    refine ((TwoCell.isConj_assoc' _ _ _).trans ((q₁.symm.trans
      (isConj_beside s₂.symm (𝟙 _) hZ')).whiskerLeft _)).trans ?_
    have h : TwoCell.IsConj d.flipSaddleCusp _ :=
      (TwoCell.isConj_comp_left _ _).trans ((isConj_coherentComp_left _ _).trans
        ((isConj_coherentComp_right _ _).trans (isConj_below_congr hs'.2 _ _ _ _)))
    exact (h.trans (isConj_below d.saddle.inv _ _ _)).symm
  · refine TwoCell.IsConj.eq ?_ hMR hML
    have h : TwoCell.IsConj d.flipCuspSaddleRev _ :=
      (TwoCell.isConj_comp_left _ _).trans ((isConj_coherentComp_left _ _).trans
        ((isConj_coherentComp_left _ _).trans ((isConj_coherentComp_right _ _).trans
          (isConj_below_congr hs'.1 _ _ _ _))))
    refine (h.trans (isConj_below d.saddle.hom _ _ _)).trans ?_
    refine (((isConj_beside s₁ (𝟙 _) hZ').trans q₂).whiskerLeft _).trans
      ((TwoCell.isConj_assoc' _ _ _).symm.trans ?_)
    refine ((@TwoCell.isConj_whiskerLeft_of_isSweep _ _ _ _ _ _ _ _ _ _ κ₂ hκ₄).trans
      (r₂.symm.whiskerLeft _)).trans ?_
    refine ((p₂.symm.trans (isConj_beside s₂.symm (𝟙 _) hR'))).trans ?_
    exact ((TwoCell.isConj_comp_left _ _).trans ((isConj_coherentComp_right _ _).trans
      ((TwoCell.isConj_sweep_comp _ _ _).whiskerRight _))).symm

end Canon.Bord2

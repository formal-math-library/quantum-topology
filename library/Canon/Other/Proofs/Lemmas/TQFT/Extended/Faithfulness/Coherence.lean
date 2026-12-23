import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.UnitInvolution
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.CircleSentences
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.MovesRobust
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.RobustCongruence
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.SwallowtailRobust
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.BraidMove
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.CoevSquare
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.EvSquare
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.MatchesBraidings
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.Syllepsis
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.SentenceReading
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Zigzags.First
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.CircleWords
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.CuspSentences

/-!
# Pastings of cusps between powers of the circle are shuffles

Read as paths of elbows and exchanges, the cusps match the moves that straighten zigzags. When
they satisfy the swallowtail, the moves with elbows are robust and the cells of the braidings are
matched, so the value of every paragraph of cusps is matched by a robust cell, and one between
powers of the circle is a shuffle.

## Main definitions

* `Bord2.Oriented.elbowReading`: the reading of the elbows in an interpretation of the cusps.

## Main results

* `Bord2.Oriented.matchesBraidings_elbowReading`: the cells of the braidings are matched.
* `Bord2.Oriented.exists_isShuffle_eval₂`.
* `Bord2.Oriented.exists_isShuffle_of_isPastingOf`: in the presented bicategory, pastings of
  cusps between powers of the circle are shuffles.
-/

namespace Canon.Bord2.Oriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory
  SymmetricMonoidalComputad SymmetricMonoidalPresentation

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  (J : (restrictComputad cusps).Interpretation M)

/-- The value of the evaluation. -/
abbrev evValue : tensorObj (J.obj Point.plus) (J.obj Point.minus) ⟶ unit := J.hom Elbow.ev

/-- The value of the coevaluation. -/
abbrev coevValue : unit ⟶ tensorObj (J.obj Point.plus) (J.obj Point.minus) := J.hom Elbow.coev

/-- The paths and squares of an elbow. -/
@[reducible]
def elbowPathReading : ∀ {a b : Word Point} (h : Elbow a b),
    PathReading J.obj (ElbowLayer Point.plus Point.minus)
      (ElbowLayer.eval J.obj (evValue J) (coevValue J)) a b (J.hom h)
  | _, _, .ev => PathReading.ev J.obj (evValue J) (coevValue J)
  | _, _, .coev => PathReading.coev J.obj (evValue J) (coevValue J)

/-- Elbows are read as layers and braidings as exchanges. -/
@[reducible]
def elbowReading : LayerReading J.obj J.hom (ElbowLayer Point.plus Point.minus)
    (ElbowLayer.eval J.obj (evValue J) (coevValue J)) :=
  .ofGenerators (fun h => (elbowPathReading J h).path) (fun h => (elbowPathReading J h).square)

/-- The reading of the zigzag of the positive point. -/
theorem pathReading_zigzagPlus : (elbowReading J).pathReading zigzagPlus =
    PathReading.zigzagFstReading J.obj (evValue J) (coevValue J) := by
  rfl

/-- The reading of the zigzag of the negative point. -/
theorem pathReading_zigzagMinus : (elbowReading J).pathReading zigzagMinus =
    PathReading.zigzagSndReading J.obj (evValue J) (coevValue J) := by
  rfl

/-- An interpretation of the cusps, as a model of the presentation without relations on them. -/
abbrev cuspModel : (restrictComputad cusps).freePresentation.Model M := ⟨J, fun h => h.elim⟩

variable {J}
  {φ' : zigzagFst (evValue J) (coevValue J ≫ braiding (J.obj Point.plus) (J.obj Point.minus)) ≅
    𝟙 (J.obj Point.plus)}
  {φ : zigzagSnd (evValue J) (coevValue J ≫ braiding (J.obj Point.plus) (J.obj Point.minus)) ≅
    𝟙 (J.obj Point.minus)}
  (hR : ∀ {L L' : List Point} {p q : Layers (ElbowLayer Point.plus Point.minus) L L'}
    (m : ElbowMove Point.plus Point.minus p q),
      PairNormal.IsRobust φ (m.eval (ElbowIsos.ofCusps φ' φ)))

include hR in
/-- A cusp of the positive point matches a robust cell. -/
theorem isMatched_plusCusp :
    (elbowReading J).IsMatched (fun {_ _ _ _} m => PairNormal.IsRobust φ m)
      (f := zigzagPlus) (g := .id plusWord) φ' :=
  (elbowReading J).isMatched_of_pathReading (pathReading_zigzagPlus J)
    rfl fun l =>
      ⟨(ElbowMove.zigzagFst (a := Point.plus) (b := Point.minus) l).eval (ElbowIsos.ofCusps φ' φ),
        hR _, PathReading.isNatural_zigzagFst φ' φ l⟩

include hR in
/-- A cusp of the negative point matches a robust cell. -/
theorem isMatched_minusCusp :
    (elbowReading J).IsMatched (fun {_ _ _ _} m => PairNormal.IsRobust φ m)
      (f := zigzagMinus) (g := .id minusWord) φ :=
  (elbowReading J).isMatched_of_pathReading (pathReading_zigzagMinus J)
    rfl fun l =>
      ⟨(ElbowMove.zigzagSnd (a := Point.plus) (b := Point.minus) l).eval (ElbowIsos.ofCusps φ' φ),
        hR _, PathReading.isNatural_zigzagSnd φ' φ l⟩

include hR in
/-- Sentences of elbows slide when the moves with elbows are robust. -/
theorem isSlidingReading_elbowReading (H : GaugeCoherent J.obj (coevValue J)) :
    LayerReading.IsSlidingReading (I := cuspModel J) (elbowReading J)
      (fun {_ _ _ _} m => PairNormal.IsRobust φ m) :=
  LayerReading.isSlidingReading_ofGenerators (I := cuspModel J)
    (PairNormal.isLayerCongruence_isRobust H (fun h => Point.noConfusion h))
    (fun x y _ _ f => hR (.ofMove (Move.slide x y f))) fun g =>
      match g with
        | .ev => fun q => PathReading.mem_exchange_ev
            (PairNormal.isLayerCongruence_isRobust H (fun h => Point.noConfusion h))
            (ElbowIsos.ofCusps φ' φ) (fun f => hR (.natEv f)) q
        | .coev => fun q => PathReading.mem_exchange_coev
            (PairNormal.isLayerCongruence_isRobust H (fun h => Point.noConfusion h))
            (ElbowIsos.ofCusps φ' φ) (fun f => hR (.natCoev f)) q

include hR in
/-- The square of the braiding at a point and an elbow matches the slide of the point. -/
theorem isMatched_braidingNat_elbow (H : GaugeCoherent J.obj (coevValue J)) :
    ∀ {a b : Word Point} (f : Elbow a b) (z : Point),
      (elbowReading J).IsMatched (fun {_ _ _ _} m => PairNormal.IsRobust φ m)
        (f := .comp (.tensor (.id (.of z)) (.of f)) (.braiding (.of z) b))
        (g := .comp (.braiding (.of z) a) (.tensor (.of f) (.id (.of z))))
        (braidingNat (𝟙 (J.obj z)) (J.hom f))
  | _, _, .ev, z => (elbowReading J).isMatched_of_pathReading rfl rfl fun l =>
      PathReading.exists_matches_braidingNat_ev
        (PairNormal.isLayerCongruence_isRobust H (fun h => Point.noConfusion h))
        (fun x L => hR (.slideEv x L)) z l
  | _, _, .coev, z => (elbowReading J).isMatched_of_pathReading rfl rfl fun l =>
      PathReading.exists_matches_braidingNat_coev (fun x L => hR (.slideCoev x L)) z l

include hR in
/-- The cells of the braidings of points are matched by robust cells. -/
theorem matchesBraidings_elbowReading (H : GaugeCoherent J.obj (coevValue J)) :
    (elbowReading J).MatchesBraidings (fun {_ _ _ _} m => PairNormal.IsRobust φ m) :=
  have h := PairNormal.isLayerCongruence_isRobust (φ := φ) H (fun h => Point.noConfusion h)
  have hs := isSlidingReading_elbowReading hR H
  have hσ := LayerReading.isMatchedClass_syllepsis (I := cuspModel J) (hR := hs)
    (fun x y l => hR (.ofMove (Move.involution x y l)))
  LayerReading.matchesBraidings_ofGenerators (I := cuspModel J) (hR := hs) (hσ := hσ)
    (fun {a b} f z =>
      have : LayerReading.IsMatchedClass (I := cuspModel J) (elbowReading J)
          (fun {_ _ _ _} m => PairNormal.IsRobust φ m)
          (braidingNat (𝟙 (ClassWords.mk (.of z) : ModelWords (cuspModel J)))
            (Sentence.of f : (ClassWords.mk a : ModelWords (cuspModel J)) ⟶
              ClassWords.mk b)).hom :=
        ⟨⟨_, isMatched_braidingNat_elbow hR H f z, rfl⟩⟩
      LayerReading.isMatchedClass_braidingNat_idRight (R := elbowReading J) (hR := hs) (hσ := hσ)
        (Sentence.of f : (ClassWords.mk a : ModelWords (cuspModel J)) ⟶ ClassWords.mk b) _)
    fun x y z => ⟨⟨_, LayerReading.isMatched_braidingNat_braiding_letters h
      (fun x y z L => hR (.ofMove (Move.braid x y z L))) x y z, rfl⟩⟩

omit hR in
/-- When the cusps of an interpretation are inverse isomorphisms satisfying the swallowtail, a
paragraph of cusps between powers of the circle has a shuffle as value. -/
theorem exists_isShuffle_eval₂
    (hsw : (zigzagCoevIso (evValue J) (coevValue J ≫
          braiding (J.obj Point.plus) (J.obj Point.minus))).hom ≫
        (coevValue J ≫ braiding (J.obj Point.plus) (J.obj Point.minus)) ◁
          tensorHom₂ φ.hom (𝟙 (𝟙 (J.obj Point.plus))) =
      (coevValue J ≫ braiding (J.obj Point.plus) (J.obj Point.minus)) ◁
        tensorHom₂ (𝟙 (𝟙 (J.obj Point.minus))) φ'.hom)
    (hplus : J.hom₂ ⟨Cell.cuspPlusDeath, .plusDeath⟩ = φ'.hom)
    (hplus' : J.hom₂ ⟨Cell.cuspPlusBirth, .plusBirth⟩ = φ'.inv)
    (hminus : J.hom₂ ⟨Cell.cuspMinusDeath, .minusDeath⟩ = φ.hom)
    (hminus' : J.hom₂ ⟨Cell.cuspMinusBirth, .minusBirth⟩ = φ.inv)
    {n k : ℕ} (π : (restrictComputad cusps).Paragraph
      (powSentence (.comp coevSentence evSentence) n)
      (powSentence (.comp coevSentence evSentence) k)) :
    ∃ (_ : n = k) (σ : endoPow (coevValue J ≫ evValue J) n ≅
        endoPow (coevValue J ≫ evValue J) n),
      IsShuffle (coevValue J ≫ evValue J) σ ∧ HEq (J.eval₂ π) σ.hom := by
  have H : GaugeCoherent J.obj (coevValue J) := gaugeCoherent _
  have hR : ∀ {L L' : List Point} {p q : Layers (ElbowLayer Point.plus Point.minus) L L'}
      (m : ElbowMove Point.plus Point.minus p q),
        PairNormal.IsRobust φ (m.eval (ElbowIsos.ofCusps φ' φ)) := fun m =>
    PairNormal.isRobust_of_swallowtail H (fun h => Point.noConfusion h) hsw m
  have hB := matchesBraidings_elbowReading hR H
  have hab : Point.plus ≠ Point.minus := nofun
  have h := PairNormal.isLayerCongruence_isRobust (φ := φ) H hab
  have hs : ∀ {x y : Word Point} (f : Sentence Elbow x y),
      (elbowReading J).Slides (fun {_ _ _ _} m => PairNormal.IsRobust φ m) f := fun f =>
    (isSlidingReading_elbowReading hR H).slides f
  obtain ⟨θ, hθ, hm⟩ := LayerReading.exists_isMatched_eval₂ h hs hB (fun η => by
    obtain ⟨η, hη⟩ := η
    cases hη with
    | plusDeath => exact ⟨φ', hplus.symm, isMatched_plusCusp hR⟩
    | plusBirth => exact ⟨φ'.symm, hplus'.symm, (isMatched_plusCusp hR).symm h⟩
    | minusDeath => exact ⟨φ, hminus.symm, isMatched_minusCusp hR⟩
    | minusBirth => exact ⟨φ.symm, hminus'.symm, (isMatched_minusCusp hR).symm h⟩) π
  obtain ⟨m, hPm, hl⟩ := hm []
  obtain ⟨rfl, σ, hσ, e⟩ := LayerReading.exists_isShuffle_of_compatible (elbowReading J) rfl H
    hPm.compatible hl
  refine ⟨rfl, σ, hσ, ?_⟩
  rw [← hθ, e]
  simp
  rfl

section Presented

/-- The cusps of the presented bicategory, as an interpretation. -/
abbrev presentedCusps : (restrictComputad cusps).Interpretation presentation.Free :=
  Free.restrictInterpretation (Free.universalModel (P := presentation))

/-- The cusp of the positive point in the presented bicategory. -/
def presentedPlusCusp : zigzagFst (evValue presentedCusps)
    (coevValue presentedCusps ≫ braiding (presentedCusps.obj Point.plus)
      (presentedCusps.obj Point.minus)) ≅ 𝟙 (presentedCusps.obj Point.plus) where
  hom := presentedCusps.hom₂ ⟨Cell.cuspPlusDeath, .plusDeath⟩
  inv := presentedCusps.hom₂ ⟨Cell.cuspPlusBirth, .plusBirth⟩
  hom_inv_id :=
    (CellData.isCoherent_ofModel (Free.universalModel (P := presentation))).cuspPlus_hom_inv
  inv_hom_id :=
    (CellData.isCoherent_ofModel (Free.universalModel (P := presentation))).cuspPlus_inv_hom

/-- The cusp of the negative point in the presented bicategory. -/
def presentedMinusCusp : zigzagSnd (evValue presentedCusps)
    (coevValue presentedCusps ≫ braiding (presentedCusps.obj Point.plus)
      (presentedCusps.obj Point.minus)) ≅ 𝟙 (presentedCusps.obj Point.minus) where
  hom := presentedCusps.hom₂ ⟨Cell.cuspMinusDeath, .minusDeath⟩
  inv := presentedCusps.hom₂ ⟨Cell.cuspMinusBirth, .minusBirth⟩
  hom_inv_id :=
    (CellData.isCoherent_ofModel (Free.universalModel (P := presentation))).cuspMinus_hom_inv
  inv_hom_id :=
    (CellData.isCoherent_ofModel (Free.universalModel (P := presentation))).cuspMinus_inv_hom

/-- A cell from one zigzag to the other straightened by the swallowtail is their comparison. -/
theorem zigzagCoevIso_hom_of_swallowtail {M : Type u} [Bicategory.{w, v} M]
    [SymmetricMonoidalBicategory M] {x y : M} {e : tensorObj x y ⟶ unit}
    {c : unit ⟶ tensorObj y x} (p : zigzagFst e c ≅ 𝟙 x) (q : zigzagSnd e c ≅ 𝟙 y)
    (h : (ρ_ c).inv ≫ c ◁ ((tensorId y x).inv ≫ tensorHom₂ (𝟙 (𝟙 y)) p.inv) ≫
      (zigzagCoevIso e c).hom ≫
        c ◁ (tensorHom₂ q.hom (𝟙 (𝟙 x)) ≫ (tensorId y x).hom) ≫ (ρ_ c).hom = 𝟙 c) :
    (zigzagCoevIso e c).hom ≫ c ◁ tensorHom₂ q.hom (𝟙 (𝟙 x)) =
      c ◁ tensorHom₂ (𝟙 (𝟙 y)) p.hom := by
  simp only [Bicategory.whiskerLeft_comp, Category.assoc] at h
  rw [Iso.inv_comp_eq, Category.comp_id] at h
  have e₁ : c ◁ tensorHom₂ (𝟙 (𝟙 y)) p.inv ≫ (zigzagCoevIso e c).hom ≫
      c ◁ tensorHom₂ q.hom (𝟙 (𝟙 x)) = 𝟙 _ := by
    rw [← cancel_epi (c ◁ (tensorId y x).inv), ← cancel_mono (c ◁ (tensorId y x).hom),
      ← cancel_mono (ρ_ c).hom]
    simp only [Category.assoc, Category.comp_id]
    rw [h, whiskerLeft_inv_hom_assoc]
  have e₂ : c ◁ tensorHom₂ (𝟙 (𝟙 y)) p.hom ≫ c ◁ tensorHom₂ (𝟙 (𝟙 y)) p.inv = 𝟙 _ := by
    rw [← Bicategory.whiskerLeft_comp, ← HomFunctor.tensorHom₂_comp, p.hom_inv_id,
      Category.comp_id, HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id]
  have := congrArg (c ◁ tensorHom₂ (𝟙 (𝟙 y)) p.hom ≫ ·) e₁
  simp only [reassoc_of% e₂, Category.comp_id] at this
  exact this

/-- Pastings of cusps between powers of the presented circle are shuffles. -/
theorem exists_isShuffle_of_isPastingOf
    {a b : ℕ} (θ : endoPow presentedCircle a ⟶ endoPow presentedCircle b)
    (h : Free.IsPastingOf cusps θ) :
    ∃ (e : a = b) (σ : endoPow presentedCircle a ≅ endoPow presentedCircle a),
      IsShuffle presentedCircle σ ∧
        θ = σ.hom ≫ eqToHom (congrArg (endoPow presentedCircle) e) := by
  obtain ⟨π, rfl⟩ := h.exists_paragraph
  have hpow : ∀ m : ℕ, endoPow presentedCircle m =
      powSentence (.comp coevSentence evSentence) m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg (Sentence.comp · (.comp coevSentence evSentence)) ih
  have hnf : ∀ m : ℕ, normalise (P := presentation) (endoPow presentedCircle m) =
      endoPow presentedCircle m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg (Sentence.comp · (.comp coevSentence evSentence)) ih
  have cast_paragraph : ∀ {f f' g g' : Sentence Elbow .unit .unit} (_ : f = f') (_ : g = g')
      (Q : (restrictComputad cusps).Paragraph f g), ∃ Q' : (restrictComputad cusps).Paragraph f' g',
        HEq (presentedCusps.eval₂ Q') (presentedCusps.eval₂ Q) := by
    intro f f' g g' e e' Q
    subst e e'
    exact ⟨Q, .rfl⟩
  obtain ⟨π', hπ⟩ := cast_paragraph (hpow a) (hpow b) π
  obtain ⟨rfl, σ, hσ, hσπ⟩ := exists_isShuffle_eval₂ (φ' := presentedPlusCusp)
    (φ := presentedMinusCusp) (zigzagCoevIso_hom_of_swallowtail _ _
      (CellData.isCoherent_ofModel (Free.universalModel (P := presentation))).swallowtail)
    rfl rfl rfl rfl π'
  refine ⟨rfl, σ, hσ, ?_⟩
  rw [eqToHom_refl, Category.comp_id]
  exact eq_of_heq (((Free.eval₂_universalModel_heq (v := .unit) (w := .unit) (includeParagraph π)
    (hnf a) (hnf a)).symm.trans (heq_of_eq (Free.eval₂_includeParagraph
      (Free.universalModel (P := presentation)) π))).trans (hπ.symm.trans hσπ))

end Presented

end Canon.Bord2.Oriented

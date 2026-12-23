import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.CircleSentences
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.CircleAlgebra
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.Orientation.Cells
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.Orientation.Straighten

/-!
# Pastings between powers of the unoriented circle are signed shuffles

A pasting of cusps and symmetry cells between powers of the circle lifts along the orientation of
its source in which every circle has the positive point first. The circles of its target then
differ from those by turning their elbows, which is the involution of the circle. So, when the
pastings of oriented cusps between powers of the circle are shuffles, this one is a shuffle
followed by the involution on some of the factors.

## Main definitions

* `Bord2.Unoriented.IsTwistProduct`: the involution on some factors of a power of the circle.

## Main results

* `Bord2.Unoriented.exists_twistProduct_of_orients`: the product of involutions depends only on
  the orientation reached.
* `Bord2.Unoriented.exists_isShuffle_twistProduct`: such pastings are signed shuffles.
-/

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory
  SymmetricMonoidalComputad SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free

open Oriented (Point plusWord minusWord)

/-- The involution of the circle on some of the factors of a power. -/
inductive IsTwistProduct : ∀ {n : ℕ}, (endoPow circle n ⟶ endoPow circle n) → Prop
  /-- No factors. -/
  | zero : IsTwistProduct (n := 0) (𝟙 (endoPow circle 0))
  /-- A further factor left as it is. -/
  | keep {n : ℕ} {τ : endoPow circle n ⟶ endoPow circle n} (h : IsTwistProduct τ) :
      IsTwistProduct (n := n + 1) (τ ▷ circle)
  /-- A further factor turned. -/
  | twist {n : ℕ} {τ : endoPow circle n ⟶ endoPow circle n} (h : IsTwistProduct τ) :
      IsTwistProduct (n := n + 1) (τ ▷ circle ≫ endoPow circle n ◁ circleTwist)

/-- A product of involutions is an involution. -/
theorem IsTwistProduct.comp_self {n : ℕ} {τ : endoPow circle n ⟶ endoPow circle n}
    (h : IsTwistProduct τ) : τ ≫ τ = 𝟙 (endoPow circle n) := by
  induction h with
  | zero => exact Category.comp_id _
  | keep _ ih =>
    exact (comp_whiskerRight _ _ _).symm.trans
      ((congrArg (fun θ => θ ▷ circle) ih).trans (id_whiskerRight _ _))
  | @twist n τ _ ih =>
    change (τ ▷ circle ≫ endoPow circle n ◁ circleTwist) ≫
      τ ▷ circle ≫ endoPow circle n ◁ circleTwist = 𝟙 (endoPow circle n ≫ circle)
    rw [Category.assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc, ih, id_whiskerRight,
      Category.id_comp, ← Bicategory.whiskerLeft_comp, circleTwist_circleTwist,
      Bicategory.whiskerLeft_id]

/-- Twisting both legs of a loop and then untwisting them by the syllepsis. -/
theorem turn_circle {B : Type*} [Bicategory B] {x y : B} {c : x ⟶ y} {e : y ⟶ x} {b : y ⟶ y}
    (t : e ≅ b ≫ e) (s : c ≅ c ≫ b) {r : b ≫ b ≫ e ⟶ e}
    (hr : b ◁ t.hom ≫ r = t.inv) :
    (s.hom ▷ e ≫ (c ≫ b) ◁ t.hom) ≫ (α_ c b (b ≫ e)).hom ≫ c ◁ r =
      (whiskerLeftIso c t ≪≫ (α_ c b e).symm ≪≫ whiskerRightIso s.symm e).inv := by
  calc _ = 𝟙 _ ⊗≫ s.hom ▷ e ⊗≫ c ◁ (b ◁ t.hom ≫ r) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [hr]; simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
        whiskerRightIso_inv]; bicategory

/-- Isomorphisms of factors, composed factor by factor. -/
theorem whisker_comp_heq {M : Type*} [Bicategory M] {x y z : M} {A B P E : x ⟶ y}
    {K L R C : y ⟶ z} {κ : A ⟶ B} {r : B ⟶ P} {τ : E ⟶ E} {k : K ⟶ L} {l : L ⟶ R} {u : C ⟶ C}
    (hA : A = E) (hP : P = E) (hK : K = C) (hR : R = C) (h : HEq (κ ≫ r) τ)
    (hu : HEq (k ≫ l) u) :
    HEq ((κ ▷ K ≫ B ◁ k) ≫ r ▷ L ≫ P ◁ l) (τ ▷ C ≫ E ◁ u) := by
  subst hA hP hK hR
  cases h; cases hu
  exact heq_of_eq (by
    rw [Category.assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc,
      ← Bicategory.whiskerLeft_comp])

/-- The circle as an oriented sentence with the positive point first. -/
abbrev straightCircle : Sentence Oriented.Elbow .unit .unit :=
  .comp Oriented.coevSentence Oriented.evSentence

/-- The oriented circle with the negative point first is the involution away from the straight
one. -/
theorem exists_turnedCircle :
    ∃ ρ : orientedCusps.Paragraph (.comp Oriented.coevTurned
        (.comp (.braiding minusWord plusWord) Oriented.evSentence)) straightCircle,
      (coevTurn.hom ▷ evHom ≫ (coevHom ≫ braiding point point) ◁ evTurn.hom) ≫
          orientedReading.eval₂ ρ = circleTwist := by
  refine ⟨.comp (.cohInv (Coherence.compAssoc (G := orientedCusps) Oriented.coevSentence
      (.braiding plusWord minusWord) (.comp (.braiding minusWord plusWord) Oriented.evSentence)))
    (Paragraph.whiskerLeft (G := orientedCusps) Oriented.coevSentence
      (.comp (.coh (Coherence.compAssoc (G := orientedCusps) (.braiding plusWord minusWord)
          (.braiding minusWord plusWord) Oriented.evSentence))
        (.comp (Paragraph.whiskerRight (G := orientedCusps)
          (.cohInv (Coherence.syllepsis (G := orientedCusps) plusWord minusWord))
            Oriented.evSentence)
          (.coh (Coherence.idComp (G := orientedCusps) Oriented.evSentence))))), ?_⟩
  let i : circle ≅ circle :=
    whiskerLeftIso coevHom evTurn ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso coevTurn.symm evHom
  have hi : i.inv = i.hom := by
    rw [← cancel_epi i.hom, i.hom_inv_id]
    exact circleTwist_circleTwist.symm
  exact (turn_circle evTurn coevTurn
    (((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)).trans
      (comp_hom_eq turn_twice.1).symm)).trans hi

/-- The universal model gives a power of the circle its own value. -/
theorem evalHom_endoPow : ∀ n : ℕ, (Free.universalModel (P := presentation)).evalHom
    (endoPow circle n) = endoPow circle n
  | 0 => rfl
  | n + 1 => congrArg (· ≫ circle) (evalHom_endoPow n)

/-- An orientation of a power of the circle, straightened, differs from the straight one by a
product of involutions. -/
theorem exists_straighten_circles : ∀ (k : ℕ) {g' : Sentence SignedElbow .unit .unit},
    Orients (endoPow circle k) g' →
    ∃ (τ : endoPow circle k ⟶ endoPow circle k)
      (ρ : orientedCusps.Paragraph (g'.substitute straightenElbow) (powSentence straightCircle k)),
      IsTwistProduct τ ∧
        HEq ((substituteIso (hom' := readElbow) straightenElbow straightenElbowIso g').hom ≫
          orientedReading.eval₂ ρ) τ
  | 0, g', h => by
    change Orients (.id .unit) g' at h
    obtain ⟨_, hu, e⟩ := h.form
    cases e
    exact ⟨_, Paragraph.id (G := orientedCusps) _, .zero, heq_of_eq (Category.comp_id _)⟩
  | k + 1, g', h => by
    change Orients (.comp (endoPow circle k) (.comp coevSentence evSentence)) g' at h
    obtain ⟨_, g'', _, h₁, h₂, rfl⟩ := h.form
    obtain ⟨_, _, _, hc, he, rfl⟩ := h₂.form
    cases h₁.ends.2
    cases hc with | @coev p q hpq => ?_
    cases he with | ev hpq' => ?_
    obtain ⟨τ, ρ, hτ, hρ⟩ := exists_straighten_circles k h₁
    have hA : forgetSigns.evalHom g'' = endoPow circle k :=
      ((eq_of_heq h₁.evalHom_heq).symm.trans (evalHom_endoPow k))
    have hP : orientedReading.evalHom (powSentence straightCircle k) = endoPow circle k :=
      eval_powSentence (obj := fun _ => point) readElbow straightCircle k
    cases p <;> cases q
    · exact absurd rfl hpq
    · refine ⟨τ ▷ circle, .comp (Paragraph.whiskerRight (G := orientedCusps) ρ _)
        (Paragraph.whiskerLeft (G := orientedCusps) _
          (Paragraph.id (G := orientedCusps) straightCircle)), hτ.keep, ?_⟩
      refine HEq.trans (whisker_comp_heq hA hP rfl rfl hρ (u := 𝟙 circle) ?_) ?_
      · exact heq_of_eq ((Category.comp_id _).trans ((congrArg₂ (· ≫ ·) (id_whiskerRight _ _)
          (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _)))
      · exact heq_of_eq (by rw [Bicategory.whiskerLeft_id, Category.comp_id])
    · obtain ⟨ρ', hρ'⟩ := exists_turnedCircle
      refine ⟨τ ▷ circle ≫ endoPow circle k ◁ circleTwist,
        .comp (Paragraph.whiskerRight (G := orientedCusps) ρ _)
          (Paragraph.whiskerLeft (G := orientedCusps) _ ρ'), hτ.twist, ?_⟩
      exact whisker_comp_heq hA hP rfl rfl hρ (heq_of_eq hρ')
    · exact absurd rfl hpq

/-- A power of the circle is normalised. -/
theorem normalise_endoPow : ∀ n : ℕ,
    normalise (P := presentation) (endoPow circle n) = endoPow circle n
  | 0 => rfl
  | n + 1 => congrArg (Sentence.comp · (.comp coevSentence evSentence)) (normalise_endoPow n)

/-- The circle with the positive point first. -/
abbrev signedCircle : Sentence SignedElbow .unit .unit :=
  .comp (.of (.coev (p := .plus) (q := .minus) nofun))
    (.of (.ev (p := .plus) (q := .minus) nofun))

/-- The powers of the signed circle orient those of the circle and straighten to those of the
straight circle by identities. -/
theorem straighten_powSentence : ∀ n : ℕ,
    Orients (endoPow circle n) (powSentence signedCircle n) ∧
      (powSentence signedCircle n).substitute straightenElbow = powSentence straightCircle n ∧
      HEq (substituteIso (hom' := readElbow) straightenElbow straightenElbowIso
        (powSentence signedCircle n)).hom (𝟙 (endoPow circle n))
  | 0 => ⟨.id .unit, rfl, .rfl⟩
  | n + 1 => by
    obtain ⟨h₁, h₂, h₃⟩ := straighten_powSentence n
    refine ⟨.comp h₁ (.comp (.coev _) (.ev _)), congrArg (Sentence.comp · straightCircle) h₂, ?_⟩
    have hA : forgetSigns.evalHom (powSentence signedCircle n) = endoPow circle n :=
      (eq_of_heq h₁.evalHom_heq).symm.trans (evalHom_endoPow n)
    have hB : orientedReading.evalHom ((powSentence signedCircle n).substitute straightenElbow) =
        endoPow circle n := by
      rw [h₂]
      exact eval_powSentence (obj := fun _ => point) readElbow straightCircle n
    refine HEq.trans ?_ (heq_of_eq (id_whiskerRight (endoPow circle n) circle))
    have key : ∀ {A B : (unit : presentation.Free) ⟶ unit} {κ : A ⟶ B},
        A = endoPow circle n → B = endoPow circle n → HEq κ (𝟙 (endoPow circle n)) →
        HEq (κ ▷ circle ≫ B ◁ (𝟙 circle)) (𝟙 (endoPow circle n) ▷ circle) := by
      intro A B κ hA hB h
      subst hA hB
      cases h
      exact heq_of_eq (by rw [Bicategory.whiskerLeft_id, Category.comp_id])
    refine HEq.trans ?_ (key hA hB h₃)
    exact heq_of_eq (congrArg (_ ≫ ·) (congrArg (_ ◁ ·) ((congrArg₂ (· ≫ ·) (id_whiskerRight _ _)
      (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _))))

/-- A conjugate of a 2-morphism, followed by a comparison of the target. -/
theorem conj_heq {C : Type*} [Category C] {E E' A A' B B' P : C} {η : E ⟶ E'} {a : A ⟶ A'}
    {κ : A ⟶ B} {κ' : A' ⟶ B'} {b : B ⟶ B'} {r : B' ⟶ P} {τ : E' ⟶ E'} (hA : A = E)
    (hA' : A' = E') (hB : B = E) (hP : P = E') (hη : HEq η a) (hκ : HEq κ (𝟙 E))
    (hτ : HEq (κ' ≫ r) τ) (h : a ≫ κ' = κ ≫ b) : HEq (b ≫ r) (η ≫ τ) := by
  subst hA hA' hB hP
  cases hη; cases hκ; cases hτ
  exact heq_of_eq (by rw [reassoc_of% h])

/-- When pastings of oriented cusps between powers of the circle are shuffles, the 2-morphisms
with an oriented pasting from the straight orientation of a power of the circle to one orientation
of another are shuffles followed by one product of involutions. -/
theorem exists_twistProduct_of_orients
    (hcoh : ∀ {n k : ℕ} (π : orientedCusps.Paragraph (powSentence straightCircle n)
      (powSentence straightCircle k)),
      ∃ (_ : n = k) (σ : endoPow circle n ≅ endoPow circle n),
        IsShuffle circle σ ∧ HEq (orientedReading.eval₂ π) σ.hom)
    {k : ℕ} {g' : Sentence SignedElbow .unit .unit} (hg : Orients (endoPow circle k) g') :
    ∃ τ : endoPow circle k ⟶ endoPow circle k, IsTwistProduct τ ∧
      ∀ {n : ℕ} (η : endoPow circle n ⟶ endoPow circle k)
        (P' : signedComputad.Paragraph (powSentence signedCircle n) g'),
        HEq η (forgetSigns.eval₂ P') →
        ∃ (e : n = k) (σ : endoPow circle n ≅ endoPow circle n), IsShuffle circle σ ∧
          η = σ.hom ≫ eqToHom (congrArg (endoPow circle) e) ≫ τ := by
  obtain ⟨τ, ρ, hτ, hρ⟩ := exists_straighten_circles k hg
  refine ⟨τ, hτ, fun {n} η P' hη => ?_⟩
  obtain ⟨hs, hsub, hκ⟩ := straighten_powSentence n
  obtain ⟨π, hπ⟩ := exists_straighten P'
  have hb : HEq (orientedReading.eval₂ (Paragraph.comp π ρ)) (η ≫ τ) :=
    conj_heq ((eq_of_heq hs.evalHom_heq).symm.trans (evalHom_endoPow n))
      ((eq_of_heq hg.evalHom_heq).symm.trans (evalHom_endoPow k))
      ((congrArg orientedReading.evalHom hsub).trans
        (eval_powSentence (obj := fun _ => point) readElbow straightCircle n))
      (eval_powSentence (obj := fun _ => point) readElbow straightCircle k) hη hκ hρ hπ
  have cast_source : ∀ {f f₁ g₁ : Sentence Oriented.Elbow .unit .unit} (e : f = f₁)
      (Q : orientedCusps.Paragraph f g₁), ∃ Q' : orientedCusps.Paragraph f₁ g₁,
        HEq (orientedReading.eval₂ Q') (orientedReading.eval₂ Q) := by
    intro f f₁ g₁ e Q
    subst e
    exact ⟨Q, .rfl⟩
  obtain ⟨Q, hQ⟩ := cast_source hsub (Paragraph.comp π ρ)
  obtain ⟨rfl, σ, hσ, hσQ⟩ := hcoh Q
  refine ⟨rfl, σ, hσ, ?_⟩
  have := eq_of_heq ((hσQ.symm.trans hQ).trans hb)
  rw [this, eqToHom_refl, Category.id_comp, Category.assoc, hτ.comp_self, Category.comp_id]

/-- A pasting of cusps and symmetry cells between normalised sentences lifts to a signed pasting
along any orientation of its source. -/
theorem exists_signed_lift {v w : Word Unit} {f g : Sentence Elbow v w}
    (hnf : normalise (P := presentation) f = f) (hng : normalise (P := presentation) g = g)
    {x y : Word Point} {f' : Sentence SignedElbow x y} (hf : Orients f f')
    {η : Quiver.Hom (V := Free.mk (P := presentation) v ⟶ Free.mk w) f g}
    (h : IsPastingOf twists η) :
    ∃ (g' : Sentence SignedElbow x y) (P' : signedComputad.Paragraph f' g'),
      Orients g g' ∧ HEq η (forgetSigns.eval₂ P') := by
  obtain ⟨θ, rfl⟩ := h.exists_paragraph
  obtain ⟨g', P', hg, hP'⟩ := exists_orients_paragraph θ hf
  exact ⟨g', P', hg, ((eval₂_universalModel_heq (includeParagraph θ) hnf hng).symm.trans
    (heq_of_eq (eval₂_includeParagraph (Free.universalModel (P := presentation)) θ))).trans hP'⟩

/-- When pastings of oriented cusps between powers of the circle are shuffles, pastings of cusps
and symmetry cells between powers of the circle are shuffles followed by involutions of factors. -/
theorem exists_isShuffle_twistProduct
    (hcoh : ∀ {n k : ℕ} (π : orientedCusps.Paragraph (powSentence straightCircle n)
      (powSentence straightCircle k)),
      ∃ (_ : n = k) (σ : endoPow circle n ≅ endoPow circle n),
        IsShuffle circle σ ∧ HEq (orientedReading.eval₂ π) σ.hom)
    {n k : ℕ} {η : endoPow circle n ⟶ endoPow circle k} (h : IsPastingOf twists η) :
    ∃ (e : n = k) (σ : endoPow circle n ≅ endoPow circle n)
      (τ : endoPow circle n ⟶ endoPow circle n), IsShuffle circle σ ∧ IsTwistProduct τ ∧
        η = (σ.hom ≫ τ) ≫ eqToHom (congrArg (endoPow circle) e) := by
  obtain ⟨g', P', hg, hη⟩ := exists_signed_lift (normalise_endoPow n) (normalise_endoPow k)
    (straighten_powSentence n).1 h
  obtain ⟨τ, hτ, H⟩ := exists_twistProduct_of_orients hcoh hg
  obtain ⟨rfl, σ, hσ, e⟩ := H η P' hη
  exact ⟨rfl, σ, τ, hσ, hτ, by simpa using e⟩

end Canon.Bord2.Unoriented

import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.CollageSourceExt
import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.Plane

/-!
# Planes pulled back relative to families of boxes

Equivalences from planes on some sub-grids of boxes to the restrictions of a plane, agreeing
where the sub-grids overlap, extend to an equivalence from one plane restricting exactly to the
given ones: only the boxes concerned are replaced. This gives conjugation with prescribed faces.

## Main definitions

* `BraidedDualizability.BrTensModel.Plane.AgreeOnPlanes`: agreement on overlaps.

## Main results

* `BraidedDualizability.BrTensModel.Plane.exists_pullback_boxes`: the pulled back plane.
* `BraidedDualizability.BrTensModel.Plane.agreeOnPlanes_of_common`: agreement from equal
  restrictions to common sub-grids.
-/

noncomputable section

open CategoryTheory Limits

namespace BraidedDualizability.BrTensModel

open Canon TensModel

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {ι : Type}
  {P' Q' : ι → Type} [∀ t, Preorder (P' t)] [∀ t, Preorder (Q' t)]

namespace Plane

variable (X : Plane k P Q) (f : ∀ t, P' t →o P) (e : ∀ t, Q' t →o Q)
  (W : ∀ t, Plane k (P' t) (Q' t)) (G : ∀ t, PlaneHom (W t) (X.restrict (f t) (e t)))

/-- Morphisms into the restrictions of a plane to families of boxes agree on overlaps. -/
structure AgreeOnPlanes : Prop where
  /-- The categories and functors of common boxes. -/
  box : ∀ (t t' : ι) {a b : P' t} (h : a ≤ b) {p q : Q' t} (g : p ≤ q) {a' b' : P' t'}
    (h' : a' ≤ b') {p' q' : Q' t'} (g' : p' ≤ q'), f t a = f t' a' → f t b = f t' b' →
      e t p = e t' p' → e t q = e t' q' →
        ((W t).row p q g).hom a b h = ((W t').row p' q' g').hom a' b' h' ∧
          HEq ((G t).box g h) ((G t').box g' h')
  /-- The common compositions along `P`. -/
  comp : ∀ (t t' : ι) {a b c : P' t} (h : a ≤ b) (h₁ : b ≤ c) {p q : Q' t} (g : p ≤ q)
    {a' b' c' : P' t'} (h' : a' ≤ b') (h₁' : b' ≤ c') {p' q' : Q' t'} (g' : p' ≤ q'),
      f t a = f t' a' → f t b = f t' b' → f t c = f t' c' → e t p = e t' p' → e t q = e t' q' →
        HEq (((W t).row p q g).comp h h₁) (((W t').row p' q' g').comp h' h₁') ∧
          HEq (fun X Y ↦ ((G t).row p q g).μ h h₁ X Y)
            fun X Y ↦ ((G t').row p' q' g').μ h' h₁' X Y
  /-- The common units along `P`. -/
  unit : ∀ (t t' : ι) (a : P' t) {p q : Q' t} (g : p ≤ q) (a' : P' t') {p' q' : Q' t'}
    (g' : p' ≤ q'), f t a = f t' a' → e t p = e t' p' → e t q = e t' q' →
      HEq (((W t).row p q g).unit a) (((W t').row p' q' g').unit a') ∧
        HEq (((G t).row p q g).ε a) (((G t').row p' q' g').ε a')
  /-- The common compositions along `Q`. -/
  vcomp : ∀ (t t' : ι) {a b : P' t} (h : a ≤ b) {p q r : Q' t} (g : p ≤ q) (g₁ : q ≤ r)
    {a' b' : P' t'} (h' : a' ≤ b') {p' q' r' : Q' t'} (g' : p' ≤ q') (g₁' : q' ≤ r'),
      f t a = f t' a' → f t b = f t' b' → e t p = e t' p' → e t q = e t' q' → e t r = e t' r' →
        HEq (((W t).vprod g g₁).functor a b h) (((W t').vprod g' g₁').functor a' b' h') ∧
          HEq (fun X Y ↦ (G t).vμ g g₁ h X Y) fun X Y ↦ (G t').vμ g' g₁' h' X Y
  /-- The common units along `Q`. -/
  vunit : ∀ (t t' : ι) {a b : P' t} (h : a ≤ b) (p : Q' t) {a' b' : P' t'} (h' : a' ≤ b')
    (p' : Q' t'), f t a = f t' a' → f t b = f t' b' → e t p = e t' p' →
      HEq (((W t).vpoint p).cell a b h) (((W t').vpoint p').cell a' b' h') ∧
        HEq ((G t).vε p h) ((G t').vε p' h')

variable {X f e W G}

/-- A unit on a category of cells equal to a given one, with the same comparison. -/
theorem exists_unit_of_eq {C : Type (u + 1)} [Category.{u} C] (x : C) {D E : PrCode k}
    (φ : D.Obj ⥤ C) (ψ : E.Obj ⥤ C) (u₀ : E.Obj) (ε₀ : x ≅ ψ.obj u₀) (h : D = E)
    (w : HEq φ ψ) : ∃ (u : D.Obj) (ε : x ≅ φ.obj u), HEq u u₀ ∧ HEq ε ε₀ := by
  subst h
  cases w
  exact ⟨u₀, ε₀, HEq.rfl, HEq.rfl⟩

variable [∀ t p q g i j h, (((G t).row p q g).app i j h).IsEquivalence]

/-- A category of cells and a functor on every box with the prescribed values. -/
theorem exists_box_code (hG : X.AgreeOnPlanes f e W G) (p q : Q) (g : p ≤ q) (i j : P)
    (h : i ≤ j) :
    ∃ (D : PrCode k) (φ : D.Obj ⥤ X.Cell i j h p q g),
      (IsCocontinuousLinear k φ ∧ φ.IsEquivalence) ∧
      ∀ (t : ι) {a b : P' t} (h₀ : a ≤ b) {c d : Q' t} (g₀ : c ≤ d), i = f t a → j = f t b →
        p = e t c → q = e t d →
          D = ((W t).row c d g₀).hom a b h₀ ∧ HEq φ ((G t).box g₀ h₀) := by
  by_cases hh : ∃ (t : ι) (a b : P' t) (_ : a ≤ b) (c d : Q' t) (_ : c ≤ d),
      i = f t a ∧ j = f t b ∧ p = e t c ∧ q = e t d
  · obtain ⟨t, a, b, h₀, c, d, g₀, rfl, rfl, rfl, rfl⟩ := hh
    exact ⟨_, (G t).box g₀ h₀,
      ⟨((G t).row c d g₀).cocontinuous a b h₀,
        inferInstanceAs (((G t).row c d g₀).app a b h₀).IsEquivalence⟩,
      fun t' _ _ h₀' _ _ g₀' h₁ h₂ h₃ h₄ ↦ hG.box t t' h₀ g₀ h₀' g₀' h₁ h₂ h₃ h₄⟩
  · exact ⟨(X.row p q g).hom i j h, 𝟭 _, ⟨⟨inferInstance, inferInstance, inferInstance⟩,
      inferInstance⟩, fun t a b h₀ c d g₀ h₁ h₂ h₃ h₄ ↦
        absurd ⟨t, a, b, h₀, c, d, g₀, h₁, h₂, h₃, h₄⟩ hh⟩

section Data

variable {D : ∀ (p q : Q), p ≤ q → ∀ i j : P, i ≤ j → PrCode k}
  {φ : ∀ (p q : Q) (g : p ≤ q) (i j : P) (h : i ≤ j), (D p q g i j h).Obj ⥤ X.Cell i j h p q g}
  (hφ : ∀ (p q : Q) (g : p ≤ q) (i j : P) (h : i ≤ j),
    (IsCocontinuousLinear k (φ p q g i j h) ∧ (φ p q g i j h).IsEquivalence) ∧
      ∀ (t : ι) {a b : P' t} (h₀ : a ≤ b) {c d : Q' t} (g₀ : c ≤ d), i = f t a → j = f t b →
        p = e t c → q = e t d →
          D p q g i j h = ((W t).row c d g₀).hom a b h₀ ∧
            HEq (φ p q g i j h) ((G t).box g₀ h₀))

include hφ

omit [∀ t p q g i j h, (((G t).row p q g).app i j h).IsEquivalence] in
/-- Compositions along `P` with the prescribed values. -/
theorem exists_comp_choice (hG : X.AgreeOnPlanes f e W G) (p q : Q) (g : p ≤ q) {i j l : P}
    (h : i ≤ j) (h' : j ≤ l) :
    ∃ (c : (D p q g i j h).Obj ⥤ (D p q g j l h').Obj ⥤ (D p q g i l (h.trans h')).Obj)
      (μ : ∀ A B, (X.row p q g).mul h h' ((φ p q g i j h).obj A) ((φ p q g j l h').obj B) ≅
        (φ p q g i l (h.trans h')).obj ((c.obj A).obj B)),
      ((∀ {A A' : (D p q g i j h).Obj} (v : A ⟶ A') (B : (D p q g j l h').Obj),
          (X.row p q g).mulRight h h' ((φ p q g i j h).map v) ((φ p q g j l h').obj B) ≫
              (μ A' B).hom =
            (μ A B).hom ≫ (φ p q g i l (h.trans h')).map ((c.map v).app B)) ∧
        ∀ (A : (D p q g i j h).Obj) {B B' : (D p q g j l h').Obj} (v : B ⟶ B'),
          (X.row p q g).mulLeft h h' ((φ p q g i j h).obj A) ((φ p q g j l h').map v) ≫
              (μ A B').hom =
            (μ A B).hom ≫ (φ p q g i l (h.trans h')).map ((c.obj A).map v)) ∧
      ∀ (t : ι) {a b b₁ : P' t} (h₀ : a ≤ b) (h₁ : b ≤ b₁) {c₀ d₀ : Q' t} (g₀ : c₀ ≤ d₀),
        i = f t a → j = f t b → l = f t b₁ → p = e t c₀ → q = e t d₀ →
          HEq c (((W t).row c₀ d₀ g₀).comp h₀ h₁) ∧
            HEq μ fun A B ↦ ((G t).row c₀ d₀ g₀).μ h₀ h₁ A B := by
  by_cases hh : ∃ (t : ι) (a b b₁ : P' t) (_ : a ≤ b) (_ : b ≤ b₁) (c₀ d₀ : Q' t) (_ : c₀ ≤ d₀),
      i = f t a ∧ j = f t b ∧ l = f t b₁ ∧ p = e t c₀ ∧ q = e t d₀
  · obtain ⟨t, a, b, b₁, h₀, h₁, c₀, d₀, g₀, rfl, rfl, rfl, rfl, rfl⟩ := hh
    have a₁ := (hφ _ _ g _ _ h).2 t h₀ g₀ rfl rfl rfl rfl
    have a₂ := (hφ _ _ g _ _ h').2 t h₁ g₀ rfl rfl rfl rfl
    have a₃ := (hφ _ _ g _ _ (h.trans h')).2 t (h₀.trans h₁) g₀ rfl rfl rfl rfl
    obtain ⟨c, μ, n, hc, hμ⟩ := exists_comp_of_eq (B := X.row _ _ g) h h' _ _ _ _ _ _
      (((W t).row c₀ d₀ g₀).comp h₀ h₁) (fun A B ↦ ((G t).row c₀ d₀ g₀).μ h₀ h₁ A B)
      (fun v B ↦ ((G t).row c₀ d₀ g₀).μ_naturality_left h₀ h₁ v B)
      (fun A _ _ v ↦ ((G t).row c₀ d₀ g₀).μ_naturality_right h₀ h₁ A v)
      a₁.1 a₂.1 a₃.1 a₁.2 a₂.2 a₃.2
    refine ⟨c, μ, n, fun t' _ _ _ h₀' h₁' _ _ g₀' e₁ e₂ e₃ e₄ e₅ ↦ ?_⟩
    obtain ⟨k₁, k₂⟩ := hG.comp t t' h₀ h₁ g₀ h₀' h₁' g₀' e₁ e₂ e₃ e₄ e₅
    exact ⟨hc.trans k₁, hμ.trans k₂⟩
  · have := (hφ p q g i l (h.trans h')).1.2
    obtain ⟨c, μ, n⟩ := exists_comp_default (B := X.row p q g) h h' (φ p q g i j h)
      (φ p q g j l h') (φ p q g i l (h.trans h'))
    exact ⟨c, μ, n, fun t a b b₁ h₀ h₁ c₀ d₀ g₀ e₁ e₂ e₃ e₄ e₅ ↦
      absurd ⟨t, a, b, b₁, h₀, h₁, c₀, d₀, g₀, e₁, e₂, e₃, e₄, e₅⟩ hh⟩

omit [∀ t p q g i j h, (((G t).row p q g).app i j h).IsEquivalence] in
/-- Compositions along `Q` with the prescribed values. -/
theorem exists_vcomp_choice (hG : X.AgreeOnPlanes f e W G) (i j : P) (h : i ≤ j) {p q r : Q}
    (g : p ≤ q) (g' : q ≤ r) :
    ∃ (c : (D p q g i j h).Obj ⥤ (D q r g' i j h).Obj ⥤ (D p r (g.trans g') i j h).Obj)
      (μ : ∀ A B, (X.col i j h).mul g g' ((φ p q g i j h).obj A) ((φ q r g' i j h).obj B) ≅
        (φ p r (g.trans g') i j h).obj ((c.obj A).obj B)),
      ((∀ {A A' : (D p q g i j h).Obj} (v : A ⟶ A') (B : (D q r g' i j h).Obj),
          (X.col i j h).mulRight g g' ((φ p q g i j h).map v) ((φ q r g' i j h).obj B) ≫
              (μ A' B).hom =
            (μ A B).hom ≫ (φ p r (g.trans g') i j h).map ((c.map v).app B)) ∧
        ∀ (A : (D p q g i j h).Obj) {B B' : (D q r g' i j h).Obj} (v : B ⟶ B'),
          (X.col i j h).mulLeft g g' ((φ p q g i j h).obj A) ((φ q r g' i j h).map v) ≫
              (μ A B').hom =
            (μ A B).hom ≫ (φ p r (g.trans g') i j h).map ((c.obj A).map v)) ∧
      ∀ (t : ι) {a b : P' t} (h₀ : a ≤ b) {c₀ d₀ d₁ : Q' t} (g₀ : c₀ ≤ d₀) (g₁ : d₀ ≤ d₁),
        i = f t a → j = f t b → p = e t c₀ → q = e t d₀ → r = e t d₁ →
          HEq c (((W t).vprod g₀ g₁).functor a b h₀) ∧
            HEq μ fun A B ↦ (G t).vμ g₀ g₁ h₀ A B := by
  by_cases hh : ∃ (t : ι) (a b : P' t) (_ : a ≤ b) (c₀ d₀ d₁ : Q' t) (_ : c₀ ≤ d₀)
      (_ : d₀ ≤ d₁), i = f t a ∧ j = f t b ∧ p = e t c₀ ∧ q = e t d₀ ∧ r = e t d₁
  · obtain ⟨t, a, b, h₀, c₀, d₀, d₁, g₀, g₁, rfl, rfl, rfl, rfl, rfl⟩ := hh
    have a₁ := (hφ _ _ g _ _ h).2 t h₀ g₀ rfl rfl rfl rfl
    have a₂ := (hφ _ _ g' _ _ h).2 t h₀ g₁ rfl rfl rfl rfl
    have a₃ := (hφ _ _ (g.trans g') _ _ h).2 t h₀ (g₀.trans g₁) rfl rfl rfl rfl
    obtain ⟨c, μ, n, hc, hμ⟩ := exists_comp_of_eq (B := X.col _ _ h) g g' _ _ _ _ _ _
      (((W t).vprod g₀ g₁).functor a b h₀) (fun A B ↦ (G t).vμ g₀ g₁ h₀ A B)
      (fun v B ↦ (G t).vμ_naturality_left g₀ g₁ h₀ v B)
      (fun A _ _ v ↦ (G t).vμ_naturality_right g₀ g₁ h₀ A v)
      a₁.1 a₂.1 a₃.1 a₁.2 a₂.2 a₃.2
    refine ⟨c, μ, n, fun t' _ _ h₀' _ _ _ g₀' g₁' e₁ e₂ e₃ e₄ e₅ ↦ ?_⟩
    obtain ⟨k₁, k₂⟩ := hG.vcomp t t' h₀ g₀ g₁ h₀' g₀' g₁' e₁ e₂ e₃ e₄ e₅
    exact ⟨hc.trans k₁, hμ.trans k₂⟩
  · obtain ⟨c, μ, n⟩ := @exists_comp_default _ _ _ _ (X.col i j h) p q r g g' _ _ _
      (φ p q g i j h) (φ q r g' i j h) (φ p r (g.trans g') i j h)
      (hφ p r (g.trans g') i j h).1.2
    exact ⟨c, μ, n, fun t a b h₀ c₀ d₀ d₁ g₀ g₁ e₁ e₂ e₃ e₄ e₅ ↦
      absurd ⟨t, a, b, h₀, c₀, d₀, d₁, g₀, g₁, e₁, e₂, e₃, e₄, e₅⟩ hh⟩

omit [∀ t p q g i j h, (((G t).row p q g).app i j h).IsEquivalence] in
/-- Units along `P` with the prescribed values. -/
theorem exists_unit_choice (hG : X.AgreeOnPlanes f e W G) (p q : Q) (g : p ≤ q) (i : P) :
    ∃ (u : (D p q g i i le_rfl).Obj)
      (ε : (X.row p q g).unit i ≅ (φ p q g i i le_rfl).obj u),
      ∀ (t : ι) (a : P' t) {c₀ d₀ : Q' t} (g₀ : c₀ ≤ d₀), i = f t a → p = e t c₀ → q = e t d₀ →
        HEq u (((W t).row c₀ d₀ g₀).unit a) ∧ HEq ε (((G t).row c₀ d₀ g₀).ε a) := by
  by_cases hh : ∃ (t : ι) (a : P' t) (c₀ d₀ : Q' t) (_ : c₀ ≤ d₀),
      i = f t a ∧ p = e t c₀ ∧ q = e t d₀
  · obtain ⟨t, a, c₀, d₀, g₀, rfl, rfl, rfl⟩ := hh
    have a₁ := (hφ _ _ g _ _ le_rfl).2 t (le_refl a) g₀ rfl rfl rfl rfl
    obtain ⟨u, ε, hu, hε⟩ := exists_unit_of_eq _ _ _ (((W t).row c₀ d₀ g₀).unit a)
      (((G t).row c₀ d₀ g₀).ε a) a₁.1 a₁.2
    refine ⟨u, ε, fun t' a' _ _ g₀' e₁ e₂ e₃ ↦ ?_⟩
    obtain ⟨k₁, k₂⟩ := hG.unit t t' a g₀ a' g₀' e₁ e₂ e₃
    exact ⟨hu.trans k₁, hε.trans k₂⟩
  · have := (hφ p q g i i le_rfl).1.2
    exact ⟨_, ((φ p q g i i le_rfl).asEquivalence.counitIso.app _).symm,
      fun t a c₀ d₀ g₀ e₁ e₂ e₃ ↦ absurd ⟨t, a, c₀, d₀, g₀, e₁, e₂, e₃⟩ hh⟩

omit [∀ t p q g i j h, (((G t).row p q g).app i j h).IsEquivalence] in
/-- Units along `Q` with the prescribed values. -/
theorem exists_vunit_choice (hG : X.AgreeOnPlanes f e W G) (p : Q) (i j : P) (h : i ≤ j) :
    ∃ (u : (D p p le_rfl i j h).Obj)
      (ε : (X.vpoint p).cell i j h ≅ (φ p p le_rfl i j h).obj u),
      ∀ (t : ι) {a b : P' t} (h₀ : a ≤ b) (c₀ : Q' t), i = f t a → j = f t b → p = e t c₀ →
        HEq u (((W t).vpoint c₀).cell a b h₀) ∧ HEq ε ((G t).vε c₀ h₀) := by
  by_cases hh : ∃ (t : ι) (a b : P' t) (_ : a ≤ b) (c₀ : Q' t),
      i = f t a ∧ j = f t b ∧ p = e t c₀
  · obtain ⟨t, a, b, h₀, c₀, rfl, rfl, rfl⟩ := hh
    have a₁ := (hφ _ _ le_rfl _ _ h).2 t h₀ (le_refl c₀) rfl rfl rfl rfl
    obtain ⟨u, ε, hu, hε⟩ := exists_unit_of_eq _ _ _ (((W t).vpoint c₀).cell a b h₀)
      ((G t).vε c₀ h₀) a₁.1 a₁.2
    refine ⟨u, ε, fun t' _ _ h₀' c₀' e₁ e₂ e₃ ↦ ?_⟩
    obtain ⟨k₁, k₂⟩ := hG.vunit t t' h₀ c₀ h₀' c₀' e₁ e₂ e₃
    exact ⟨hu.trans k₁, hε.trans k₂⟩
  · have := (hφ p p le_rfl i j h).1.2
    exact ⟨_, ((φ p p le_rfl i j h).asEquivalence.counitIso.app _).symm,
      fun t a b h₀ c₀ e₁ e₂ e₃ ↦ absurd ⟨t, a, b, h₀, c₀, e₁, e₂, e₃⟩ hh⟩

end Data

/-- Equivalences from planes on families of boxes to the restrictions of a plane, agreeing on
overlaps, extend to one from a plane with exactly these restrictions. -/
theorem exists_pullback_boxes (hG : X.AgreeOnPlanes f e W G) :
    ∃ (Y : Plane k P Q) (F : PlaneHom Y X),
      (∀ p q g i j h, ((F.row p q g).app i j h).IsEquivalence) ∧
      ∀ t, Y.restrict (f t) (e t) = W t ∧ HEq (F.restrict (f t) (e t)) (G t) := by
  choose D φ hφ using exists_box_code hG
  choose c μ hc using fun p q (g : p ≤ q) i j l (h : i ≤ j) (h' : j ≤ l) ↦
    exists_comp_choice (i := i) (j := j) (l := l) hφ hG p q g h h'
  choose cv μv hcv using fun i j (h : i ≤ j) p q r (g : p ≤ q) (g' : q ≤ r) ↦
    exists_vcomp_choice (p := p) (q := q) (r := r) hφ hG i j h g g'
  choose u ε hu using exists_unit_choice hφ hG
  choose uv εv huv using exists_vunit_choice hφ hG
  let S : ∀ p q (g : p ≤ q), CollageSource (X.row p q g) := fun p q g ↦
    { hom := D p q g
      app := φ p q g
      cocontinuous := fun i j h ↦ (hφ p q g i j h).1.1
      isEquivalence := fun i j h ↦ (hφ p q g i j h).1.2
      comp := fun h h' ↦ c p q g _ _ _ h h'
      unit := u p q g
      μ := fun h h' ↦ μ p q g _ _ _ h h'
      ε := ε p q g
      μ_naturality_left := fun h h' ↦ (hc p q g _ _ _ h h').1.1
      μ_naturality_right := fun h h' ↦ (hc p q g _ _ _ h h').1.2 }
  let T : PlaneSource X :=
    { row := fun p q g ↦ (S p q g).collage
      hom := fun p q g ↦ (S p q g).toHom
      isEquivalence := fun p q g i j h ↦ (hφ p q g i j h).1.2
      prod := fun {p q r} g g' ↦
        { functor := fun i j h ↦ cv i j h p q r g g'
          ν := fun {i j} h ↦ μv i j h p q r g g'
          ν_naturality := fun {i j} h {A A'} v {B B'} v' ↦ by
            have n₁ := (hcv i j h p q r g g').1.1 v B
            have n₂ := (hcv i j h p q r g g').1.2 A' v'
            simp only [CollageProduct.map, bimap, Category.assoc, Functor.map_comp]
            exact (congrArg (_ ≫ ·) n₂).trans ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) n₁).trans (Category.assoc _ _ _))) }
      point := fun p ↦ ⟨uv p, fun {i j} h ↦ εv p i j h⟩ }
  refine ⟨T.plane, T.toHom, fun p q g i j h ↦ (hφ p q g i j h).1.2, fun t ↦ ?_⟩
  have := fun p q g i j h ↦
    (inferInstance : (((G t).row p q g).app i j h).IsEquivalence)
  have hS : ∀ (c₀ d₀ : Q' t) (g₀ : c₀ ≤ d₀),
      ((S (e t c₀) (e t d₀) ((e t).monotone g₀)).restrict (f t)).collage = (W t).row c₀ d₀ g₀ ∧
        HEq ((S (e t c₀) (e t d₀) ((e t).monotone g₀)).restrict (f t)).toHom
          ((G t).row c₀ d₀ g₀) := fun c₀ d₀ g₀ ↦
    CollageSource.collage_eq_of_heq _ ((G t).row c₀ d₀ g₀)
      (fun a b h ↦ ((hφ _ _ _ _ _ ((f t).monotone h)).2 t h g₀ rfl rfl rfl rfl).1)
      (fun a b h ↦ ((hφ _ _ _ _ _ ((f t).monotone h)).2 t h g₀ rfl rfl rfl rfl).2)
      (fun h h' ↦ ((hc _ _ _ _ _ _ ((f t).monotone h) ((f t).monotone h')).2
        t h h' g₀ rfl rfl rfl rfl rfl).1)
      (fun h h' ↦ ((hc _ _ _ _ _ _ ((f t).monotone h) ((f t).monotone h')).2
        t h h' g₀ rfl rfl rfl rfl rfl).2)
      (fun a ↦ (hu _ _ _ _ t a g₀ rfl rfl rfl).1) fun a ↦ (hu _ _ _ _ t a g₀ rfl rfl rfl).2
  refine (T.restrict (f t) (e t)).plane_eq_of_heq (G t) (fun c₀ d₀ g₀ ↦ (hS c₀ d₀ g₀).1)
    (fun c₀ d₀ g₀ ↦ (hS c₀ d₀ g₀).2) (fun {c₀ d₀ d₁} g₀ g₁ ↦ ?_) (fun {c₀ d₀ d₁} g₀ g₁ ↦ ?_)
    (fun c₀ ↦ ?_) fun c₀ ↦ ?_
  · refine Function.hfunext rfl fun a a' ha ↦ ?_
    cases ha
    refine Function.hfunext rfl fun b b' hb ↦ ?_
    cases hb
    refine Function.hfunext rfl fun h h' _ ↦ ?_
    exact ((hcv _ _ ((f t).monotone h) _ _ _ _ _).2 t h g₀ g₁ rfl rfl rfl rfl rfl).1
  · refine Function.hfunext rfl fun a a' ha ↦ ?_
    cases ha
    refine Function.hfunext rfl fun b b' hb ↦ ?_
    cases hb
    refine Function.hfunext rfl fun h h' _ ↦ ?_
    exact ((hcv _ _ ((f t).monotone h) _ _ _ _ _).2 t h g₀ g₁ rfl rfl rfl rfl rfl).2
  · refine Function.hfunext rfl fun a a' ha ↦ ?_
    cases ha
    refine Function.hfunext rfl fun b b' hb ↦ ?_
    cases hb
    refine Function.hfunext rfl fun h h' _ ↦ ?_
    exact (huv _ _ _ ((f t).monotone h) t h c₀ rfl rfl rfl).1
  · refine Function.hfunext rfl fun a a' ha ↦ ?_
    cases ha
    refine Function.hfunext rfl fun b b' hb ↦ ?_
    cases hb
    refine Function.hfunext rfl fun h h' _ ↦ ?_
    exact (huv _ _ _ ((f t).monotone h) t h c₀ rfl rfl rfl).2

section Common

variable {R S : Type} [Preorder R] [Preorder S]

omit [∀ t p q g i j h, (((G t).row p q g).app i j h).IsEquivalence] in
/-- Equal morphisms between equal planes have equal data at every box. -/
theorem heq_data {Y₁ Y₂ Z₁ Z₂ : Plane k R S} (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂) {F₁ : PlaneHom Y₁ Z₁}
    {F₂ : PlaneHom Y₂ Z₂} (hF : HEq F₁ F₂) :
    (∀ p q (g : p ≤ q) i j (h : i ≤ j), (Y₁.row p q g).hom i j h = (Y₂.row p q g).hom i j h ∧
        HEq (F₁.box g h) (F₂.box g h)) ∧
      (∀ p q (g : p ≤ q) {i j l : R} (h : i ≤ j) (h' : j ≤ l),
        HEq ((Y₁.row p q g).comp h h') ((Y₂.row p q g).comp h h') ∧
          HEq (fun A B ↦ (F₁.row p q g).μ h h' A B) fun A B ↦ (F₂.row p q g).μ h h' A B) ∧
      (∀ p q (g : p ≤ q) i, HEq ((Y₁.row p q g).unit i) ((Y₂.row p q g).unit i) ∧
        HEq ((F₁.row p q g).ε i) ((F₂.row p q g).ε i)) ∧
      (∀ {p q r : S} (g : p ≤ q) (g' : q ≤ r) i j (h : i ≤ j),
        HEq ((Y₁.vprod g g').functor i j h) ((Y₂.vprod g g').functor i j h) ∧
          HEq (fun A B ↦ F₁.vμ g g' h A B) fun A B ↦ F₂.vμ g g' h A B) ∧
      ∀ p i j (h : i ≤ j), HEq ((Y₁.vpoint p).cell i j h) ((Y₂.vpoint p).cell i j h) ∧
        HEq (F₁.vε p h) (F₂.vε p h) := by
  subst hY hZ
  cases hF
  exact ⟨fun _ _ _ _ _ _ ↦ ⟨rfl, HEq.rfl⟩, fun _ _ _ _ _ _ _ _ ↦ ⟨HEq.rfl, HEq.rfl⟩,
    fun _ _ _ _ ↦ ⟨HEq.rfl, HEq.rfl⟩, fun _ _ _ _ _ ↦ ⟨HEq.rfl, HEq.rfl⟩,
    fun _ _ _ _ ↦ ⟨HEq.rfl, HEq.rfl⟩⟩

end Common

omit [∀ t p q g i j h, (((G t).row p q g).app i j h).IsEquivalence] in
/-- Morphisms agree on overlaps if any two have equal restrictions to a common sub-grid which
meets every coincidence of their points. -/
theorem agreeOnPlanes_of_common
    (h : ∀ t t', ∃ (R S : Type) (_ : Preorder R) (_ : Preorder S) (r : R →o P' t) (r' : R →o P' t')
      (s : S →o Q' t) (s' : S →o Q' t'),
      (f t).comp r = (f t').comp r' ∧ (e t).comp s = (e t').comp s' ∧
      (∀ a a', f t a = f t' a' → ∃ c, r c = a ∧ r' c = a') ∧
      (∀ p p', e t p = e t' p' → ∃ c, s c = p ∧ s' c = p') ∧
      (∀ c d, r c ≤ r d → c ≤ d) ∧ (∀ c d, s c ≤ s d → c ≤ d) ∧
      (W t).restrict r s = (W t').restrict r' s' ∧
      HEq ((G t).restrict r s) ((G t').restrict r' s')) :
    X.AgreeOnPlanes f e W G := by
  have key : ∀ t t', ∀ {R S : Type} [Preorder R] [Preorder S] {r : R →o P' t} {r' : R →o P' t'}
      {s : S →o Q' t} {s' : S →o Q' t'}, (f t).comp r = (f t').comp r' →
      (e t).comp s = (e t').comp s' →
      (X.restrict (f t) (e t)).restrict r s = (X.restrict (f t') (e t')).restrict r' s' := by
    intro t t' R S _ _ r r' s s' hr hs
    change X.restrict ((f t).comp r) ((e t).comp s) = X.restrict ((f t').comp r') ((e t').comp s')
    rw [hr, hs]
  refine ⟨fun t t' a b h₀ p q g₀ a' b' h₀' p' q' g₀' e₁ e₂ e₃ e₄ ↦ ?_,
    fun t t' a b c h₀ h₁ p q g₀ a' b' c' h₀' h₁' p' q' g₀' e₁ e₂ e₃ e₄ e₅ ↦ ?_,
    fun t t' a p q g₀ a' p' q' g₀' e₁ e₂ e₃ ↦ ?_,
    fun t t' a b h₀ p q r₀ g₀ g₁ a' b' h₀' p' q' r₀' g₀' g₁' e₁ e₂ e₃ e₄ e₅ ↦ ?_,
    fun t t' a b h₀ p a' b' h₀' p' e₁ e₂ e₃ ↦ ?_⟩
  all_goals
    obtain ⟨R, S, _, _, r, r', s, s', hr, hs, cr, cs, mr, ms, hW, hF⟩ := h t t'
    obtain ⟨hb, hc, hu, hvc, hvu⟩ := heq_data hW (key t t' hr hs) hF
  · obtain ⟨a₀, rfl, rfl⟩ := cr _ _ e₁
    obtain ⟨b₀, rfl, rfl⟩ := cr _ _ e₂
    obtain ⟨p₀, rfl, rfl⟩ := cs _ _ e₃
    obtain ⟨q₀, rfl, rfl⟩ := cs _ _ e₄
    exact hb p₀ q₀ (ms _ _ g₀) a₀ b₀ (mr _ _ h₀)
  · obtain ⟨a₀, rfl, rfl⟩ := cr _ _ e₁
    obtain ⟨b₀, rfl, rfl⟩ := cr _ _ e₂
    obtain ⟨c₀, rfl, rfl⟩ := cr _ _ e₃
    obtain ⟨p₀, rfl, rfl⟩ := cs _ _ e₄
    obtain ⟨q₀, rfl, rfl⟩ := cs _ _ e₅
    exact hc p₀ q₀ (ms _ _ g₀) (mr _ _ h₀) (mr _ _ h₁)
  · obtain ⟨a₀, rfl, rfl⟩ := cr _ _ e₁
    obtain ⟨p₀, rfl, rfl⟩ := cs _ _ e₂
    obtain ⟨q₀, rfl, rfl⟩ := cs _ _ e₃
    exact hu p₀ q₀ (ms _ _ g₀) a₀
  · obtain ⟨a₀, rfl, rfl⟩ := cr _ _ e₁
    obtain ⟨b₀, rfl, rfl⟩ := cr _ _ e₂
    obtain ⟨p₀, rfl, rfl⟩ := cs _ _ e₃
    obtain ⟨q₀, rfl, rfl⟩ := cs _ _ e₄
    obtain ⟨r₀₀, rfl, rfl⟩ := cs _ _ e₅
    exact hvc (ms _ _ g₀) (ms _ _ g₁) a₀ b₀ (mr _ _ h₀)
  · obtain ⟨a₀, rfl, rfl⟩ := cr _ _ e₁
    obtain ⟨b₀, rfl, rfl⟩ := cr _ _ e₂
    obtain ⟨p₀, rfl, rfl⟩ := cs _ _ e₃
    exact hvu p₀ a₀ b₀ (mr _ _ h₀)

end Plane

end BraidedDualizability.BrTensModel

end

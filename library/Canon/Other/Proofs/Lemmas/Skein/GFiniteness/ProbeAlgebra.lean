import Canon.Other.Proofs.Lemmas.Category.Meridian
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationCalculus
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.BandDiagram
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeDiagrams
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.States

/-!
# Values of the diagrams of probes

Two strands cut by colours and encircled by the loops of the colours are, up to a scalar, the two
strands turned back through the colours, or zero. A diagram that closes a line of ends between two
morphisms, with a turn through its colour on every end, has the value of their composite through
the colours. All turns are coupons, so that a diagram needs no minima and maxima.

## Main definitions

* `Canon.Skein.SkeinColours.bandBoxes`: the coupons of a band with a loop.
* `Canon.Skein.SkeinColours.bendDown`, `bendUp`, `portBox`: the coupons of a cut band and its ports.

## Main statements

* `Canon.Skein.SkeinColours.exists_band_relation`: the values at a band.
* `Canon.Skein.SkeinColours.exists_eval_vertexDiagram`: the values at a vertex.
-/

noncomputable section

open CategoryTheory MonoidalCategory ExactPairing
open Canon.RibbonCategory (leftExactPairing leftExactPairing_evaluation
  leftExactPairing_coevaluation leftEvaluation_naturality)

namespace Canon.Skein

universe w v u

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The coupon colour of an endomorphism of one end. -/
def endColour (a : TangleEnd V) (g : endObject id a ⟶ endObject id a) : CouponColour V [a] [a] :=
  g ▷ 𝟙_ V

/-- The diagram of one coupon. -/
def couponDiagram {s t : List (TangleEnd V)} (g : CouponColour V s t) :
    SlicedTangle V (CouponColour V) s t where
  slices := [⟨[], .coupon g, []⟩]
  isPath := ⟨List.append_nil s, List.append_nil t⟩

variable [BraidedCategory V] [RibbonCategory V]

/-- The coupon colour of a minimum. -/
def cupColour (a : TangleEnd V) : CouponColour V [] [a, a.flip] :=
  SlicedTangle.cupMap id a ≫ endObject id a ◁ (ρ_ (endObject id a.flip)).inv

/-- The coupon colour of a maximum. -/
def capColour (a : TangleEnd V) : CouponColour V [a, a.flip] [] :=
  endObject id a ◁ (ρ_ (endObject id a.flip)).hom ≫ SlicedTangle.capMap id a

/-- A loop with a coupon around two strands, its minimum and its maximum drawn as coupons. -/
def bandLoop (x y : TangleEnd V) {W : V} (f : W ⟶ W) :
    SlicedTangle V (CouponColour V) [x, y] [x, y] where
  slices :=
    [⟨[x, y], .coupon (s := []) (t := [(W, true), (W, false)]) (cupColour (W, true)), []⟩,
      ⟨[x], .crossing y (W, true) true, [(W, false)]⟩,
      ⟨[], .crossing x (W, true) true, [y, (W, false)]⟩,
      ⟨[], .coupon (s := [(W, true)]) (t := [(W, true)]) (strandColour f), [x, y, (W, false)]⟩,
      ⟨[], .crossing (W, true) x true, [y, (W, false)]⟩,
      ⟨[x], .crossing (W, true) y true, [(W, false)]⟩,
      ⟨[x, y], .coupon (s := [(W, true), (W, false)]) (t := []) (capColour (W, true)), []⟩]
  isPath := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- With coupons for its extrema the loop has the same value. -/
theorem eval_bandLoop (x y : TangleEnd V) {W : V} (f : W ⟶ W) :
    (bandLoop x y f).eval id (fun _ _ g => g) = loopEndomorphism (endsObject id [x, y]) f :=
  eval_encircled x y f

/-- The value of a coupon is its colour. -/
theorem eval_couponDiagram {s t : List (TangleEnd V)} (g : CouponColour V s t) :
    (couponDiagram g).eval id (fun _ _ g => g) = g := by
  refine eq_of_heq (HEq.trans ?_ ((padEnds_nil_right id [] g).trans (heq_of_eq ?_)))
  · have : ∀ {A B C D : V} (h₁ : A = B) (h₂ : C = D) (k : B ⟶ C),
        HEq (eqToHom h₁ ≫ k ≫ eqToHom h₂) k := by
      rintro _ _ _ _ rfl rfl k; simp
    exact this _ _ _
  · simp [padLeft, tensorListAppendIso]

omit [BraidedCategory V] [RibbonCategory V] in
/-- An end coupon beside strands on its right. -/
lemma padRight_endColour (a : TangleEnd V) (g : endObject id a ⟶ endObject id a)
    (r : List (TangleEnd V)) : padRight id (endColour a g) r = g ▷ endsObject id r := by
  change (endObject id a ◁ (λ_ _).inv ≫ (α_ _ _ _).inv) ≫ (g ▷ 𝟙_ V) ▷ _ ≫
    (α_ _ _ _).hom ≫ endObject id a ◁ (λ_ _).hom = _
  monoidal

/-- The loop is the meridian. -/
theorem loopEndomorphism_eq_meridian (X : V) {W : V} (f : W ⟶ W) :
    loopEndomorphism X f = meridian W f X := by
  rw [loopEndomorphism, meridian, BraidedCategory.braiding_naturality_right_assoc]

/-- The loop is natural in the strand. -/
@[reassoc]
theorem loopEndomorphism_naturality {X Y : V} (g : X ⟶ Y) {W : V} (f : W ⟶ W) :
    g ≫ loopEndomorphism Y f = loopEndomorphism X f ≫ g := by
  simp only [loopEndomorphism_eq_meridian, meridian_naturality]

omit [BraidedCategory V] [RibbonCategory V] in
/-- The turn of a strand pointing up through two equal endomorphisms. -/
private lemma turn_up (X : V) (p : X ⟶ X) :
    (η_ X Xᘁ ≫ (p ⊗ₘ pᘁ)) ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X Xᘁ =
      (λ_ X).hom ≫ (p ≫ p) ≫ (ρ_ X).inv := by
  rw [tensorHom_def', coevaluation_comp_rightAdjointMate_assoc, ← comp_whiskerRight,
    comp_whiskerRight, Category.assoc, associator_naturality_left_assoc, ← whisker_exchange,
    evaluation_coevaluation_assoc]
  simp

/-- The turn of a strand pointing down through two equal endomorphisms. -/
private lemma turn_down (X : V) (p : X ⟶ X) :
    RibbonCategory.leftCoevaluation X ▷ Xᘁ ≫ (α_ _ _ _).hom ≫
        Xᘁ ◁ ((p ⊗ₘ pᘁ) ≫ RibbonCategory.leftEvaluation X) =
      (λ_ Xᘁ).hom ≫ (pᘁ ≫ pᘁ) ≫ (ρ_ Xᘁ).inv := by
  let := leftExactPairing X
  have h : RibbonCategory.leftCoevaluation X ▷ Xᘁ ≫ (α_ _ _ _).hom ≫
      Xᘁ ◁ RibbonCategory.leftEvaluation X = (λ_ Xᘁ).hom ≫ (ρ_ Xᘁ).inv := by
    rw [← leftExactPairing_evaluation, ← leftExactPairing_coevaluation]
    exact @evaluation_coevaluation V _ _ Xᘁ X (leftExactPairing X)
  rw [tensorHom_def, Category.assoc, ← leftEvaluation_naturality, ← comp_whiskerRight_assoc,
    leftEvaluation_naturality, comp_rightAdjointMate]
  calc RibbonCategory.leftCoevaluation X ▷ Xᘁ ≫ (α_ _ _ _).hom ≫
        Xᘁ ◁ (X ◁ (pᘁ ≫ pᘁ) ≫ RibbonCategory.leftEvaluation X)
      = (RibbonCategory.leftCoevaluation X ▷ Xᘁ ≫ (Xᘁ ⊗ X) ◁ (pᘁ ≫ pᘁ)) ≫ (α_ _ _ _).hom ≫
          Xᘁ ◁ RibbonCategory.leftEvaluation X := by monoidal
    _ = (𝟙_ V ◁ (pᘁ ≫ pᘁ)) ≫ RibbonCategory.leftCoevaluation X ▷ Xᘁ ≫ (α_ _ _ _).hom ≫
          Xᘁ ◁ RibbonCategory.leftEvaluation X := by
        rw [← whisker_exchange, Category.assoc]
    _ = _ := by rw [h]; monoidal

namespace SkeinColours

variable [Preadditive V] {R : Type w} [CommRing R] [Linear R V] (C : SkeinColours V R)

/-- An end coloured by a colour. -/
abbrev lineEnd (a : C.Colour × Bool) : TangleEnd V := Prod.map C.obj id a

/-- The endomorphism of a coloured end by its colour. -/
def endProj : ∀ a : C.Colour × Bool, endObject id (C.lineEnd a) ⟶ endObject id (C.lineEnd a)
  | (a, true) => C.proj a
  | (a, false) => (C.proj a)ᘁ

/-- The line of a pair of colours at a band. -/
abbrev bandEnds (a a' : C.Colour) : List (TangleEnd V) := [(C.obj a, true), (C.obj a', false)]

/-- The line of a pair of colours as a tensor product. -/
abbrev bandIso (a a' : C.Colour) : C.obj a ⊗ (C.obj a')ᘁ ≅ endsObject id (C.bandEnds a a') :=
  whiskerLeftIso (C.obj a) (ρ_ (C.obj a')ᘁ).symm

/-- The turn down through a colour. -/
def bendDown (a : C.Colour) : CouponColour V (C.bandEnds a a) [] :=
  (C.bandIso a a).inv ≫ (C.proj a ⊗ₘ (C.proj a)ᘁ) ≫ RibbonCategory.leftEvaluation (C.obj a)

/-- The turn up through a colour. -/
def bendUp (a : C.Colour) : CouponColour V [] (C.bandEnds a a) :=
  η_ (C.obj a) (C.obj a)ᘁ ≫ (C.proj a ⊗ₘ (C.proj a)ᘁ) ≫ (C.bandIso a a).hom

/-- Two strands, each with the coupon of its colour. -/
def pairDiagram (a a' : C.Colour) :
    SlicedTangle V (CouponColour V) (C.bandEnds a a') (C.bandEnds a a') where
  slices :=
    [⟨[], .coupon (endColour (C.obj a, true) (C.endProj (a, true))), [(C.obj a', false)]⟩,
      ⟨[(C.obj a, true)], .coupon (endColour (C.obj a', false) (C.endProj (a', false))), []⟩]
  isPath := ⟨rfl, rfl, rfl⟩

/-- The coupons of a band with a loop around two colours: the colours below and above it. -/
def bandBoxes (a a' : C.Colour) {W : V} (f : W ⟶ W) :
    BandBoxes (CouponColour V) (C.obj a) (C.obj a') W where
  low := endColour (C.obj a, true) (C.endProj (a, true))
  high := endColour (C.obj a', false) (C.endProj (a', false))
  bottom := cupColour (W, true)
  middle := strandColour f
  top := capColour (W, true)
  lowAbove := endColour (C.obj a, true) (C.endProj (a, true))
  highAbove := endColour (C.obj a', false) (C.endProj (a', false))

/-- The coupons at a port of a coloured end: a turn, an identity and the end of a band cut through
its colour. -/
def portBox : C.Colour × Bool → PortBox (CouponColour V)
  | (a, false) => .outgoing (C.obj a) (C.obj a) (cupColour (C.obj a, false))
      (endColour (C.obj a, false) (𝟙 _)) (C.bendDown a)
  | (a, true) => .incoming (C.obj a) (C.obj a) (C.bendUp a) (endColour (C.obj a, true) (𝟙 _))
      (capColour (C.obj a, false))

/-- The low and the high end at the port of a coloured end have its colour and direction. -/
theorem ends_portBox (a : C.Colour × Bool) :
    (C.portBox a).highEnd = C.lineEnd a ∧ (C.portBox a).lowEnd = C.lineEnd a := by
  obtain ⟨a, _ | _⟩ := a <;> exact ⟨rfl, rfl⟩

/-- The three slices at the port of one end, as a diagram. -/
def endTurn (a : C.Colour × Bool) :
    SlicedTangle V (CouponColour V) [C.lineEnd a] [C.lineEnd a] :=
  SlicedTangle.copy ⟨(C.portBox a).slices [] [], (C.portBox a).isPath_slices [] []⟩
    (by simp [(C.ends_portBox a).1]) (by simp [(C.ends_portBox a).2])

/-- The turns on the ends of a line, from left to right. -/
def lineTurns : ∀ s : List (C.Colour × Bool),
    SlicedTangle V (CouponColour V) (s.map C.lineEnd) (s.map C.lineEnd)
  | [] => SlicedTangle.id []
  | a :: s =>
    ((C.endTurn a).whiskerRight (s.map C.lineEnd)).comp ((lineTurns s).whiskerLeft [C.lineEnd a])

/-- The turns on a line have the slices of its ports. -/
theorem vertexSlices_eq (s : List (C.Colour × Bool)) : ∀ L : List (TangleEnd V),
    vertexSlices L (s.map C.portBox) = (C.lineTurns s).slices.map fun x => x.whisker L [] := by
  induction s with
  | nil => exact fun L => rfl
  | cons a s ih =>
    intro L
    have hm : (s.map C.portBox).map PortBox.highEnd = s.map C.lineEnd :=
      (List.map_map ..).trans (List.map_congr_left fun b _ => (C.ends_portBox b).1)
    simp only [List.map_cons, vertexSlices, lineTurns, SlicedTangle.slices_comp,
      SlicedTangle.slices_whiskerLeft, SlicedTangle.slices_whiskerRight, List.map_append, hm, ih,
      endTurn, SlicedTangle.slices_copy, List.map_map, (C.ends_portBox a).2]
    congr 1
    · obtain ⟨a, _ | _⟩ := a <;>
        simp [portBox, PortBox.slices, SlicedTangle.Slice.whisker]
    · refine List.map_congr_left fun x _ => ?_
      ext1 <;> simp [SlicedTangle.Slice.whisker]

/-- The value of two strands with the coupons of their colours. -/
theorem eval_pairDiagram (a a' : C.Colour) :
    (C.pairDiagram a a').eval id (fun _ _ g => g) =
      (C.bandIso a a').inv ≫ (C.proj a ⊗ₘ (C.proj a')ᘁ) ≫ (C.bandIso a a').hom := by
  change 𝟙 _ ≫ padEnds id [] [(C.obj a', false)]
      (endColour (C.obj a, true) (C.endProj (a, true))) ≫
    𝟙 _ ≫ padEnds id [(C.obj a, true)] []
      (endColour (C.obj a', false) (C.endProj (a', false))) ≫ 𝟙 _ = _
  rw [padEnds_cons, padEnds_nil_left, padEnds_nil_left, padRight_endColour, padRight_endColour,
    tensorHom_def]
  change 𝟙 _ ≫ C.proj a ▷ ((C.obj a')ᘁ ⊗ 𝟙_ V) ≫ 𝟙 _ ≫
    C.obj a ◁ ((C.proj a')ᘁ ▷ 𝟙_ V) ≫ 𝟙 _ = _
  change _ = C.obj a ◁ (ρ_ _).hom ≫
    (C.proj a ▷ _ ≫ C.obj a ◁ (C.proj a')ᘁ) ≫ C.obj a ◁ (ρ_ _).inv
  monoidal

omit [BraidedCategory V] [RibbonCategory V] [Preadditive V] in
/-- An identity coupon between other strands is the identity. -/
private lemma padEnds_endColour_id (l r : List (TangleEnd V)) (a : TangleEnd V) :
    padEnds id l r (endColour a (𝟙 (endObject id a))) = 𝟙 _ := by
  rw [endColour, id_whiskerRight]
  exact padEnds_eqToHom id l r rfl

/-- The value of the turn on one end. -/
theorem eval_endTurn (a : C.Colour × Bool) :
    (C.endTurn a).eval id (fun _ _ g => g) =
      endColour (C.lineEnd a) (C.endProj a ≫ C.endProj a) := by
  obtain ⟨a, _ | _⟩ := a
  · change 𝟙 _ ≫ padEnds id [] [(C.obj a, false)] (cupColour (C.obj a, false)) ≫
      𝟙 _ ≫ padEnds id [(C.obj a, false), (C.obj a, true)] [] (endColour (C.obj a, false) (𝟙 _)) ≫
      𝟙 _ ≫ padEnds id [(C.obj a, false)] [] (C.bendDown a) ≫ 𝟙 _ =
      ((C.proj a)ᘁ ≫ (C.proj a)ᘁ : (C.obj a)ᘁ ⟶ (C.obj a)ᘁ) ▷ 𝟙_ V
    rw [padEnds_endColour_id]
    refine Eq.trans ?_ (show 𝟙 _ ≫ padEnds id [] [(C.obj a, false)] (cupColour (C.obj a, false)) ≫
      𝟙 _ ≫ padEnds id [(C.obj a, false)] [] (C.bendDown a) ≫ 𝟙 _ = _ from ?_)
    · simp only [Category.id_comp]
      exact congrArg _ (Category.id_comp _)
    rw [padEnds_cons, padEnds_nil_left, padEnds_nil_left, bendDown]
    suffices key : ∀ (X : V) (p : X ⟶ X) (q : (Xᘁ : V) ⟶ (Xᘁ : V)), q = pᘁ →
      𝟙 _ ≫ ((λ_ _).inv ≫ (RibbonCategory.leftCoevaluation X ≫
          (Xᘁ : V) ◁ (ρ_ X).inv) ▷ ((Xᘁ : V) ⊗ 𝟙_ V) ≫
        (α_ _ _ _).hom ≫ (Xᘁ : V) ◁ ((α_ _ _ _).hom ≫ X ◁ (λ_ _).hom)) ≫
      𝟙 _ ≫ (Xᘁ : V) ◁ ((X ◁ ((Xᘁ : V) ◁ (λ_ _).inv ≫ (α_ _ _ _).inv) ≫
          (α_ _ _ _).inv) ≫
        (X ◁ (ρ_ (Xᘁ : V)).hom ≫ (p ⊗ₘ q) ≫ RibbonCategory.leftEvaluation X) ▷ 𝟙_ V ≫
          (λ_ _).hom) ≫ 𝟙 _ = (q ≫ q) ▷ 𝟙_ V from key _ _ _ rfl
    intro X p q hq
    subst hq
    have h := turn_down X p
    calc _ = (λ_ _).inv ▷ 𝟙_ V ≫ (RibbonCategory.leftCoevaluation X ▷ (Xᘁ : V) ≫
          (α_ _ _ _).hom ≫ (Xᘁ : V) ◁ ((p ⊗ₘ pᘁ) ≫
            RibbonCategory.leftEvaluation X)) ▷ 𝟙_ V ≫ (ρ_ _).hom ▷ 𝟙_ V := by
          monoidal
      _ = _ := by rw [h]; monoidal
  · change 𝟙 _ ≫ padEnds id [] [(C.obj a, true)] (C.bendUp a) ≫
      𝟙 _ ≫ padEnds id [] [(C.obj a, false), (C.obj a, true)] (endColour (C.obj a, true) (𝟙 _)) ≫
      𝟙 _ ≫ padEnds id [(C.obj a, true)] [] (capColour (C.obj a, false)) ≫ 𝟙 _ =
      (C.proj a ≫ C.proj a) ▷ 𝟙_ V
    rw [padEnds_endColour_id]
    refine Eq.trans ?_ (show 𝟙 _ ≫ padEnds id [] [(C.obj a, true)] (C.bendUp a) ≫
      𝟙 _ ≫ padEnds id [(C.obj a, true)] [] (capColour (C.obj a, false)) ≫ 𝟙 _ = _ from ?_)
    · simp only [Category.id_comp]
      exact congrArg _ (Category.id_comp _)
    rw [padEnds_cons, padEnds_nil_left, padEnds_nil_left, bendUp]
    suffices key : ∀ (X : V) (p : X ⟶ X) (q : (Xᘁ : V) ⟶ (Xᘁ : V)), q = pᘁ →
      𝟙 _ ≫ ((λ_ _).inv ≫ (η_ X (Xᘁ : V) ≫ (p ⊗ₘ q) ≫
          X ◁ (ρ_ (Xᘁ : V)).inv) ▷ (X ⊗ 𝟙_ V) ≫
        (α_ _ _ _).hom ≫ X ◁ ((α_ _ _ _).hom ≫ (Xᘁ : V) ◁ (λ_ _).hom)) ≫
      𝟙 _ ≫ X ◁ (((Xᘁ : V) ◁ (X ◁ (λ_ _).inv ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv) ≫
        ((Xᘁ : V) ◁ (ρ_ X).hom ≫ ε_ X (Xᘁ : V)) ▷ 𝟙_ V ≫ (λ_ _).hom) ≫ 𝟙 _ =
      (p ≫ p) ▷ 𝟙_ V from key _ _ _ rfl
    intro X p q hq
    subst hq
    have h := turn_up X p
    calc _ = (λ_ _).inv ▷ 𝟙_ V ≫ ((η_ X (Xᘁ : V) ≫ (p ⊗ₘ pᘁ)) ▷
          X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X (Xᘁ : V)) ▷ 𝟙_ V ≫ (ρ_ _).hom ▷ 𝟙_ V := by
          monoidal
      _ = _ := by rw [h]; monoidal

variable [MonoidalPreadditive V] [MonoidalLinear R V]

omit [RightRigidCategory V] [BraidedCategory V] [RibbonCategory V] in
/-- Scalars come out of a tensor product of morphisms. -/
private lemma smul_tensor_smul {X Y X' Y' : V} (c d : R) (f : X ⟶ Y) (g : X' ⟶ Y') :
    (c • f) ⊗ₘ (d • g) = (c * d) • (f ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]

/-- The endomorphism of a coloured end is idempotent up to a scalar. -/
theorem exists_endProj_comp (a : C.Colour × Bool) :
    ∃ r : R, r ≠ 0 ∧ C.endProj a ≫ C.endProj a = r • C.endProj a := by
  obtain ⟨r, hr, h⟩ := C.exists_proj_comp a.1
  refine ⟨r, hr, ?_⟩
  obtain ⟨a, _ | _⟩ := a
  · change (C.proj a)ᘁ ≫ (C.proj a)ᘁ = r • (C.proj a)ᘁ
    rw [← comp_rightAdjointMate, h]
    simp [rightAdjointMate]
  · exact h

variable [IsDomain R]

/-- A pair of colours is idempotent up to a scalar. -/
theorem exists_pairProj_comp (a a' : C.Colour) :
    ∃ r : R, r ≠ 0 ∧ (C.proj a ⊗ₘ (C.proj a')ᘁ) ≫ (C.proj a ⊗ₘ (C.proj a')ᘁ) =
      r • (C.proj a ⊗ₘ (C.proj a')ᘁ) := by
  obtain ⟨r, hr, h⟩ := C.exists_endProj_comp (a, true)
  obtain ⟨r', hr', h'⟩ := C.exists_endProj_comp (a', false)
  replace h : C.proj a ≫ C.proj a = r • C.proj a := h
  replace h' : (C.proj a')ᘁ ≫ (C.proj a')ᘁ = r' • (C.proj a')ᘁ := h'
  refine ⟨r * r', mul_ne_zero hr hr', ?_⟩
  rw [tensorHom_comp_tensorHom, h, h', tensorHom_def, tensorHom_def]
  simp [smul_smul, mul_comm]

/-- A combination of the loops of a level has at every pair of colours of the level, cut by its
colours, the value of the turn through the colour if they are equal, and zero otherwise, up to
non-zero scalars. -/
theorem exists_band_relation :
    ∃ c : ℕ, ∀ N, ∃ (m : ℕ) (W : Fin m → V) (f : ∀ j, W j ⟶ W j) (w : Fin m → R),
      (∀ j, C.lvl (W j) ≤ c * (N + 1)) ∧
      (∀ a ∈ C.colours N, ∀ a' ∈ C.colours N, a ≠ a' →
        ∑ j, w j • (bandDiagram (C.bandBoxes a a' (f j))).eval id (fun _ _ g => g) = 0) ∧
      ∀ a ∈ C.colours N, ∃ z : R, z ≠ 0 ∧
        ∑ j, w j • (bandDiagram (C.bandBoxes a a (f j))).eval id (fun _ _ g => g) =
          z • (cutDiagram (C.bendDown a) (C.bendUp a)).eval id (fun _ _ g => g) := by
  obtain ⟨c, hc⟩ := C.exists_loops
  refine ⟨c, fun N => ?_⟩
  obtain ⟨m, W, f, w, hW, hne, heq⟩ := hc N
  have key : ∀ a a', ∃ r : R, r ≠ 0 ∧
      ∑ j, w j • (bandDiagram (C.bandBoxes a a' (f j))).eval id (fun _ _ g => g) =
        r • ((C.bandIso a a').inv ≫ ((C.proj a ⊗ₘ (C.proj a')ᘁ) ≫
          ∑ j, w j • loopEndomorphism (C.obj a ⊗ (C.obj a')ᘁ) (f j)) ≫
            (C.bandIso a a').hom) := by
    intro a a'
    obtain ⟨r, hr, hP⟩ := C.exists_pairProj_comp a a'
    refine ⟨r, hr, ?_⟩
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show bandDiagram (C.bandBoxes a a' (f j)) =
        (C.pairDiagram a a').comp ((bandLoop _ _ (f j)).comp (C.pairDiagram a a')) from rfl,
      SlicedTangle.eval_comp, SlicedTangle.eval_comp, eval_bandLoop, C.eval_pairDiagram]
    have hι : (C.bandIso a a').hom ≫ loopEndomorphism (endsObject id (C.bandEnds a a')) (f j) ≫
        (C.bandIso a a').inv = loopEndomorphism (C.obj a ⊗ (C.obj a')ᘁ) (f j) := by
      rw [loopEndomorphism_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
    simp only [Category.assoc]
    rw [reassoc_of% hι, ← loopEndomorphism_naturality_assoc, reassoc_of% hP]
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]
  refine ⟨m, W, f, w, hW, fun a ha a' ha' h => ?_, fun a ha => ?_⟩
  · obtain ⟨r, -, hr⟩ := key a a'
    rw [hr, hne a ha a' ha' h, Limits.zero_comp, Limits.comp_zero]
    exact smul_zero r
  · obtain ⟨r, hr0, hr⟩ := key a a
    obtain ⟨z, hz, hza⟩ := heq a ha
    refine ⟨r * z, mul_ne_zero hr0 hz, ?_⟩
    rw [hr, hza, show cutDiagram (C.bendDown a) (C.bendUp a) =
        (couponDiagram (C.bendDown a)).comp (couponDiagram (C.bendUp a)) from rfl,
      SlicedTangle.eval_comp, eval_couponDiagram, eval_couponDiagram, bendDown, bendUp]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, smul_smul]
    exact congrArg (fun g => (r * z) • ((C.bandIso a a).inv ≫ g))
      (Category.assoc _ _ _).symm

/-- The turns on a line pass its morphisms through the colours, up to a scalar. -/
theorem exists_eval_lineTurns : ∀ s : List (C.Colour × Bool), ∃ r : R, r ≠ 0 ∧
    (C.lineTurns s).eval id (fun _ _ g => g) = r • endsProj C.proj s
  | [] => ⟨1, one_ne_zero, (SlicedTangle.eval_id _ _ _).trans (one_smul R _).symm⟩
  | a :: s => by
    obtain ⟨r, hr, h⟩ := exists_eval_lineTurns s
    obtain ⟨r', hr', h'⟩ := C.exists_endProj_comp a
    refine ⟨r' * r, mul_ne_zero hr' hr, ?_⟩
    refine (SlicedTangle.eval_comp id _ ((C.endTurn a).whiskerRight (s.map C.lineEnd))
      ((C.lineTurns s).whiskerLeft [C.lineEnd a])).trans ?_
    rw [SlicedTangle.eval_whiskerRight, SlicedTangle.eval_whiskerLeft, C.eval_endTurn,
      padRight_endColour, h', h]
    have hleft : ∀ g : C.lineObject s ⟶ C.lineObject s,
        padLeft id [C.lineEnd a] g = endObject id (C.lineEnd a) ◁ g := fun g => by
      change (endObject id (C.lineEnd a) ◁ (λ_ _).inv ≫ (α_ _ _ _).inv) ≫
        (endObject id (C.lineEnd a) ⊗ 𝟙_ V) ◁ g ≫
          (α_ _ _ _).hom ≫ endObject id (C.lineEnd a) ◁ (λ_ _).hom = _
      monoidal
    rw [hleft]
    have hcons : endsProj C.proj (a :: s) = C.endProj a ⊗ₘ endsProj C.proj s := by
      obtain ⟨a, _ | _⟩ := a <;> rfl
    rw [hcons]
    exact (tensorHom_def _ _).symm.trans (smul_tensor_smul r' r _ _)

/-- Morphisms through the colours are fixed by them up to a scalar. -/
theorem exists_endsProj_comp_eq (s : List (C.Colour × Bool)) : ∃ r : R, r ≠ 0 ∧
    ∀ ψ ∈ C.invariants s, endsProj C.proj s ≫ ψ = r • ψ := by
  suffices h : ∃ r : R, r ≠ 0 ∧ endsProj C.proj s ≫ endsProj C.proj s = r • endsProj C.proj s by
    obtain ⟨r, hr, h⟩ := h
    refine ⟨r, hr, ?_⟩
    rintro _ ⟨g, rfl⟩
    simp only [Linear.leftComp_apply, ← Category.assoc, h, Linear.smul_comp]
  induction s with
  | nil => exact ⟨1, one_ne_zero, (Category.comp_id _).trans (one_smul R _).symm⟩
  | cons a s ih =>
    obtain ⟨r, hr, h⟩ := ih
    obtain ⟨r', hr', h'⟩ := C.exists_endProj_comp a
    refine ⟨r' * r, mul_ne_zero hr' hr, ?_⟩
    obtain ⟨a, _ | _⟩ := a <;>
    · simp only [endProj] at h'
      simp only [endsProj]
      exact ((tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (· ⊗ₘ ·) h' h)).trans
        (smul_tensor_smul r' r _ _)

/-- The value at a vertex with the ports of coloured ends: the composite of the two morphisms, up
to a non-zero scalar that does not depend on them. -/
theorem exists_eval_vertexDiagram (s : List (C.Colour × Bool)) : ∃ r : R, r ≠ 0 ∧
    ∀ (φ : 𝟙_ V ⟶ C.lineObject s), ∀ ψ ∈ C.invariants s,
    ∀ (high : CouponColour V [] ((s.map C.portBox).map PortBox.highEnd))
      (low : CouponColour V ((s.map C.portBox).map PortBox.lowEnd) []), HEq high φ → HEq low ψ →
      (vertexDiagram (s.map C.portBox) high low).eval id (fun _ _ g => g) = r • (φ ≫ ψ) := by
  obtain ⟨r, hr, h⟩ := C.exists_eval_lineTurns s
  obtain ⟨r', hr', h'⟩ := C.exists_endsProj_comp_eq s
  refine ⟨r * r', mul_ne_zero hr hr', fun φ ψ hψ high low hhigh hlow => ?_⟩
  have hd : vertexDiagram (s.map C.portBox) high low =
      (couponDiagram (s := []) (t := s.map C.lineEnd) φ).comp
        ((C.lineTurns s).comp (couponDiagram (s := s.map C.lineEnd) (t := []) ψ)) := by
    have e₁ : (s.map C.portBox).map PortBox.highEnd = s.map C.lineEnd :=
      (List.map_map ..).trans (List.map_congr_left fun b _ => (C.ends_portBox b).1)
    have e₂ : (s.map C.portBox).map PortBox.lowEnd = s.map C.lineEnd :=
      (List.map_map ..).trans (List.map_congr_left fun b _ => (C.ends_portBox b).2)
    have hs₁ : ∀ {t t' : List (TangleEnd V)} (g : CouponColour V [] t) (g' : CouponColour V [] t'),
        t = t' → HEq g g' → (⟨[], .coupon g, []⟩ : SlicedTangle.Slice V (CouponColour V)) =
          ⟨[], .coupon g', []⟩ := by
      intro t t' g g' e hg
      cases e
      cases hg
      rfl
    have hs₂ : ∀ {t t' : List (TangleEnd V)} (g : CouponColour V t []) (g' : CouponColour V t' []),
        t = t' → HEq g g' → (⟨[], .coupon g, []⟩ : SlicedTangle.Slice V (CouponColour V)) =
          ⟨[], .coupon g', []⟩ := by
      intro t t' g g' e hg
      cases e
      cases hg
      rfl
    ext1
    simp only [vertexDiagram, SlicedTangle.slices_comp, couponDiagram, List.singleton_append,
      C.vertexSlices_eq, SlicedTangle.Slice.whisker_nil, List.map_id']
    rw [hs₁ high φ e₁ hhigh, hs₂ low ψ e₂ hlow]
  rw [hd]
  refine (SlicedTangle.eval_comp id _ _ _).trans ?_
  refine (congrArg₂ (· ≫ ·) (eval_couponDiagram (s := []) (t := s.map C.lineEnd) φ)
    ((SlicedTangle.eval_comp id _ _ _).trans
    (congrArg₂ (· ≫ ·) h (eval_couponDiagram (s := s.map C.lineEnd) (t := []) ψ)))).trans ?_
  change φ ≫ (r • endsProj C.proj s) ≫ ψ = _
  rw [Linear.smul_comp, h' ψ hψ, smul_smul, Linear.comp_smul]

end SkeinColours

end Canon.Skein

end

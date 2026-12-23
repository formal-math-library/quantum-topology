import Canon.Other.Proofs.Knot.Tangle.SlicedMove
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationCalculus
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LeftDuality
import Canon.Other.Proofs.Lemmas.Category.Ribbon.TwistedPairing

/-!
# The evaluation is invariant under the Turaev moves
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {κ : Type w} (F : κ → C)

namespace SlicedTangle

open RibbonCategory

/-- The exact pairing that goes with the minimum whose left end is `a`. -/
@[instance_reducible]
def endPairing : ∀ a : TangleEnd κ, ExactPairing (endObject F a) (endObject F a.flip)
  | (c, true) => (HasRightDual.exact : ExactPairing (F c) (F c)ᘁ)
  | (c, false) => leftExactPairing (F c)

lemma cupMap_eq : ∀ a : TangleEnd κ,
    cupMap F a = @coevaluation _ _ _ (endObject F a) (endObject F a.flip) (endPairing F a)
  | (c, true) => rfl
  | (c, false) => (leftExactPairing_coevaluation (F c)).symm

lemma capMap_flip_eq : ∀ a : TangleEnd κ,
    HEq (capMap F a.flip)
      (@evaluation _ _ _ (endObject F a) (endObject F a.flip) (endPairing F a))
  | (c, true) => HEq.rfl
  | (c, false) => HEq.rfl

lemma capMap_eq_twisted : ∀ a : TangleEnd κ,
    capMap F a =
      twistedPairing (@evaluation _ _ _ (endObject F a) (endObject F a.flip) (endPairing F a))
  | (c, true) => rfl
  | (c, false) => evaluation_eq_twisted (F c)

lemma capMap_eq_twisted_inv : ∀ a : TangleEnd κ,
    capMap F a = (twist (endObject F a)).inv ▷ endObject F a.flip ≫
      (β_ (endObject F a.flip) (endObject F a)).inv ≫
      @evaluation _ _ _ (endObject F a) (endObject F a.flip) (endPairing F a)
  | (c, true) => leftEvaluation_eq (F c)
  | (c, false) => evaluation_eq_twisted_inv (F c)

lemma cupMap_flip_eq_twisted : ∀ a : TangleEnd κ,
    HEq (cupMap F a.flip)
      (cupMap F a ≫ (β_ (endObject F a) (endObject F a.flip)).hom ≫
        endObject F a.flip ◁ (twist (endObject F a)).hom)
  | (c, true) => HEq.rfl
  | (c, false) => heq_of_eq (coevaluation_eq_twisted (F c))

lemma cupMap_flip_eq_twisted_inv : ∀ a : TangleEnd κ,
    HEq (cupMap F a.flip)
      (cupMap F a ≫ (β_ (endObject F a.flip) (endObject F a)).inv ≫
        endObject F a.flip ◁ (twist (endObject F a)).inv)
  | (c, true) => heq_of_eq (leftCoevaluation_eq (F c))
  | (c, false) => heq_of_eq (coevaluation_eq_twisted_inv (F c))

variable {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))

/-- Two words are evaluated alike. -/
def EvalEq (w w' : List (Slice κ Coupon)) : Prop :=
  ∃ (s t : List (TangleEnd κ)) (h : IsPath s w t) (h' : IsPath s w' t),
    evalPath F G w h = evalPath F G w' h'

lemma IsPath.src_unique {s s' t t' : List (TangleEnd κ)} {w : List (Slice κ Coupon)}
    (hw : w ≠ []) (h : IsPath s w t) (h' : IsPath s' w t') : s = s' :=
  match w, hw, h, h' with
  | _ :: _, _, h, h' => h.1.symm.trans h'.1

lemma evalEq_step {w w' : List (Slice κ Coupon)} (e : EvalEq F G w w')
    {u v v' : List (TangleEnd κ)} (l r : List (TangleEnd κ))
    (h : IsPath u (w.map (Slice.whisker · l r)) v)
    (h' : IsPath u (w'.map (Slice.whisker · l r)) v') :
    ∃ hv : v = v', evalPath F G _ h ≫ eqToHom (congrArg (endsObject F) hv) =
      evalPath F G _ h' := by
  obtain ⟨s, t, p, p', hp⟩ := e
  rcases eq_or_ne w [] with rfl | hw
  · rcases eq_or_ne w' [] with rfl | hw'
    · exact ⟨(show u = v from h).symm.trans h', by simp [evalPath]⟩
    · obtain rfl := (IsPath.src_unique (by simpa using hw') (p'.whisker l r) h')
      obtain rfl := IsPath.tgt_unique (p.whisker l r) h
      obtain rfl := IsPath.tgt_unique (p'.whisker l r) h'
      exact ⟨rfl, by rw [evalPath_whisker F G l r p, evalPath_whisker F G l r p', hp]; simp⟩
  · obtain rfl := (IsPath.src_unique (by simpa using hw) (p.whisker l r) h)
    obtain rfl := IsPath.tgt_unique (p.whisker l r) h
    obtain rfl := IsPath.tgt_unique (p'.whisker l r) h'
    exact ⟨rfl, by rw [evalPath_whisker F G l r p, evalPath_whisker F G l r p', hp]; simp⟩

lemma eval_eq_of_step {R : List (Slice κ Coupon) → List (Slice κ Coupon) → Prop}
    (hR : ∀ w w', R w w' → EvalEq F G w w') {s t : List (TangleEnd κ)}
    {d d' : SlicedTangle κ Coupon s t} (h : Step R d d') : d.eval F G = d'.eval F G := by
  obtain ⟨b, a, w, w', l, r, hw, hd, hd'⟩ := h
  obtain ⟨ds, dp⟩ := d
  obtain ⟨ds', dp'⟩ := d'
  obtain rfl : ds = _ := hd
  obtain rfl : ds' = _ := hd'
  obtain ⟨u, hb, hwa⟩ := isPath_append_iff.1 dp
  obtain ⟨v, hw₁, ha⟩ := isPath_append_iff.1 hwa
  obtain ⟨u', hb', hwa'⟩ := isPath_append_iff.1 dp'
  obtain ⟨v', hw₁', ha'⟩ := isPath_append_iff.1 hwa'
  obtain rfl := IsPath.tgt_unique hb hb'
  obtain ⟨rfl, he⟩ := evalEq_step F G (hR w w' hw) l r hw₁ hw₁'
  change evalPath F G _ dp = evalPath F G _ dp'
  rw [evalPath_append F G hb hwa dp, evalPath_append F G hb hwa' dp',
    evalPath_append F G hw₁ ha hwa, evalPath_append F G hw₁' ha' hwa']
  simp [← he]

lemma eval_eq_of_locallyEquivalent {R : List (Slice κ Coupon) → List (Slice κ Coupon) → Prop}
    (hR : ∀ w w', R w w' → EvalEq F G w w') {s t : List (TangleEnd κ)}
    {d d' : SlicedTangle κ Coupon s t} (h : LocallyEquivalent R d d') :
    d.eval F G = d'.eval F G := by
  induction h with
  | rel x y h => exact eval_eq_of_step F G hR h
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

open Generator in
lemma evalEq_crossingPair (a b : TangleEnd κ) (o : Bool) :
    EvalEq F G [⟨[], crossing a b o, []⟩, ⟨[], crossing b a !o, []⟩] [] := by
  refine ⟨[a, b], [a, b], ⟨rfl, rfl, rfl⟩, rfl, ?_⟩
  change 𝟙 (endsObject F [a, b]) ≫ Slice.eval F G ⟨[], crossing a b o, []⟩ ≫
    𝟙 (endsObject F [b, a]) ≫ Slice.eval F G ⟨[], crossing b a !o, []⟩ ≫
    𝟙 (endsObject F [a, b]) = 𝟙 (endsObject F [a, b])
  rcases o <;> simp only [Slice.eval, padEnds, Generator.eval, crossingMap, Generator.src,
    Generator.tgt, Slice.tgt, List.nil_append, List.cons_append,
    tensorList_cons, tensorList_nil, tensorListAppendIso_cons,
    tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Bool.not_false, Bool.not_true]
  · calc
      _ = 𝟙 _ ⊗≫ ((β_ (endObject F b) (endObject F a)).inv ≫
            (β_ (endObject F b) (endObject F a)).hom) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [Iso.inv_hom_id]; monoidal
  · calc
      _ = 𝟙 _ ⊗≫ ((β_ (endObject F a) (endObject F b)).hom ≫
            (β_ (endObject F a) (endObject F b)).inv) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [Iso.hom_inv_id]; monoidal

open Generator in
lemma evalEq_triangle (a b c : TangleEnd κ) :
    EvalEq F G
      [⟨[], crossing a b true, [c]⟩, ⟨[b], crossing a c true, []⟩, ⟨[], crossing b c true, [a]⟩]
      [⟨[a], crossing b c true, []⟩, ⟨[], crossing a c true, [b]⟩, ⟨[c], crossing a b true, []⟩] :=
          by
  refine ⟨[a, b, c], [c, b, a], ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  change 𝟙 (endsObject F [a, b, c]) ≫ Slice.eval F G ⟨[], crossing a b true, [c]⟩ ≫
      𝟙 (endsObject F [b, a, c]) ≫ Slice.eval F G ⟨[b], crossing a c true, []⟩ ≫
      𝟙 (endsObject F [b, c, a]) ≫ Slice.eval F G ⟨[], crossing b c true, [a]⟩ ≫
      𝟙 (endsObject F [c, b, a]) =
    𝟙 (endsObject F [a, b, c]) ≫ Slice.eval F G ⟨[a], crossing b c true, []⟩ ≫
      𝟙 (endsObject F [a, c, b]) ≫ Slice.eval F G ⟨[], crossing a c true, [b]⟩ ≫
      𝟙 (endsObject F [c, a, b]) ≫ Slice.eval F G ⟨[c], crossing a b true, []⟩ ≫
      𝟙 (endsObject F [c, b, a])
  simp only [Slice.eval, padEnds, Generator.eval, crossingMap, Generator.src,
    Generator.tgt, Slice.tgt, List.nil_append, List.cons_append,
    tensorList_cons, tensorList_nil, tensorListAppendIso_cons,
    tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  have h := BraidedCategory.yang_baxter' (endObject F a) (endObject F b) (endObject F c)
  calc
    _ = 𝟙 _ ⊗≫ ((β_ (endObject F a) (endObject F b)).hom ▷ endObject F c ⊗≫
          endObject F b ◁ (β_ (endObject F a) (endObject F c)).hom ⊗≫
          (β_ (endObject F b) (endObject F c)).hom ▷ endObject F a) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [h]; monoidal

open Generator in
lemma evalEq_zigzagLeft : ∀ a : TangleEnd κ,
    EvalEq F G [⟨[a], cup a.flip, []⟩, ⟨[], cap a, [a]⟩] []
  | (c, d) => by
    refine ⟨[(c, d)], [(c, d)], ⟨rfl, ?_, ?_⟩, rfl, ?_⟩
    · simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    · simp [Slice.tgt, Generator.tgt, IsPath]
    cases d
    · change 𝟙 (endsObject F [(c, false)]) ≫ Slice.eval F G ⟨[(c, false)], cup (c, true), []⟩ ≫
        𝟙 (endsObject F [(c, false), (c, true), (c, false)]) ≫
        Slice.eval F G ⟨[], cap (c, false), [(c, false)]⟩ ≫
        𝟙 (endsObject F [(c, false)]) = 𝟙 (endsObject F [(c, false)])
      simp only [Slice.eval, padEnds, Generator.eval, cupMap, capMap, Generator.src,
        Generator.tgt, Slice.tgt, List.nil_append, List.cons_append,
        tensorList_cons, tensorList_nil, tensorListAppendIso_cons,
        tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
        whiskerLeftIso_hom, whiskerLeftIso_inv]
      dsimp [TangleEnd.flip, endObject]
      calc
        _ = 𝟙 _ ⊗≫ (((F c)ᘁ : C) ◁ η_ (F c) (F c)ᘁ ⊗≫ ε_ (F c) (F c)ᘁ ▷ ((F c)ᘁ : C)) ▷ 𝟙_ C ⊗≫
            𝟙 _ := by
          monoidal
        _ = _ := by rw [coevaluation_evaluation'']; monoidal
    · change 𝟙 (endsObject F [(c, true)]) ≫ Slice.eval F G ⟨[(c, true)], cup (c, false), []⟩ ≫
        𝟙 (endsObject F [(c, true), (c, false), (c, true)]) ≫
        Slice.eval F G ⟨[], cap (c, true), [(c, true)]⟩ ≫
        𝟙 (endsObject F [(c, true)]) = 𝟙 (endsObject F [(c, true)])
      simp only [Slice.eval, padEnds, Generator.eval, cupMap, capMap, Generator.src,
        Generator.tgt, Slice.tgt, List.nil_append, List.cons_append,
        tensorList_cons, tensorList_nil, tensorListAppendIso_cons,
        tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
        whiskerLeftIso_hom, whiskerLeftIso_inv]
      dsimp [TangleEnd.flip, endObject]
      let := leftExactPairing (F c)
      rw [← leftExactPairing_evaluation, ← leftExactPairing_coevaluation]
      calc
        _ = 𝟙 _ ⊗≫ (F c ◁ η_ (F c)ᘁ (F c) ⊗≫ ε_ (F c)ᘁ (F c) ▷ F c) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
          monoidal
        _ = _ := by rw [coevaluation_evaluation'']; monoidal

open Generator in
lemma evalEq_slideCup (x a : TangleEnd κ) (o : Bool) :
    EvalEq F G
      [⟨[x], cup a, []⟩, ⟨[], crossing x a o, [a.flip]⟩, ⟨[a], crossing x a.flip o, []⟩]
      [⟨[], cup a, [x]⟩] := by
  refine ⟨[x], [a, a.flip, x], ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
  change 𝟙 (endsObject F [x]) ≫ Slice.eval F G ⟨[x], cup a, []⟩ ≫
      𝟙 (endsObject F [x, a, a.flip]) ≫ Slice.eval F G ⟨[], crossing x a o, [a.flip]⟩ ≫
      𝟙 (endsObject F [a, x, a.flip]) ≫ Slice.eval F G ⟨[a], crossing x a.flip o, []⟩ ≫
      𝟙 (endsObject F [a, a.flip, x]) =
    𝟙 (endsObject F [x]) ≫ Slice.eval F G ⟨[], cup a, [x]⟩ ≫ 𝟙 (endsObject F [a, a.flip, x])
  cases o <;>
    simp only [Slice.eval, padEnds, Generator.eval, crossingMap, Generator.src, Generator.tgt,
      Slice.tgt, List.nil_append, List.cons_append,
      tensorList_cons, tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv]
  · calc
      _ = 𝟙 _ ⊗≫ (endObject F x ◁ cupMap F a ≫
            (β_ (endObject F a ⊗ endObject F a.flip) (endObject F x)).inv) ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_left_inv]; monoidal
      _ = _ := by
        rw [BraidedCategory.braiding_inv_naturality_right, braiding_inv_tensorUnit_left]
        monoidal
  · calc
      _ = 𝟙 _ ⊗≫ (endObject F x ◁ cupMap F a ≫
            (β_ (endObject F x) (endObject F a ⊗ endObject F a.flip)).hom) ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_right_hom]; monoidal
      _ = _ := by
        rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
        monoidal

open Generator in
lemma evalEq_zigzagRight : ∀ a : TangleEnd κ,
    EvalEq F G [⟨[], cup a, [a]⟩, ⟨[a], cap a.flip, []⟩] []
  | (c, d) => by
    refine ⟨[(c, d)], [(c, d)], ⟨rfl, ?_, ?_⟩, rfl, ?_⟩
    · simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    · simp [Slice.tgt, Generator.tgt, IsPath]
    cases d
    · change 𝟙 (endsObject F [(c, false)]) ≫ Slice.eval F G ⟨[], cup (c, false), [(c, false)]⟩ ≫
        𝟙 (endsObject F [(c, false), (c, true), (c, false)]) ≫
        Slice.eval F G ⟨[(c, false)], cap (c, true), []⟩ ≫
        𝟙 (endsObject F [(c, false)]) = 𝟙 (endsObject F [(c, false)])
      simp only [Slice.eval, padEnds, Generator.eval, cupMap, capMap, Generator.src,
        Generator.tgt, Slice.tgt, List.nil_append, List.cons_append,
        tensorList_cons, tensorList_nil, tensorListAppendIso_cons,
        tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
        whiskerLeftIso_hom, whiskerLeftIso_inv]
      dsimp [TangleEnd.flip, endObject]
      let := leftExactPairing (F c)
      rw [← leftExactPairing_evaluation, ← leftExactPairing_coevaluation]
      calc
        _ = 𝟙 _ ⊗≫ (η_ (F c)ᘁ (F c) ▷ ((F c)ᘁ : C) ⊗≫
              ((F c)ᘁ : C) ◁ ε_ (F c)ᘁ (F c)) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
          monoidal
        _ = _ := by rw [evaluation_coevaluation'']; monoidal
    · change 𝟙 (endsObject F [(c, true)]) ≫ Slice.eval F G ⟨[], cup (c, true), [(c, true)]⟩ ≫
        𝟙 (endsObject F [(c, true), (c, false), (c, true)]) ≫
        Slice.eval F G ⟨[(c, true)], cap (c, false), []⟩ ≫
        𝟙 (endsObject F [(c, true)]) = 𝟙 (endsObject F [(c, true)])
      simp only [Slice.eval, padEnds, Generator.eval, cupMap, capMap, Generator.src,
        Generator.tgt, Slice.tgt, List.nil_append, List.cons_append,
        tensorList_cons, tensorList_nil, tensorListAppendIso_cons,
        tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
        whiskerLeftIso_hom, whiskerLeftIso_inv]
      dsimp [TangleEnd.flip, endObject]
      calc
        _ = 𝟙 _ ⊗≫ (η_ (F c) (F c)ᘁ ▷ F c ⊗≫ F c ◁ ε_ (F c) (F c)ᘁ) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
          monoidal
        _ = _ := by rw [evaluation_coevaluation'']; monoidal

open Generator in
lemma evalEq_slideCap (x a : TangleEnd κ) (o : Bool) :
    EvalEq F G
      [⟨[], crossing x a o, [a.flip]⟩, ⟨[a], crossing x a.flip o, []⟩, ⟨[], cap a, [x]⟩]
      [⟨[x], cap a, []⟩] := by
  refine ⟨[x, a, a.flip], [x], ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
  change 𝟙 (endsObject F [x, a, a.flip]) ≫ Slice.eval F G ⟨[], crossing x a o, [a.flip]⟩ ≫
      𝟙 (endsObject F [a, x, a.flip]) ≫ Slice.eval F G ⟨[a], crossing x a.flip o, []⟩ ≫
      𝟙 (endsObject F [a, a.flip, x]) ≫ Slice.eval F G ⟨[], cap a, [x]⟩ ≫
      𝟙 (endsObject F [x]) =
    𝟙 (endsObject F [x, a, a.flip]) ≫ Slice.eval F G ⟨[x], cap a, []⟩ ≫ 𝟙 (endsObject F [x])
  cases o <;>
    simp only [Slice.eval, padEnds, Generator.eval, crossingMap, Generator.src, Generator.tgt,
      Slice.tgt, List.nil_append, List.cons_append,
      tensorList_cons, tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv]
  · calc
      _ = 𝟙 _ ⊗≫ ((β_ (endObject F a ⊗ endObject F a.flip) (endObject F x)).inv ≫
            capMap F a ▷ endObject F x) ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_left_inv]; monoidal
      _ = _ := by
        rw [← BraidedCategory.braiding_inv_naturality_right, braiding_inv_tensorUnit_left]
        monoidal
  · calc
      _ = 𝟙 _ ⊗≫ ((β_ (endObject F x) (endObject F a ⊗ endObject F a.flip)).hom ≫
            capMap F a ▷ endObject F x) ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_right_hom]; monoidal
      _ = _ := by
        rw [← BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
        monoidal

open Generator in
lemma evalEq_curl (a : TangleEnd κ) (o : Bool) :
    EvalEq F G [⟨[a], cup a, []⟩, ⟨[], crossing a a o, [a.flip]⟩, ⟨[a], cap a, []⟩]
      [⟨[], cup a.flip, [a]⟩, ⟨[a.flip], crossing a a o, []⟩, ⟨[], cap a.flip, [a]⟩] := by
  obtain ⟨c, d⟩ := a
  refine ⟨[(c, d)], [(c, d)], ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, ?_, ?_, ?_⟩, ?_⟩
  · simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  · simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  · simp [Slice.tgt, Generator.tgt, IsPath]
  cases d <;> cases o
  · let : ExactPairing (endObject F (c, false)) (endObject F (c, true)) := endPairing F (c, false)
    change 𝟙 (endsObject F [(c, false)]) ≫ Slice.eval F G ⟨[(c, false)], cup (c, false), []⟩ ≫
        𝟙 (endsObject F [(c, false), (c, false), (c, true)]) ≫
        Slice.eval F G ⟨[], crossing (c, false) (c, false) false, [(c, true)]⟩ ≫
        𝟙 (endsObject F [(c, false), (c, false), (c, true)]) ≫
        Slice.eval F G ⟨[(c, false)], cap (c, false), []⟩ ≫ 𝟙 (endsObject F [(c, false)]) =
      𝟙 (endsObject F [(c, false)]) ≫ Slice.eval F G ⟨[], cup (c, true), [(c, false)]⟩ ≫
        𝟙 (endsObject F [(c, true), (c, false), (c, false)]) ≫
        Slice.eval F G ⟨[(c, true)], crossing (c, false) (c, false) false, []⟩ ≫
        𝟙 (endsObject F [(c, true), (c, false), (c, false)]) ≫
        Slice.eval F G ⟨[], cap (c, true), [(c, false)]⟩ ≫ 𝟙 (endsObject F [(c, false)])
    simp only [Slice.eval, padEnds, Generator.eval, crossingMap, Generator.src, Generator.tgt,
      Slice.tgt, List.nil_append, List.cons_append,
      tensorList_cons, tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv]
    have h₁ := eq_of_heq (cupMap_flip_eq_twisted_inv F (c, false))
    have h₂ := eq_of_heq (capMap_flip_eq F (c, false))
    erw [h₁, h₂, capMap_eq_twisted_inv, cupMap_eq]
    calc
      _ = 𝟙 _ ⊗≫ (𝟙 (endObject F (c, false)) ⊗≫ endObject F (c, false) ◁ η_ (endObject F (c, false))
          (endObject F (c, true)) ⊗≫ (β_ (endObject F (c, false)) (endObject F (c,
              false))).inv ▷ endObject F (c, true) ⊗≫
            endObject F (c, false) ◁ ((twist (endObject F (c, false))).inv ▷ endObject F (c, true) ≫
                (β_ (endObject F (c, true)) (endObject F (c, false))).inv ≫
                    ε_ (endObject F (c, false)) (endObject F (c, true))) ⊗≫
                        𝟙 (endObject F (c, false))) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (𝟙 (endObject F (c, false)) ⊗≫ (η_ (endObject F (c, false)) (endObject F (c,
          true)) ≫ (β_ (endObject F (c, true)) (endObject F (c, false))).inv ≫ endObject F (c,
              true) ◁ (twist (endObject F (c, false))).inv) ▷ endObject F (c, false) ⊗≫
                  endObject F (c, true) ◁ (β_ (endObject F (c, false)) (endObject F (c,
                      false))).inv ⊗≫
            ε_ (endObject F (c, false)) (endObject F (c, true)) ▷ endObject F (c, false) ⊗≫
                𝟙 (endObject F (c, false))) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
        rw [curl_right_inv, curl_left_inv]
      _ = _ := by monoidal
  · let : ExactPairing (endObject F (c, false)) (endObject F (c, true)) := endPairing F (c, false)
    change 𝟙 (endsObject F [(c, false)]) ≫ Slice.eval F G ⟨[(c, false)], cup (c, false), []⟩ ≫
        𝟙 (endsObject F [(c, false), (c, false), (c, true)]) ≫
        Slice.eval F G ⟨[], crossing (c, false) (c, false) true, [(c, true)]⟩ ≫
        𝟙 (endsObject F [(c, false), (c, false), (c, true)]) ≫
        Slice.eval F G ⟨[(c, false)], cap (c, false), []⟩ ≫ 𝟙 (endsObject F [(c, false)]) =
      𝟙 (endsObject F [(c, false)]) ≫ Slice.eval F G ⟨[], cup (c, true), [(c, false)]⟩ ≫
        𝟙 (endsObject F [(c, true), (c, false), (c, false)]) ≫
        Slice.eval F G ⟨[(c, true)], crossing (c, false) (c, false) true, []⟩ ≫
        𝟙 (endsObject F [(c, true), (c, false), (c, false)]) ≫
        Slice.eval F G ⟨[], cap (c, true), [(c, false)]⟩ ≫ 𝟙 (endsObject F [(c, false)])
    simp only [Slice.eval, padEnds, Generator.eval, crossingMap, Generator.src, Generator.tgt,
      Slice.tgt, List.nil_append, List.cons_append,
      tensorList_cons, tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv]
    have h₁ := eq_of_heq (cupMap_flip_eq_twisted F (c, false))
    have h₂ := eq_of_heq (capMap_flip_eq F (c, false))
    erw [h₁, h₂, capMap_eq_twisted, cupMap_eq]
    calc
      _ = 𝟙 _ ⊗≫ (𝟙 (endObject F (c, false)) ⊗≫ endObject F (c, false) ◁ η_ (endObject F (c, false))
          (endObject F (c, true)) ⊗≫ (β_ (endObject F (c, false)) (endObject F (c,
              false))).hom ▷ endObject F (c, true) ⊗≫
            endObject F (c, false) ◁ twistedPairing (ε_ (endObject F (c, false)) (endObject F (c,
                true))) ⊗≫ 𝟙 (endObject F (c, false))) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (𝟙 (endObject F (c, false)) ⊗≫ (η_ (endObject F (c, false)) (endObject F (c,
          true)) ≫ (β_ (endObject F (c, false)) (endObject F (c, true))).hom ≫ endObject F (c,
              true) ◁ (twist (endObject F (c, false))).hom) ▷ endObject F (c, false) ⊗≫
                  endObject F (c, true) ◁ (β_ (endObject F (c, false)) (endObject F (c,
                      false))).hom ⊗≫
            ε_ (endObject F (c, false)) (endObject F (c, true)) ▷ endObject F (c, false) ⊗≫
                𝟙 (endObject F (c, false))) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
        rw [curl_right, curl_left]
      _ = _ := by monoidal
  · let : ExactPairing (endObject F (c, true)) (endObject F (c, false)) := endPairing F (c, true)
    change 𝟙 (endsObject F [(c, true)]) ≫ Slice.eval F G ⟨[(c, true)], cup (c, true), []⟩ ≫
        𝟙 (endsObject F [(c, true), (c, true), (c, false)]) ≫
        Slice.eval F G ⟨[], crossing (c, true) (c, true) false, [(c, false)]⟩ ≫
        𝟙 (endsObject F [(c, true), (c, true), (c, false)]) ≫
        Slice.eval F G ⟨[(c, true)], cap (c, true), []⟩ ≫ 𝟙 (endsObject F [(c, true)]) =
      𝟙 (endsObject F [(c, true)]) ≫ Slice.eval F G ⟨[], cup (c, false), [(c, true)]⟩ ≫
        𝟙 (endsObject F [(c, false), (c, true), (c, true)]) ≫
        Slice.eval F G ⟨[(c, false)], crossing (c, true) (c, true) false, []⟩ ≫
        𝟙 (endsObject F [(c, false), (c, true), (c, true)]) ≫
        Slice.eval F G ⟨[], cap (c, false), [(c, true)]⟩ ≫ 𝟙 (endsObject F [(c, true)])
    simp only [Slice.eval, padEnds, Generator.eval, crossingMap, Generator.src, Generator.tgt,
      Slice.tgt, List.nil_append, List.cons_append,
      tensorList_cons, tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv]
    have h₁ := eq_of_heq (cupMap_flip_eq_twisted_inv F (c, true))
    have h₂ := eq_of_heq (capMap_flip_eq F (c, true))
    erw [h₁, h₂, capMap_eq_twisted_inv, cupMap_eq]
    calc
      _ = 𝟙 _ ⊗≫ (𝟙 (endObject F (c, true)) ⊗≫ endObject F (c, true) ◁ η_ (endObject F (c, true))
          (endObject F (c, false)) ⊗≫ (β_ (endObject F (c, true)) (endObject F (c,
              true))).inv ▷ endObject F (c, false) ⊗≫
            endObject F (c, true) ◁ ((twist (endObject F (c, true))).inv ▷ endObject F (c, false) ≫
                (β_ (endObject F (c, false)) (endObject F (c, true))).inv ≫
                    ε_ (endObject F (c, true)) (endObject F (c, false))) ⊗≫
                        𝟙 (endObject F (c, true))) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (𝟙 (endObject F (c, true)) ⊗≫ (η_ (endObject F (c, true)) (endObject F (c,
          false)) ≫ (β_ (endObject F (c, false)) (endObject F (c, true))).inv ≫ endObject F (c,
              false) ◁ (twist (endObject F (c, true))).inv) ▷ endObject F (c, true) ⊗≫
                  endObject F (c, false) ◁ (β_ (endObject F (c, true)) (endObject F (c,
                      true))).inv ⊗≫
            ε_ (endObject F (c, true)) (endObject F (c, false)) ▷ endObject F (c, true) ⊗≫
                𝟙 (endObject F (c, true))) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
        rw [curl_right_inv, curl_left_inv]
      _ = _ := by monoidal
  · let : ExactPairing (endObject F (c, true)) (endObject F (c, false)) := endPairing F (c, true)
    change 𝟙 (endsObject F [(c, true)]) ≫ Slice.eval F G ⟨[(c, true)], cup (c, true), []⟩ ≫
        𝟙 (endsObject F [(c, true), (c, true), (c, false)]) ≫
        Slice.eval F G ⟨[], crossing (c, true) (c, true) true, [(c, false)]⟩ ≫
        𝟙 (endsObject F [(c, true), (c, true), (c, false)]) ≫
        Slice.eval F G ⟨[(c, true)], cap (c, true), []⟩ ≫ 𝟙 (endsObject F [(c, true)]) =
      𝟙 (endsObject F [(c, true)]) ≫ Slice.eval F G ⟨[], cup (c, false), [(c, true)]⟩ ≫
        𝟙 (endsObject F [(c, false), (c, true), (c, true)]) ≫
        Slice.eval F G ⟨[(c, false)], crossing (c, true) (c, true) true, []⟩ ≫
        𝟙 (endsObject F [(c, false), (c, true), (c, true)]) ≫
        Slice.eval F G ⟨[], cap (c, false), [(c, true)]⟩ ≫ 𝟙 (endsObject F [(c, true)])
    simp only [Slice.eval, padEnds, Generator.eval, crossingMap, Generator.src, Generator.tgt,
      Slice.tgt, List.nil_append, List.cons_append,
      tensorList_cons, tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv]
    have h₁ := eq_of_heq (cupMap_flip_eq_twisted F (c, true))
    have h₂ := eq_of_heq (capMap_flip_eq F (c, true))
    erw [h₁, h₂, capMap_eq_twisted, cupMap_eq]
    calc
      _ = 𝟙 _ ⊗≫ (𝟙 (endObject F (c, true)) ⊗≫ endObject F (c, true) ◁ η_ (endObject F (c, true))
          (endObject F (c, false)) ⊗≫ (β_ (endObject F (c, true)) (endObject F (c,
              true))).hom ▷ endObject F (c, false) ⊗≫
            endObject F (c, true) ◁ twistedPairing (ε_ (endObject F (c, true)) (endObject F (c,
                false))) ⊗≫ 𝟙 (endObject F (c, true))) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (𝟙 (endObject F (c, true)) ⊗≫ (η_ (endObject F (c, true)) (endObject F (c,
          false)) ≫ (β_ (endObject F (c, true)) (endObject F (c, false))).hom ≫ endObject F (c,
              false) ◁ (twist (endObject F (c, true))).hom) ▷ endObject F (c, true) ⊗≫
                  endObject F (c, false) ◁ (β_ (endObject F (c, true)) (endObject F (c,
                      true))).hom ⊗≫
            ε_ (endObject F (c, true)) (endObject F (c, false)) ▷ endObject F (c, true) ⊗≫
                𝟙 (endObject F (c, true))) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
        rw [curl_right, curl_left]
      _ = _ := by monoidal

/-- Events on different strands commute. -/
lemma evalEq_interchange (g h : Generator κ Coupon) (m : List (TangleEnd κ)) :
    EvalEq F G [⟨[], g, m ++ h.src⟩, ⟨g.tgt ++ m, h, []⟩]
      [⟨g.src ++ m, h, []⟩, ⟨[], g, m ++ h.tgt⟩] := by
  have p : IsPath (g.src ++ (m ++ h.src))
      [⟨[], g, m ++ h.src⟩, ⟨g.tgt ++ m, h, []⟩] (g.tgt ++ (m ++ h.tgt)) :=
    ⟨rfl, by simp [Slice.src, Slice.tgt], by simp [IsPath, Slice.tgt]⟩
  have p' : IsPath (g.src ++ (m ++ h.src))
      [⟨g.src ++ m, h, []⟩, ⟨[], g, m ++ h.tgt⟩] (g.tgt ++ (m ++ h.tgt)) :=
    ⟨by simp [Slice.src], by simp [Slice.src, Slice.tgt], by simp [IsPath, Slice.tgt]⟩
  refine ⟨_, _, p, p', ?_⟩
  have left (r : List (TangleEnd κ)) :
      HEq (Slice.eval F G ⟨[], g, r⟩) (padRight F (g.eval F G) r) :=
    heq_of_eq (padEnds_nil_left F r _)
  have right (l : List (TangleEnd κ)) :
      HEq (Slice.eval F G ⟨l ++ m, h, []⟩) (padLeft F l (padLeft F m (h.eval F G))) :=
    (padEnds_nil_right F (l ++ m) _).trans
      (endsHom_heq F (List.append_assoc _ _ _) (List.append_assoc _ _ _)
        (padLeft_append F _ _ _))
  set k := padLeft F m (h.eval F G) with hk
  have key : padRight F (g.eval F G) (m ++ h.src) ≫ padLeft F g.tgt k =
      padLeft F g.src k ≫ padRight F (g.eval F G) (m ++ h.tgt) := by
    simp only [padLeft, padRight, Category.assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc]
  simp only [evalPath]
  refine eq_of_heq (HEq.trans ?_ ((heq_of_eq key).trans ?_))
  · refine (eqToHom_comp_heq ..).trans ?_
    refine endsComp_heq F (by simp [Slice.src]) (by simp [Slice.tgt]) (by simp) (left _) ?_
    refine (eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans (right _))
  · refine HEq.symm ((eqToHom_comp_heq ..).trans ?_)
    refine endsComp_heq F (by simp [Slice.src]) (by simp [Slice.tgt]) (by simp) (right _) ?_
    refine (eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans (left _))

/-- Each Turaev move leaves the evaluation unchanged. -/
lemma evalEq_of_move {w w' : List (Slice κ Coupon)} (h : Move w w') : EvalEq F G w w' := by
  cases h with
  | interchange g h m => exact evalEq_interchange F G g h m
  | curl a o => exact evalEq_curl F G a o
  | crossingPair a b o => exact evalEq_crossingPair F G a b o
  | triangle a b c => exact evalEq_triangle F G a b c
  | zigzagLeft a => exact evalEq_zigzagLeft F G a
  | zigzagRight a => exact evalEq_zigzagRight F G a
  | slideCup x a o => exact evalEq_slideCup F G x a o
  | slideCap x a o => exact evalEq_slideCap F G x a o

end SlicedTangle

end Canon

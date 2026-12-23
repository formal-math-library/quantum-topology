/-
Tests of the equivalence of sliced tangle diagrams under local moves and of the framed moves of
Turaev.
-/
import Canon.Lemmas.Links3.Tangle.CurlPair
import Canon.Published3.Tangle.SlicedIsotopy
import Canon.Published3.Tangle.Writhe

/-!
# Tests for local moves of sliced tangle diagrams

* The equivalence that a set of replacements generates is the least family of equivalence relations
  which contains the replacements and is compatible with stacking and with vertical strands.  No
  replacements give equality; the moves of regular isotopy give `Diagram.Layered.RegularIsotopic`.
* The framed moves are (T0), (T1) in its framed form, (T2) to (T5); with the slides across coupons
  they are the moves of regular isotopy and the exchange of curls.
* Two opposite curls on one side of a strand cancel.  The framed moves keep the writhe, so one curl
  cannot be removed, and a crossing is not isotopic to two vertical strands.
-/

namespace Published3

open Diagram.Layered SlicedWord

universe u v

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)} {s t r : List (TangleEnd I)}
  {R : List (SimpleTangle I K) → List (SimpleTangle I K) → Prop}

/-! ### Local replacements -/

namespace SlicedTangle

/-- For the moves of regular isotopy the equivalence is regular isotopy. -/
theorem locallyEquivalent_move_iff (T T' : SlicedTangle bot top s t) :
    LocallyEquivalent (Move TangleEnd.flip bot top) T T' ↔ RegularIsotopic T T' :=
  Iff.rfl

/-- Without replacements only equal diagrams are equivalent. -/
theorem locallyEquivalent_false_iff (T T' : SlicedTangle bot top s t) :
    LocallyEquivalent (fun _ _ => False) T T' ↔ T = T' := by
  refine ⟨fun h => ?_, fun h => h ▸ .refl _⟩
  induction h with
  | rel T T' h =>
    obtain ⟨_, _, _, _, _, _, h, -⟩ := h
    exact h.elim
  | refl T => rfl
  | symm T T' _ ih => exact ih.symm
  | trans T T' T'' _ _ ih ih' => exact ih.trans ih'

/-- The relation is an equivalence relation. -/
theorem equivalence_locallyEquivalent :
    Equivalence (LocallyEquivalent (bot := bot) (top := top) (s := s) (t := t) R) :=
  ⟨.refl, .symm, .trans⟩

/-- A replacement of `R` that has the same ends on both sides gives equivalent diagrams. -/
theorem locallyEquivalent_of_rel {T T' : SlicedTangle bot top s t} (h : R T.1 T'.1) :
    LocallyEquivalent R T T' :=
  .of_step (.of_rel h)

/-- Stacks of equivalent diagrams are equivalent. -/
theorem locallyEquivalent_comp {T T' : SlicedTangle bot top s t} {S S' : SlicedTangle bot top t r}
    (h : LocallyEquivalent R T T') (h' : LocallyEquivalent R S S') :
    LocallyEquivalent R (T.comp S) (T'.comp S') :=
  h.comp h'

/-- Equivalent diagrams side by side are equivalent. -/
theorem locallyEquivalent_tensor {s' t' : List (TangleEnd I)} {T T' : SlicedTangle bot top s t}
    {S S' : SlicedTangle bot top s' t'} (h : LocallyEquivalent R T T')
    (h' : LocallyEquivalent R S S') : LocallyEquivalent R (T.tensor S) (T'.tensor S') :=
  h.tensor h'

/-- The relation is contained in every family of equivalence relations that contains the
replacements of `R` and is compatible with stacking and with vertical strands on both sides. -/
theorem locallyEquivalent_least
    {E : ∀ s t : List (TangleEnd I), SlicedTangle bot top s t → SlicedTangle bot top s t → Prop}
    (hE : ∀ s t, Equivalence (E s t))
    (hR : ∀ {s t} (T T' : SlicedTangle bot top s t), R T.1 T'.1 → E s t T T')
    (hcomp : ∀ {s t r} {T T' : SlicedTangle bot top s t} {S S' : SlicedTangle bot top t r},
      E s t T T' → E t r S S' → E s r (T.comp S) (T'.comp S'))
    (hleft : ∀ {s t} (p) {T T' : SlicedTangle bot top s t}, E s t T T' →
      E _ _ (T.whiskerLeft p) (T'.whiskerLeft p))
    (hright : ∀ {s t} (q) {T T' : SlicedTangle bot top s t}, E s t T T' →
      E _ _ (T.whiskerRight q) (T'.whiskerRight q))
    {T T' : SlicedTangle bot top s t} (h : LocallyEquivalent R T T') : E s t T T' := by
  -- a replacement in a diagram of which the replaced part has the ends `x` below
  have key : ∀ {T T' : SlicedTangle bot top s t} {B C M M' : List (SimpleTangle I K)}
      {p q x : List (TangleEnd I)}, R M M' → T.1 = B ++ M.map (Layer.whisker p q) ++ C →
      T'.1 = B ++ M'.map (Layer.whisker p q) ++ C →
      IsPath TangleEnd.flip bot top s B (p ++ x ++ q) → E s t T T' := by
    rintro ⟨w, h⟩ ⟨w', h'⟩ B C M M' p q x hM rfl rfl hB
    obtain ⟨v, hv, hC⟩ := isPath_append_iff.1 h
    obtain ⟨u, hu, hm⟩ := isPath_append_iff.1 hv
    obtain rfl := isPath_unique hB hu
    obtain ⟨v', hv', hC'⟩ := isPath_append_iff.1 h'
    obtain ⟨u', hu', hm'⟩ := isPath_append_iff.1 hv'
    obtain rfl := isPath_unique hB hu'
    obtain ⟨y, rfl, hy⟩ := exists_isPath_of_whisker hm
    obtain rfl := isPath_unique_bottom hC hC'
    obtain ⟨y', e, hy'⟩ := exists_isPath_of_whisker hm'
    obtain rfl : y = y' := List.append_cancel_left (List.append_cancel_right e)
    have h1 := hcomp (hcomp ((hE _ _).refl ⟨B, hB⟩)
      (hright q (hleft p (hR (⟨M, hy⟩ : SlicedTangle bot top x y) ⟨M', hy'⟩ hM))))
      ((hE _ _).refl ⟨C, hC⟩)
    refine (congrArg₂ (E _ _) (Subtype.ext ?_) (Subtype.ext ?_)).mp h1
    · exact congrArg (B ++ · ++ C) ((map_whisker_map_whisker [] q p [] M).trans (by simp))
    · exact congrArg (B ++ · ++ C) ((map_whisker_map_whisker [] q p [] M').trans (by simp))
  -- the ends below the replaced part, when it is not empty
  have ends : ∀ {w : List (SimpleTangle I K)} {B C M : List (SimpleTangle I K)}
      {l : SimpleTangle I K} {p q : List (TangleEnd I)}, IsPath TangleEnd.flip bot top s w t →
      w = B ++ (l :: M).map (Layer.whisker p q) ++ C →
      IsPath TangleEnd.flip bot top s B (p ++ l.bottom bot ++ q) := by
    rintro w B C M l p q h rfl
    obtain ⟨v, hv, -⟩ := isPath_append_iff.1 h
    obtain ⟨u, hu, hm⟩ := isPath_append_iff.1 hv
    have e : u = p ++ l.bottom bot ++ q :=
      hm.1.trans (by simp [Layer.dom, Layer.whisker, SimpleTangle.bottom, ElementaryTangle.bottom])
    exact e ▸ hu
  induction h with
  | rel T T' h =>
    obtain ⟨B, C, M, M', p, q, hM, e, e'⟩ := h
    cases M with
    | cons l M => exact key hM e e' (ends T.2 e)
    | nil =>
      cases M' with
      | cons l M' => exact key hM e e' (ends T'.2 e')
      | nil =>
        obtain rfl : T = T' := Subtype.ext (e.trans e'.symm)
        exact (hE s t).refl T
  | refl T => exact (hE s t).refl T
  | symm T T' _ ih => exact (hE s t).symm ih
  | trans T T' T'' _ _ ih ih' => exact (hE s t).trans ih ih'

end SlicedTangle

/-! ### The framed moves of Turaev -/

section FramedMove

open Piece

/-- (T0) Two elementary tangles with the vertical strands `m` between them are met in either
order. -/
theorem framedMove_interchange (g h : ElementaryTangle I K) (m : List (TangleEnd I)) :
    FramedMove bot top
      [([], g, m ++ h.bottom bot), (g.top top ++ m, h, [])]
      [(g.bottom bot ++ m, h, []), ([], g, m ++ h.top top)] :=
  .interchange g h m

/-- (T1), framed: a curl on the right of a strand is replaced by the curl on its left with the same
crossing. -/
theorem framedMove_curl (a : TangleEnd I) (over : Bool) :
    FramedMove bot top
      [([a], cup a, []), ([], cross a a over, [a.flip]), ([a], cap a.flip, [])]
      [([], cup a.flip, [a]), ([a.flip], cross a a over, []), ([], cap a, [a])] :=
  .curl a over

/-- (T2) Two opposite crossings cancel: the strand `a`, over `b` at the first one, is over `b` at
the second one as well. -/
theorem framedMove_cancel (a b : TangleEnd I) (over : Bool) :
    FramedMove bot top [([], cross a b over, []), ([], cross b a (!over), [])] [] :=
  .cancel a b over

/-- (T3) The three strands `a`, `b`, `c` cross each other in two orders; `a` is over the other two
and `b` over `c`, or all the other way round. -/
theorem framedMove_triangle (a b c : TangleEnd I) (over : Bool) :
    FramedMove bot top
      [([], cross a b over, [c]), ([b], cross a c over, []), ([], cross b c over, [a])]
      [([a], cross b c over, []), ([], cross a c over, [b]), ([c], cross a b over, [])] :=
  .triangle a b c over

/-- (T4) The two zigzags of a strand are straightened. -/
theorem framedMove_zigzag (a : TangleEnd I) :
    FramedMove bot top [([], cup a, [a]), ([a], cap a, [])] [] ∧
      FramedMove bot top [([a.flip], cup a, []), ([], cap a, [a.flip])] [] :=
  ⟨.zigzag_right a, .zigzag_left a⟩

/-- (T5) A strand `z` that crosses one leg of a maximum, or of a minimum, crosses the other leg
instead. -/
theorem framedMove_slide (z a : TangleEnd I) (over : Bool) :
    FramedMove bot top [([a.flip], cross z a over, []), ([], cap a, [z])]
        [([], cross a.flip z (!over), [a]), ([z], cap a, [])] ∧
      FramedMove bot top [([z], cup a, []), ([], cross z a over, [a.flip])]
        [([], cup a, [z]), ([a], cross a.flip z (!over), [])] :=
  ⟨.slide_cap z a over, .slide_cup z a over⟩

/-- The slide of a strand across a coupon is no framed move. -/
theorem not_framedMove_of_isCouponSlide {M M' : List (SimpleTangle I K)}
    (h : IsCouponSlide bot top M M') : ¬ FramedMove bot top M M' := by
  rintro (⟨-, h'⟩ | ⟨a, over, rfl, -⟩)
  · exact h' h
  · obtain ⟨z, k, o, h, -⟩ := h
    simp [cup, node] at h

/-- With the slides across coupons the framed moves are the moves of regular isotopy and the
exchange of curls. -/
theorem framedMove_or_isCouponSlide_iff (M M' : List (SimpleTangle I K)) :
    FramedMove bot top M M' ∨ IsCouponSlide bot top M M' ↔
      Move TangleEnd.flip bot top M M' ∨ IsCurlExchange M M' := by
  constructor
  · rintro ((⟨h, -⟩ | h) | ⟨z, k, over, h⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨z, k, over, h⟩)))))))
  · rintro (h | h)
    · by_cases h' : IsCouponSlide bot top M M'
      · exact Or.inr h'
      · exact Or.inl (Or.inl ⟨h, h'⟩)
    · exact Or.inl (Or.inr h)

/-- Two opposite curls on one side of a strand, one after the other, cancel. -/
theorem locallyEquivalent_curl_curl (a : TangleEnd I) (over : Bool)
    {T T' : SlicedTangle bot top [a] [a]}
    (hT : T.1 = [([a], cup a, []), ([], cross a a over, [a.flip]), ([a], cap a.flip, []),
      ([a], cup a, []), ([], cross a a (!over), [a.flip]), ([a], cap a.flip, [])])
    (hT' : T'.1 = []) : SlicedTangle.LocallyEquivalent (FramedMove bot top) T T' := by
  obtain ⟨w, h⟩ := T
  obtain ⟨w', h'⟩ := T'
  subst hT hT'
  exact (wordEquivalent_curl_curl a over).2.2

/-- The framed moves keep the writhe. -/
theorem writhe_eq_of_framedMove {T T' : SlicedTangle bot top s t}
    (h : SlicedTangle.LocallyEquivalent (FramedMove bot top) T T') : T.writhe = T'.writhe := by
  induction h with
  | refl T => rfl
  | symm T T' _ ih => exact ih.symm
  | trans T T' T'' _ _ ih ih' => exact ih.trans ih'
  | rel T T' h =>
    obtain ⟨B, C, M, M', p, q, hM, e, e'⟩ := h
    have key : (M.map fun l => ElementaryTangle.sign l.2.1).sum =
        (M'.map fun l => ElementaryTangle.sign l.2.1).sum := by
      rcases hM with ⟨hM, hs⟩ | ⟨a, o, rfl, rfl⟩
      · rcases hM with ⟨g, h, m, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ |
          ⟨⟨i, b⟩, ⟨j, c⟩, o, rfl, rfl⟩ | ⟨⟨i, b⟩, ⟨j, c⟩, o, rfl, rfl⟩ |
          ⟨⟨i, b⟩, ⟨j, c⟩, o, rfl, rfl⟩ | ⟨a, b, c, o, rfl, rfl⟩ | ⟨z, k, o, h⟩
        · simp [add_comm]
        · simp [ElementaryTangle.sign, cup, cap]
        · simp [ElementaryTangle.sign, cup, cap]
        · cases b <;> cases c <;> cases o <;>
            simp [ElementaryTangle.sign, cap, cross, TangleEnd.flip]
        · cases b <;> cases c <;> cases o <;>
            simp [ElementaryTangle.sign, cup, cross, TangleEnd.flip]
        · cases b <;> cases c <;> cases o <;> simp [ElementaryTangle.sign, cross]
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          omega
        · exact absurd ⟨z, k, o, h⟩ hs
      · simp [ElementaryTangle.sign, cup, cap, cross]
    have hw : ∀ N : List (SimpleTangle I K),
        ((N.map (Layer.whisker p q)).map fun l => ElementaryTangle.sign l.2.1).sum =
          (N.map fun l => ElementaryTangle.sign l.2.1).sum := fun N => by
      rw [List.map_map]
      rfl
    rw [SlicedTangle.writhe, SlicedTangle.writhe, e, e']
    simp only [List.map_append, List.sum_append, hw, key]

/-- A single curl cannot be removed: the framed moves do not contain the first move of
Reidemeister. -/
theorem not_locallyEquivalent_curl (a : TangleEnd I) (over : Bool)
    {T T' : SlicedTangle bot top [a] [a]}
    (hT : T.1 = [([a], cup a, []), ([], cross a a over, [a.flip]), ([a], cap a.flip, [])])
    (hT' : T'.1 = []) : ¬ SlicedTangle.LocallyEquivalent (FramedMove bot top) T T' := by
  intro h
  have h1 := writhe_eq_of_framedMove h
  rw [SlicedTangle.writhe, SlicedTangle.writhe, hT, hT'] at h1
  cases over <;> simp [ElementaryTangle.sign, cup, cap, cross] at h1

/-- The crossing of two strands of the same colour and direction is not isotopic to two vertical
strands, nor to the opposite crossing. -/
theorem not_locallyEquivalent_crossing (a : TangleEnd I)
    {T T' T₀ : SlicedTangle bot top [a, a] [a, a]} (hT : T.1 = [([], cross a a true, [])])
    (hT' : T'.1 = [([], cross a a false, [])]) (hT₀ : T₀.1 = []) :
    ¬ SlicedTangle.LocallyEquivalent (FramedMove bot top) T T₀ ∧
      ¬ SlicedTangle.LocallyEquivalent (FramedMove bot top) T T' := by
  constructor
  · intro h
    have h1 := writhe_eq_of_framedMove h
    rw [SlicedTangle.writhe, SlicedTangle.writhe, hT, hT₀] at h1
    simp [ElementaryTangle.sign, cross] at h1
  · intro h
    have h1 := writhe_eq_of_framedMove h
    rw [SlicedTangle.writhe, SlicedTangle.writhe, hT, hT'] at h1
    simp only [ElementaryTangle.sign, cross, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at h1
    simp at h1

end FramedMove

end Published3

/-
Tests of the framed unoriented tangles and of their category.
-/
import Canon.Published3.Tangle.UnorientedFramedTangle
import Canon.Lemmas.Links3.Tangle.BracketOperator
import Canon.Lemmas.Links3.Tangle.WhitneyTrick
import Mathlib.CategoryTheory.Iso
import Mathlib.Data.ZMod.Basic

/-!
# Tests of the framed unoriented tangles

* Stacking of sliced diagrams, with the second diagram on top.
* The moves: two opposite curls may be removed, one curl or two equal curls may not, and both sides
  of a move have the same end points, also inside a diagram.
* Framed tangles: opposite curls are inverse to each other, a curl on the left of a strand is the
  curl of the same sign on the right, and every move of regular isotopy is an isotopy.
* The Kauffman bracket is an invariant of framed tangles.  So a curl has infinite order, the two
  crossings are different tangles, a circle is not the empty tangle, and the Hopf link is not two
  circles.
* The category: composition, identities, the isomorphisms given by a crossing and by a curl, and the
  numbers of end points between which there are tangles.
-/

namespace Published3

namespace UnorientedFramedTangleSanity

open CategoryTheory Diagram Diagram.Sliced UnorientedSlicedTangle

/-! ### Diagrams -/

/-- The second diagram is on top: a minimum followed by a maximum is a circle, and a maximum
followed by a minimum is a tangle with two end points on each side. -/
theorem comp_min_max : ∃ (D : UnorientedSlicedTangle 0 2) (E : UnorientedSlicedTangle 2 0),
    D.rows = [[.min]] ∧ E.rows = [[.max]] ∧ (D.comp E).rows = [[.max], [.min]] ∧
      (E.comp D).rows = [[.min], [.max]] :=
  ⟨⟨[[.min]], by decide⟩, ⟨[[.max]], by decide⟩, rfl, rfl, rfl, rfl⟩

/-- Stacking is associative. -/
theorem comp_assoc {a b c d : ℕ} (D : UnorientedSlicedTangle a b) (E : UnorientedSlicedTangle b c)
    (F : UnorientedSlicedTangle c d) : (D.comp E).comp F = D.comp (E.comp F) :=
  Subtype.ext (List.append_assoc F.1 E.1 D.1).symm

/-! ### The moves -/

/-- Two opposite curls on a strand, in either order, may be removed. -/
theorem isFramedMove_curls :
    IsFramedMove [[.id, .max], [.crossPos, .id], [.id, .min], [.id, .max], [.crossNeg, .id],
        [.id, .min]] [[.id]] ∧
      IsFramedMove [[.id, .max], [.crossNeg, .id], [.id, .min], [.id, .max], [.crossPos, .id],
        [.id, .min]] [[.id]] :=
  ⟨Or.inl ⟨rfl, Or.inl rfl⟩, Or.inl ⟨rfl, Or.inr rfl⟩⟩

/-- The moves of regular isotopy are framed Turaev moves; for instance the second and the third
Reidemeister move. -/
theorem isFramedMove_reidemeister :
    IsFramedMove [[.crossPos], [.crossNeg]] [[.id, .id]] ∧
      IsFramedMove [[.crossPos, .id], [.id, .crossPos], [.crossPos, .id]]
        [[.id, .crossPos], [.crossPos, .id], [.id, .crossPos]] :=
  ⟨Or.inr WhitneyTrick.second, Or.inr WhitneyTrick.third⟩

/-- One curl may not be removed, and neither may two equal curls. -/
theorem not_isFramedMove_curl :
    ¬ IsFramedMove [[.id, .max], [.crossPos, .id], [.id, .min]] [[.id]] ∧
      ¬ IsFramedMove [[.id, .max], [.crossPos, .id], [.id, .min], [.id, .max], [.crossPos, .id],
        [.id, .min]] [[.id]] := by
  constructor <;> rintro (⟨-, h⟩ | h | ⟨s₁, s₂, h, -⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · simp at h
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · simp at h

/-- A word of two parts, one above the other. -/
theorem isSliced_append (w₁ w₂ : List (List Elementary)) (b t : ℕ) :
    IsSliced (w₁ ++ w₂) b t ↔ ∃ m, IsSliced w₁ m t ∧ IsSliced w₂ b m := by
  induction w₁ generalizing t with
  | nil => simp [IsSliced]
  | cons s w ih => simp [IsSliced, ih, and_assoc]

/-- Vertical strands on both sides of a row add their end points. -/
theorem simpleEnds_pad (l r : ℕ) (s : List Elementary) (b : Bool) :
    simpleEnds (pad l r s) b = l + simpleEnds s b + r := by
  simp [pad, simpleEnds, Elementary.ends, add_assoc]

/-- The end points of two rows side by side. -/
theorem simpleEnds_append (s s' : List Elementary) (b : Bool) :
    simpleEnds (s ++ s') b = simpleEnds s b + simpleEnds s' b := by
  simp [simpleEnds]

/-- **A move does not change the end points**: when the diagram `w` has `b` end points at the bottom
and `t` at the top, so has every diagram obtained from it by a framed Turaev move. -/
theorem IsFramedStep.isSliced {w w' : List (List Elementary)} (h : IsFramedStep w w') {b t : ℕ}
    (hw : IsSliced w b t) : IsSliced w' b t := by
  obtain ⟨u, v, L, R, l, r, hm, rfl, rfl⟩ := h
  have key : ∀ b t, IsSliced (L.map (pad l r)) b t → IsSliced (R.map (pad l r)) b t := by
    intro b t
    have e : ∀ c, simpleEnds [] c = 0 ∧ simpleEnds [Elementary.id] c = 1 ∧
        simpleEnds [Elementary.id, .id] c = 2 ∧ simpleEnds [Elementary.crossPos] c = 2 ∧
        simpleEnds [Elementary.crossNeg] c = 2 ∧ simpleEnds [Elementary.crossPos, .id] c = 3 ∧
        simpleEnds [Elementary.crossNeg, .id] c = 3 ∧ simpleEnds [.id, Elementary.crossPos] c = 3 ∧
        simpleEnds [.id, Elementary.crossNeg] c = 3 := by decide
    have e' : simpleEnds [Elementary.max, .id] true = 1 ∧
        simpleEnds [Elementary.max, .id] false = 3 ∧ simpleEnds [Elementary.id, .max] true = 1 ∧
        simpleEnds [Elementary.id, .max] false = 3 ∧ simpleEnds [Elementary.min, .id] true = 3 ∧
        simpleEnds [Elementary.min, .id] false = 1 ∧ simpleEnds [Elementary.id, .min] true = 3 ∧
        simpleEnds [Elementary.id, .min] false = 1 := by decide
    rcases hm with ⟨rfl, rfl | rfl⟩ | hm | ⟨s₁, s₂, rfl, rfl | rfl⟩
    · simp [curl, IsSliced, simpleEnds_pad, e, e']
    · simp [curl, IsSliced, simpleEnds_pad, e, e']
    · simp only [regularMoves, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [List.map_cons, List.map_nil, IsSliced, simpleEnds_pad, e, e', true_and] <;> omega
    · simp only [List.map_cons, List.map_nil, IsSliced, simpleEnds_pad, simpleEnds_append,
        BracketOperator.simpleEnds_replicate_id, true_and]
      omega
    · simp only [List.map_cons, List.map_nil, IsSliced, simpleEnds_pad, simpleEnds_append,
        BracketOperator.simpleEnds_replicate_id, true_and]
      omega
  obtain ⟨m, hu, hv⟩ := (isSliced_append _ _ _ _).1 hw
  obtain ⟨m', hu, hL⟩ := (isSliced_append _ _ _ _).1 hu
  exact (isSliced_append _ _ _ _).2 ⟨m, (isSliced_append _ _ _ _).2 ⟨m', hu, key _ _ hL⟩, hv⟩

/-! ### Framed tangles -/

/-- The framed tangle of a sliced diagram. -/
def mk {b t : ℕ} (w : List (List Elementary)) (h : IsSliced w b t := by decide) :
    UnorientedFramedTangle b t :=
  Quotient.mk _ ⟨w, h⟩

/-- Every framed tangle has a sliced diagram. -/
theorem exists_mk {b t : ℕ} (x : UnorientedFramedTangle b t) : ∃ w h, x = mk w h :=
  Quotient.inductionOn x fun D => ⟨D.1, D.2, rfl⟩

/-- Two diagrams that differ by a framed Turaev move present the same framed tangle. -/
theorem mk_eq_of_isFramedStep {b t : ℕ} {w w' : List (List Elementary)} (h : IsFramedStep w w')
    (hw : IsSliced w b t) : mk w hw = mk w' (IsFramedStep.isSliced h hw) :=
  Quotient.sound (Relation.EqvGen.rel _ _ h)

/-- Diagrams that are regularly isotopic present the same framed tangle. -/
theorem mk_eq_of_stripTangle {n : ℕ} {w w' : List (List Elementary)} {hw : IsSliced w n n}
    {hw' : IsSliced w' n n} (h : StripTangle.mk w hw = StripTangle.mk w' hw') :
    mk w hw = mk w' hw' := by
  have key : ∀ D E : {w : List (List Elementary) // IsSliced w n n}, (regularSetoid n).r D E →
      (framedSetoid n n).r D E := by
    intro D E h
    induction h with
    | rel x y h =>
      obtain ⟨u, v, L, R, l, r, hm, hx, hy⟩ := h
      exact Relation.EqvGen.rel _ _ ⟨u, v, L, R, l, r, Or.inr hm, hx, hy⟩
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  exact Quotient.sound (key _ _ (Quotient.exact h))

/-- The composite of the framed tangles of two diagrams is that of the second one on top of the
first one. -/
theorem comp_mk {b m t : ℕ} {w w' : List (List Elementary)} (hw : IsSliced w b m)
    (hw' : IsSliced w' m t) :
    (mk w hw).comp (mk w' hw') = mk (w' ++ w) (isSliced_stack hw' hw) :=
  rfl

/-- A row of vertical strands may be left out. -/
theorem mk_strands (n : ℕ) :
    mk [List.replicate n Elementary.id] (b := n) (t := n)
      (by simp [IsSliced, BracketOperator.simpleEnds_replicate_id]) = mk [] rfl :=
  mk_eq_of_isFramedStep
    ⟨[], [], [[]], [], n, 0, Or.inr (Or.inl (by decide)), by simp [pad], rfl⟩ _

/-- **Opposite curls are inverse to each other**: a strand with a curl and, below it, the opposite
curl on the same side is a vertical strand. -/
theorem mk_curl_curl :
    mk (b := 1) (t := 1) [[.id, .max], [.crossPos, .id], [.id, .min], [.id, .max], [.crossNeg, .id],
        [.id, .min]] = mk [] rfl ∧
      mk (b := 1) (t := 1) [[.id, .max], [.crossNeg, .id], [.id, .min], [.id, .max],
        [.crossPos, .id], [.id, .min]] = mk [] rfl :=
  ⟨(mk_eq_of_isFramedStep ⟨[], [], _, [[.id]], 0, 0, isFramedMove_curls.1, rfl, rfl⟩ _).trans
      (mk_strands 1),
    (mk_eq_of_isFramedStep ⟨[], [], _, [[.id]], 0, 0, isFramedMove_curls.2, rfl, rfl⟩ _).trans
      (mk_strands 1)⟩

/-- **The side of a curl does not matter**: a curl on the left of a strand is the same framed tangle
as the curl with the same crossing on the right.  Up to regular isotopy the two are different. -/
theorem mk_curl_left :
    mk (b := 1) (t := 1) [[.max, .id], [.id, .crossPos], [.min, .id]] =
        mk [[.id, .max], [.crossPos, .id], [.id, .min]] ∧
      mk (b := 1) (t := 1) [[.max, .id], [.id, .crossNeg], [.min, .id]] =
        mk [[.id, .max], [.crossNeg, .id], [.id, .min]] := by
  have key : ∀ x y z : UnorientedFramedTangle 1 1, y.comp x = mk [] rfl → z.comp y = mk [] rfl →
      z = x := by
    intro x y z h h'
    obtain ⟨u, hu, rfl⟩ := exists_mk x
    obtain ⟨v, hv, rfl⟩ := exists_mk y
    obtain ⟨w, hw, rfl⟩ := exists_mk z
    calc mk w hw = (mk w hw).comp (mk [] rfl) := rfl
      _ = (mk w hw).comp ((mk v hv).comp (mk u hu)) := by rw [h]
      _ = ((mk w hw).comp (mk v hv)).comp (mk u hu) := by
        simp only [comp_mk, List.append_assoc]
      _ = (mk [] rfl).comp (mk u hu) := by rw [h']
      _ = mk u hu := congrArg (Quotient.mk _) (Subtype.ext (List.append_nil u))
  exact ⟨key _ (mk [[.id, .max], [.crossNeg, .id], [.id, .min]]) _ mk_curl_curl.1
      (mk_eq_of_stripTangle WhitneyTrick.mk_curl_crossNeg),
    key _ (mk [[.id, .max], [.crossPos, .id], [.id, .min]]) _ mk_curl_curl.2
      (mk_eq_of_stripTangle WhitneyTrick.mk_curl_crossPos)⟩

/-! ### The Kauffman bracket -/

/-- A framed Turaev move does not change the operator of the Kauffman bracket. -/
theorem word_eq_of_isFramedStep {R : Type*} [CommRing R] (A : Rˣ) {w w' : List (List Elementary)}
    (h : IsFramedStep w w') : BracketOperator.word A w = BracketOperator.word A w' := by
  obtain ⟨u, v, L, M, l, r, hm, rfl, rfl⟩ := h
  have h : BracketOperator.word A L = BracketOperator.word A M := by
    rcases hm with ⟨rfl, rfl | rfl⟩ | hm
    · exact (BracketOperator.word_curls A).1.trans (BracketOperator.word_strand A).symm
    · exact (BracketOperator.word_curls A).2.trans (BracketOperator.word_strand A).symm
    · exact BracketOperator.word_eq_of_isLocalRegularMove A hm
  simp only [BracketOperator.word_append, BracketOperator.word_map_pad, h]

/-- The further vertical strands stay on their side: the third Reidemeister move on the first three
of four strands does not lead to crossings of the last three. -/
theorem isFramedStep_third :
    IsFramedStep [[.crossPos, .id, .id], [.id, .crossPos, .id], [.crossPos, .id, .id]]
        [[.id, .crossPos, .id], [.crossPos, .id, .id], [.id, .crossPos, .id]] ∧
      ¬ IsFramedStep [[.crossPos, .id, .id], [.id, .crossPos, .id], [.crossPos, .id, .id]]
        [[.id, .id, .crossPos], [.id, .crossPos, .id], [.id, .id, .crossPos]] := by
  refine ⟨⟨[], [], _, _, 0, 1, isFramedMove_reidemeister.2, rfl, rfl⟩, fun h => ?_⟩
  have h := word_eq_of_isFramedStep (⟨2, 3, by decide, by decide⟩ : (ZMod 5)ˣ) h
  have h := congrFun (LinearMap.congr_fun h fun s => if s.get 0 then 1 else 0) fun k => k = 0
  exact absurd h (by decide)

/-- The Kauffman bracket of a framed tangle, as a linear operator, with values in a commutative
ring `R` at a unit `A`: the operator of any of its diagrams. -/
def bracket {R : Type*} [CommRing R] (A : Rˣ) {b t : ℕ} :
    UnorientedFramedTangle b t → Module.End R (BracketOperator.Space R) :=
  Quotient.lift (fun D => BracketOperator.word A D.1) <| by
    have key : ∀ D E : UnorientedSlicedTangle b t, (framedSetoid b t).r D E →
        BracketOperator.word A D.1 = BracketOperator.word A E.1 := by
      intro D E h
      induction h with
      | rel x y h => exact word_eq_of_isFramedStep A h
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact key

/-- The curl with the crossing `crossPos`, `k` times one above the other, on one strand. -/
def curls : ℕ → UnorientedFramedTangle 1 1
  | 0 => mk [] rfl
  | k + 1 => (curls k).comp (mk [[.id, .max], [.crossPos, .id], [.id, .min]])

/-- **A curl has infinite order**: `k ≥ 1` equal curls on a strand are not a vertical strand.  So a
curl cannot be removed, and the framing of a strand counts its curls. -/
theorem curls_ne (k : ℕ) (hk : 0 < k) : curls k ≠ mk [] rfl := by
  let A : ℚˣ := Units.mk0 2 two_ne_zero
  have key : ∀ k, bracket A (curls k) = ((-8 : ℚ) ^ k) • 1 := by
    intro k
    induction k with
    | zero => exact (one_smul _ _).symm
    | succ k ih =>
      have h : bracket A (curls (k + 1)) =
          BracketOperator.word A [[.id, .max], [.crossPos, .id], [.id, .min]] *
            bracket A (curls k) := by
        obtain ⟨w, hw, h⟩ := exists_mk (curls k)
        rw [curls, h]
        exact BracketOperator.word_append _ _ _
      have h₈ : -((A : ℚˣ) : ℚ) ^ 3 = -8 := by norm_num [A]
      rw [h, ih, BracketOperator.word_curl_crossPos, smul_mul_smul_comm, one_mul, h₈, pow_succ']
  intro h
  have h₁ : (-8 : ℚ) ^ k * 1 = 1 := congrFun (LinearMap.congr_fun
    ((key k).symm.trans (congrArg (bracket A) h)) fun _ => 1) fun _ => false
  have h₂ : |(-8 : ℚ)| ^ k = 1 := by rw [← abs_pow, ← mul_one ((-8 : ℚ) ^ k), h₁, abs_one]
  exact absurd h₂ (one_lt_pow₀ (by norm_num) hk.ne').ne'

/-- The bracket with values in the integers modulo 5, at `A = 2`, applied to a constant function. -/
def value {b t : ℕ} (x : UnorientedFramedTangle b t) : ZMod 5 :=
  bracket (⟨2, 3, by decide, by decide⟩ : (ZMod 5)ˣ) x (fun _ => 1) fun _ => false

/-- The two crossings are different framed tangles. -/
theorem mk_crossPos_ne : mk (b := 2) (t := 2) [[.crossPos]] ≠ mk [[.crossNeg]] :=
  fun h => absurd (congrArg value h) (by decide)

/-- A circle is not the empty tangle, and the Hopf link is not two circles. -/
theorem mk_hopf_ne :
    mk (b := 0) (t := 0) [[.max], [.min]] ≠ mk [] rfl ∧
      mk (b := 0) (t := 0) [[.max], [.id, .max, .id], [.crossPos, .id, .id], [.crossPos, .id, .id],
        [.id, .min, .id], [.min]] ≠ mk [[.max, .max], [.min, .min]] :=
  ⟨fun h => absurd (congrArg value h) (by decide), fun h => absurd (congrArg value h) (by decide)⟩

/-- The two trefoils, with the framing of the plane, are different, and neither is a circle. -/
theorem mk_trefoil_ne :
    mk (b := 0) (t := 0) [[.max], [.id, .max, .id], [.crossPos, .id, .id], [.crossPos, .id, .id],
        [.crossPos, .id, .id], [.id, .min, .id], [.min]] ≠
      mk [[.max], [.id, .max, .id], [.crossNeg, .id, .id], [.crossNeg, .id, .id],
        [.crossNeg, .id, .id], [.id, .min, .id], [.min]] ∧
    mk (b := 0) (t := 0) [[.max], [.id, .max, .id], [.crossPos, .id, .id], [.crossPos, .id, .id],
        [.crossPos, .id, .id], [.id, .min, .id], [.min]] ≠ mk [[.max], [.min]] :=
  ⟨fun h => absurd (congrArg value h) (by decide), fun h => absurd (congrArg value h) (by decide)⟩

/-! ### The category -/

/-- The object of the category with `n` end points. -/
def obj (n : ℕ) : UnorientedFramedTangleCategory :=
  n

/-- The morphism given by a framed tangle. -/
def hom {b t : ℕ} (x : UnorientedFramedTangle b t) : obj b ⟶ obj t :=
  x

/-- A minimum followed by a maximum is a circle, and not the identity of the empty set of end
points: in a composite the second tangle is on top of the first one. -/
theorem min_comp_max :
    hom (mk (b := 0) (t := 2) [[.min]]) ≫ hom (mk (b := 2) (t := 0) [[.max]]) =
        hom (mk [[.max], [.min]]) ∧
      hom (mk (b := 0) (t := 2) [[.min]]) ≫ hom (mk (b := 2) (t := 0) [[.max]]) ≠ 𝟙 (obj 0) :=
  ⟨rfl, mk_hopf_ne.1⟩

/-- The identity of `n` end points is the tangle of `n` vertical strands. -/
theorem id_eq_strands (n : ℕ) :
    𝟙 (obj n) = hom (mk (b := n) (t := n) [List.replicate n Elementary.id]
      (by simp [IsSliced, BracketOperator.simpleEnds_replicate_id])) :=
  (mk_strands n).symm

/-- A crossing is an isomorphism, whose inverse is the opposite crossing. -/
theorem exists_crossing : ∃ c : obj 2 ≅ obj 2,
    c.hom = hom (mk [[.crossPos]]) ∧ c.inv = hom (mk [[.crossNeg]]) ∧ c ≠ c.symm :=
  ⟨⟨hom (mk [[.crossPos]]), hom (mk [[.crossNeg]]),
    mk_eq_of_stripTangle (n := 2) (WhitneyTrick.remove (n := 2) WhitneyTrick.second' [] [] 0 0),
    mk_eq_of_stripTangle (n := 2) (WhitneyTrick.remove (n := 2) WhitneyTrick.second [] [] 0 0)⟩,
    rfl, rfl, fun h => mk_crossPos_ne (congrArg Iso.hom h)⟩

/-- A curl is an automorphism of one end point, whose inverse is the opposite curl, and it is not
the identity: it is the twist of the framing. -/
theorem exists_twist : ∃ θ : obj 1 ≅ obj 1,
    θ.hom = hom (mk [[.id, .max], [.crossPos, .id], [.id, .min]]) ∧
      θ.inv = hom (mk [[.id, .max], [.crossNeg, .id], [.id, .min]]) ∧ θ ≠ Iso.refl _ :=
  ⟨⟨hom (mk [[.id, .max], [.crossPos, .id], [.id, .min]]),
    hom (mk [[.id, .max], [.crossNeg, .id], [.id, .min]]), mk_curl_curl.2, mk_curl_curl.1⟩,
    rfl, rfl, fun h => curls_ne 1 one_pos (congrArg Iso.hom h)⟩

/-- Some framed tangles are invertible without being identities. -/
theorem exists_iso_ne_refl : ∃ (n : UnorientedFramedTangleCategory) (θ : n ≅ n), θ ≠ Iso.refl n :=
  ⟨obj 1, exists_twist.choose, exists_twist.choose_spec.2.2⟩

/-- The number of end points of a row of elementary pieces is even. -/
theorem even_ends (s : List Elementary) : Even (simpleEnds s false + simpleEnds s true) := by
  induction s with
  | nil => exact ⟨0, rfl⟩
  | cons e s ih =>
    have h : Even (e.ends false + e.ends true) := by cases e <;> decide
    simpa only [simpleEnds, List.map_cons, List.sum_cons, add_add_add_comm] using h.add ih

/-- There is a framed tangle from `b` to `t` end points exactly when `b + t` is even. -/
theorem nonempty_hom_iff (b t : ℕ) : Nonempty (obj b ⟶ obj t) ↔ Even (b + t) := by
  constructor
  · rintro ⟨x⟩
    obtain ⟨w, hw, -⟩ := exists_mk (b := b) (t := t) x
    induction w generalizing t with
    | nil => exact (show b = t from hw) ▸ ⟨b, rfl⟩
    | cons s w ih =>
      obtain ⟨h, hw⟩ := hw
      have h₁ := ih _ (mk w hw) hw
      have h₂ := even_ends s
      rw [h] at h₂
      rw [Nat.even_add] at h₁ h₂ ⊢
      exact h₁.trans h₂
  · intro h
    have h₁ : ∀ e : Elementary, ∀ k c b, simpleEnds (List.replicate k e ++ List.replicate c .id) b =
        k * e.ends b + c := by
      intro e k c b
      simp [simpleEnds, Elementary.ends]
    refine ⟨hom (mk (b := b) (t := t) [List.replicate (t / 2) .min ++ List.replicate (t % 2) .id,
      List.replicate (b / 2) .max ++ List.replicate (b % 2) .id] ?_)⟩
    simp only [IsSliced, h₁, Elementary.ends]
    rw [Nat.even_iff] at h
    omega

end UnorientedFramedTangleSanity

end Published3

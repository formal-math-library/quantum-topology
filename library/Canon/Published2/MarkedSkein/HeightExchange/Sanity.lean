/-
Tests for the height exchange relation.
-/
import Canon.Lemmas.Skein.MullerExchange.LoopExchange
import Canon.Published2.MarkedSkein.HeightExchange
import Canon.Published2.MarkedSkein.Lift.Sanity
import Canon.Skein.MulticurveLinkRelations.Sanity

/-!
# Tests for the height exchange relation

The relation follows from Muller's boundary skein relation.  A function which has it for every
parameter, and a constant function, which has it for the parameter `1` only.  The classes in the
skein algebra satisfy it at a loop.
-/

namespace Published2.MarkedSkein.HeightExchangeTests

noncomputable section

open Set Skein Skein.HomotopicMulticurves MulticurveLink
open scoped Manifold ContDiff

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

open Classical in
/-- The ends `a` and `b` of the link at the marked point `p` are next to each other in height, `a`
above `b`, and no two ends at `p` are simultaneous. -/
structure IsJustAbove (L : MulticurveLink I M) (p : S) (a b : L.curves × ℝ) : Prop where
  /-- The point is marked. -/
  mem : p ∈ M
  /-- The first end is at the point. -/
  left : a ∈ multicurveStrands L.curves p
  /-- The second end is at the point. -/
  right : b ∈ multicurveStrands L.curves p
  /-- The ends are different. -/
  ne : a ≠ b
  /-- The first end is above the second. -/
  isOver : L.Over a b
  /-- No two ends are simultaneous. -/
  antisymm : ∀ x ∈ multicurveStrands L.curves p, ∀ y ∈ multicurveStrands L.curves p,
    L.Over x y → L.Over y x → x = y
  /-- Every other end is above both or below both. -/
  adjacent : ∀ x ∈ multicurveStrands L.curves p, x ≠ a → x ≠ b → (L.Over x a ↔ L.Over x b)

namespace IsJustAbove

variable {L : MulticurveLink I M} {p : S}

open Classical in
/-- Every other end is below both or above both. -/
theorem adjacent' {a b : L.curves × ℝ} (h : IsJustAbove L p a b) {x : L.curves × ℝ}
    (hx : x ∈ multicurveStrands L.curves p) (hxa : x ≠ a) (hxb : x ≠ b) :
    L.Over a x ↔ L.Over b x := by
  constructor <;> intro h1 <;> by_contra h2
  · have h3 := (L.over_total p _ h.right x hx).resolve_left h2
    exact hxa (h.antisymm _ hx _ h.left ((h.adjacent x hx hxa hxb).2 h3) h1)
  · have h3 := (L.over_total p _ h.left x hx).resolve_left h2
    exact hxb (h.antisymm _ hx _ h.right ((h.adjacent x hx hxa hxb).1 h3) h1)

open Classical in
/-- A strand compared with one of the two ends is an end at the same point. -/
theorem mem_of_over {a b : L.curves × ℝ} (h : IsJustAbove L p a b) {x y : L.curves × ℝ}
    (hy : y = a ∨ y = b) (hxy : L.Over x y ∨ L.Over y x) : x ∈ multicurveStrands L.curves p := by
  have hyp : y ∈ multicurveStrands L.curves p := by
    rcases hy with rfl | rfl
    exacts [h.left, h.right]
  rcases hxy with h1 | h1
  · obtain ⟨q, hx, hy'⟩ := L.mem_of_over _ _ h1
    exact (hy'.2.symm.trans hyp.2 : q = p) ▸ hx
  · obtain ⟨q, hy', hx⟩ := L.mem_of_over _ _ h1
    exact (hy'.2.symm.trans hyp.2 : q = p) ▸ hx

open Classical in
/-- The link in which the two ends are simultaneous. -/
def merge {a b : L.curves × ℝ} (h : IsJustAbove L p a b) : MulticurveLink I M where
  curves := L.curves
  transverse := L.transverse
  Over x y := L.Over x y ∨ (x = a ∨ x = b) ∧ (y = a ∨ y = b)
  mem_of_over x y := by
    rintro (h1 | ⟨h1 | h1, h2 | h2⟩)
    · exact L.mem_of_over x y h1
    all_goals
      rw [h1, h2]
      exact ⟨p, by first | exact h.left | exact h.right, by first | exact h.left | exact h.right⟩
  over_total p' x hx y hy := (L.over_total p' x hx y hy).imp Or.inl Or.inl
  over_trans x y z := by
    rintro (h1 | ⟨hx, hy⟩) (h2 | ⟨hy', hz⟩)
    · exact Or.inl (L.over_trans x y z h1 h2)
    · by_cases hx : x = a ∨ x = b
      · exact Or.inr ⟨hx, hz⟩
      · push Not at hx
        have hi := h.adjacent x (h.mem_of_over hy' (Or.inl h1)) hx.1 hx.2
        rcases hy' with rfl | rfl <;> rcases hz with rfl | rfl
        exacts [Or.inl h1, Or.inl (hi.1 h1), Or.inl (hi.2 h1), Or.inl h1]
    · by_cases hz : z = a ∨ z = b
      · exact Or.inr ⟨hx, hz⟩
      · push Not at hz
        have hi := h.adjacent' (h.mem_of_over hy (Or.inr h2)) hz.1 hz.2
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        exacts [Or.inl h2, Or.inl (hi.2 h2), Or.inl (hi.1 h2), Or.inl h2]
    · exact Or.inr ⟨hx, hz⟩
  over_antisymm p' hp' x hx y hy := by
    have key : ∀ z ∈ multicurveStrands L.curves p', ¬(z = a ∨ z = b) := by
      rintro z hz (rfl | rfl)
      exacts [hp' (hz.2.symm.trans h.left.2 ▸ h.mem), hp' (hz.2.symm.trans h.right.2 ▸ h.mem)]
    rintro (h1 | h1) (h2 | h2)
    exacts [L.over_antisymm p' hp' x hx y hy h1 h2, absurd h2.1 (key y hy), absurd h1.1 (key x hx),
      absurd h1.1 (key x hx)]

open Classical in
/-- The two links are those of Muller's boundary skein relation: the exponent of the square root of
the parameter is `1` if the upper end is clockwise from the lower one. -/
theorem isBoundaryMerge {a b : L.curves × ℝ} (h : IsJustAbove L p a b) (hp : p ∈ I.boundary S)
    (o : Manifold.Orientation I S) : IsBoundaryMerge o L h.merge
      (if IsClockwiseFrom o p (a.1.1.outward a.2) (b.1.1.outward b.2) then 1 else -1) := by
  have hba : ¬L.Over b a := fun h1 => h.ne (h.antisymm _ h.left _ h.right h.isOver h1)
  have hrefl : ∀ x ∈ multicurveStrands L.curves p, L.Over x x := fun x hx =>
    (L.over_total p x hx x hx).elim id id
  refine ⟨p, h.mem, hp, a, {b}, true, h.left, Finset.singleton_nonempty b,
    by simpa using h.ne, ?_, ?_, ?_, rfl, ⟨rfl, ?_⟩, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton.1 hx]
    exact ⟨h.right, h.isOver, hba⟩
  · intro y hy x hx
    rw [Finset.mem_singleton.1 hy, Finset.mem_singleton]
    refine ⟨?_, fun h1 => h.antisymm _ hx _ h.right h1.1 h1.2⟩
    rintro rfl
    exact ⟨hrefl _ hx, hrefl _ hx⟩
  · intro x hx hxa
    refine ⟨fun h1 => hxa (h.antisymm _ hx _ h.left h1.1 h1.2), fun hxb y hy => ?_⟩
    rw [Finset.mem_singleton] at hxb
    rw [Finset.mem_singleton.1 hy]
    exact ⟨h.adjacent x hx hxa hxb, h.adjacent' hx hxa hxb⟩
  · intro p' hp' v w
    refine ⟨fun ⟨x, y, hx, hy, h1⟩ => ⟨x, y, hx, hy, Or.inl h1⟩, fun ⟨x, y, hx, hy, h1⟩ =>
      ⟨x, y, hx, hy, h1.resolve_right fun h2 => hp' ?_⟩⟩
    have hx' := hx.1.2
    rcases h2.1 with e | e <;> rw [e] at hx'
    exacts [hx'.symm.trans h.left.2, hx'.symm.trans h.right.2]
  · intro v w
    constructor
    · rintro ⟨x, y, hx, hy, h1 | h1⟩
      · exact Or.inl ⟨x, y, hx, hy, h1⟩
      · exact Or.inr ⟨x, y, Finset.mem_insert.2 (h1.1.imp_right Finset.mem_singleton.2),
          Finset.mem_insert.2 (h1.2.imp_right Finset.mem_singleton.2), hx, hy⟩
    · rintro (⟨x, y, hx, hy, h1⟩ | ⟨x, y, h1, h2, hx, hy⟩)
      · exact ⟨x, y, hx, hy, Or.inl h1⟩
      · exact ⟨x, y, hx, hy, Or.inr ⟨(Finset.mem_insert.1 h1).imp_right Finset.mem_singleton.1,
          (Finset.mem_insert.1 h2).imp_right Finset.mem_singleton.1⟩⟩
  · rw [if_pos rfl, clockwiseSum, Finset.sum_singleton]

open Classical in
/-- With the heights exchanged, `b` is just above `a`. -/
theorem exchange {a b : L.curves × ℝ} (h : IsJustAbove L p a b) :
    IsJustAbove (exchangeStrands L h.left h.right) p b a where
  mem := h.mem
  left := h.right
  right := h.left
  ne := h.ne.symm
  isOver := by
    show L.Over (Equiv.swap a b b) (Equiv.swap a b a)
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact h.isOver
  antisymm x hx y hy h1 h2 := by
    have key : ∀ z ∈ multicurveStrands L.curves p,
        Equiv.swap a b z ∈ multicurveStrands L.curves p := fun z hz => by
      rw [Equiv.swap_apply_def]
      split_ifs
      exacts [h.right, h.left, hz]
    exact (Equiv.swap a b).injective (h.antisymm _ (key x hx) _ (key y hy) h1 h2)
  adjacent := by
    have key : ∀ x ∈ multicurveStrands L.curves p, x ≠ b → x ≠ a →
        (L.Over (Equiv.swap a b x) (Equiv.swap a b b) ↔
          L.Over (Equiv.swap a b x) (Equiv.swap a b a)) := by
      intro x hx hxb hxa
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxa hxb]
      exact h.adjacent x hx hxa hxb
    exact key

open Classical in
/-- The link with simultaneous ends is the same for both orders. -/
theorem merge_exchange {a b : L.curves × ℝ} (h : IsJustAbove L p a b) :
    h.exchange.merge = h.merge := by
  have key : ∀ x y, (L.Over (Equiv.swap a b x) (Equiv.swap a b y) ∨
      (x = b ∨ x = a) ∧ (y = b ∨ y = a)) ↔ (L.Over x y ∨ (x = a ∨ x = b) ∧ (y = a ∨ y = b)) := by
    intro x y
    by_cases hx : x = a ∨ x = b <;> by_cases hy : y = a ∨ y = b
    · exact iff_of_true (Or.inr ⟨hx.symm, hy.symm⟩) (Or.inr ⟨hx, hy⟩)
    · have hy' := hy
      push Not at hy'
      rw [or_iff_left fun h1 => hy h1.2.symm, or_iff_left fun h1 => hy h1.2,
        Equiv.swap_apply_of_ne_of_ne hy'.1 hy'.2]
      have hi : y ∈ multicurveStrands L.curves p → (L.Over a y ↔ L.Over b y) := fun h1 =>
        h.adjacent' h1 hy'.1 hy'.2
      rcases hx with rfl | rfl
      · rw [Equiv.swap_apply_left]
        exact ⟨fun h1 => (hi (h.mem_of_over (Or.inr rfl) (Or.inr h1))).2 h1,
          fun h1 => (hi (h.mem_of_over (Or.inl rfl) (Or.inr h1))).1 h1⟩
      · rw [Equiv.swap_apply_right]
        exact ⟨fun h1 => (hi (h.mem_of_over (Or.inl rfl) (Or.inr h1))).1 h1,
          fun h1 => (hi (h.mem_of_over (Or.inr rfl) (Or.inr h1))).2 h1⟩
    · have hx' := hx
      push Not at hx'
      rw [or_iff_left fun h1 => hx h1.1.symm, or_iff_left fun h1 => hx h1.1,
        Equiv.swap_apply_of_ne_of_ne hx'.1 hx'.2]
      have hi : x ∈ multicurveStrands L.curves p → (L.Over x a ↔ L.Over x b) := fun h1 =>
        h.adjacent x h1 hx'.1 hx'.2
      rcases hy with rfl | rfl
      · rw [Equiv.swap_apply_left]
        exact ⟨fun h1 => (hi (h.mem_of_over (Or.inr rfl) (Or.inl h1))).2 h1,
          fun h1 => (hi (h.mem_of_over (Or.inl rfl) (Or.inl h1))).1 h1⟩
      · rw [Equiv.swap_apply_right]
        exact ⟨fun h1 => (hi (h.mem_of_over (Or.inl rfl) (Or.inl h1))).1 h1,
          fun h1 => (hi (h.mem_of_over (Or.inr rfl) (Or.inl h1))).2 h1⟩
    · have hx' := hx
      have hy' := hy
      push Not at hx' hy'
      rw [or_iff_left fun h1 => hx h1.1.symm, or_iff_left fun h1 => hx h1.1,
        Equiv.swap_apply_of_ne_of_ne hx'.1 hx'.2, Equiv.swap_apply_of_ne_of_ne hy'.1 hy'.2]
  have hext : ∀ {K K' : MulticurveLink I M}, K.curves = K'.curves → HEq K.Over K'.Over →
      K = K' := by
    rintro ⟨⟩ ⟨⟩ hc hO
    cases hc
    cases hO
    rfl
  exact hext rfl (heq_of_eq (funext fun x => funext fun y => propext (key x y)))

end IsJustAbove

open Classical in
/-- **The relation follows from Muller's boundary skein relation.**  Let `F` be a function of links
which satisfies that relation, with the square root `v` of the parameter, and let the value of `f`
at every lift of a link be the value of `F` at the link.  Then `f` satisfies the height exchange
relation with the parameter `v ^ 2`.  On the surface no ray at a marked point is both clockwise
and counterclockwise from another one. -/
theorem hasHeightExchange_of_boundaryRelation {o : Manifold.Orientation I S}
    (ho : ∀ p ∈ M, ∀ v w : E, IsClockwiseFrom o p v w → ¬IsClockwiseFrom o p w v)
    (hM : IsTotallyDisconnected M) {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    (v : Rˣ) {F : MulticurveLink I M → N}
    (hF : ∀ L L₀ n, IsBoundaryMerge o L L₀ n → F L = ((v ^ n : Rˣ) : R) • F L₀)
    {f : MarkedTangle I M → N} (hf : ∀ (L : MulticurveLink I M) (hL) (η) (r)
      (h : IsAdmissible L η r), f (liftedTangle L hM hL h) = F L) :
    HasHeightExchange o hM (v ^ 2) f := by
  intro L hL p a b ha hb hp hne hab hadj hcw η η' r r' h h'
  have hj : IsJustAbove L p a b := ⟨hp, ha, hb, hne, hab, fun x _ y _ h1 h2 => by
    by_contra hxy
    exact LiftTests.not_isAdmissible_of_simultaneous h1 h2 hxy η r h, hadj⟩
  have hbd : p ∈ I.boundary S := by
    have := (hL _ Multiset.coe_mem a.2).2 (ha.2.symm ▸ hp)
    rwa [ha.2] at this
  have h1 := hF _ _ _ (hj.isBoundaryMerge hbd o)
  have h2 := hF _ _ _ (hj.exchange.isBoundaryMerge hbd o)
  rw [if_pos hcw] at h1
  rw [if_neg (ho p hp _ _ hcw), hj.merge_exchange] at h2
  refine (hf L hL η r h).trans (Eq.trans ?_
    (congrArg (fun n => ((v ^ 2 : Rˣ) : R) • n) (hf (exchangeStrands L ha hb) hL η' r' h')).symm)
  show F L = ((v ^ 2 : Rˣ) : R) • F (exchangeStrands L hj.left hj.right)
  rw [h1, h2, smul_smul, ← Units.val_mul]
  congr 2
  group

open Classical in
/-- **The ends of a lift at a point with two ends are not connected**: between the bands of two
ends next to each other in height there is a gap. -/
theorem IsJustAbove.not_isPreconnected {L : MulticurveLink I M} {p : S} {a b : L.curves × ℝ}
    (hj : IsJustAbove L p a b) (hM : IsTotallyDisconnected M)
    (hL : ∀ x ∈ L.curves, ∀ t, x.toFun t ∈ I.boundary S ↔ x.toFun t ∈ M) {η : L.curves → ℝ → ℝ}
    {r : ℝ} (h : IsAdmissible L η r) :
    ¬IsPreconnected {z | (p, z) ∈ (liftedTangle L hM hL h).1.2 ()} := by
  have hab := h.2.2 a b hj.isOver hj.ne
  have hr := h.1
  have hmem : ∀ c ∈ multicurveStrands L.curves p,
      η c.1 c.2 ∈ {z | (p, z) ∈ (liftedTangle L hM hL h).1.2 ()} := by
    intro c hc
    refine ⟨(LiftTests.mem_liftedTangle_iff hM hL h _).2 ⟨c.1, c.2, ?_, hc.2, ?_⟩, hj.mem⟩
    · have := hc.1
      unfold MarkedCurve.params at this
      unfold MarkedCurve.domain
      split_ifs at this ⊢
      exacts [mem_univ _, this]
    · rw [sub_self, abs_zero]
      exact hr.le
  intro hpre
  obtain ⟨hz, -⟩ := hpre.ordConnected.out (hmem b hj.right) (hmem a hj.left)
    (show (η b.1 b.2 + η a.1 a.2) / 2 ∈ Icc (η b.1 b.2) (η a.1 a.2) by constructor <;> linarith)
  obtain ⟨x, t, ht, hx, hd⟩ := (LiftTests.mem_liftedTangle_iff hM hL h _).1 hz
  have hs := MulticurveBands.strandAt_mem x ht
  rw [hx] at hs
  have hη : η x t = η (MulticurveLink.strandAt x t).1 (MulticurveLink.strandAt x t).2 :=
    (MulticurveBands.apply_normParam (h.2.1 x).2 t).symm
  rw [hη] at hd
  generalize MulticurveLink.strandAt x t = s at hs hd
  have hd' := abs_le.1 hd
  simp only at hd'
  by_cases hsa : s = a
  · rw [hsa] at hd'
    linarith [hd'.1]
  by_cases hsb : s = b
  · rw [hsb] at hd'
    linarith [hd'.2]
  rcases L.over_total p s hs a hj.left with h1 | h1
  · linarith [h.2.2 s a h1 hsa, hd'.1]
  · linarith [h.2.2 b s ((hj.adjacent' hs hsa hsb).1 h1) (Ne.symm hsb), hd'.2]

open Classical in
/-- **An example for every parameter**: the function which is `1` on the tangles with at most one
end over each marked point and `0` on the others satisfies the relation. -/
theorem hasHeightExchange_simpleEnds (o : Manifold.Orientation I S) (hM : IsTotallyDisconnected M)
    {R : Type*} [CommRing R] (q : Rˣ) :
    HasHeightExchange o hM q fun T : MarkedTangle I M =>
      if ∀ p, IsPreconnected {z | (p, z) ∈ T.1.2 ()} then (1 : R) else 0 := by
  intro L hL p a b ha hb hp hne hab hadj hcw η η' r r' h h'
  have hj : IsJustAbove L p a b := ⟨hp, ha, hb, hne, hab, fun x _ y _ h1 h2 => by
    by_contra hxy
    exact LiftTests.not_isAdmissible_of_simultaneous h1 h2 hxy η r h, hadj⟩
  have h1 := hj.not_isPreconnected hM hL h
  have h2 := hj.exchange.not_isPreconnected hM hL h'
  have e1 : (if ∀ p, IsPreconnected {z | (p, z) ∈ (liftedTangle L hM hL h).1.2 ()} then (1 : R)
      else 0) = 0 := if_neg fun h3 => h1 (h3 p)
  have e2 : (if ∀ p, IsPreconnected {z | (p, z) ∈
      (liftedTangle (exchangeStrands L ha hb) hM hL h').1.2 ()} then (1 : R) else 0) = 0 :=
    if_neg fun h3 => h2 (h3 p)
  exact e1.trans ((congrArg (fun n : R => (q : R) • n) e2).trans (smul_zero _)).symm

end General

section CrossedFork

attribute [local instance] CrossedFork.fact_finrank

open Classical in
/-- The start of an arc is an end of the link at the origin. -/
theorem exists_start (b : Bool) : ∃ x : CrossedFork.link.curves × ℝ,
    x ∈ multicurveStrands CrossedFork.link.curves CrossedFork.origin ∧
      x.1.1 = CrossedFork.arc b ∧ x.2 = 0 ∧ x.1.1.outward x.2 = CrossedFork.velocity b 0 := by
  obtain ⟨x, hx⟩ := PlaneMarkedCurve.exists_coe_eq (show CrossedFork.arc b ∈
    ({CrossedFork.arc true, CrossedFork.arc false} : Multiset _) by cases b <;> simp)
  refine ⟨(x, 0), CrossedFork.mem_strands_origin.2 rfl, hx, rfl, ?_⟩
  show x.1.outward 0 = _
  rw [hx, CrossedFork.outward_arc b (left_mem_Icc.2 zero_le_one), if_neg zero_ne_one]

/-- At the origin the arc which leaves it downwards is clockwise from the other one. -/
theorem isClockwiseFrom_velocity :
    IsClockwiseFrom HalfPlaneBand.halfPlaneOrientation CrossedFork.origin
      (CrossedFork.velocity true 0) (CrossedFork.velocity false 0) := by
  have h0 : CrossedFork.origin = HalfPlaneArcs.origin := by
    refine Subtype.ext ?_
    rw [HalfPlaneArcs.origin, HalfPlaneArcs.arc_apply _ (left_mem_Icc.2 zero_le_one),
      CrossedFork.origin, CrossedFork.arc_apply _ (left_mem_Icc.2 zero_le_one)]
    simp [CrossedFork.point]
  have h1 : ∀ b, CrossedFork.velocity b 0 = HalfPlaneArcs.tip b := fun b => by
    ext i
    fin_cases i <;> cases b <;>
      simp [(CrossedFork.velocity_apply _ _).1, (CrossedFork.velocity_apply _ _).2,
        CrossedFork.side, HalfPlaneArcs.tip]
  rw [h0, h1, h1]
  exact (MulticurveLinkRelationsSanity.isClockwiseFrom_tips).1

open Classical in
/-- Heights for the crossed arcs with the order at the origin exchanged: the first arc starts below
the second one and passes over it at the crossing. -/
def risingHeight (x : CrossedFork.link.curves) (t : ℝ) : ℝ :=
  if x.1 = CrossedFork.arc true then 24 * t - 3 else 0

open Classical in
/-- These heights are admissible for the link with the order at the origin exchanged. -/
theorem isAdmissible_risingHeight {a b : CrossedFork.link.curves × ℝ}
    (ha : a ∈ multicurveStrands CrossedFork.link.curves CrossedFork.origin)
    (hb : b ∈ multicurveStrands CrossedFork.link.curves CrossedFork.origin)
    (ha' : a.1.1 = CrossedFork.arc true) (hb' : b.1.1 = CrossedFork.arc false) :
    IsAdmissible (exchangeStrands CrossedFork.link ha hb) risingHeight 1 := by
  have hinj := CrossArcs.injOn_strands_pair rfl rfl CrossedFork.arc_ne (CrossedFork.injOn_arc _)
    (CrossedFork.injOn_arc _)
  have hne : ∀ x : CrossedFork.link.curves × ℝ, x.1.1 = CrossedFork.arc false →
      x.1.1 ≠ CrossedFork.arc true := fun x hx h => CrossedFork.arc_ne (h.symm.trans hx)
  have key : ∀ x y : CrossedFork.link.curves × ℝ, CrossedFork.link.Over x y → x ≠ y →
      risingHeight (Equiv.swap a b y).1 (Equiv.swap a b y).2 + 2 * 1 <
        risingHeight (Equiv.swap a b x).1 (Equiv.swap a b x).2 := by
    rintro x y ⟨⟨p, hx, hy⟩, hor⟩ hxy
    have hdiff : x.1.1 ≠ y.1.1 := fun e => hxy (hinj p hx hy e)
    have hy' : y.1.1 = CrossedFork.arc false := by
      rcases CrossArcs.eq_or_eq_of_pair y.1 with e | e
      · exact absurd ((hor e).trans e.symm) hdiff
      · exact e
    have hx' : x.1.1 = CrossedFork.arc true := by
      rcases CrossArcs.eq_or_eq_of_pair x.1 with e | e
      · exact e
      · exact absurd (e.trans hy'.symm) hdiff
    have ht : x.2 ∈ Icc (0 : ℝ) 1 := by
      have := hx.1
      rw [hx'] at this
      exact this
    have hu : y.2 ∈ Icc (0 : ℝ) 1 := by
      have := hy.1
      rw [hy'] at this
      exact this
    have hmeet := hx.2.trans hy.2.symm
    rw [hx', hy'] at hmeet
    obtain ⟨htu, h0 | h1⟩ := CrossedFork.eq_of_arc_eq ht hu hmeet
    · have hxa : x = a := hinj _ (CrossedFork.mem_strands_origin.2 h0) ha (hx'.trans ha'.symm)
      have hyb : y = b := hinj _ (CrossedFork.mem_strands_origin.2 (htu.symm.trans h0)) hb
        (hy'.trans hb'.symm)
      rw [hxa, hyb, Equiv.swap_apply_left, Equiv.swap_apply_right, risingHeight, risingHeight,
        if_pos ha', if_neg (hne _ hb'), CrossedFork.mem_strands_origin.1 ha]
      norm_num
    · have hx0 : x.2 ≠ 0 := by rw [h1]; norm_num
      have hy0 : y.2 ≠ 0 := by rw [← htu, h1]; norm_num
      have ha0 := CrossedFork.mem_strands_origin.1 ha
      have hb0 := CrossedFork.mem_strands_origin.1 hb
      rw [Equiv.swap_apply_of_ne_of_ne (fun e => hx0 ((congrArg Prod.snd e).trans ha0))
          fun e => hx0 ((congrArg Prod.snd e).trans hb0),
        Equiv.swap_apply_of_ne_of_ne (fun e => hy0 ((congrArg Prod.snd e).trans ha0))
          fun e => hy0 ((congrArg Prod.snd e).trans hb0),
        risingHeight, risingHeight, if_pos hx', if_neg (hne _ hy'), h1]
      norm_num
  have key' : ∀ x y : CrossedFork.link.curves × ℝ,
      CrossedFork.link.Over (Equiv.swap a b x) (Equiv.swap a b y) → x ≠ y →
      risingHeight y.1 y.2 + 2 * 1 < risingHeight x.1 x.2 := by
    intro x y h hxy
    have := key _ _ h fun e => hxy ((Equiv.swap a b).injective e)
    rwa [Equiv.swap_apply_self, Equiv.swap_apply_self] at this
  refine ⟨one_pos, fun x => ⟨?_, fun hx => ?_⟩, key'⟩
  · show ContDiffOn ℝ _ (fun t => risingHeight x t) _
    unfold risingHeight
    split_ifs
    · exact ((contDiff_const.mul contDiff_id).sub contDiff_const).contDiffOn
    · exact contDiffOn_const
  · rcases CrossArcs.eq_or_eq_of_pair x with e | e <;> rw [e] at hx <;>
      exact absurd hx Bool.false_ne_true

/-- **A function without the relation**: a constant function has it with the parameter `1`, but not
with the parameter `-1`, since the heights of the two arcs at the origin can be exchanged. -/
theorem hasHeightExchange_const_iff (q : ℤˣ) :
    HasHeightExchange HalfPlaneBand.halfPlaneOrientation CrossedFork.isTotallyDisconnected_marked q
      (fun _ : MarkedTangle (𝓡∂ 2) CrossedFork.marked => (1 : ℤ)) ↔ q = 1 := by
  classical
  constructor
  · intro h
    obtain ⟨a, ha, ha', ha0, hao⟩ := exists_start true
    obtain ⟨b, hb, hb', hb0, hbo⟩ := exists_start false
    have hne : a ≠ b := fun e => CrossedFork.arc_ne (ha'.symm.trans (e ▸ hb'))
    have h1 := h CrossedFork.link (fun _ hx t => CrossedFork.mem_boundary_iff hx t)
      CrossedFork.origin a b ha hb CrossedFork.origin_mem hne ⟨⟨_, ha, hb⟩, fun _ => ha'⟩
      (fun x hx hxa hxb => by
        exfalso
        have hinj := CrossArcs.injOn_strands_pair rfl rfl CrossedFork.arc_ne
          (CrossedFork.injOn_arc _) (CrossedFork.injOn_arc _) CrossedFork.origin
        rcases CrossArcs.eq_or_eq_of_pair x.1 with e | e
        exacts [hxa (hinj hx ha (e.trans ha'.symm)), hxb (hinj hx hb (e.trans hb'.symm))])
      (by rw [hao, hbo]; exact isClockwiseFrom_velocity) _ _ _ _ LiftTests.isAdmissible_height
      (isAdmissible_risingHeight ha hb ha' hb')
    exact Units.ext (by simpa using h1.symm)
  · rintro rfl
    intro L hL p a b ha hb _ _ _ _ _ η η' r r' h h'
    simp

end CrossedFork

section SkeinClass

attribute [local instance] CrossedFork.fact_finrank

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {M : Set S}

open Classical in
/-- The class of a lift of a link with one curve, an arc `x`, is that of a single band of
half-width `1` over `x`. -/
theorem exists_mk_liftedTangle_eq {L : MulticurveLink (𝓡∂ 2) M}
    {x : MarkedCurve (𝓡∂ 2) S M} (hx : L.curves = {x}) (hxl : x.loop = false)
    (hM : IsTotallyDisconnected M)
    (hL : ∀ y ∈ L.curves, ∀ t, y.toFun t ∈ (𝓡∂ 2).boundary S ↔ y.toFun t ∈ M)
    {η : L.curves → ℝ → ℝ} {r : ℝ} (h : IsAdmissible L η r) (y : L.curves)
    (o : Manifold.Orientation (𝓡∂ 2) S) {R : Type*} [CommRing R] (q : Rˣ) :
    ∃ hT : IsTangleParam (𝓡∂ 2) M (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand x.toFun (fun t => η y t / r) 1),
      MullerSkein.mk o M R q (liftedTangle L hM hL h) =
        MullerSkein.mk o M R q (arcTangle hT () ()) := by
  have hr := h.1
  have hcoe : ∀ z : L.curves, z.1 = x := fun z => Multiset.mem_singleton.1 (hx ▸ Multiset.coe_mem)
  have hsub : ∀ z : L.curves, z = y := fun z => PlaneMarkedCurve.coe_injective_of_nodup
    (m := L.curves) (hx ▸ Multiset.nodup_singleton x) ((hcoe z).trans (hcoe y).symm)
  have h1 : IsAdmissible L (fun z t => η z t / r) 1 := by
    refine ⟨one_pos, fun z => ⟨(h.2.1 z).1.div_const r, fun hz t => ?_⟩, fun a b hab hne => ?_⟩
    · show η z (t + 1) / r = η z t / r
      rw [(h.2.1 z).2 hz t]
    · have := h.2.2 a b hab hne
      rw [div_add' _ _ _ hr.ne', div_lt_div_iff_of_pos_right hr]
      linarith
  have hyl : ∀ z : L.curves, z.1.loop = false := fun z => by rw [hcoe z, hxl]
  let f : Fin 1 ≃ {z : L.curves // z.1.loop = false} :=
    { toFun := fun _ => ⟨y, hyl y⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun z => Subtype.ext (hsub z.1).symm }
  have he : IsEmpty {z : L.curves // z.1.loop = true} :=
    ⟨fun z => Bool.false_ne_true ((hyl z.1).symm.trans z.2)⟩
  let e : Fin 0 ≃ {z : L.curves // z.1.loop = true} := Equiv.equivOfIsEmpty _ _
  have hT := MulticurveBands.isTangleParam hM hL h1.1 (fun z => (h1.2.1 z).1)
    (fun z => (h1.2.1 z).2) h1.lt_abs_sub e f
  have hB := MulticurveBands.bandSystemSet_eq (fun z t => η z t / r) 1 e f
  have hc : (fun i => verticalBand (e i).1.1.toFun (fun t => η (e i).1 t / r) 1) =
      fun i : Fin 0 => i.elim0 := funext fun i => i.elim0
  have ha : (fun j => verticalBand (f j).1.1.toFun (fun t => η (f j).1 t / r) 1) =
      fun _ : Fin 1 => verticalBand x.toFun (fun t => η y t / r) 1 := funext fun _ => by
    show verticalBand y.1.toFun (fun t => η y t / r) 1 = _
    rw [hcoe y]
  rw [hc, ha] at hT hB
  refine ⟨hT, ?_⟩
  have h2 : MullerSkein.mk o M R q (liftedTangle L hM hL h) =
      MullerSkein.mk o M R q (liftedTangle L hM hL h1) :=
    congrArg (fun c => (Submodule.Quotient.mk (Finsupp.single c 1) : MullerSkein o M R q))
      (Quot.sound (LiftTests.isotopicB_liftedTangle hM hL h h1))
  rw [h2]
  exact congrArg _ (StatedTangle.ext_of_fst_eq hB.symm)

open Classical in
/-- **The skein algebra satisfies the relation at a loop.**  Let the link consist of one arc `x`,
which leaves and reaches a marked point along two straight segments of an oriented chart, its
start being clockwise from its end.  Then the class of the tangle in which the start is the higher
end is `q` times the class of the tangle in which it is the lower one, on every oriented surface
and for all heights. -/
theorem mk_liftedTangle_of_isStandardLoop [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S}
    {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedHalfDisc o ψ) {L : MulticurveLink (𝓡∂ 2) M}
    {x : MarkedCurve (𝓡∂ 2) S M} (hx : L.curves = {x}) (hxl : x.loop = false)
    (hs : LoopExchange.IsStandardLoop ψ x.toFun M) (hM : IsTotallyDisconnected M)
    (hL : ∀ y ∈ L.curves, ∀ t, y.toFun t ∈ (𝓡∂ 2).boundary S ↔ y.toFun t ∈ M) {p : S}
    {a b : L.curves × ℝ} (ha : a ∈ multicurveStrands L.curves p)
    (hb : b ∈ multicurveStrands L.curves p) (ha0 : a.2 = 0) (hb1 : b.2 = 1) (hab : L.Over a b)
    {η η' : L.curves → ℝ → ℝ} {r r' : ℝ} (h : IsAdmissible L η r)
    (h' : IsAdmissible (exchangeStrands L ha hb) η' r') {R : Type*} [CommRing R] (q : Rˣ) :
    MullerSkein.mk o M R q (liftedTangle L hM hL h) =
      (q : R) • MullerSkein.mk o M R q (liftedTangle (exchangeStrands L ha hb) hM hL h') := by
  obtain ⟨hT, eT⟩ := exists_mk_liftedTangle_eq hx hxl hM hL h a.1 o q
  obtain ⟨hU, eU⟩ :=
    exists_mk_liftedTangle_eq (L := exchangeStrands L ha hb) hx hxl hM hL h' a.1 o q
  have hne : a ≠ b := fun e => zero_ne_one (ha0.symm.trans ((congrArg Prod.snd e).trans hb1))
  have hcoe : ∀ z : L.curves, z.1 = x := fun z => Multiset.mem_singleton.1 (hx ▸ Multiset.coe_mem)
  have hba : b.1 = a.1 := PlaneMarkedCurve.coe_injective_of_nodup (m := L.curves)
    (hx ▸ Multiset.nodup_singleton x) ((hcoe _).trans (hcoe _).symm)
  have h1 := h.2.2 a b hab hne
  have h2 := h'.2.2 b a (by
    show L.Over (Equiv.swap a b b) (Equiv.swap a b a)
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_right]) hne.symm
  rw [hba, ha0, hb1] at h1 h2
  have h3 := hs.mk_band_eq_of_lt hψ q hU
    (div_lt_div_of_pos_right (by linarith [h'.1] : η' a.1 0 < η' a.1 1) h'.1) hT
    (div_lt_div_of_pos_right (by linarith [h.1] : η a.1 1 < η a.1 0) h.1)
  rw [eT]
  refine Eq.trans ?_ (congrArg (fun n => (q : R) • n) (eU.trans h3)).symm
  rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

end SkeinClass

end

end Published2.MarkedSkein.HeightExchangeTests

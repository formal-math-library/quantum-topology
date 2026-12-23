import Canon.Skein.Category.Basic.Core
import Canon.RibbonGraph.Graph
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

/-!
# Tests for the ribbon graphs of `Canon.Skein.Category.Basic.Core`

## Ribbon graphs

Four graphs are used throughout: a single free ribbon, a single annulus, a graph with a
coupon, a ribbon attached below it, a ribbon attached above it, an annulus and a free ribbon, of
both directions, and a fork, two ribbons of opposite directions above one coupon.

* The structure: a base of a ribbon is attached at most once and an annulus is attached to
  nothing, so the places of the coupons number at most twice the ribbons that are not annuli.
  The data are those of the ribbon graphs of `Canon.RibbonGraph.Graph`, by a bijection that
  keeps the free bases.
* The gluing: ribbons are glued to each other only as annuli, with the same parameter across
  the ribbon, and to coupons only from an attached base into the named base of the coupon, in
  disjoint places that follow each other along the base.
* The space: a free ribbon gives a square and an annulus gives the product of a circle and an
  interval, not a Möbius band; points off the bases are glued to nothing.
* The free bases are those none of whose points is glued; they are embedded intervals, the two
  bases of an annulus are one interval, and an attached base lies on a base of its coupon.
-/

namespace RibbonGraph

open unitInterval Set

/-! ### Four ribbon graphs -/

/-- A single ribbon of direction `+`, attached to nothing. -/
abbrev strip : RibbonGraph where
  ribbons := 1
  coupons := 0
  up := fun _ => true
  closed := fun _ => false
  arity := fun _ _ => 0
  slot := ⟨fun x => x.1.elim0, fun x => x.1.elim0⟩
  not_closed := fun x => x.1.elim0

/-- A single annulus: one ribbon of direction `+` whose two bases are glued to each other. -/
abbrev annulus : RibbonGraph where
  ribbons := 1
  coupons := 0
  up := fun _ => true
  closed := fun _ => true
  arity := fun _ _ => 0
  slot := ⟨fun x => x.1.elim0, fun x => x.1.elim0⟩
  not_closed := fun x => x.1.elim0

/-- A ribbon graph with one coupon and four ribbons. The ribbon `0`, of direction `-`, is
attached by its top base to the bottom base of the coupon; the ribbon `1`, of direction `+`, is
attached by its bottom base to the top base of the coupon; the ribbon `2` is an annulus; the
ribbon `3`, of direction `-`, is attached to nothing. -/
abbrev figure : RibbonGraph where
  ribbons := 4
  coupons := 1
  up := ![false, true, true, false]
  closed := ![false, false, true, false]
  arity := fun _ _ => 1
  slot := ⟨fun x => if x.2.1 then (1, false) else (0, true), by
    rintro ⟨c, b, k⟩ ⟨c', b', k'⟩ h
    obtain rfl : c = c' := Subsingleton.elim _ _
    have hk : k.1 = k'.1 := by have := k.2; have := k'.2; omega
    cases b <;> cases b' <;> simp at h
    · exact congrArg _ (congrArg _ (Fin.ext hk))
    · exact congrArg _ (congrArg _ (Fin.ext hk))⟩
  not_closed := by
    rintro ⟨c, b, k⟩
    cases b <;> rfl

/-- A ribbon graph with one coupon and two ribbons, both attached by their bottom bases to the
top base of the coupon: the ribbon `0`, of direction `+`, in the first place and the ribbon `1`,
of direction `-`, in the second place. Nothing is attached to the bottom base of the coupon. -/
abbrev fork : RibbonGraph where
  ribbons := 2
  coupons := 1
  up := ![true, false]
  closed := fun _ => false
  arity := fun _ b => if b then 2 else 0
  slot := ⟨fun x => (⟨x.2.2.1 % 2, Nat.mod_lt _ (by norm_num)⟩, false), by
    rintro ⟨c, b, k⟩ ⟨c', b', k'⟩ h
    obtain rfl : c = c' := Subsingleton.elim _ _
    cases b
    · exact absurd k.2 (by simp)
    · cases b'
      · exact absurd k'.2 (by simp)
      · have hk : k.1 < 2 := k.2
        have hk' : k'.1 < 2 := k'.2
        have h2 : k.1 % 2 = k'.1 % 2 := by simpa using h
        have h3 : k.1 = k'.1 := by omega
        exact congrArg _ (congrArg _ (Fin.ext h3))⟩
  not_closed := fun _ => rfl

/-! ### The structure -/

/-- A base of a ribbon is attached to at most one place of a coupon. -/
theorem slot_injective (G : RibbonGraph) : Function.Injective G.slot :=
  G.slot.injective

/-- A ribbon that is an annulus is attached to no coupon. -/
theorem closed_slot (G : RibbonGraph) (x : Σ c b, Fin (G.arity c b)) :
    G.closed (G.slot x).1 = false :=
  G.not_closed x

/-- Every ribbon has two bases and an annulus has none to attach: the number of places of the
coupons is at most twice the number of the ribbons that are not annuli. -/
theorem sum_arity_le (G : RibbonGraph) :
    ∑ c, ∑ b, G.arity c b ≤ 2 * (Finset.univ.filter fun r => G.closed r = false).card := by
  have h1 : Fintype.card (Σ c b, Fin (G.arity c b)) = ∑ c, ∑ b, G.arity c b := by
    simp [Fintype.card_sigma]
  have h2 : ((Finset.univ.filter fun r => G.closed r = false) ×ˢ
      (Finset.univ : Finset Bool)).card =
      2 * (Finset.univ.filter fun r => G.closed r = false).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  rw [← h1, ← h2, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn G.slot (fun x _ => ?_) G.slot.injective.injOn
  simp [G.not_closed x]

/-- A ribbon graph with a single ribbon has at most two places on its coupons: three bases
cannot be attached. -/
theorem sum_arity_le_two (G : RibbonGraph) (h : G.ribbons = 1) :
    ∑ c, ∑ b, G.arity c b ≤ 2 := by
  refine (sum_arity_le G).trans ?_
  have : (Finset.univ.filter fun r => G.closed r = false).card ≤ 1 := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, h]
  omega

/-- If all ribbons are annuli, the coupons have no places. -/
theorem arity_eq_zero_of_closed (G : RibbonGraph) (h : ∀ r, G.closed r = true)
    (c : Fin G.coupons) (b : Bool) : G.arity c b = 0 := by
  by_contra h0
  have := G.not_closed ⟨c, b, ⟨0, Nat.pos_of_ne_zero h0⟩⟩
  rw [h] at this
  exact absurd this (by simp)

/-! ### The ribbon graphs of `Canon.RibbonGraph.Graph` -/

/-- The ribbon graph of `Canon.RibbonGraph.Graph` with the same ribbons, directions, annuli and
coupons, in which the bases attached to a base of a coupon are listed in the order of their
places. -/
def toRibbonGraphB (G : RibbonGraph) : RibbonGraphB where
  ribbons := G.ribbons
  coupons := G.coupons
  dir := G.up
  annular := G.closed
  legs c top := List.ofFn fun k : Fin (G.arity c top) => G.slot ⟨c, top, k⟩
  legs_nodup c top := List.nodup_ofFn.2 fun k k' h => by
    simpa using G.slot.injective h
  legs_disjoint c top c' top' hne a ha ha' := by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨k', hk'⟩ := List.mem_ofFn.1 ha'
    have := G.slot.injective hk'
    simp only [Sigma.mk.injEq] at this
    obtain ⟨rfl, h2⟩ := this
    exact hne (by rw [(Sigma.mk.inj (eq_of_heq h2)).1])
  annular_not_leg r e c top hr hmem := by
    obtain ⟨k, hk⟩ := List.mem_ofFn.1 hmem
    have := G.not_closed ⟨c, top, k⟩
    rw [hk, hr] at this
    exact absurd this (by simp)

/-- The ribbon graph of this file with the data of a ribbon graph of `Canon.RibbonGraph.Graph`. -/
def ofRibbonGraphB (Γ : RibbonGraphB) : RibbonGraph where
  ribbons := Γ.ribbons
  coupons := Γ.coupons
  up := Γ.dir
  closed := Γ.annular
  arity c b := (Γ.legs c b).length
  slot := ⟨fun x => (Γ.legs x.1 x.2.1).get x.2.2, by
    rintro ⟨c, b, k⟩ ⟨c', b', k'⟩ h
    simp only at h
    by_cases hcb : (c, b) = (c', b')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcb
      rw [(Γ.legs_nodup c b).get_inj_iff] at h
      rw [h]
    · exact (Γ.legs_disjoint c b c' b' hcb (List.get_mem _ _)
        (by rw [h]; exact List.get_mem _ _)).elim⟩
  not_closed := by
    rintro ⟨c, b, k⟩
    by_contra h
    simp only [Bool.not_eq_false] at h
    exact Γ.annular_not_leg _ _ c b h (List.get_mem _ _)

/-- Every ribbon graph of `Canon.RibbonGraph.Graph` comes from one of this file. -/
theorem toRibbonGraphB_ofRibbonGraphB (Γ : RibbonGraphB) :
    (ofRibbonGraphB Γ).toRibbonGraphB = Γ := by
  obtain ⟨n, m, d, a, legs, h1, h2, h3⟩ := Γ
  simp only [toRibbonGraphB, ofRibbonGraphB, RibbonGraphB.mk.injEq, heq_eq_eq, true_and]
  funext c top
  exact List.ofFn_get _

/-- The two forms of a ribbon graph carry the same data: the passage to the form of
`Canon.RibbonGraph.Graph` is a bijection. -/
theorem toRibbonGraphB_bijective : Function.Bijective toRibbonGraphB := by
  refine ⟨?_, fun Γ => ⟨_, toRibbonGraphB_ofRibbonGraphB Γ⟩⟩
  rintro ⟨n, m, u, cl, ar, sl, nc⟩ ⟨n', m', u', cl', ar', sl', nc'⟩ h
  injection h with h1 h2 h3 h4 h5
  dsimp only at h1 h2
  subst h1 h2
  dsimp only at h3 h4 h5
  obtain rfl := eq_of_heq h3
  obtain rfl := eq_of_heq h4
  have h5 := eq_of_heq h5
  have har : ar = ar' := by
    funext c b
    have := congrArg List.length (congrFun (congrFun h5 c) b)
    simpa using this
  subst har
  have hsl : sl = sl' := by
    ext ⟨c, b, k⟩ : 1
    exact congrFun (List.ofFn_injective (congrFun (congrFun h5 c) b)) k
  subst hsl
  rfl

/-- The free bases are the same in the two forms. -/
theorem isFree_toRibbonGraphB (G : RibbonGraph) (b : Fin G.ribbons × Bool) :
    G.toRibbonGraphB.IsFree b ↔ G.IsFree b := by
  refine and_congr_right fun _ =>
    ⟨fun h ⟨⟨c, top, k⟩, hk⟩ => h c top (List.mem_ofFn.2 ⟨k, hk⟩),
      fun h c top hm => ?_⟩
  obtain ⟨k, hk⟩ := List.mem_ofFn.1 hm
  exact h ⟨⟨c, top, k⟩, hk⟩

/-! ### The places on a base of a coupon -/

/-- The place `k` of the `n` places of a base, at the parameter `s`, is the point
`(2 * k + 1 + s) / (2 * n + 1)` of the base. -/
theorem coe_slotPos (n : ℕ) (k : Fin n) (s : I) :
    (slotPos n k s : ℝ) = (2 * (k : ℝ) + 1 + s) / (2 * n + 1) := by
  have hk : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.2
  have hn : (0 : ℝ) < 2 * n + 1 := by positivity
  have hk0 : (0 : ℝ) ≤ (k : ℕ) := by positivity
  have hmem : (2 * ((k : ℕ) : ℝ) + 1 + s) / (2 * n + 1) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · have := s.2.1
      positivity
    · rw [div_le_one hn]
      linarith [s.2.2]
  rw [slotPos, projIcc_of_mem _ hmem]

/-- The places of a base lie strictly inside the base. -/
theorem slotPos_mem_Ioo (n : ℕ) (k : Fin n) (s : I) :
    (slotPos n k s : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have hk : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.2
  have hn : (0 : ℝ) < 2 * n + 1 := by positivity
  have hk0 : (0 : ℝ) ≤ (k : ℕ) := by positivity
  rw [coe_slotPos]
  constructor
  · have := s.2.1
    positivity
  · rw [div_lt_one hn]
    linarith [s.2.2]

/-- The places of a base are disjoint and follow each other in their order along the base. -/
theorem slotPos_lt_slotPos (n : ℕ) {k k' : Fin n} (h : k < k') (s s' : I) :
    slotPos n k s < slotPos n k' s' := by
  have hk : ((k : ℕ) : ℝ) + 1 ≤ (k' : ℕ) := by exact_mod_cast h
  have hn : (0 : ℝ) < 2 * n + 1 := by positivity
  rw [← Subtype.coe_lt_coe, coe_slotPos, coe_slotPos, div_lt_div_iff_of_pos_right hn]
  linarith [s.2.2, s'.2.1]

/-- A base of a ribbon is glued into its place injectively. -/
theorem slotPos_injective (n : ℕ) (k : Fin n) : Function.Injective (slotPos n k) := by
  intro s s' h
  have hn : (0 : ℝ) < 2 * n + 1 := by positivity
  have := congrArg (Subtype.val) h
  rw [coe_slotPos, coe_slotPos, div_left_inj' hn.ne'] at this
  exact Subtype.ext (by linarith)

/-! ### Gluing -/

/-- Points of ribbons are glued to each other in one way only: the bottom base of an annulus
to its top base, with the same parameter across the ribbon. -/
theorem glue_inl_inl_iff (G : RibbonGraph) (r r' : Fin G.ribbons) (t t' s s' : I) :
    G.Glue (.inl (r, t, s)) (.inl (r', t', s')) ↔
      G.closed r = true ∧ r' = r ∧ t = 0 ∧ t' = 1 ∧ s' = s := by
  constructor
  · intro h
    generalize hx : (Sum.inl (r, t, s) : _ ⊕ Fin G.coupons × I × I) = x
      at h
    generalize hy : (Sum.inl (r', t', s') : _ ⊕ Fin G.coupons × I × I) = y
      at h
    cases h with
    | annulus r₀ s₀ hc =>
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hx hy
      obtain ⟨rfl, rfl, rfl⟩ := hx
      obtain ⟨rfl, rfl, rfl⟩ := hy
      exact ⟨hc, rfl, rfl, rfl, rfl⟩
    | coupon c b k s₀ => exact absurd hy (by simp)
  · rintro ⟨hc, rfl, rfl, rfl, rfl⟩
    exact Glue.annulus _ _ hc

/-- No point of a coupon is glued onto another point: the gluing goes from the bases of the
ribbons. -/
theorem not_glue_inr (G : RibbonGraph) (q : Fin G.coupons × I × I)
    (y : (Fin G.ribbons × I × I) ⊕ (Fin G.coupons × I × I)) : ¬G.Glue (.inr q) y := by
  intro h
  generalize hx : (Sum.inr q : _ ⊕ Fin G.coupons × I × I) = x at h
  cases h <;> exact absurd hx (by simp)

/-- A point of a ribbon is glued to a point of a coupon only from a base of the ribbon that is
attached to the coupon, into the base of the coupon named by the place, strictly inside it. -/
theorem glue_inl_inr (G : RibbonGraph) {r : Fin G.ribbons} {t s : I} {c : Fin G.coupons}
    {x y : I} (h : G.Glue (.inl (r, t, s)) (.inr (c, x, y))) :
    ∃ (b : Bool) (k : Fin (G.arity c b)), (G.slot ⟨c, b, k⟩).1 = r ∧
      t = (if (G.slot ⟨c, b, k⟩).2 then 1 else 0) ∧ y = (if b then 1 else 0) ∧
      (x : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  generalize hx : (Sum.inl (r, t, s) : _ ⊕ Fin G.coupons × I × I) = p
    at h
  generalize hy : (Sum.inr (c, x, y) : _ ⊕ Fin G.coupons × I × I) = q
    at h
  cases h with
  | annulus r₀ s₀ hc => exact absurd hy (by simp)
  | coupon c₀ b k s₀ =>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hx hy
    obtain ⟨rfl, rfl, rfl⟩ := hx
    obtain ⟨rfl, rfl, rfl⟩ := hy
    exact ⟨b, k, rfl, rfl, rfl, slotPos_mem_Ioo _ _ _⟩

/-- Every base in a place of a coupon is glued there: the end of the ribbon goes into the base
of the coupon named by the place, with the parameter across the ribbon kept when exactly one of
two things holds, that the ribbon has the direction `+` and that its base and the base of the
coupon are both bottom or both top bases, and reversed otherwise. -/
theorem glue_slot (G : RibbonGraph) (c : Fin G.coupons) (b : Bool) (k : Fin (G.arity c b))
    (s : I) :
    G.Glue (.inl ((G.slot ⟨c, b, k⟩).1, if (G.slot ⟨c, b, k⟩).2 then 1 else 0, s))
      (.inr (c, slotPos _ k
        (if xor (G.up (G.slot ⟨c, b, k⟩).1) ((G.slot ⟨c, b, k⟩).2 == b) then s else σ s),
        if b then 1 else 0)) := by
  have h := Glue.coupon (G := G) c b k s
  have e : ((G.up (G.slot ⟨c, b, k⟩).1 == (G.slot ⟨c, b, k⟩).2) ^^ b) =
      xor (G.up (G.slot ⟨c, b, k⟩).1) ((G.slot ⟨c, b, k⟩).2 == b) := by
    cases G.up (G.slot ⟨c, b, k⟩).1 <;> cases (G.slot ⟨c, b, k⟩).2 <;> cases b <;> rfl
  rwa [e] at h

/-- In the graph of the figure the top base of the ribbon `0`, of direction `-`, is glued into
the bottom base of the coupon, with the parameter across the ribbon reversed. -/
theorem figure_glue_zero (s : I) :
    figure.Glue (.inl (0, 1, s)) (.inr (0, slotPos 1 0 (σ s), 0)) :=
  Glue.coupon (G := figure) 0 false 0 s

/-- In the graph of the figure the bottom base of the ribbon `1`, of direction `+`, is glued
into the top base of the coupon, with the same parameter across the ribbon. -/
theorem figure_glue_one (s : I) :
    figure.Glue (.inl (1, 0, s)) (.inr (0, slotPos 1 0 s, 1)) :=
  Glue.coupon (G := figure) 0 true 0 s

/-! ### The points of the space -/

/-- Every point of the space of a ribbon graph is a point of a ribbon or of a coupon. -/
theorem pt_surjective (G : RibbonGraph) : Function.Surjective G.pt :=
  fun x => Quot.exists_rep x

/-- Two points of the pieces give the same point of the space exactly if a chain of gluings,
each read in either direction, leads from one to the other. -/
theorem pt_eq_pt_iff (G : RibbonGraph)
    (x y : (Fin G.ribbons × I × I) ⊕ (Fin G.coupons × I × I)) :
    G.pt x = G.pt y ↔ Relation.EqvGen G.Glue x y :=
  Quot.eq

/-- A point of a piece that is glued to nothing, in either direction, is a point of the space
by itself. -/
theorem pt_eq_pt_iff_of_forall_not_glue (G : RibbonGraph)
    {x : (Fin G.ribbons × I × I) ⊕ (Fin G.coupons × I × I)} (h₁ : ∀ y, ¬G.Glue x y)
    (h₂ : ∀ y, ¬G.Glue y x) (y : (Fin G.ribbons × I × I) ⊕ (Fin G.coupons × I × I)) :
    G.pt x = G.pt y ↔ y = x := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have key : ∀ a b, G.Glue a b → (a = x) = (b = x) := fun a b hab =>
    propext ⟨fun ha => (h₁ b (ha ▸ hab)).elim, fun hb => (h₂ a (hb ▸ hab)).elim⟩
  have := congrArg (Quot.lift (fun z => z = x) key) h
  exact this.mp rfl

/-- Apart from the attachments the pieces are disjoint: a point of a ribbon that is not on one
of its two bases is glued to nothing. -/
theorem pt_inl_eq_pt_iff (G : RibbonGraph) (r : Fin G.ribbons) {t : I} (h0 : t ≠ 0)
    (h1 : t ≠ 1) (s : I) (y : (Fin G.ribbons × I × I) ⊕ (Fin G.coupons × I × I)) :
    G.pt (.inl (r, t, s)) = G.pt y ↔ y = .inl (r, t, s) := by
  refine pt_eq_pt_iff_of_forall_not_glue G (fun z hz => ?_) (fun z hz => ?_) y
  · generalize hx : (Sum.inl (r, t, s) : _ ⊕ Fin G.coupons × I × I) = p
      at hz
    cases hz with
    | annulus r₀ s₀ hc =>
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hx
      exact h0 hx.2.1
    | coupon c b k s₀ =>
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hx
      have := hx.2.1
      split_ifs at this
      · exact h1 this
      · exact h0 this
  · generalize hx : (Sum.inl (r, t, s) : _ ⊕ Fin G.coupons × I × I) = p
      at hz
    cases hz with
    | annulus r₀ s₀ hc =>
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hx
      exact h1 hx.2.1
    | coupon c b k s₀ => exact absurd hx (by simp)

/-- Apart from the attachments the pieces are disjoint: a point of a coupon that is not on one
of its two bases is glued to nothing. -/
theorem pt_inr_eq_pt_iff (G : RibbonGraph) (c : Fin G.coupons) (x : I) {y : I} (h0 : y ≠ 0)
    (h1 : y ≠ 1) (z : (Fin G.ribbons × I × I) ⊕ (Fin G.coupons × I × I)) :
    G.pt (.inr (c, x, y)) = G.pt z ↔ z = .inr (c, x, y) := by
  refine pt_eq_pt_iff_of_forall_not_glue G (fun w hw => ?_) (fun w hw => ?_) z
  · generalize hx : (Sum.inr (c, x, y) : _ ⊕ Fin G.coupons × I × I) = p
      at hw
    cases hw <;> exact absurd hx (by simp)
  · generalize hx : (Sum.inr (c, x, y) : _ ⊕ Fin G.coupons × I × I) = p
      at hw
    cases hw with
    | annulus r₀ s₀ hc => exact absurd hx (by simp)
    | coupon c₀ b k s₀ =>
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hx
      have := hx.2.2
      split_ifs at this
      · exact h1 this
      · exact h0 this

/-! ### The space -/

/-- The space of a ribbon graph is compact. -/
theorem compactSpace_space (G : RibbonGraph) : CompactSpace G.space :=
  inferInstanceAs (CompactSpace (Quot _))

/-- The space of a single free ribbon is the square `[0, 1]²`, with the parameters of the
ribbon as coordinates. -/
theorem exists_homeomorph_strip :
    ∃ h : strip.space ≃ₜ I × I, ∀ t s, h (strip.pt (.inl (0, t, s))) = (t, s) := by
  let f : (Fin strip.ribbons × I × I) ⊕ (Fin strip.coupons × I × I) → I × I :=
    Sum.elim (fun p => p.2) fun q => q.1.elim0
  have hE : IsEmpty (Fin strip.coupons × I × I) := ⟨fun q => q.1.elim0⟩
  have hf : Continuous f :=
    continuous_sum_dom.2 ⟨continuous_snd, continuous_of_discreteTopology⟩
  have hg : ∀ a a', strip.Glue a a' → f a = f a' := by
    intro a a' h
    cases h with
    | annulus r s hr => exact absurd hr (by simp)
    | coupon c b k s => exact c.elim0
  refine ⟨{ toFun := Quot.lift f hg
            invFun := fun p => strip.pt (.inl (0, p))
            left_inv := ?_
            right_inv := fun p => rfl
            continuous_toFun := continuous_quot_lift _ hf
            continuous_invFun := continuous_quot_mk.comp
              (continuous_inl.comp (continuous_const.prodMk continuous_id)) }, fun t s => rfl⟩
  refine Quot.ind fun a => ?_
  rcases a with ⟨r, p⟩ | q
  · obtain rfl : r = 0 := Subsingleton.elim _ _
    rfl
  · exact q.1.elim0

/-- Gluing the two bases of a ribbon to each other turns it into an annulus: the space of a
single annulus is the product of a circle and the interval `[0, 1]`, by the map that winds the
parameter along the ribbon once round the circle and keeps the parameter across it. -/
theorem exists_homeomorph_annulus :
    ∃ h : annulus.space ≃ₜ AddCircle (1 : ℝ) × I,
      ∀ t s : I, h (annulus.pt (.inl (0, t, s))) = (((t : ℝ) : AddCircle (1 : ℝ)), s) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let f : (Fin annulus.ribbons × I × I) ⊕ (Fin annulus.coupons × I × I) →
      AddCircle (1 : ℝ) × I :=
    Sum.elim (fun p => (((p.2.1 : ℝ) : AddCircle (1 : ℝ)), p.2.2)) fun q => q.1.elim0
  have hE : IsEmpty (Fin annulus.coupons × I × I) := ⟨fun q => q.1.elim0⟩
  have hf : Continuous f :=
    continuous_sum_dom.2 ⟨((AddCircle.continuous_mk' 1).comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd), continuous_of_discreteTopology⟩
  have hg : ∀ a a', annulus.Glue a a' → f a = f a' := by
    intro a a' h
    cases h with
    | annulus r s hr =>
      simp only [f, Sum.elim_inl, Set.Icc.coe_zero, Set.Icc.coe_one, AddCircle.coe_zero,
        AddCircle.coe_period]
    | coupon c b k s => exact c.elim0
  have key : ∀ x : annulus.space,
      ∃ t s : I, (t : ℝ) < 1 ∧ x = annulus.pt (.inl (0, t, s)) := by
    refine Quot.ind fun a => ?_
    rcases a with ⟨r, t, s⟩ | q
    · obtain rfl : r = 0 := Subsingleton.elim _ _
      rcases lt_or_eq_of_le t.2.2 with ht | ht
      · exact ⟨t, s, ht, rfl⟩
      · refine ⟨0, s, by norm_num, ?_⟩
        obtain rfl : t = 1 := Subtype.ext ht
        exact (Quot.sound (Glue.annulus (G := annulus) 0 s rfl)).symm
    · exact q.1.elim0
  have hinj : Function.Injective (Quot.lift f hg) := by
    intro x y hxy
    obtain ⟨t, s, ht, rfl⟩ := key x
    obtain ⟨t', s', ht', rfl⟩ := key y
    change (((t : ℝ) : AddCircle (1 : ℝ)), s) = (((t' : ℝ) : AddCircle (1 : ℝ)), s') at hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h2, rfl⟩ := hxy
    rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) ⟨t.2.1, by simpa using ht⟩
      ⟨t'.2.1, by simpa using ht'⟩] at h2
    obtain rfl : t = t' := Subtype.ext h2
    rfl
  have hsurj : Function.Surjective (Quot.lift f hg) := by
    rintro ⟨z, s⟩
    let y := AddCircle.equivIco 1 0 z
    have hy : (y : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨y.2.1, le_of_lt (by simpa using y.2.2)⟩
    refine ⟨annulus.pt (.inl (0, ⟨y, hy⟩, s)), ?_⟩
    change (((y : ℝ) : AddCircle (1 : ℝ)), s) = (z, s)
    rw [AddCircle.coe_equivIco]
  have hcont : Continuous (Equiv.ofBijective _ ⟨hinj, hsurj⟩) := continuous_quot_lift _ hf
  have : CompactSpace annulus.space := compactSpace_space annulus
  exact ⟨hcont.homeoOfEquivCompactToT2, fun t s => rfl⟩

/-- The two bases of an annulus are glued with the same parameter across the ribbon. -/
theorem annulus_pt_zero_eq (s : I) :
    annulus.pt (.inl (0, 0, s)) = annulus.pt (.inl (0, 1, s)) :=
  Quot.sound (Glue.annulus (G := annulus) 0 s rfl)

/-- The two bases of an annulus are not glued with the parameter across the ribbon reversed:
the annulus is not a Möbius band. -/
theorem annulus_pt_zero_ne : annulus.pt (.inl (0, 0, 0)) ≠ annulus.pt (.inl (0, 1, 1)) := by
  obtain ⟨h, hh⟩ := exists_homeomorph_annulus
  intro e
  have := congrArg h e
  rw [hh, hh] at this
  exact zero_ne_one (congrArg Prod.snd this)

/-- The two bases of a free ribbon are not glued to each other. -/
theorem strip_pt_zero_ne (s s' : I) : strip.pt (.inl (0, 0, s)) ≠ strip.pt (.inl (0, 1, s')) := by
  obtain ⟨h, hh⟩ := exists_homeomorph_strip
  intro e
  have := congrArg h e
  rw [hh, hh] at this
  exact zero_ne_one (congrArg Prod.fst this)

/-! ### Free bases -/

/-- A base of a ribbon is free exactly if none of its points is glued to anything, in either
direction. -/
theorem isFree_iff_forall_not_glue (G : RibbonGraph) (r : Fin G.ribbons) (e : Bool) :
    G.IsFree (r, e) ↔ ∀ (s : I) (y : (Fin G.ribbons × I × I) ⊕ (Fin G.coupons × I × I)),
      ¬G.Glue (.inl (r, if e then 1 else 0, s)) y ∧
        ¬G.Glue y (.inl (r, if e then 1 else 0, s)) := by
  constructor
  · rintro ⟨hc, hs⟩ s y
    constructor
    · intro h
      generalize hx : (Sum.inl (r, (if e then 1 else 0 : I), s) :
        (Fin G.ribbons × I × I) ⊕ (Fin G.coupons × I × I)) = p at h
      cases h with
      | annulus r₀ s₀ h0 =>
        simp only [Sum.inl.injEq, Prod.mk.injEq] at hx
        rw [← hx.1, hc] at h0
        exact absurd h0 (by simp)
      | coupon c b k s₀ =>
        simp only [Sum.inl.injEq, Prod.mk.injEq] at hx
        refine hs ⟨⟨c, b, k⟩, Prod.ext hx.1.symm ?_⟩
        have h2 := hx.2.1
        cases e <;> cases h3 : (G.slot ⟨c, b, k⟩).2 <;> simp [h3] at h2 ⊢
    · intro h
      generalize hx : (Sum.inl (r, (if e then 1 else 0 : I), s) :
        (Fin G.ribbons × I × I) ⊕ (Fin G.coupons × I × I)) = p at h
      cases h with
      | annulus r₀ s₀ h0 =>
        simp only [Sum.inl.injEq, Prod.mk.injEq] at hx
        rw [← hx.1, hc] at h0
        exact absurd h0 (by simp)
      | coupon c b k s₀ => exact absurd hx (by simp)
  · intro h
    constructor
    · by_contra hc
      simp only [Bool.not_eq_false] at hc
      have hg := Glue.annulus (G := G) r 0 hc
      cases e
      · exact (h 0 _).1 hg
      · exact (h 0 _).2 hg
    · rintro ⟨⟨c, b, k⟩, hk⟩
      have hg := Glue.coupon (G := G) c b k 0
      rw [hk] at hg
      exact (h 0 _).1 hg

/-- Both bases of a free ribbon are free. -/
theorem isFree_strip (b : Fin strip.ribbons × Bool) : strip.IsFree b :=
  ⟨rfl, fun ⟨x, _⟩ => x.1.elim0⟩

/-- The bases of an annulus are not free. -/
theorem not_isFree_annulus (b : Fin annulus.ribbons × Bool) : ¬annulus.IsFree b :=
  fun h => absurd h.1 (by simp)

/-- The free bases of the graph of the figure: the bottom base of the ribbon below the coupon,
the top base of the ribbon above it, and the two bases of the free ribbon. -/
theorem isFree_figure_iff (b : Fin figure.ribbons × Bool) :
    figure.IsFree b ↔ b = (0, false) ∨ b = (1, true) ∨ b.1 = 3 := by
  have hr : ∀ b : Fin figure.ribbons × Bool,
      b ∈ range figure.slot ↔ b = (0, true) ∨ b = (1, false) := by
    intro b
    constructor
    · rintro ⟨⟨c, top, k⟩, rfl⟩
      cases top
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨0, false, 0⟩, rfl⟩
      · exact ⟨⟨0, true, 0⟩, rfl⟩
  obtain ⟨r, e⟩ := b
  unfold IsFree
  rw [hr]
  fin_cases r <;> cases e <;> simp

/-! ### The bases of the ribbons -/

/-- A free base is an embedded interval: its points are distinct points of the space. -/
theorem base_injective_of_isFree (G : RibbonGraph) {b : Fin G.ribbons × Bool} (h : G.IsFree b) :
    Function.Injective (G.base b) := by
  obtain ⟨r, e⟩ := b
  intro s s' hs
  have h' := (isFree_iff_forall_not_glue G r e).1 h s
  have := (pt_eq_pt_iff_of_forall_not_glue G (fun y => (h' y).1) (fun y => (h' y).2) _).1 hs
  simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at this
  exact this.symm

/-- The two bases of an annulus are the same interval of the space. -/
theorem base_false_eq_base_true (G : RibbonGraph) {r : Fin G.ribbons} (h : G.closed r = true) :
    G.base (r, false) = G.base (r, true) :=
  ContinuousMap.ext fun s => Quot.sound (Glue.annulus r s h)

/-- A base in a place of a coupon lies on the base of the coupon named by the place, strictly
inside it. -/
theorem base_slot (G : RibbonGraph) (c : Fin G.coupons) (b : Bool) (k : Fin (G.arity c b))
    (s : I) :
    ∃ x : I, (x : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
      G.base (G.slot ⟨c, b, k⟩) s = G.pt (.inr (c, x, if b then 1 else 0)) :=
  ⟨_, slotPos_mem_Ioo _ _ _, Quot.sound (Glue.coupon c b k s)⟩

/-- In the graph of the figure the top base of the ribbon `0` is the interval of the bottom base
of the coupon between the parameters `1 / 3` and `2 / 3`, run from right to left. -/
theorem figure_base_zero (s : I) :
    figure.base (0, true) s = figure.pt (.inr (0, slotPos 1 0 (σ s), 0)) :=
  Quot.sound (Glue.coupon (G := figure) 0 false 0 s)

/-- Across a base in a place the ribbon runs monotonically along the base of the coupon: from
left to right where it is directed upwards, from right to left where it is directed downwards. -/
theorem base_slot_monotone (G : RibbonGraph) (c : Fin G.coupons) (b : Bool)
    (k : Fin (G.arity c b)) :
    ∃ f : I → I, (if ((G.up (G.slot ⟨c, b, k⟩).1 == (G.slot ⟨c, b, k⟩).2) ^^ b)
        then StrictMono f else StrictAnti f) ∧
      ∀ s, G.base (G.slot ⟨c, b, k⟩) s = G.pt (.inr (c, f s, if b then 1 else 0)) := by
  refine ⟨fun s => slotPos _ k
    (if ((G.up (G.slot ⟨c, b, k⟩).1 == (G.slot ⟨c, b, k⟩).2) ^^ b) then s else σ s),
    ?_, fun s => Quot.sound (Glue.coupon c b k s)⟩
  have hn : (0 : ℝ) < 2 * G.arity c b + 1 := by positivity
  split_ifs <;> intro x y h <;>
    rw [← Subtype.coe_lt_coe, coe_slotPos, coe_slotPos, div_lt_div_iff_of_pos_right hn] <;>
    linarith [Subtype.coe_lt_coe.2 h, coe_symm_eq x, coe_symm_eq y]

/-- In the graph of the figure the ribbon `0` points downwards, so the corner `s = 0` of its top
base lands to the right of the corner `s = 1` on the bottom base of the coupon. -/
theorem figure_base_zero_corners :
    ∃ x x' : I, x' < x ∧ figure.base (0, true) 0 = figure.pt (.inr (0, x, 0)) ∧
      figure.base (0, true) 1 = figure.pt (.inr (0, x', 0)) := by
  refine ⟨slotPos 1 0 1, slotPos 1 0 0, ?_, ?_, ?_⟩
  · rw [← Subtype.coe_lt_coe, coe_slotPos, coe_slotPos]
    norm_num
  · rw [figure_base_zero, symm_zero]
  · rw [figure_base_zero, symm_one]

/-- In the fork the ribbon in the first place is attached to the left of the ribbon in the
second place. -/
theorem fork_bases_ordered :
    ∃ x x' : I, x < x' ∧ fork.base (0, false) 0 = fork.pt (.inr (0, x, 1)) ∧
      fork.base (1, false) 0 = fork.pt (.inr (0, x', 1)) :=
  ⟨_, _, slotPos_lt_slotPos 2 (k := 0) (k' := 1) (by decide) 0 (σ 0),
    Quot.sound (Glue.coupon (G := fork) 0 true (0 : Fin 2) 0),
    Quot.sound (Glue.coupon (G := fork) 0 true (1 : Fin 2) 0)⟩

/-- Two ribbons attached side by side to one base of a coupon share no point of the space. -/
theorem fork_bases_disjoint (s s' : I) : fork.base (0, false) s ≠ fork.base (1, false) s' := by
  intro h
  let pos : fork.space → I :=
    Quot.lift (fun p => Sum.elim
      (fun q => slotPos 2 (if q.1 = 0 then 0 else 1) (if q.1 = 0 then q.2.2 else σ q.2.2))
      (fun q => q.2.1) p) fun a b hab => by
      cases hab with
      | annulus r s hc => simp at hc
      | coupon c b k s =>
        fin_cases c
        cases b
        · exact k.elim0
        · fin_cases k <;> rfl
  have e := congrArg pos h
  change slotPos 2 0 s = slotPos 2 1 (σ s') at e
  exact (slotPos_lt_slotPos 2 (k := 0) (k' := 1) (by decide) s (σ s')).ne e

/-- The bottom base of a free ribbon is the side `t = 0` of the square. -/
theorem strip_base_false (s : I) : strip.base (0, false) s = strip.pt (.inl (0, 0, s)) :=
  rfl

/-- The top base of a free ribbon is the side `t = 1` of the square. -/
theorem strip_base_true (s : I) : strip.base (0, true) s = strip.pt (.inl (0, 1, s)) :=
  rfl

/-- A base glued into a place keeps the parameter across it exactly where
`Canon.RibbonGraph.Graph` reads the ribbon as directed upwards at the coupon. -/
theorem glue_coupon_upward (G : RibbonGraph) (c : Fin G.coupons) (b : Bool)
    (k : Fin (G.arity c b)) (s : I) :
    G.Glue (.inl ((G.slot ⟨c, b, k⟩).1, if (G.slot ⟨c, b, k⟩).2 then 1 else 0, s))
      (.inr (c, slotPos _ k
        (if G.toRibbonGraphB.upward (G.slot ⟨c, b, k⟩) (!b) then s else σ s),
        if b then 1 else 0)) := by
  have e : G.toRibbonGraphB.upward (G.slot ⟨c, b, k⟩) (!b) =
      ((G.up (G.slot ⟨c, b, k⟩).1 == (G.slot ⟨c, b, k⟩).2) ^^ b) := by
    generalize G.slot ⟨c, b, k⟩ = p
    obtain ⟨r, e⟩ := p
    show ((e == G.up r) == !b) = Bool.xor (G.up r == e) b
    cases G.up r <;> cases e <;> cases b <;> rfl
  rw [e]
  exact Glue.coupon c b k s

end RibbonGraph

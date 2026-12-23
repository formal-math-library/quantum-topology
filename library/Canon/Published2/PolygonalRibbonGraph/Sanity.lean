import Canon.Published2.PolygonalRibbonGraph
import Mathlib.Algebra.CharP.Invertible

/-!
# Tests of polygonal ribbon graphs

Starts and ends of strands are equally many; a strand without corners is vertical; triangles are
embedded and loops with two corners are not; a coupon between two strands; segments as ribbons.
-/

namespace Published2.PolygonalRibbonGraphSanity

open CategoryTheory PolygonalRibbonGraph RibbonGraphB Set

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- As many strands start at the sides as end there. -/
theorem card_isStart (Γ : PolygonalRibbonGraph C) :
    Nat.card {p : Place Γ.row // p.IsStart} = Nat.card {p : Place Γ.row // ¬ p.IsStart} := by
  have := Finite.of_equiv _ Γ.tail
  have := Finite.of_equiv _ Γ.head
  have : Finite {p : Place Γ.row // p.IsStart} := .of_injective (Sum.inr (α := Fin Γ.corners))
    Sum.inr_injective
  have : Finite {p : Place Γ.row // ¬ p.IsStart} := .of_injective (Sum.inr (α := Fin Γ.corners))
    Sum.inr_injective
  have h := (Nat.card_congr Γ.tail).symm.trans (Nat.card_congr Γ.head)
  rw [Nat.card_sum, Nat.card_sum] at h
  exact Nat.add_left_cancel h

/-- The coupons of an embedded ribbon graph are pieces of vertical planes in the open slab. -/
theorem coupon_mem {Γ : PolygonalRibbonGraph C} {L : Layout Γ} (h : L.IsEmbedded)
    (c : Fin Γ.coupons) : (Icc (L.lower c) (L.upper c)).Nonempty ∧
      ∀ q ∈ Icc (L.lower c) (L.upper c), q.1 = (L.lower c).1 ∧ q.2.2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.coupon c
  exact ⟨⟨L.lower c, le_rfl, h1.le, h2.le, h4.le⟩, fun q hq =>
    ⟨le_antisymm (hq.2.1.trans_eq h1.symm) hq.1.1, h3.trans_le hq.1.2.2, hq.2.2.2.trans_lt h5⟩⟩

/-! ### A strand without corners -/

/-- A strand of colour `X` from the bottom face to the top face, without corners. -/
def strand (X : C) : PolygonalRibbonGraph C where
  coupons := 0
  row _ := [(X, true)]
  label c := c.elim0
  corners := 0
  segments := 1
  colour _ := X
  tail :=
    { toFun _ := .inr ⟨⟨.face false, (0 : Fin 1)⟩, rfl⟩
      invFun _ := 0
      left_inv _ := Subsingleton.elim _ _
      right_inv := by
        rintro (v | ⟨⟨_ | ⟨c, _⟩, i⟩, h⟩)
        · exact v.elim0
        · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          simp [Place.IsStart, Side.above] at h
          subst h
          rfl
        · exact c.elim0 }
  head :=
    { toFun _ := .inr ⟨⟨.face true, (0 : Fin 1)⟩, fun h => Bool.noConfusion h⟩
      invFun _ := 0
      left_inv _ := Subsingleton.elim _ _
      right_inv := by
        rintro (v | ⟨⟨_ | ⟨c, _⟩, i⟩, h⟩)
        · exact v.elim0
        · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          simp [Place.IsStart, Side.above] at h
          subst h
          rfl
        · exact c.elim0 }
  colour_tail s p _ := by simp
  colour_head s p _ := by simp
  colour_corner s s' v := v.elim0

/-- A strand without corners is an embedded ribbon graph just when it is vertical. -/
theorem isEmbedded_strand_iff (X : C) (L : Layout (strand X)) :
    L.IsEmbedded ↔ (L.place ⟨.face false, (0 : Fin 1)⟩).2.2 = 0 ∧
      L.place ⟨.face true, (0 : Fin 1)⟩ =
        L.place ⟨.face false, (0 : Fin 1)⟩ + (0, 0, 1) := by
  constructor
  · intro h
    have h0 : (L.place ⟨.face false, (0 : Fin 1)⟩).2.2 = 0 := (h.place (.face false) (0 : Fin 1)).1
    have h1 : (L.place ⟨.face true, (0 : Fin 1)⟩).2.2 = 1 := (h.place (.face true) (0 : Fin 1)).1
    obtain ⟨r, -, hr⟩ := h.tail (0 : Fin 1) _ rfl
    have hr : L.place ⟨.face true, (0 : Fin 1)⟩ = L.place ⟨.face false, (0 : Fin 1)⟩ +
      (0, 0, 1 * r) := hr
    have h2 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hr
    simp [h0, h1] at h2
    exact ⟨h0, by rw [hr, ← h2, one_mul]⟩
  · rintro ⟨h0, h1⟩
    have hst : ∀ s, (L.start s) = (L.place ⟨.face false, (0 : Fin 1)⟩, (1, 0, 0)) := fun _ => rfl
    have hsp : ∀ s, (L.stop s) = (L.place ⟨.face true, (0 : Fin 1)⟩, (1, 0, 0)) := fun _ => rfl
    refine ⟨fun c => c.elim0, fun v => v.elim0, ?_, ?_, ?_, ?_, fun s s' v => v.elim0, ?_, ?_, ?_⟩
    · rintro (top | ⟨c, _⟩) i
      · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        refine ⟨?_, fun j hj => absurd (Subsingleton.elim (α := Fin 1) _ _) hj.ne⟩
        cases top
        · exact h0
        · have e : (L.place ⟨.face true, (0 : Fin 1)⟩).2.2 = 1 := by rw [h1]; simp [h0]
          exact e
      · exact c.elim0
    · rintro s p h
      obtain rfl := Sum.inr.inj h
      have e : L.place ⟨.face true, (0 : Fin 1)⟩ = L.place ⟨.face false, (0 : Fin 1)⟩ +
        (0, 0, outward true * 1) := by simpa [outward] using h1
      exact ⟨1, one_pos, e⟩
    · rintro s p h
      obtain rfl := Sum.inr.inj h
      have e : L.place ⟨.face false, (0 : Fin 1)⟩ = L.place ⟨.face true, (0 : Fin 1)⟩ +
        (0, 0, outward false * 1) := by rw [h1]; simp [outward, add_assoc]
      exact ⟨1, one_pos, e⟩
    · intro s t ht
      rw [hst, hsp, h1, LinearIndependent.pair_iff]
      simp
    · exact fun s s' h => absurd (Subsingleton.elim (α := Fin 1) s s') h
    · exact fun c => c.elim0
    · exact fun s c => c.elim0

/-! ### Closed polygons -/

/-- A closed strand of colour `X` with `n` corners. -/
def loop (X : C) (n : ℕ) : PolygonalRibbonGraph C where
  coupons := 0
  row _ := []
  label c := c.elim0
  corners := n
  segments := n
  colour _ := X
  tail :=
    { toFun v := .inl v
      invFun := Sum.elim id fun p => p.1.2.elim0
      left_inv _ := rfl
      right_inv := by
        rintro (v | p)
        · rfl
        · exact p.1.2.elim0 }
  head := (finRotate n).trans
    { toFun v := .inl v
      invFun := Sum.elim id fun p => p.1.2.elim0
      left_inv _ := rfl
      right_inv := by
        rintro (v | p)
        · rfl
        · exact p.1.2.elim0 }
  colour_tail s p := p.1.2.elim0
  colour_head s p := p.1.2.elim0
  colour_corner _ _ _ _ _ := rfl

/-- A closed strand with two corners is not embedded. -/
theorem not_isEmbedded_loop_two (X : C) (L : Layout (loop X 2)) : ¬ L.IsEmbedded := by
  intro h
  have h0 : ∀ p q : ℝ × ℝ × ℝ, p = L.corner (0 : Fin 2) → q = L.corner (1 : Fin 2) → p ≠ q := by
    rintro _ _ rfl rfl e
    have h2 := (h.framing (0 : Fin 2) 0 ⟨le_rfl, zero_le_one⟩).ne_zero 0
    exact h2 (sub_eq_zero.2 e.symm)
  have h1 := midpoint_mem_segment (𝕜 := ℝ) (L.corner (0 : Fin 2)) (L.corner (1 : Fin 2))
  obtain ⟨v, hv, -⟩ := h.inter (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one
    ⟨h1, segment_symm ℝ (L.corner (0 : Fin 2)) (L.corner (1 : Fin 2)) ▸ h1⟩
  obtain rfl | rfl := (Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inr rfl⟩ :
    ∀ v : Fin 2, v = 0 ∨ v = 1) v
  · exact h0 _ _ rfl rfl ((midpoint_eq_left_iff (R := ℝ)).1 hv)
  · exact h0 _ _ rfl rfl ((midpoint_eq_right_iff (R := ℝ)).1 hv)

/-- The corners of a triangle. -/
noncomputable def vertex : Fin 3 → ℝ × ℝ × ℝ :=
  ![(0, 0, 1 / 4), (0, 1, 1 / 4), (0, 0, 1 / 2)]

/-- A triangle as a layout, with the framing vector `(r, 0, 0)` at all corners. -/
noncomputable def triangle (X : C) (r : ℝ) : Layout (loop X 3) :=
  ⟨vertex, fun _ => (r, 0, 0), fun p => p.2.elim0, fun c => c.elim0, fun c => c.elim0⟩

/-- Two sides of a triangle that follow each other have only a corner in common. -/
theorem segment_inter_segment (s : Fin 3) :
    segment ℝ (vertex s) (vertex (s + 1)) ∩ segment ℝ (vertex (s + 1)) (vertex (s + 2)) ⊆
      {vertex (s + 1)} := by
  rintro q ⟨⟨a, b, ha, hb, hab, rfl⟩, ⟨a', b', ha', hb', hab', h⟩⟩
  have h2 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h
  have h3 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
  fin_cases s <;> simp [vertex] at h2 h3 ⊢
  · constructor <;> linarith
  · constructor <;> linarith
  · linarith

/-- A vector along the line of sight is independent of each vector that is not along it. -/
theorem linearIndependent_sight {q : ℝ × ℝ × ℝ} {r : ℝ} (hr : r ≠ 0) (hq : q.2 ≠ 0) :
    LinearIndependent ℝ ![q, (r, 0, 0)] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  have h2 : a • q.2 = 0 := by simpa [← Prod.zero_eq_mk] using congrArg Prod.snd h
  obtain rfl := (smul_eq_zero.1 h2).resolve_right hq
  exact ⟨rfl, by simpa [hr] using congrArg Prod.fst h⟩

/-- A triangle is an embedded ribbon graph. -/
theorem isEmbedded_triangle (X : C) {r : ℝ} (hr : r ≠ 0) : (triangle X r).IsEmbedded := by
  have e : ∀ s : Fin 3, finRotate 3 s = s + 1 := finRotate_apply
  refine ⟨fun c => c.elim0, ?_, fun s i => i.elim0, fun s p => p.1.2.elim0, fun s p => p.1.2.elim0,
    ?_, ?_, ?_, fun c => c.elim0, fun s c => c.elim0⟩
  · intro v
    change Fin 3 at v
    fin_cases v <;> norm_num [triangle, vertex]
  · intro s t ht
    change Fin 3 at s
    change LinearIndependent ℝ ![vertex (finRotate 3 s) - vertex s,
      AffineMap.lineMap ((r, 0, 0) : ℝ × ℝ × ℝ) (r, 0, 0) t]
    rw [AffineMap.lineMap_same_apply, e]
    refine linearIndependent_sight hr fun h => ?_
    fin_cases s <;> simp [vertex] at h
    norm_num at h
  · intro s s' v h h' t ht
    change Fin 3 at s s' v
    obtain rfl : finRotate 3 s = v := Sum.inl.inj h
    obtain rfl : s' = finRotate 3 s := Sum.inl.inj h'
    refine linearIndependent_sight hr fun h => ?_
    change (AffineMap.lineMap (vertex (finRotate 3 s) - vertex s)
      (vertex (finRotate 3 (finRotate 3 s)) - vertex (finRotate 3 s)) t).2 = 0 at h
    rw [e, e] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    fin_cases s <;> simp [vertex, AffineMap.lineMap_apply] at h1 h2 <;> try norm_num at h2
    all_goals linarith
  · intro s s' h q hq
    change Fin 3 at s s'
    change q ∈ segment ℝ (vertex s) (vertex (finRotate 3 s)) ∩
      segment ℝ (vertex s') (vertex (finRotate 3 s')) at hq
    rw [e, e] at hq
    obtain rfl | rfl := (by decide : ∀ s s' : Fin 3, s ≠ s' → s' = s + 1 ∨ s = s' + 1) s s' h
    · rw [add_assoc] at hq
      exact ⟨(show Fin 3 from s + 1), segment_inter_segment s hq,
        Or.inl ⟨congrArg Sum.inl (e s), rfl⟩⟩
    · rw [add_assoc] at hq
      exact ⟨(show Fin 3 from s' + 1), segment_inter_segment s' hq.symm,
        Or.inr ⟨rfl, congrArg Sum.inl (e s')⟩⟩

/-- The framing need not point towards the viewer. -/
theorem exists_isEmbedded_away (X : C) :
    ∃ L : Layout (loop X 3), L.IsEmbedded ∧ ∀ v, (L.normal v).1 < 0 :=
  ⟨triangle X (-1), isEmbedded_triangle X (by norm_num), fun _ => neg_one_lt_zero⟩

/-! ### A coupon -/

/-- A coupon coloured by a morphism `f`, with one strand below and one above. -/
def couponGraph {X Y : C} (f : X ⟶ Y) : PolygonalRibbonGraph C where
  coupons := 1
  row
    | .face top | .base _ top => [(bif top then Y else X, true)]
  label _ := f
  corners := 0
  segments := 2
  colour s := bif finTwoEquiv s then Y else X
  tail := finTwoEquiv.trans
    { toFun
        | false => .inr ⟨⟨.face false, (0 : Fin 1)⟩, rfl⟩
        | true => .inr ⟨⟨.base 0 true, (0 : Fin 1)⟩, rfl⟩
      invFun := Sum.elim Fin.elim0 fun p => match p.1.1 with
        | .face _ => false
        | .base _ _ => true
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by
        rintro (v | ⟨⟨⟨_ | _⟩ | ⟨c, _ | _⟩, i⟩, h⟩)
        · exact v.elim0
        all_goals obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        · rfl
        · exact Bool.noConfusion h
        · exact Bool.noConfusion h
        · obtain rfl : c = 0 := Subsingleton.elim _ _
          rfl }
  head := finTwoEquiv.trans
    { toFun
        | false => .inr ⟨⟨.base 0 false, (0 : Fin 1)⟩, fun h => Bool.noConfusion h⟩
        | true => .inr ⟨⟨.face true, (0 : Fin 1)⟩, fun h => Bool.noConfusion h⟩
      invFun := Sum.elim Fin.elim0 fun p => match p.1.1 with
        | .face _ => true
        | .base _ _ => false
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by
        rintro (v | ⟨⟨⟨_ | _⟩ | ⟨c, _ | _⟩, i⟩, h⟩)
        · exact v.elim0
        all_goals obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        · exact (h rfl).elim
        · rfl
        · obtain rfl : c = 0 := Subsingleton.elim _ _
          rfl
        · exact (h rfl).elim }
  colour_tail := Fin.forall_fin_two.2
    ⟨fun _ h => by obtain rfl := Sum.inr.inj h; rfl, fun _ h => by obtain rfl := Sum.inr.inj h; rfl⟩
  colour_head := Fin.forall_fin_two.2
    ⟨fun _ h => by obtain rfl := Sum.inr.inj h; rfl, fun _ h => by obtain rfl := Sum.inr.inj h; rfl⟩
  colour_corner s s' v := v.elim0

/-- The coupon in the middle of the slab, with vertical strands. -/
noncomputable def couponLayout {X Y : C} (f : X ⟶ Y) : Layout (couponGraph f) where
  corner v := v.elim0
  normal v := v.elim0
  place p := (0, 0, match p.1 with
    | .face top => level top
    | .base _ top => (1 + level top) / 3)
  lower _ := (0, -1, 1 / 3)
  upper _ := (0, 1, 2 / 3)

theorem start_coupon {X Y : C} (f : X ⟶ Y) :
    ∀ s : Fin 2, ((couponLayout f).start s).1 = (0, 0, 2 / 3 * (s : ℝ)) := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · change ((0 : ℝ), (0 : ℝ), level false) = _
    simp [level]
  · change ((0 : ℝ), (0 : ℝ), (1 + level true) / 3) = _
    norm_num [level]

theorem stop_coupon {X Y : C} (f : X ⟶ Y) :
    ∀ s : Fin 2, ((couponLayout f).stop s).1 = (0, 0, 1 / 3 + 2 / 3 * (s : ℝ)) := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · change ((0 : ℝ), (0 : ℝ), (1 + level false) / 3) = _
    simp [level]
  · change ((0 : ℝ), (0 : ℝ), level true) = _
    norm_num [level]

/-- The points of the strands below and above the coupon. -/
theorem mem_segment_coupon {X Y : C} (f : X ⟶ Y) (s : Fin 2) {q : ℝ × ℝ × ℝ}
    (h : q ∈ segment ℝ ((couponLayout f).start s).1 ((couponLayout f).stop s).1) :
    q.1 = 0 ∧ q.2.1 = 0 ∧ 2 / 3 * (s : ℝ) ≤ q.2.2 ∧ q.2.2 ≤ 1 / 3 + 2 / 3 * (s : ℝ) := by
  rw [start_coupon, stop_coupon] at h
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  have h3 : a * (2 / 3 * (s : ℝ)) + b * (1 / 3 + 2 / 3 * (s : ℝ)) = 2 / 3 * (s : ℝ) + b / 3 := by
    linear_combination (2 / 3 * (s : ℝ)) * hab
  refine ⟨by simp, by simp, ?_, ?_⟩
  · change _ ≤ a * (2 / 3 * (s : ℝ)) + b * (1 / 3 + 2 / 3 * (s : ℝ))
    linarith
  · change a * (2 / 3 * (s : ℝ)) + b * (1 / 3 + 2 / 3 * (s : ℝ)) ≤ _
    linarith

/-- A coupon with two strands is an embedded ribbon graph. -/
theorem isEmbedded_couponLayout {X Y : C} (f : X ⟶ Y) : (couponLayout f).IsEmbedded := by
  refine ⟨?_, fun v => v.elim0, ?_, ?_, ?_, ?_, fun s s' v => v.elim0, ?_, ?_, ?_⟩
  · intro c
    norm_num [couponLayout]
  · rintro (top | ⟨c, top⟩) i
    · exact ⟨rfl, fun j hj => absurd (Subsingleton.elim (α := Fin 1) i j) hj.ne⟩
    · refine ⟨⟨rfl, ?_, ?_⟩, fun j hj => absurd (Subsingleton.elim (α := Fin 1) i j) hj.ne⟩
      · norm_num [couponLayout]
      · cases top <;> norm_num [couponLayout, level]
  · refine Fin.forall_fin_two.2 ⟨fun p h => ?_, fun p h => ?_⟩ <;> obtain rfl := Sum.inr.inj h
    · refine ⟨1 / 3, by norm_num, ?_⟩
      change ((0 : ℝ), (0 : ℝ), (1 + level false) / 3) =
        ((0 : ℝ), (0 : ℝ), level false) + (0, 0, outward true * (1 / 3))
      norm_num [level, outward]
    · refine ⟨1 / 3, by norm_num, ?_⟩
      change ((0 : ℝ), (0 : ℝ), level true) =
        ((0 : ℝ), (0 : ℝ), (1 + level true) / 3) + (0, 0, outward true * (1 / 3))
      norm_num [level, outward]
  · refine Fin.forall_fin_two.2 ⟨fun p h => ?_, fun p h => ?_⟩ <;> obtain rfl := Sum.inr.inj h
    · refine ⟨1 / 3, by norm_num, ?_⟩
      change ((0 : ℝ), (0 : ℝ), level false) =
        ((0 : ℝ), (0 : ℝ), (1 + level false) / 3) + (0, 0, outward false * (1 / 3))
      norm_num [level, outward]
    · refine ⟨1 / 3, by norm_num, ?_⟩
      change ((0 : ℝ), (0 : ℝ), (1 + level true) / 3) =
        ((0 : ℝ), (0 : ℝ), level true) + (0, 0, outward false * (1 / 3))
      norm_num [level, outward]
  · intro s t _
    change Fin 2 at s
    have h2 : ∀ s : Fin 2, ((couponLayout f).start s).2 = (1, 0, 0) ∧
        ((couponLayout f).stop s).2 = (1, 0, 0) := Fin.forall_fin_two.2 ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    rw [start_coupon, stop_coupon, (h2 s).1, (h2 s).2, LinearIndependent.pair_iff]
    simp
  · intro s s' h q hq
    change Fin 2 at s s'
    have h1 := mem_segment_coupon f s hq.1
    have h2 := mem_segment_coupon f s' hq.2
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := (by decide : ∀ s s' : Fin 2, s ≠ s' →
      s = 0 ∧ s' = 1 ∨ s = 1 ∧ s' = 0) s s' h <;> norm_num at h1 h2 <;> linarith
  · exact fun c c' h => absurd (Subsingleton.elim (α := Fin 1) c c') h
  · intro s c q hq
    change Fin 2 at s
    have h1 := mem_segment_coupon f s hq.1
    have h2 : 1 / 3 ≤ q.2.2 := hq.2.1.2.2
    have h3 : q.2.2 ≤ 2 / 3 := hq.2.2.2.2
    obtain rfl | rfl := (by decide : ∀ s : Fin 2, s = 0 ∨ s = 1) s
    · refine ⟨false, (0 : Fin 1), ?_⟩
      change q = ((0 : ℝ), (0 : ℝ), (1 + level false) / 3)
      simp at h1
      exact Prod.ext h1.1 (Prod.ext h1.2.1 (by simp [level]; linarith))
    · refine ⟨true, (0 : Fin 1), ?_⟩
      change q = ((0 : ℝ), (0 : ℝ), (1 + level true) / 3)
      simp at h1
      exact Prod.ext h1.1 (Prod.ext h1.2.1 (by norm_num [level]; linarith))

/-! ### Ribbons and coupons -/

open Classical in
/-- The segment attached at a place, and whether it ends there. -/
noncomputable def attached (Γ : PolygonalRibbonGraph C) (p : Place Γ.row) : Fin Γ.segments × Bool :=
  if h : p.IsStart then (Γ.tail.symm (.inr ⟨p, h⟩), false) else (Γ.head.symm (.inr ⟨p, h⟩), true)

theorem attached_injective (Γ : PolygonalRibbonGraph C) : Function.Injective (attached Γ) := by
  intro p q h
  unfold attached at h
  split_ifs at h with h1 h2 h2
  · simpa using h
  · exact Bool.noConfusion (congrArg Prod.snd h)
  · exact Bool.noConfusion (congrArg Prod.snd h)
  · simpa using h

/-- The segments and the coupons of a pattern, with the strands cut at the corners, are the ribbons
and the coupons of a ribbon graph in the sense of the library. -/
noncomputable def graph (Γ : PolygonalRibbonGraph C) : RibbonGraphB where
  ribbons := Γ.segments
  coupons := Γ.coupons
  dir _ := true
  annular _ := false
  legs c top := List.ofFn fun i : Fin (Γ.row (.base c top)).length => attached Γ ⟨.base c top, i⟩
  legs_nodup c top := List.nodup_ofFn.2 fun i j h => by simpa using attached_injective Γ h
  legs_disjoint c top c' top' h b hb hb' := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
    obtain ⟨j, hj⟩ := List.mem_ofFn.1 hb'
    have := congrArg Sigma.fst (attached_injective Γ hj)
    simp at this
    exact h (Prod.ext this.1.symm this.2.symm)
  annular_not_leg _ _ _ _ h := Bool.noConfusion h

/-- The rows of a pattern list the colours and directions of the ribbons attached to a coupon. -/
theorem map_legs_graph (Γ : PolygonalRibbonGraph C) (c : Fin Γ.coupons) (top : Bool) :
    ((graph Γ).legs c top).map (fun b => (Γ.colour b.1, (graph Γ).upward b !top)) =
      Γ.row (.base c top) := by
  refine List.map_ofFn.trans (Eq.trans (congrArg List.ofFn (funext fun i => ?_)) (List.ofFn_get _))
  change (Γ.colour (attached Γ ⟨.base c top, i⟩).1,
    ((attached Γ ⟨.base c top, i⟩).2 == true) == !top) = (Γ.row (.base c top)).get i
  by_cases h : Place.IsStart (row := Γ.row) ⟨.base c top, i⟩
  · have h1 := Γ.colour_tail _ ⟨_, h⟩ (Γ.tail.apply_symm_apply _)
    have h2 : ((Γ.row (.base c top)).get i).2 = top := h
    rw [attached, dif_pos h, h1]
    exact Prod.ext rfl (by cases top <;> exact h2.symm)
  · have h1 := Γ.colour_head _ ⟨_, h⟩ (Γ.head.apply_symm_apply _)
    have h2 : ¬ ((Γ.row (.base c top)).get i).2 = top := h
    rw [attached, dif_neg h, h1]
    exact Prod.ext rfl (by cases top <;> simpa using h2)

end Published2.PolygonalRibbonGraphSanity

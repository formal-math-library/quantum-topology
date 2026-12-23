import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnChart
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Charts near a chart of a drawing

Strands that stay near those of a chart of a word of slices, that meet where they meet and keep
their order just next to their common ends, show the same word.

## Main definitions

* `Canon.Skein.RibbonLevel.Chart.IsTracking`: strands near those of a chart.

## Main statements

* `Canon.Skein.RibbonLevel.Chart.IsWord.eventually_of_isTracking`
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein.RibbonLevel.Chart

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {C : Chart κ} {n : ℕ} {point : Fin n → Point} {label : Fin n → CouponLabel κ Coupon}

variable (C) in
/-- Its strands are continuous graphs over their intervals of heights. -/
def IsGraphs : Prop :=
  ∀ i, C.lo i ≤ C.hi i ∧ ContinuousOn (C.place i) (Icc (C.lo i) (C.hi i)) ∧
    ∀ y ∈ Icc (C.lo i) (C.hi i), C.place i y 1 = y

variable (C) in
/-- The strands `place'` over their intervals are `ρ`-near those of the chart, begin and end
together or at coupons where those do, and within `σ` of common ends have the same order. -/
structure IsTracking (point : Fin n → Point) (σ ρ : ℝ) (lo' hi' : Fin C.size → ℝ)
    (place' : Fin C.size → ℝ → Point) (point' : Fin n → Point) : Prop where
  dist_lo : ∀ i, |lo' i - C.lo i| ≤ ρ
  dist_hi : ∀ i, |hi' i - C.hi i| ≤ ρ
  near : ∀ i, ∀ y ∈ Icc (lo' i) (hi' i),
    place' i y 1 = y ∧ ∃ y' ∈ Icc (C.lo i) (C.hi i), dist (place' i y) (C.place i y') ≤ ρ
  dist_point : ∀ c, dist (point' c) (point c) ≤ ρ
  lo_coupon : ∀ i c, C.lo i = point c 1 → C.place i (C.lo i) = point c →
    lo' i = point' c 1 ∧ place' i (lo' i) = point' c
  hi_coupon : ∀ i c, C.hi i = point c 1 → C.place i (C.hi i) = point c →
    hi' i = point' c 1 ∧ place' i (hi' i) = point' c
  lo_pair : ∀ i j, C.lo i = C.lo j → C.place i (C.lo i) = C.place j (C.lo j) →
    lo' i = lo' j ∧ place' i (lo' i) = place' j (lo' j) ∧
      ((∀ y ∈ Ioc (C.lo i) (C.lo i + σ), C.place i y 0 < C.place j y 0) →
        ∀ y ∈ Ioc (lo' i) (C.lo i + σ), place' i y 0 < place' j y 0)
  hi_pair : ∀ i j, C.hi i = C.hi j → C.place i (C.hi i) = C.place j (C.hi j) →
    hi' i = hi' j ∧ place' i (hi' i) = place' j (hi' j) ∧
      ((∀ y ∈ Ico (C.hi i - σ) (C.hi i), C.place i y 0 < C.place j y 0) →
        ∀ y ∈ Ico (C.hi i - σ) (hi' i), place' i y 0 < place' j y 0)

/-- An open condition on the pairs of two compact sets in a closed set holds near them too. -/
theorem exists_margin {K K' : Set Point} (hK : IsCompact K) (hK' : IsCompact K')
    {T U : Set (Point × Point)} (hT : IsClosed T) (hU : IsOpen U)
    (h : ∀ p ∈ K, ∀ q ∈ K', (p, q) ∈ T → (p, q) ∈ U) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ p q, (∃ p' ∈ K, dist p p' ≤ ρ) → (∃ q' ∈ K', dist q q' ≤ ρ) →
      (p, q) ∈ T → (p, q) ∈ U := by
  obtain ⟨r, hr, hrd⟩ := Disjoint.exists_cthickenings (s := K ×ˢ K') (t := T \ U)
    (disjoint_left.2 fun x hx hx' => hx'.2 (h x.1 hx.1 x.2 hx.2 hx'.1)) (hK.prod hK')
    (hT.sdiff hU)
  filter_upwards [Ioc_mem_nhdsGT hr] with ρ hρ p q ⟨p', hp, hp'⟩ ⟨q', hq, hq'⟩ hT'
  by_contra hU'
  refine disjoint_left.1 hrd ?_ (Metric.self_subset_cthickening _ ⟨hT', hU'⟩)
  exact Metric.mem_cthickening_of_dist_le (p, q) (p', q') r _ ⟨hp, hq⟩
    (max_le (hp'.trans hρ.2) (hq'.trans hρ.2))

/-- Eventually a strict inequality survives an error. -/
theorem eventually_add_lt {x y : ℝ} (h : x < y) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), x + ρ < y := by
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h)] with ρ hρ
  linarith [hρ.2]

variable (hG : C.IsGraphs)
include hG

/-- An order that holds where two strands share heights holds for nearby strands. -/
theorem eventually_lt {i j : Fin C.size} {a b : ℝ}
    (h : ∀ y ∈ Icc a b, y ∈ Icc (C.lo i) (C.hi i) → y ∈ Icc (C.lo j) (C.hi j) →
      C.place i y 0 < C.place j y 0) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ p q : Point, (∃ y ∈ Icc (C.lo i) (C.hi i), dist p (C.place i y) ≤ ρ) →
      (∃ y ∈ Icc (C.lo j) (C.hi j), dist q (C.place j y) ≤ ρ) →
      p 1 = q 1 → p 1 ∈ Icc a b → p 0 < q 0 := by
  have hK := fun k => isCompact_Icc.image_of_continuousOn (hG k).2.1
  refine (exists_margin (hK i) (hK j) (T := {x | x.1 1 = x.2 1 ∧ x.1 1 ∈ Icc a b})
    (U := {x | x.1 0 < x.2 0}) ((isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_Icc.preimage (by fun_prop))) (isOpen_lt (by fun_prop) (by fun_prop)) ?_).mono
    fun ρ hρ p q ⟨y, hy, hp⟩ ⟨y', hy', hq⟩ he hm =>
      hρ p q ⟨_, mem_image_of_mem _ hy, hp⟩ ⟨_, mem_image_of_mem _ hy', hq⟩ ⟨he, hm⟩
  rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ ⟨he, hm⟩
  obtain rfl : y = y' := by rwa [(hG i).2.2 y hy, (hG j).2.2 y' hy'] at he
  exact h y ((hG i).2.2 y hy ▸ hm) hy hy'

/-- Strands in order stay in order. -/
theorem eventually_isOrdered {a b : ℝ} {l : List (Fin C.size)}
    (h : ∀ y ∈ Icc a b, C.IsOrdered y l) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ lo' hi' place' (point' : Fin n → Point), ∀ σ,
      C.IsTracking point σ ρ lo' hi' place' point' →
      ∀ y ∈ Icc a b, (∀ i ∈ l, y ∈ Icc (lo' i) (hi' i)) →
        (C.moved lo' hi' place').IsOrdered y l := by
  have key : ∀ i j, [i, j].Sublist l → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ p q : Point,
      (∃ y ∈ Icc (C.lo i) (C.hi i), dist p (C.place i y) ≤ ρ) →
      (∃ y ∈ Icc (C.lo j) (C.hi j), dist q (C.place j y) ≤ ρ) →
      p 1 = q 1 → p 1 ∈ Icc a b → p 0 < q 0 := fun i j hij =>
    eventually_lt hG fun y hy _ _ => List.pairwise_iff_forall_sublist.1 (h y hy) hij
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_imp_distrib_left.2 (key i j)] with ρ hρ lo' hi' place' point' σ hT y hy hmem
  refine List.pairwise_iff_forall_sublist.2 fun {i j} hij => ?_
  have hi := hT.near i y (hmem i (hij.subset (by simp)))
  have hj := hT.near j y (hmem j (hij.subset (by simp)))
  exact hρ i j hij _ _ hi.2 hj.2 (hi.1.trans hj.1.symm) (hi.1.symm ▸ hy)

/-- A strand between two lists stays between them. -/
theorem eventually_sides {a b : ℝ} {A B : List (Fin C.size)} {k : Fin C.size}
    (h : ∀ y ∈ Icc a b, y ∈ Icc (C.lo k) (C.hi k) →
      (∀ x ∈ A, C.place x y 0 < C.place k y 0) ∧ ∀ x ∈ B, C.place k y 0 < C.place x y 0) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ lo' hi' place' (point' : Fin n → Point), ∀ σ,
      C.IsTracking point σ ρ lo' hi' place' point' →
      ∀ y ∈ Icc a b, y ∈ Icc (lo' k) (hi' k) →
        (∀ x ∈ A, y ∈ Icc (lo' x) (hi' x) → place' x y 0 < place' k y 0) ∧
          ∀ x ∈ B, y ∈ Icc (lo' x) (hi' x) → place' k y 0 < place' x y 0 := by
  have hA : ∀ x, x ∈ A → _ := fun x hx =>
    eventually_lt hG (i := x) (j := k) (a := a) (b := b) fun y hy _ hk => (h y hy hk).1 x hx
  have hB : ∀ x, x ∈ B → _ := fun x hx =>
    eventually_lt hG (i := k) (j := x) (a := a) (b := b) fun y hy hk _ => (h y hy hk).2 x hx
  filter_upwards [eventually_all.2 fun x => eventually_imp_distrib_left.2 (hA x),
    eventually_all.2 fun x => eventually_imp_distrib_left.2 (hB x)]
    with ρ h₁ h₂ lo' hi' place' point' σ hT y hy hk
  refine ⟨fun x hx hxy => ?_, fun x hx hxy => ?_⟩
  · exact h₁ x hx _ _ (hT.near x y hxy).2 (hT.near k y hk).2
      ((hT.near x y hxy).1.trans (hT.near k y hk).1.symm) ((hT.near x y hxy).1.symm ▸ hy)
  · exact h₂ x hx _ _ (hT.near k y hk).2 (hT.near x y hxy).2
      ((hT.near k y hk).1.trans (hT.near x y hxy).1.symm) ((hT.near k y hk).1.symm ▸ hy)

/-- A strand beside a coupon stays beside it. -/
theorem eventually_beside {i : Fin C.size} {c : Fin n} (left : Bool)
    (h : bif left then C.place i (point c 1) 0 < point c 0
      else point c 0 < C.place i (point c 1) 0) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ lo' hi' place' (point' : Fin n → Point), ∀ σ,
      C.IsTracking point σ ρ lo' hi' place' point' → point' c 1 ∈ Icc (lo' i) (hi' i) →
      bif left then place' i (point' c 1) 0 < point' c 0
        else point' c 0 < place' i (point' c 1) 0 := by
  refine (exists_margin (isCompact_Icc.image_of_continuousOn (hG i).2.1)
    (isCompact_singleton (x := point c))
    (T := {x | x.1 1 = x.2 1}) (U := {x | bif left then x.1 0 < x.2 0 else x.2 0 < x.1 0})
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ ?_).mono
      fun ρ hρ lo' hi' place' point' σ hT hm => ?_
  · cases left
    · exact isOpen_lt (by fun_prop) (by fun_prop)
    · exact isOpen_lt (by fun_prop) (by fun_prop)
  · rintro _ ⟨y, hy, rfl⟩ q (rfl : q = point c) (he : C.place i y 1 = point c 1)
    obtain rfl : y = point c 1 := by rwa [(hG i).2.2 y hy] at he
    exact h
  · obtain ⟨h₁, y, hy, hd⟩ := hT.near i _ hm
    exact hρ _ _ ⟨_, mem_image_of_mem _ hy, hd⟩ ⟨point c, rfl, hT.dist_point c⟩ h₁

/-- The order of two strands from a common lower end survives. -/
theorem eventually_lt_above {i j : Fin C.size} {σ b : ℝ} (hσ : 0 < σ) (hij : C.lo i = C.lo j)
    (he : C.place i (C.lo i) = C.place j (C.lo j))
    (h : ∀ y ∈ Ioc (C.lo i) b, C.place i y 0 < C.place j y 0)
    (hb : C.lo i + σ ≤ b) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ lo' hi' place' (point' : Fin n → Point),
      C.IsTracking point σ ρ lo' hi' place' point' →
      ∀ y ∈ Ioc (lo' i) b, y ≤ hi' i → y ≤ hi' j → place' i y 0 < place' j y 0 := by
  have key := eventually_lt hG (i := i) (j := j) (a := C.lo i + σ / 2) (b := b)
    fun y hy _ _ => h y ⟨by linarith [hy.1], hy.2⟩
  filter_upwards [key] with ρ hρ lo' hi' place' point' hT y hy hi₁ hj₁
  obtain ⟨hlo, -, hord⟩ := hT.lo_pair i j hij he
  rcases le_or_gt y (C.lo i + σ) with hy' | hy'
  · exact hord (fun t ht => h t ⟨ht.1, ht.2.trans hb⟩) y ⟨hy.1, hy'⟩
  · have h₁ := hT.near i y ⟨hy.1.le, hi₁⟩
    have h₂ := hT.near j y ⟨hlo ▸ hy.1.le, hj₁⟩
    exact hρ _ _ h₁.2 h₂.2 (h₁.1.trans h₂.1.symm) (h₁.1.symm ▸ ⟨by linarith, hy.2⟩)

/-- The order of two strands to a common upper end survives. -/
theorem eventually_lt_below {i j : Fin C.size} {σ a : ℝ} (hσ : 0 < σ) (hij : C.hi i = C.hi j)
    (he : C.place i (C.hi i) = C.place j (C.hi j))
    (h : ∀ y ∈ Ico a (C.hi i), C.place i y 0 < C.place j y 0)
    (ha : a ≤ C.hi i - σ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ lo' hi' place' (point' : Fin n → Point),
      C.IsTracking point σ ρ lo' hi' place' point' →
      ∀ y ∈ Ico a (hi' i), lo' i ≤ y → lo' j ≤ y → place' i y 0 < place' j y 0 := by
  have key := eventually_lt hG (i := i) (j := j) (a := a) (b := C.hi i - σ / 2)
    fun y hy _ _ => h y ⟨hy.1, by linarith [hy.2]⟩
  filter_upwards [key] with ρ hρ lo' hi' place' point' hT y hy hi₁ hj₁
  obtain ⟨hhi, -, hord⟩ := hT.hi_pair i j hij he
  rcases le_or_gt (C.hi i - σ) y with hy' | hy'
  · exact hord (fun t ht => h t ⟨ha.trans ht.1, ht.2⟩) y ⟨hy', hy.2⟩
  · have h₁ := hT.near i y ⟨hi₁, hy.2.le⟩
    have h₂ := hT.near j y ⟨hj₁, hhi ▸ hy.2.le⟩
    exact hρ _ _ h₁.2 h₂.2 (h₁.1.trans h₂.1.symm) (h₁.1.symm ▸ ⟨hy.1, by linarith⟩)

omit hG in
/-- The lists and spans of a slab survive, its two ends apart. -/
theorem eventually_isListed {a b : ℝ} {l : List (Fin C.size)} (h : C.IsListed a b l) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ lo' hi' place', (∀ i, |lo' i - C.lo i| ≤ ρ) →
      (∀ i, |hi' i - C.hi i| ≤ ρ) →
      (C.moved lo' hi' place').IsListed a b l := by
  have key : ∀ i, ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      i ∈ l ∨ b + ρ < C.lo i ∨ C.hi i + ρ < a := fun i => by
    by_cases hi : i ∈ l
    · exact .of_forall fun _ => .inl hi
    by_cases hlo : C.lo i ≤ b
    · have : C.hi i < a := lt_of_not_ge fun hh => hi (h.2 i hlo hh)
      exact (eventually_add_lt this).mono fun ρ hρ => .inr (.inr hρ)
    · exact (eventually_add_lt (not_le.1 hlo)).mono fun ρ hρ => .inr (.inl hρ)
  filter_upwards [eventually_all.2 key] with ρ hρ lo' hi' place' hlo hhi
  refine ⟨h.1, fun i h₁ h₂ => ?_⟩
  change lo' i ≤ b at h₁
  change a ≤ hi' i at h₂
  rcases hρ i with h' | h' | h'
  · exact h'
  · linarith [(abs_le.1 (hlo i)).1]
  · linarith [(abs_le.1 (hhi i)).2]

omit hG in
/-- A slab without coupons stays so. -/
theorem eventually_noCoupon {a b : ℝ} (h : NoCoupon point a b) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ point' : Fin n → Point,
      (∀ c, dist (point' c) (point c) ≤ ρ) → NoCoupon point' a b := by
  have key : ∀ c, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), point c 1 + ρ < a ∨ b + ρ < point c 1 := fun c => by
    by_cases hc : a ≤ point c 1
    · exact (eventually_add_lt (lt_of_not_ge fun hb => h c ⟨hc, hb⟩)).mono fun _ => .inr
    · exact (eventually_add_lt (not_le.1 hc)).mono fun _ => .inl
  filter_upwards [eventually_all.2 key] with ρ hρ point' hp c hc
  have := abs_le.1 ((PiLp.norm_apply_le (point' c - point c) 1).trans
    ((dist_eq_norm _ _).symm.trans_le (hp c)))
  simp only [PiLp.sub_apply] at this
  rcases hρ c with h' | h' <;> linarith [hc.1, hc.2]

omit hG in
/-- Strands that reach into the slab of a slice reach beyond its two levels. -/
theorem IsSlice.lo_lt {x : Slice κ Coupon} {a b : ℝ} (hab : a < b)
    (h : C.IsSlice point label x a b) {i : Fin C.size} (h₁ : C.lo i ≤ b) (h₂ : a ≤ C.hi i) :
    C.lo i < b ∧ a < C.hi i := by
  obtain ⟨A, B, -, -, hs, -, hg⟩ := h
  have out : ∀ k ∈ A ++ B, C.lo k < b ∧ a < C.hi k := fun k hk =>
    ⟨(hs k hk).1.trans_lt hab, hab.trans_le (hs k hk).2⟩
  obtain ⟨l, g, r⟩ := x
  cases g with
  | crossing u v o =>
    obtain ⟨k, k', -, -, hspan, hl, -⟩ := hg
    have hi := hl.2 i h₁ h₂
    simp only [List.mem_append, List.mem_cons] at hi
    rcases hi with hi | rfl | rfl | hi
    · exact out i (List.mem_append_left _ hi)
    · exact ⟨(hspan i (by simp)).1.trans_lt hab, hab.trans_le (hspan i (by simp)).2⟩
    · exact ⟨(hspan i (by simp)).1.trans_lt hab, hab.trans_le (hspan i (by simp)).2⟩
    · exact out i (List.mem_append_right _ hi)
  | cup u =>
    obtain ⟨k, k', m, hm, -, -, e₁, e₂, b₁, b₂, hl, -⟩ := hg
    have hi := hl.2 i h₁ h₂
    simp only [List.mem_append, List.mem_cons] at hi
    rcases hi with hi | rfl | rfl | hi
    · exact out i (List.mem_append_left _ hi)
    · exact ⟨e₁ ▸ hm.2, hab.trans_le b₁⟩
    · exact ⟨e₂ ▸ hm.2, hab.trans_le b₂⟩
    · exact out i (List.mem_append_right _ hi)
  | cap u =>
    obtain ⟨k, k', m, hm, -, -, e₁, e₂, b₁, b₂, hl, -⟩ := hg
    have hi := hl.2 i h₁ h₂
    simp only [List.mem_append, List.mem_cons] at hi
    rcases hi with hi | rfl | rfl | hi
    · exact out i (List.mem_append_left _ hi)
    · exact ⟨b₁.trans_lt hab, e₁ ▸ hm.1⟩
    · exact ⟨b₂.trans_lt hab, e₂ ▸ hm.1⟩
    · exact out i (List.mem_append_right _ hi)
  | @coupon src tgt box =>
    obtain ⟨c, S, T, -, hm, -, -, -, hS, hT, -, hl, -⟩ := hg
    have hi := hl.2 i h₁ h₂
    simp only [List.mem_append] at hi
    rcases hi with ((hi | hi) | hi) | hi
    · exact out i (List.mem_append_left _ hi)
    · exact ⟨(hS i hi).1.trans_lt hab, (hS i hi).2 ▸ hm.1⟩
    · exact ⟨(hT i hi).1 ▸ hm.2, hab.trans_le (hT i hi).2⟩
    · exact out i (List.mem_append_right _ hi)

omit hG in
/-- No strand that reaches a level of a word has its upper end there. -/
theorem IsWord.lt_hi : ∀ {w : List (Slice κ Coupon)} {s : List (TangleEnd κ)} {a b : ℝ}, a < b →
    C.IsWord point label w s a b → ∀ {i : Fin C.size}, C.lo i ≤ a → a ≤ C.hi i → a < C.hi i
  | [], _, _, _, hab, ⟨_, _, _, hl, hs, _⟩, i, h₁, h₂ =>
    hab.trans_le (hs i (hl.2 i (h₁.trans hab.le) h₂)).2
  | _ :: _, _, _, _, _, ⟨_, hc, hx, _⟩, _, h₁, h₂ =>
    (hx.lo_lt hc.1 (h₁.trans hc.1.le) h₂).2

/-- Strands near those of a slice show the slice. -/
theorem IsSlice.eventually {x : Slice κ Coupon} {a b : ℝ} (hab : a < b)
    (h : C.IsSlice point label x a b) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ lo' hi' place' point',
      C.IsTracking point σ ρ lo' hi' place' point' → (∀ i, C.lo i ≤ a → lo' i ≤ a) →
      (∀ i, b ≤ C.hi i → b ≤ hi' i) →
      (C.moved lo' hi' place').IsSlice point' label x a b := by
  obtain ⟨A, B, hA, hB, hs, ho, hg⟩ := h
  have dist_coord : ∀ {p q : Point} {r : ℝ}, dist p q ≤ r → |p 1 - q 1| ≤ r := fun {p q r} hd =>
    (PiLp.norm_apply_le (p - q) 1).trans ((dist_eq_norm p q).symm.trans_le hd)
  -- pairwise conditions with one list between the outer strands
  have combine : ∀ {lo' hi' place'} {y : ℝ} {l : List (Fin C.size)},
      (C.moved lo' hi' place').IsOrdered y (A ++ B) →
      (C.moved lo' hi' place').IsOrdered y l →
      (∀ k ∈ l, (∀ x ∈ A, place' x y 0 < place' k y 0) ∧ ∀ x ∈ B, place' k y 0 < place' x y 0) →
      (C.moved lo' hi' place').IsOrdered y (A ++ l ++ B) := fun {lo' hi' place' y l} h₁ h₂ h₃ => by
    simp only [IsOrdered, List.pairwise_append] at h₁ h₂ ⊢
    refine ⟨⟨h₁.1, h₂, fun x hx k hk => (h₃ k hk).1 x hx⟩, h₁.2.1, fun x hx z hz => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    exacts [h₁.2.2 x hx z hz, (h₃ x hx).2 z hz]
  obtain ⟨l, g, r⟩ := x
  cases g with
  | crossing u v o =>
    obtain ⟨i, j, hu, hv, hspan, hl, hnc, hord, hai, hbj, hz⟩ := hg
    refine .of_forall fun σ => ?_
    have hi' := hspan i (by simp)
    have hj' := hspan j (by simp)
    have hO := fun k (hk : ∀ y ∈ Icc a b, C.IsOrdered y (A ++ k :: B)) =>
      eventually_sides (point := point) hG (a := a) (b := b) (A := A) (B := B) (k := k)
        fun y hy _ => by
          have := hk y hy
          simp only [IsOrdered, List.pairwise_append, List.pairwise_cons] at this
          exact ⟨fun x hx => this.2.2 x hx k (by simp), this.2.1.1⟩
    have hzev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ p q : Point,
        (∃ p' ∈ C.place i '' Icc (C.lo i) (C.hi i), dist p p' ≤ ρ) →
        (∃ q' ∈ C.place j '' Icc (C.lo j) (C.hi j), dist q q' ≤ ρ) →
        p 1 = q 1 ∧ p 1 ∈ Icc a b ∧ p 0 = q 0 → bif o then q 2 < p 2 else p 2 < q 2 := by
      refine exists_margin (isCompact_Icc.image_of_continuousOn (hG i).2.1)
        (isCompact_Icc.image_of_continuousOn (hG j).2.1)
        (T := {x | x.1 1 = x.2 1 ∧ x.1 1 ∈ Icc a b ∧ x.1 0 = x.2 0})
        (U := {x | bif o then x.2 2 < x.1 2 else x.1 2 < x.2 2})
        ((isClosed_eq (by fun_prop) (by fun_prop)).inter ((isClosed_Icc.preimage
          (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))) ?_ ?_
      · cases o <;> exact isOpen_lt (by fun_prop) (by fun_prop)
      · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ ⟨he, hm, hx⟩
        obtain rfl : y = y' := by rwa [(hG i).2.2 y hy, (hG j).2.2 y' hy'] at he
        exact hz y ((hG i).2.2 y hy ▸ hm) hx
    filter_upwards [eventually_isListed hl, eventually_noCoupon hnc,
      eventually_isOrdered (point := point) hG ho, hO i fun y hy => (hord y hy).1,
      hO j fun y hy => (hord y hy).2, hzev,
      eventually_lt hG (i := i) (j := j) (a := a) (b := a)
        fun y hy _ _ => le_antisymm hy.2 hy.1 ▸ hai,
      eventually_lt hG (i := j) (j := i) (a := b) (b := b)
        fun y hy _ _ => le_antisymm hy.2 hy.1 ▸ hbj]
      with ρ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ lo' hi' place' point' hT hlo hhi
    have hdom : ∀ k ∈ A ++ B ++ [i, j], ∀ y ∈ Icc a b, y ∈ Icc (lo' k) (hi' k) := by
      intro k hk y hy
      have : C.lo k ≤ a ∧ b ≤ C.hi k := by
        rcases List.mem_append.1 hk with hk | hk
        exacts [hs k hk, hspan k hk]
      exact ⟨(hlo k this.1).trans hy.1, hy.2.trans (hhi k this.2)⟩
    have hOAB := fun y hy => h₃ lo' hi' place' point' σ hT y hy
      fun k hk => hdom k (List.mem_append_left _ hk) y hy
    refine ⟨A, B, hA, hB, fun k hk => ⟨hlo k (hs k hk).1, hhi k (hs k hk).2⟩, hOAB,
      i, j, hu, hv, fun k hk => ⟨hlo k (hspan k hk).1, hhi k (hspan k hk).2⟩,
      h₁ lo' hi' place' hT.dist_lo hT.dist_hi, h₂ point' hT.dist_point,
      fun y hy => ⟨?_, ?_⟩, ?_, ?_, fun y hy he => ?_⟩
    · have hk := h₄ lo' hi' place' point' σ hT y hy (hdom i (by simp) y hy)
      simpa using combine (l := [i]) (hOAB y hy) (List.pairwise_singleton _ _) fun k hk' => by
        obtain rfl := List.mem_singleton.1 hk'
        exact ⟨fun x hx => hk.1 x hx (hdom x (by simp [hx]) y hy),
          fun x hx => hk.2 x hx (hdom x (by simp [hx]) y hy)⟩
    · have hk := h₅ lo' hi' place' point' σ hT y hy (hdom j (by simp) y hy)
      simpa using combine (l := [j]) (hOAB y hy) (List.pairwise_singleton _ _) fun k hk' => by
        obtain rfl := List.mem_singleton.1 hk'
        exact ⟨fun x hx => hk.1 x hx (hdom x (by simp [hx]) y hy),
          fun x hx => hk.2 x hx (hdom x (by simp [hx]) y hy)⟩
    · have e₁ := hT.near i a (hdom i (by simp) a (left_mem_Icc.2 hab.le))
      have e₂ := hT.near j a (hdom j (by simp) a (left_mem_Icc.2 hab.le))
      exact h₇ _ _ e₁.2 e₂.2 (e₁.1.trans e₂.1.symm) (by simp [e₁.1])
    · have e₁ := hT.near i b (hdom i (by simp) b (right_mem_Icc.2 hab.le))
      have e₂ := hT.near j b (hdom j (by simp) b (right_mem_Icc.2 hab.le))
      exact h₈ _ _ e₂.2 e₁.2 (e₂.1.trans e₁.1.symm) (by simp [e₂.1])
    · obtain ⟨e₁, y₁, hy₁, hd₁⟩ := hT.near i y (hdom i (by simp) y hy)
      obtain ⟨e₂, y₂, hy₂, hd₂⟩ := hT.near j y (hdom j (by simp) y hy)
      exact h₆ _ _ ⟨_, mem_image_of_mem _ hy₁, hd₁⟩ ⟨_, mem_image_of_mem _ hy₂, hd₂⟩
        ⟨e₁.trans e₂.symm, e₁.symm ▸ hy, he⟩
  | cup u =>
    obtain ⟨i, j, m, hm, hu, hv, li, lj, hbi, hbj, hl, hnc, he, hord, hlt⟩ := hg
    have hpl : C.place i (C.lo i) = C.place j (C.lo j) := by rw [li, lj]; exact he
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hm.2)] with σ hσ
    have hO := fun k (hk₀ : C.lo k = m) (hk : ∀ y ∈ Icc m b, C.IsOrdered y (A ++ k :: B)) =>
      eventually_sides (point := point) hG (a := a) (b := b) (A := A) (B := B) (k := k)
        fun y hy hy' => by
          have := hk y ⟨hk₀ ▸ hy'.1, hy.2⟩
          simp only [IsOrdered, List.pairwise_append, List.pairwise_cons] at this
          exact ⟨fun x hx => this.2.2 x hx k (by simp), this.2.1.1⟩
    filter_upwards [eventually_isListed hl, eventually_noCoupon hnc,
      eventually_isOrdered (point := point) hG ho, hO i li fun y hy => (hord y hy).1,
      hO j lj fun y hy => (hord y hy).2,
      eventually_lt_above (point := point) hG hσ.1 (li.trans lj.symm) hpl
        (fun y hy => hlt y ⟨li ▸ hy.1, hy.2⟩) (b := b) (by linarith [hσ.2]),
      eventually_add_lt hm.1, eventually_add_lt hm.2]
      with ρ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ lo' hi' place' point' hT hlo hhi
    obtain ⟨hl', hp', -⟩ := hT.lo_pair i j (li.trans lj.symm) hpl
    have hm' : lo' i ∈ Ioo a b := by
      have := abs_le.1 (hT.dist_lo i)
      constructor <;> linarith
    have hdom : ∀ k ∈ A ++ B, ∀ y ∈ Icc a b, y ∈ Icc (lo' k) (hi' k) := fun k hk y hy =>
      ⟨(hlo k (hs k hk).1).trans hy.1, hy.2.trans (hhi k (hs k hk).2)⟩
    have hOAB := fun y hy => h₃ lo' hi' place' point' σ hT y hy fun k hk => hdom k hk y hy
    refine ⟨A, B, hA, hB, fun k hk => ⟨hlo k (hs k hk).1, hhi k (hs k hk).2⟩, hOAB,
      i, j, lo' i, hm', hu, hv, rfl, hl'.symm, hhi i hbi, hhi j hbj,
      h₁ lo' hi' place' hT.dist_lo hT.dist_hi, h₂ point' hT.dist_point,
      hp'.trans (by rw [← hl']), fun y hy => ?_, fun y hy =>
        h₆ lo' hi' place' point' hT y hy (hy.2.trans (hhi i hbi)) (hy.2.trans (hhi j hbj))⟩
    have hy' : y ∈ Icc a b := ⟨hm'.1.le.trans hy.1, hy.2⟩
    refine ⟨?_, ?_⟩
    · have hk := h₄ lo' hi' place' point' σ hT y hy' ⟨hy.1, hy.2.trans (hhi i hbi)⟩
      simpa using combine (l := [i]) (hOAB y hy') (List.pairwise_singleton _ _) fun k hk' => by
        obtain rfl := List.mem_singleton.1 hk'
        exact ⟨fun x hx => hk.1 x hx (hdom x (by simp [hx]) y hy'),
          fun x hx => hk.2 x hx (hdom x (by simp [hx]) y hy')⟩
    · have hk := h₅ lo' hi' place' point' σ hT y hy' ⟨hl' ▸ hy.1, hy.2.trans (hhi j hbj)⟩
      simpa using combine (l := [j]) (hOAB y hy') (List.pairwise_singleton _ _) fun k hk' => by
        obtain rfl := List.mem_singleton.1 hk'
        exact ⟨fun x hx => hk.1 x hx (hdom x (by simp [hx]) y hy'),
          fun x hx => hk.2 x hx (hdom x (by simp [hx]) y hy')⟩
  | cap u =>
    obtain ⟨i, j, m, hm, hu, hv, li, lj, hai, haj, hl, hnc, he, hord, hlt⟩ := hg
    have hpl : C.place i (C.hi i) = C.place j (C.hi j) := by rw [li, lj]; exact he
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hm.1)] with σ hσ
    have hO := fun k (hk₀ : C.hi k = m) (hk : ∀ y ∈ Icc a m, C.IsOrdered y (A ++ k :: B)) =>
      eventually_sides (point := point) hG (a := a) (b := b) (A := A) (B := B) (k := k)
        fun y hy hy' => by
          have := hk y ⟨hy.1, hk₀ ▸ hy'.2⟩
          simp only [IsOrdered, List.pairwise_append, List.pairwise_cons] at this
          exact ⟨fun x hx => this.2.2 x hx k (by simp), this.2.1.1⟩
    filter_upwards [eventually_isListed hl, eventually_noCoupon hnc,
      eventually_isOrdered (point := point) hG ho, hO i li fun y hy => (hord y hy).1,
      hO j lj fun y hy => (hord y hy).2,
      eventually_lt_below (point := point) hG hσ.1 (li.trans lj.symm) hpl
        (fun y hy => hlt y ⟨hy.1, li ▸ hy.2⟩) (a := a) (by linarith [hσ.2]),
      eventually_add_lt hm.1, eventually_add_lt hm.2]
      with ρ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ lo' hi' place' point' hT hlo hhi
    obtain ⟨hl', hp', -⟩ := hT.hi_pair i j (li.trans lj.symm) hpl
    have hm' : hi' i ∈ Ioo a b := by
      have := abs_le.1 (hT.dist_hi i)
      constructor <;> linarith
    have hdom : ∀ k ∈ A ++ B, ∀ y ∈ Icc a b, y ∈ Icc (lo' k) (hi' k) := fun k hk y hy =>
      ⟨(hlo k (hs k hk).1).trans hy.1, hy.2.trans (hhi k (hs k hk).2)⟩
    have hOAB := fun y hy => h₃ lo' hi' place' point' σ hT y hy fun k hk => hdom k hk y hy
    refine ⟨A, B, hA, hB, fun k hk => ⟨hlo k (hs k hk).1, hhi k (hs k hk).2⟩, hOAB,
      i, j, hi' i, hm', hu, hv, rfl, hl'.symm, hlo i hai, hlo j haj,
      h₁ lo' hi' place' hT.dist_lo hT.dist_hi, h₂ point' hT.dist_point,
      hp'.trans (by rw [← hl']), fun y hy => ?_, fun y hy =>
        h₆ lo' hi' place' point' hT y hy ((hlo i hai).trans hy.1) ((hlo j haj).trans hy.1)⟩
    have hy' : y ∈ Icc a b := ⟨hy.1, hy.2.trans hm'.2.le⟩
    refine ⟨?_, ?_⟩
    · have hk := h₄ lo' hi' place' point' σ hT y hy' ⟨(hlo i hai).trans hy.1, hy.2⟩
      simpa using combine (l := [i]) (hOAB y hy') (List.pairwise_singleton _ _) fun k hk' => by
        obtain rfl := List.mem_singleton.1 hk'
        exact ⟨fun x hx => hk.1 x hx (hdom x (by simp [hx]) y hy'),
          fun x hx => hk.2 x hx (hdom x (by simp [hx]) y hy')⟩
    · have hk := h₅ lo' hi' place' point' σ hT y hy' ⟨(hlo j haj).trans hy.1, hl' ▸ hy.2⟩
      simpa using combine (l := [j]) (hOAB y hy') (List.pairwise_singleton _ _) fun k hk' => by
        obtain rfl := List.mem_singleton.1 hk'
        exact ⟨fun x hx => hk.1 x hx (hdom x (by simp [hx]) y hy'),
          fun x hx => hk.2 x hx (hdom x (by simp [hx]) y hy')⟩
  | @coupon src tgt box =>
    obtain ⟨c, S, T, hlab, hm, huniq, hSe, hTe, hS, hT', hpl, hl, hAc, hcB, hoS, hoT⟩ := hg
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hm.1), Ioo_mem_nhdsGT (sub_pos.2 hm.2)]
      with σ hσ hσ'
    have hsS : ∀ k, k ∈ S → _ := fun k hk =>
      eventually_sides (point := point) hG (a := a) (b := b) (A := A) (B := B) (k := k)
        fun y hy hy' => by
          rcases ((hS k hk).2 ▸ hy'.2 : y ≤ point c 1).lt_or_eq with hlt | rfl
          · have := hoS y ⟨hy.1, hlt⟩
            simp only [IsOrdered, List.pairwise_append, List.mem_append] at this
            exact ⟨fun x hx => this.1.2.2 x hx k hk, this.2.2 k (.inr hk)⟩
          · rw [hpl k (List.mem_append_left _ hk)]
            exact ⟨hAc, hcB⟩
    have hsT : ∀ k, k ∈ T → _ := fun k hk =>
      eventually_sides (point := point) hG (a := a) (b := b) (A := A) (B := B) (k := k)
        fun y hy hy' => by
          rcases ((hT' k hk).1 ▸ hy'.1 : point c 1 ≤ y).lt_or_eq with hlt | rfl
          · have := hoT y ⟨hlt, hy.2⟩
            simp only [IsOrdered, List.pairwise_append, List.mem_append] at this
            exact ⟨fun x hx => this.1.2.2 x hx k hk, this.2.2 k (.inr hk)⟩
          · rw [hpl k (List.mem_append_right _ hk)]
            exact ⟨hAc, hcB⟩
    have hpS : ∀ i j, [i, j].Sublist S → _ := fun i j hij =>
      eventually_lt_below (point := point) hG (a := a) (i := i) (j := j) hσ.1
        ((hS i (hij.subset (by simp))).2.trans (hS j (hij.subset (by simp))).2.symm)
        (by rw [(hS i (hij.subset (by simp))).2, (hS j (hij.subset (by simp))).2,
          hpl i (List.mem_append_left _ (hij.subset (by simp))),
          hpl j (List.mem_append_left _ (hij.subset (by simp)))])
        (fun y hy => by
          have := hoS y ⟨hy.1, (hS i (hij.subset (by simp))).2 ▸ hy.2⟩
          exact List.pairwise_iff_forall_sublist.1 this
            (hij.trans ((List.sublist_append_right A S).trans (List.sublist_append_left _ B))))
        (by rw [(hS i (hij.subset (by simp))).2]; linarith [hσ.2])
    have hpT : ∀ i j, [i, j].Sublist T → _ := fun i j hij =>
      eventually_lt_above (point := point) hG (b := b) (i := i) (j := j) hσ.1
        ((hT' i (hij.subset (by simp))).1.trans (hT' j (hij.subset (by simp))).1.symm)
        (by rw [(hT' i (hij.subset (by simp))).1, (hT' j (hij.subset (by simp))).1,
          hpl i (List.mem_append_right _ (hij.subset (by simp))),
          hpl j (List.mem_append_right _ (hij.subset (by simp)))])
        (fun y hy => by
          have := hoT y ⟨(hT' i (hij.subset (by simp))).1 ▸ hy.1, hy.2⟩
          exact List.pairwise_iff_forall_sublist.1 this
            (hij.trans ((List.sublist_append_right A T).trans (List.sublist_append_left _ B))))
        (by rw [(hT' i (hij.subset (by simp))).1]; linarith [hσ'.2])
    have hA' : ∀ k, k ∈ A → _ := fun k hk =>
      eventually_beside (point := point) hG (i := k) (c := c) true (hAc k hk)
    have hB' : ∀ k, k ∈ B → _ := fun k hk =>
      eventually_beside (point := point) hG (i := k) (c := c) false (hcB k hk)
    have hu' : ∀ c', c' ≠ c → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
        point c' 1 + ρ < a ∨ b + ρ < point c' 1 := fun c' hc' => by
      by_cases h' : a ≤ point c' 1
      · exact (eventually_add_lt (lt_of_not_ge fun hb => hc' (huniq c' ⟨h', hb⟩))).mono
          fun _ => .inr
      · exact (eventually_add_lt (not_le.1 h')).mono fun _ => .inl
    filter_upwards [eventually_isListed hl, eventually_isOrdered (point := point) hG ho,
      eventually_all.2 fun k => eventually_imp_distrib_left.2 (hsS k),
      eventually_all.2 fun k => eventually_imp_distrib_left.2 (hsT k),
      eventually_all.2 fun i => eventually_all.2 fun j =>
        eventually_imp_distrib_left.2 (hpS i j),
      eventually_all.2 fun i => eventually_all.2 fun j =>
        eventually_imp_distrib_left.2 (hpT i j),
      eventually_all.2 fun k => eventually_imp_distrib_left.2 (hA' k),
      eventually_all.2 fun k => eventually_imp_distrib_left.2 (hB' k),
      eventually_all.2 fun c' => eventually_imp_distrib_left.2 (hu' c'),
      eventually_add_lt hm.1, eventually_add_lt hm.2]
      with ρ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ lo' hi' place' point' hT hlo hhi
    have hm' : point' c 1 ∈ Ioo a b := by
      have := abs_le.1 (dist_coord (hT.dist_point c))
      constructor <;> linarith
    have hS' : ∀ k ∈ S, hi' k = point' c 1 ∧ place' k (hi' k) = point' c := fun k hk =>
      hT.hi_coupon k c (hS k hk).2 ((hS k hk).2.symm ▸ hpl k (List.mem_append_left _ hk))
    have hT'' : ∀ k ∈ T, lo' k = point' c 1 ∧ place' k (lo' k) = point' c := fun k hk =>
      hT.lo_coupon k c (hT' k hk).1 ((hT' k hk).1.symm ▸ hpl k (List.mem_append_right _ hk))
    have hdom : ∀ k ∈ A ++ B, ∀ y ∈ Icc a b, y ∈ Icc (lo' k) (hi' k) := fun k hk y hy =>
      ⟨(hlo k (hs k hk).1).trans hy.1, hy.2.trans (hhi k (hs k hk).2)⟩
    have hOAB := fun y hy => h₂ lo' hi' place' point' σ hT y hy fun k hk => hdom k hk y hy
    have hmI : point' c 1 ∈ Icc a b := Ioo_subset_Icc_self hm'
    refine ⟨A, B, hA, hB, fun k hk => ⟨hlo k (hs k hk).1, hhi k (hs k hk).2⟩, hOAB,
      c, S, T, hlab, hm', fun c' hc' => by_contra fun hne => ?_, hSe, hTe,
      fun k hk => ⟨hlo k (hS k hk).1, (hS' k hk).1⟩,
      fun k hk => ⟨(hT'' k hk).1, hhi k (hT' k hk).2⟩, fun k hk => ?_,
      h₁ lo' hi' place' hT.dist_lo hT.dist_hi,
      fun k hk => h₇ k hk lo' hi' place' point' σ hT (hdom k (List.mem_append_left _ hk) _ hmI),
      fun k hk => h₈ k hk lo' hi' place' point' σ hT (hdom k (List.mem_append_right _ hk) _ hmI),
      fun y hy => ?_, fun y hy => ?_⟩
    · have := abs_le.1 (dist_coord (hT.dist_point c'))
      rcases h₉ c' hne with h' | h' <;> linarith [hc'.1, hc'.2]
    · rcases List.mem_append.1 hk with hk | hk
      · rw [← (hS' k hk).1]
        exact (hS' k hk).2
      · rw [← (hT'' k hk).1]
        exact (hT'' k hk).2
    · have hy' : y ∈ Icc a b := ⟨hy.1, hy.2.le.trans hm'.2.le⟩
      have hd : ∀ k ∈ S, y ∈ Icc (lo' k) (hi' k) := fun k hk =>
        ⟨(hlo k (hS k hk).1).trans hy.1, (hS' k hk).1 ▸ hy.2.le⟩
      refine combine (hOAB y hy') (List.pairwise_iff_forall_sublist.2 fun {i j} hij => ?_)
        fun k hk => ?_
      · exact h₅ i j hij lo' hi' place' point' hT y
          ⟨hy.1, (hS' i (hij.subset (by simp))).1.symm ▸ hy.2⟩
          (hd i (hij.subset (by simp))).1 (hd j (hij.subset (by simp))).1
      · have hk' := h₃ k hk lo' hi' place' point' σ hT y hy' (hd k hk)
        exact ⟨fun x hx => hk'.1 x hx (hdom x (by simp [hx]) y hy'),
          fun x hx => hk'.2 x hx (hdom x (by simp [hx]) y hy')⟩
    · have hy' : y ∈ Icc a b := ⟨hm'.1.le.trans hy.1.le, hy.2⟩
      have hd : ∀ k ∈ T, y ∈ Icc (lo' k) (hi' k) := fun k hk =>
        ⟨(hT'' k hk).1 ▸ hy.1.le, hy.2.trans (hhi k (hT' k hk).2)⟩
      refine combine (hOAB y hy') (List.pairwise_iff_forall_sublist.2 fun {i j} hij => ?_)
        fun k hk => ?_
      · exact h₆ i j hij lo' hi' place' point' hT y
          ⟨(hT'' i (hij.subset (by simp))).1.symm ▸ hy.1, hy.2⟩
          (hd i (hij.subset (by simp))).2 (hd j (hij.subset (by simp))).2
      · have hk' := h₄ k hk lo' hi' place' point' σ hT y hy' (hd k hk)
        exact ⟨fun x hx => hk'.1 x hx (hdom x (by simp [hx]) y hy'),
          fun x hx => hk'.2 x hx (hdom x (by simp [hx]) y hy')⟩

/-- Strands near those of a chart of a word show the word. -/
theorem IsWord.eventually_of_isTracking : ∀ {w : List (Slice κ Coupon)} {s : List (TangleEnd κ)}
    {a b : ℝ}, a < b → C.IsWord point label w s a b →
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ lo' hi' place' point',
      C.IsTracking point σ ρ lo' hi' place' point' → (∀ i, C.lo i ≤ a → lo' i ≤ a) →
      (∀ i, b ≤ C.hi i → b ≤ hi' i) →
      (C.moved lo' hi' place').IsWord point' label w s a b
  | [], _, a, b, hab, ⟨hnc, l, hls, hl, hsp, ho⟩ => .of_forall fun σ => by
    filter_upwards [eventually_noCoupon hnc, eventually_isListed hl,
      eventually_isOrdered (point := point) hG ho]
      with ρ h₁ h₂ h₃ lo' hi' place' point' hT hlo hhi
    exact ⟨h₁ point' hT.dist_point, l, hls, h₂ lo' hi' place' hT.dist_lo hT.dist_hi,
      fun i hi => ⟨hlo i (hsp i hi).1, hhi i (hsp i hi).2⟩,
      fun y hy => h₃ lo' hi' place' point' σ hT y hy fun i hi =>
        ⟨(hlo i (hsp i hi).1).trans hy.1, hy.2.trans (hhi i (hsp i hi).2)⟩⟩
  | x :: w, _, a, b, _, ⟨c, hc, hx, hw⟩ => by
    filter_upwards [IsSlice.eventually hG hc.1 hx,
      IsWord.eventually_of_isTracking hc.2 hw] with σ h₁ h₂
    have hlo : ∀ i, C.lo i ≤ c → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), C.lo i + ρ < c := fun i hi => by
      refine eventually_add_lt (hi.lt_of_ne fun he => ?_)
      have h' := (hx.lo_lt hc.1 hi ((he ▸ hc.1.le).trans (hG i).1)).1
      exact h'.ne he
    have hhi : ∀ i, c ≤ C.hi i → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), c + ρ < C.hi i := fun i hi => by
      refine eventually_add_lt (hi.lt_of_ne fun he => ?_)
      exact (hw.lt_hi hc.2 (he.symm ▸ (hG i).1) hi).ne he
    filter_upwards [h₁, h₂, eventually_all.2 fun i => eventually_imp_distrib_left.2 (hlo i),
      eventually_all.2 fun i => eventually_imp_distrib_left.2 (hhi i)]
      with ρ g₁ g₂ g₃ g₄ lo' hi' place' point' hT hla hhb
    refine ⟨c, hc, g₁ lo' hi' place' point' hT hla fun i hi => ?_,
      g₂ lo' hi' place' point' hT (fun i hi => ?_) hhb⟩
    · linarith [g₄ i hi, (abs_le.1 (hT.dist_hi i)).1]
    · linarith [g₃ i hi, (abs_le.1 (hT.dist_lo i)).2]

end Canon.Skein.RibbonLevel.Chart

end

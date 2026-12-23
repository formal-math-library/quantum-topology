/-
Convex polygons and their triangulations.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Regular.Flips

/-!
# Convex polygons

A plane configuration in convex position has a cyclic enumeration, in which the diagonals `i k`
and `j l` cross for `i < j < k < l`.  The triangles of a regular triangulation have no crossing
sides, one of them stands on `0, n - 1`, and one stands on each side `i k` with points between;
so they are the triangles of a binary tree.
-/

noncomputable section

open Finset
open scoped Classical

namespace SpineCalculus.Regular

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Finset E} {h : E → ℝ}

/-- An enumeration of a convex polygon in cyclic order. -/
structure IsCyclicEnum (A : Finset E) (n : ℕ) (e : ℕ → E) : Prop where
  injOn : Set.InjOn e (range n : Set ℕ)
  image_eq : (range n).image e = A
  crossing : ∀ i j k l, i < j → j < k → k < l → l < n → ∃ w,
    IsDependence {e i, e j, e k, e l} w ∧ 0 < w (e i) ∧ w (e j) < 0 ∧ 0 < w (e k) ∧ w (e l) < 0
  side : ∀ i k, i < k → k < n → ∃ g : E →ᵃ[ℝ] ℝ, g (e i) = 0 ∧ g (e k) = 0 ∧
    (∀ j, i < j → j < k → g (e j) < 0) ∧ ∀ j, j < n → j < i ∨ k < j → 0 < g (e j)

/-- The oriented area form on three points in the coordinates `u`, `v`. -/
def area (u v : E →ᵃ[ℝ] ℝ) (a b c : E) : ℝ :=
  (u b - u a) * (v c - v a) - (u c - u a) * (v b - v a)

/-- Exchanging the last two points changes the sign of the area. -/
theorem area_swap (u v : E →ᵃ[ℝ] ℝ) (a b c : E) : area u v a c b = -area u v a b c := by
  unfold area; ring

/-- Exchanging the first two points changes the sign of the area. -/
theorem area_swap_left (u v : E →ᵃ[ℝ] ℝ) (a b c : E) : area u v b a c = -area u v a b c := by
  unfold area; ring

/-- The area form as an affine function of its last point. -/
theorem exists_affine_area (u v : E →ᵃ[ℝ] ℝ) (a b : E) :
    ∃ g : E →ᵃ[ℝ] ℝ, ∀ c, g c = area u v a b c :=
  ⟨(u b - u a) • (v - AffineMap.const ℝ E (v a)) - (v b - v a) • (u - AffineMap.const ℝ E (u a)),
    fun c => by simp [area]; ring⟩

/-- Four points of a plane configuration are dependent with the areas of the triangles as
weights. -/
theorem exists_dependence_area {o p q : E} {u v : E →ᵃ[ℝ] ℝ}
    (hpt : ∀ x ∈ A, x = o + u x • (p - o) + v x • (q - o)) {a b c d : E} (ha : a ∈ A) (hb : b ∈ A)
    (hc : c ∈ A) (hd : d ∈ A) (hnd : List.Nodup [a, b, c, d]) :
    ∃ w, IsDependence {a, b, c, d} w ∧ w a = area u v b c d ∧ w b = -area u v a c d ∧
      w c = area u v a b d ∧ w d = -area u v a b c := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd, -⟩ := hnd
  set w : E → ℝ := Pi.single a (area u v b c d) + Pi.single b (-area u v a c d) +
    Pi.single c (area u v a b d) + Pi.single d (-area u v a b c) with hw
  have ea : w a = area u v b c d := by simp [hw, hab, hac, had]
  have eb : w b = -area u v a c d := by simp [hw, Ne.symm hab, hbc, hbd]
  have ec : w c = area u v a b d := by simp [hw, Ne.symm hac, Ne.symm hbc, hcd]
  have ed : w d = -area u v a b c := by simp [hw, Ne.symm had, Ne.symm hbd, Ne.symm hcd]
  refine ⟨w, ⟨fun z hz => ?_, ?_, ?_⟩, ea, eb, ec, ed⟩
  · simp only [mem_insert, mem_singleton, not_or] at hz
    simp [hw, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
  · rw [sum_insert (by simp [hab, hac, had]), sum_insert (by simp [hbc, hbd]),
      sum_insert (by simp [hcd]), sum_singleton, ea, eb, ec, ed]
    unfold area; ring
  · rw [sum_insert (by simp [hab, hac, had]), sum_insert (by simp [hbc, hbd]),
      sum_insert (by simp [hcd]), sum_singleton, ea, eb, ec, ed]
    calc area u v b c d • a + ((-area u v a c d) • b + (area u v a b d • c + (-area u v a b c) • d))
        = area u v b c d • (o + u a • (p - o) + v a • (q - o)) +
          ((-area u v a c d) • (o + u b • (p - o) + v b • (q - o)) +
          (area u v a b d • (o + u c • (p - o) + v c • (q - o)) +
          (-area u v a b c) • (o + u d • (p - o) + v d • (q - o)))) := by
          rw [← hpt a ha, ← hpt b hb, ← hpt c hc, ← hpt d hd]
      _ = 0 := by unfold area; module

/-- In convex position any three points are independent. -/
theorem IsConvexPosition.affineIndependent_of_card (hA : IsConvexPosition A) {G : Finset E}
    (hG : G ⊆ A) (hcard : G.card ≤ 3) : AffineIndependent ℝ ((↑) : G → E) := by
  refine affineIndependent_iff_dependence.2 fun w hw => ?_
  by_contra hne
  have h1 := hA.two_le_card_pos (hw.mono hG) hne
  have h2 := hA.two_le_card_pos (hw.mono hG).neg (neg_ne_zero.2 hne)
  simp only [Pi.neg_apply, neg_pos] at h2
  have hsub : A.filter (fun p => 0 < w p) ∪ A.filter (fun p => w p < 0) ⊆ G := fun p hp => by
    by_contra hpG
    rcases mem_union.1 hp with hp | hp <;>
      simp [hw.1 p hpG] at hp
  have := card_le_card hsub
  rw [card_union_of_disjoint (disjoint_filter.2 fun p _ h1 => h1.le.not_gt)] at this
  omega

/-- Three different points of a polygon form a basis. -/
theorem IsConvexPosition.isBasisIn_of_card (hA : IsConvexPosition A)
    (hn : ∀ G, IsBasisIn A G → G.card = 3) {G : Finset E} (hG : G ⊆ A) (hcard : G.card = 3) :
    IsBasisIn A G := by
  obtain ⟨H, hGH, hH⟩ :=
    exists_isBasisIn_superset hG (hA.affineIndependent_of_card hG hcard.le)
  rwa [eq_of_subset_of_card_le hGH (by rw [hn H hH, hcard])]

omit [Module ℝ E] in
/-- A finite set with a strict linear order has an increasing enumeration. -/
theorem exists_increasing_enumeration (s : Finset E) (r : E → E → Prop)
    (tri : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r x y ∨ r y x) (irr : ∀ x ∈ s, ¬r x x)
    (trans : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, r x y → r y z → r x z) :
    ∃ f : ℕ → E, (∀ i, i < s.card → f i ∈ s) ∧ (∀ x ∈ s, ∃ i, i < s.card ∧ f i = x) ∧
      ∀ i j, i < j → j < s.card → r (f i) (f j) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  let rank : E → ℕ := fun x => #(s.filter fun y => r y x)
  have hmono : ∀ x ∈ s, ∀ y ∈ s, r x y → rank x < rank y := fun x hx y hy hxy => by
    refine card_lt_card ((ssubset_iff_of_subset fun z hz => ?_).2
      ⟨x, mem_filter.2 ⟨hx, hxy⟩, fun hx' => irr x hx (mem_filter.1 hx').2⟩)
    exact mem_filter.2 ⟨(mem_filter.1 hz).1,
      trans z (mem_filter.1 hz).1 x hx y hy (mem_filter.1 hz).2 hxy⟩
  have hlt : ∀ x ∈ s, rank x < s.card := fun x hx =>
    card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).2
      ⟨x, hx, fun hx' => irr x hx (mem_filter.1 hx').2⟩)
  have hinj : Set.InjOn rank (s : Set E) := fun x hx y hy hxy => by
    by_contra hne
    rcases tri x hx y hy hne with h | h
    · exact (hmono x hx y hy h).ne hxy
    · exact (hmono y hy x hx h).ne hxy.symm
  have hsurj : s.image rank = range s.card :=
    eq_of_subset_of_card_le (fun i hi => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
      exact mem_range.2 (hlt x hx)) (by rw [card_image_of_injOn hinj, card_range])
  have hex : ∀ i, i < s.card → ∃ x ∈ s, rank x = i := fun i hi =>
    mem_image.1 (hsurj.symm ▸ mem_range.2 hi)
  have : Nonempty E := ⟨0⟩
  refine ⟨Function.invFunOn rank (s : Set E), fun i hi => Function.invFunOn_mem (hex i hi),
    fun x hx => ⟨rank x, hlt x hx, hinj.leftInvOn_invFunOn hx⟩, fun i j hij hj => ?_⟩
  have hi := hij.trans hj
  have mi := Function.invFunOn_mem (hex i hi)
  have mj := Function.invFunOn_mem (hex j hj)
  have ei := Function.invFunOn_eq (hex i hi)
  have ej := Function.invFunOn_eq (hex j hj)
  refine (tri _ mi _ mj fun h => hij.ne (ei.symm.trans ((congrArg rank h).trans ej))).resolve_right
    fun h => ?_
  have := hmono _ mj _ mi h
  omega

/-- **A convex polygon has a cyclic enumeration.** -/
theorem exists_isCyclicEnum (hA : IsConvexPosition A) (hn : ∀ G, IsBasisIn A G → G.card = 3) :
    ∃ e : ℕ → E, IsCyclicEnum A A.card e := by
  obtain ⟨G, -, hG⟩ := exists_isBasisIn_superset (A := A) (t := ∅) (empty_subset _)
    (affineIndependent_iff_dependence.2 fun w hw => funext fun p => hw.1 p (notMem_empty p))
  obtain ⟨o, p, q, hop, hoq, hpq, rfl⟩ := card_eq_three.1 (hn G hG)
  set u := coord {o, p, q} p with hu
  set v := coord {o, p, q} q with hv
  have hval : ∀ z ∈ ({o, p, q} : Finset E), u z = (if z = p then 1 else 0) ∧
      v z = if z = q then 1 else 0 := fun z hz =>
    ⟨coord_apply hG.indep hz, coord_apply hG.indep hz⟩
  have hpt : ∀ x ∈ A, x = o + u x • (p - o) + v x • (q - o) := fun x hx => by
    obtain ⟨c, -, h1, h2⟩ := exists_weights_of_mem_affineSpan (s := ({o, p, q} : Finset E))
      (hG.span ▸ subset_affineSpan ℝ _ (mem_coe.2 hx))
    rw [coord_eq_weight hG.indep h1 h2 (by simp), coord_eq_weight hG.indep h1 h2 (by simp)]
    rw [sum_insert (by simp [hop, hoq]), sum_insert (by simp [hpq]), sum_singleton] at h1 h2
    have : c o = 1 - c p - c q := by linarith
    rw [← h2, this]
    module
  have hne : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c → area u v a b c ≠ 0 := by
    intro a ha b hb c hc hab hac hbc h0
    obtain ⟨g, hg⟩ := exists_affine_area u v a b
    have hb' := hA.isBasisIn_of_card hn (G := {a, b, c}) (by simp [insert_subset_iff, ha, hb, hc])
      (card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩)
    have hzero : ∀ z ∈ ({o, p, q} : Finset E), area u v a b z = 0 := fun z hz => by
      rw [← hg z]
      refine eqOn_affineSpan (g := AffineMap.const ℝ E (0 : ℝ)) (fun y hy => ?_)
        (hb'.span ▸ subset_affineSpan ℝ _ (mem_coe.2 (hG.subset hz)))
      simp only [mem_coe, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · rw [hg]; simp [area]
      · rw [hg]; simp [area]
      · rw [hg, h0]; rfl
    have zo := hzero o (by simp)
    have zp := hzero p (by simp)
    have zq := hzero q (by simp)
    obtain ⟨uo, vo⟩ := hval o (by simp)
    obtain ⟨up, vp⟩ := hval p (by simp)
    obtain ⟨uq, vq⟩ := hval q (by simp)
    simp only [area, uo, vo, up, vp, uq, vq, if_neg hop, if_neg hoq, if_neg hpq,
      if_neg hpq.symm, if_true] at zo zp zq
    refine hab ?_
    rw [hpt a ha, hpt b hb, show u a = u b by linarith, show v a = v b by linarith]
  have hoA : o ∈ A := hG.subset (by simp)
  -- the order seen from `o`
  set r : E → E → Prop := fun x y => 0 < area u v o x y
  have hsign : ∀ {a b c d : E}, a ∈ A → b ∈ A → c ∈ A → d ∈ A → List.Nodup [a, b, c, d] →
      area u v a c d > 0 → area u v a b c > 0 →
      0 < area u v b c d ∧ 0 < area u v a b d := by
    intro a b c d ha hb hc hd hnd h1 h2
    obtain ⟨w, hw, wa, wb, wc, wd⟩ := exists_dependence_area hpt ha hb hc hd hnd
    have hw0 : w ≠ 0 := fun e => by simp [e] at wd; linarith
    have hcard := hA.two_le_card_pos
      (hw.mono (by simp [insert_subset_iff, ha, hb, hc, hd])) hw0
    have hsub : (A.filter fun z => 0 < w z) ⊆ {a, c} := fun z hz => by
      simp only [mem_filter] at hz
      have : z ∈ ({a, b, c, d} : Finset E) := by
        by_contra hz'
        simp [hw.1 z hz'] at hz
      simp only [mem_insert, mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · linarith [hz.2]
      · exact Or.inr rfl
      · linarith [hz.2]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have e : (A.filter fun z => 0 < w z) = {a, c} := eq_of_subset_of_card_le hsub
      (by rw [card_pair hnd.1.2.1]; exact hcard)
    exact ⟨wa ▸ (mem_filter.1 (show a ∈ A.filter fun z => 0 < w z by simp [e])).2,
      wc ▸ (mem_filter.1 (show c ∈ A.filter fun z => 0 < w z by simp [e])).2⟩
  obtain ⟨f, hf, hfsurj, hfr⟩ := exists_increasing_enumeration (A.erase o) r
    (fun x hx y hy hxy => by
      rw [mem_erase] at hx hy
      rcases (hne o hoA x hx.2 y hy.2 hx.1.symm hy.1.symm hxy).lt_or_gt with h' | h'
      · exact Or.inr (by show 0 < area u v o y x; rw [area_swap]; linarith)
      · exact Or.inl h')
    (fun x _ => by simp [r, area])
    (fun x hx y hy z hz hxy hyz => by
      rw [mem_erase] at hx hy hz
      have hxy' : x ≠ y := fun e => by subst e; simp [r, area] at hxy
      have hyz' : y ≠ z := fun e => by subst e; simp [r, area] at hyz
      have hxz' : x ≠ z := fun e => by
        subst e
        have : area u v o x y = -area u v o y x := area_swap u v o y x
        simp only [r] at hxy hyz
        linarith
      exact (hsign hoA hx.2 hy.2 hz.2
        (by simp [hx.1.symm, hy.1.symm, hz.1.symm, hxy', hxz', hyz']) hyz hxy).2)
  set e : ℕ → E := fun i => if i = 0 then o else f (i - 1)
  have hcardA : A.card = #(A.erase o) + 1 := (card_erase_add_one hoA).symm
  have hmem : ∀ i, i < A.card → e i ∈ A ∧ (i ≠ 0 → e i ≠ o) := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · simp [e, hoA]
    · have := mem_erase.1 (hf (i - 1) (by omega))
      simp only [e, if_neg h0.ne']
      exact ⟨this.2, fun _ => this.1⟩
  have hpos : ∀ i j k, i < j → j < k → k < A.card → 0 < area u v (e i) (e j) (e k) := by
    have h0 : ∀ j k, 0 < j → j < k → k < A.card → 0 < area u v o (e j) (e k) :=
        fun j k h1 h2 h3 => by
      simp only [e, if_neg h1.ne', if_neg (h1.trans h2).ne']
      exact hfr (j - 1) (k - 1) (by omega) (by omega)
    intro i j k hij hjk hk
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simpa [e] using h0 j k hij hjk hk
    have hij' := h0 i j hi hij (hjk.trans hk)
    have hjk' := h0 j k (hi.trans hij) hjk hk
    have ne : ∀ {a b}, a < b → b < A.card → 0 < a → e a ≠ e b := fun {a b} hab hb ha he => by
      have := h0 a b ha hab hb
      simp [he, area] at this
    refine (hsign hoA (hmem i (by omega)).1 (hmem j (by omega)).1 (hmem k hk).1 ?_ hjk' hij').1
    simp [((hmem i (by omega)).2 hi.ne').symm, ((hmem j (by omega)).2 (by omega)).symm,
      ((hmem k hk).2 (by omega)).symm, ne hij (by omega) hi, ne (hij.trans hjk) hk hi,
      ne hjk hk (by omega)]
  have hinj : Set.InjOn e (range A.card : Set ℕ) := by
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    by_contra hne'
    have key : ∀ {a b}, a < b → b < A.card → e a ≠ e b := fun {a b} hlt hb he => by
      rcases Nat.eq_zero_or_pos a with rfl | h0
      · exact (hmem b hb).2 (by omega) (by simpa [e] using he.symm)
      · have := hpos 0 a b h0 hlt hb
        simp [he, area] at this
    rcases lt_or_gt_of_ne hne' with h' | h'
    · exact key h' hb hab
    · exact key h' ha hab.symm
  refine ⟨e, hinj, eq_of_subset_of_card_le (fun z hz => ?_)
    (by rw [card_image_of_injOn hinj, card_range]), fun i j k l hij hjk hkl hl => ?_,
    fun i k hik hk => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
    exact (hmem i (mem_range.1 hi)).1
  · have ne : ∀ {a b}, a < b → b < A.card → e a ≠ e b := fun hlt hb he =>
      hlt.ne (hinj (by simp; omega) (by simp; omega) he)
    obtain ⟨w, hw, wa, wb, wc, wd⟩ := exists_dependence_area hpt (hmem i (by omega)).1
      (hmem j (by omega)).1 (hmem k (by omega)).1 (hmem l hl).1
      (by simp [ne hij (by omega), ne (hij.trans hjk) (by omega), ne ((hij.trans hjk).trans hkl) hl,
        ne hjk (by omega), ne (hjk.trans hkl) hl, ne hkl hl])
    exact ⟨w, hw, wa ▸ hpos j k l hjk hkl hl, wb ▸ neg_neg_iff_pos.2 (hpos i k l (hij.trans hjk)
      hkl hl), wc ▸ hpos i j l hij (hjk.trans hkl) hl,
      wd ▸ neg_neg_iff_pos.2 (hpos i j k hij hjk (by omega))⟩
  · obtain ⟨g, hg⟩ := exists_affine_area u v (e i) (e k)
    refine ⟨g, by simp [hg, area], by simp [hg, area], fun j h1 h2 => ?_,
      fun j hj h => ?_⟩
    · rw [hg, area_swap]
      linarith [hpos i j k h1 h2 hk]
    · rw [hg]
      rcases h with h | h
      · rw [area_swap, area_swap_left, neg_neg]
        exact hpos j i k h hik hk
      · exact hpos i k j hik h hj

namespace IsCyclicEnum

variable {n : ℕ} {e : ℕ → E} (he : IsCyclicEnum A n e)
include he

/-- The enumerated points are in the configuration. -/
theorem mem {i : ℕ} (hi : i < n) : e i ∈ A :=
  he.image_eq ▸ mem_image_of_mem e (mem_range.2 hi)

/-- Different numbers give different points. -/
theorem ne {i j : ℕ} (hij : i < j) (hj : j < n) : e i ≠ e j := fun h =>
  hij.ne (he.injOn (by simp; omega) (by simp; omega) h)

/-- Two sides of simplices do not cross. -/
theorem not_crossing (hh : IsSimplicial A h) (hn : ∀ G, IsBasisIn A G → G.card = 3)
    {F F' : Finset E} (hF : IsFacet A h F) (hF' : IsFacet A h F') {i j k l : ℕ} (hij : i < j)
    (hjk : j < k) (hkl : k < l) (hl : l < n) (hi' : e i ∈ F) (hk' : e k ∈ F) (hj' : e j ∈ F') :
    e l ∉ F' := by
  intro hl'
  have nij := he.ne hij (by omega)
  have nik := he.ne (hij.trans hjk) (by omega)
  have nil := he.ne ((hij.trans hjk).trans hkl) hl
  have njk := he.ne hjk (by omega)
  have njl := he.ne (hjk.trans hkl) hl
  have nkl := he.ne hkl hl
  obtain ⟨w, hw, wi, wj, wk, wl⟩ := he.crossing i j k l hij hjk hkl hl
  set a := e i
  set b := e j
  set c := e k
  set d := e l
  have h1 := hw.2.1
  have h2 := hw.2.2
  rw [sum_insert (by simp [nij, nik, nil]), sum_insert (by simp [njk, njl]),
    sum_insert (by simp [nkl]), sum_singleton] at h1 h2
  set T := w a + w c with hT
  have hTpos : 0 < T := by linarith
  let u : E → ℝ := Pi.single a (w a / T) + Pi.single c (w c / T)
  let u' : E → ℝ := Pi.single b (-(w b) / T) + Pi.single d (-(w d) / T)
  have sumF : ∀ (s : Finset E) (x y : E), x ∈ s → y ∈ s → x ≠ y → ∀ r r' : ℝ,
      ∑ z ∈ s, (Pi.single x r + Pi.single y r' : E → ℝ) z = r + r' ∧
      ∑ z ∈ s, (Pi.single x r + Pi.single y r' : E → ℝ) z • z = r • x + r' • y := by
    intro s x y hx hy _ r r'
    constructor
    · simp [sum_add_distrib, hx, hy]
    · simp only [Pi.add_apply, add_smul, sum_add_distrib]
      simp [Pi.single_apply, ite_smul, hx, hy]
  have hx : (w a / T) • a + (w c / T) • c = (-(w b) / T) • b + (-(w d) / T) • d := by
    rw [← sub_eq_zero]
    calc _ = T⁻¹ • (w a • a + (w b • b + (w c • c + w d • d))) := by
          simp only [smul_add, smul_smul, div_eq_inv_mul]
          module
      _ = 0 := by rw [h2, smul_zero]
  have key : ∀ z ∈ F, z ∉ F' → u z = 0 := fun z hz hz' =>
    hF.weight_eq_zero hF' (u := u) (v := u') (x := (w a / T) • a + (w c / T) • c)
      (fun z _ => by
        simp only [u, Pi.add_apply, Pi.single_apply]
        have := div_pos wi hTpos
        have := div_pos wk hTpos
        split_ifs <;> linarith)
      ((sumF F a c hi' hk' nik _ _).1.trans (by rw [← add_div, div_self hTpos.ne']))
      (sumF F a c hi' hk' nik _ _).2
      (fun z _ => by
        simp only [u', Pi.add_apply, Pi.single_apply]
        have := div_pos (neg_pos.2 wj) hTpos
        have := div_pos (neg_pos.2 wl) hTpos
        split_ifs <;> linarith)
      ((sumF F' b d hj' hl' njl _ _).1.trans (by
        rw [← add_div, div_eq_one_iff_eq hTpos.ne']; linarith))
      ((sumF F' b d hj' hl' njl _ _).2.trans hx.symm) hz hz'
  have ha : a ∈ F' := by
    by_contra hz
    have := key a hi' hz
    simp [u, nik] at this
    rcases this with h' | h' <;> linarith
  have hc : c ∈ F' := by
    by_contra hz
    have := key c hk' hz
    simp [u, nik.symm] at this
    rcases this with h' | h' <;> linarith
  have h4 : #({a, b, c, d} : Finset E) = 4 := by
    simp [nij, nik, nil, njk, njl, nkl]
  have := card_le_card (show ({a, b, c, d} : Finset E) ⊆ F' by
    simp [insert_subset_iff, ha, hj', hc, hl'])
  rw [h4, hn F' (hF'.isBasisIn (hh F' hF'))] at this
  omega

/-- A facet has the ends of the side from the first to the last point. -/
theorem exists_outer (h : E → ℝ) (hn : 2 ≤ n) :
    ∃ F, IsFacet A h F ∧ e 0 ∈ F ∧ e (n - 1) ∈ F := by
  obtain ⟨g, g0, g1, gneg, -⟩ := he.side 0 (n - 1) (by omega) (by omega)
  have hle : ∀ p ∈ A, 0 ≤ (-g) p := fun p hp => by
    rw [← he.image_eq, mem_image] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [mem_range] at hj
    rcases Nat.eq_zero_or_pos j with rfl | h1
    · simp [g0]
    rcases (show j = n - 1 ∨ j < n - 1 by omega) with rfl | h2
    · simp [g1]
    · simp [(gneg j h1 h2).le]
  have hz : zeroSet A (-g) = {e 0, e (n - 1)} := by
    ext p
    simp only [mem_zeroSet, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hp, hgp⟩
      rw [← he.image_eq, mem_image] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      rw [mem_range] at hj
      by_contra hne
      push Not at hne
      have h1 : 0 < j := Nat.pos_of_ne_zero fun e0 => hne.1 (by rw [e0])
      have h2 : j < n - 1 := by
        rcases (show j = n - 1 ∨ j < n - 1 by omega) with h' | h'
        · exact absurd (by rw [h']) hne.2
        · exact h'
      simp [(gneg j h1 h2).ne] at hgp
    · rintro (rfl | rfl)
      · exact ⟨he.mem (by omega), by simp [g0]⟩
      · exact ⟨he.mem (by omega), by simp [g1]⟩
  obtain ⟨G, hG⟩ := exists_isFacet (zeroSet A (-g)) h
  obtain ⟨F, hF, rfl, hspan⟩ := (isFacet_zeroSet_iff hle).1 hG
  have hne := he.ne (show 0 < n - 1 by omega) (by omega)
  rw [hz] at hspan
  refine ⟨F, hF, ?_, ?_⟩ <;> by_contra hout
  · have hsub : F ∩ {e 0, e (n - 1)} ⊆ {e (n - 1)} := fun z hz => by
      simp only [mem_inter, mem_insert, mem_singleton] at hz ⊢
      rcases hz.2 with rfl | rfl
      · exact absurd hz.1 hout
      · rfl
    have hm := affineSpan_mono ℝ (coe_subset.2 hsub) (hspan.symm ▸
      subset_affineSpan ℝ _ (by simp : e 0 ∈ (({e 0, e (n - 1)} : Finset E) : Set E)))
    rw [coe_singleton, AffineSubspace.mem_affineSpan_singleton] at hm
    exact hne hm
  · have hsub : F ∩ {e 0, e (n - 1)} ⊆ {e 0} := fun z hz => by
      simp only [mem_inter, mem_insert, mem_singleton] at hz ⊢
      rcases hz.2 with rfl | rfl
      · rfl
      · exact absurd hz.1 hout
    have hm := affineSpan_mono ℝ (coe_subset.2 hsub) (hspan.symm ▸
      subset_affineSpan ℝ _ (by simp : e (n - 1) ∈ (({e 0, e (n - 1)} : Finset E) : Set E)))
    rw [coe_singleton, AffineSubspace.mem_affineSpan_singleton] at hm
    exact hne hm.symm

/-- **Exactly one triangle stands on a side of a triangle towards points between its ends.** -/
theorem existsUnique_triangle (hA : IsConvexPosition A) (hn : ∀ G, IsBasisIn A G → G.card = 3)
    (hh : IsSimplicial A h) {i k : ℕ} (hik : i + 1 < k) (hk : k < n)
    (hF : ∃ F, IsFacet A h F ∧ e i ∈ F ∧ e k ∈ F) :
    ∃! j, i < j ∧ j < k ∧ IsFacet A h {e i, e j, e k} := by
  obtain ⟨F, hF, hi', hk'⟩ := hF
  obtain ⟨g, gi, gk, gneg, gpos⟩ := he.side i k (by omega) hk
  have hnik := he.ne (show i < k by omega) hk
  have hg0 : ∀ p ∈ ({e i, e k} : Finset E), g p = 0 := by simp [gi, gk]
  have hspan : ∀ q ∈ A, g q ≠ 0 →
      affineSpan ℝ ((insert q {e i, e k} : Finset E) : Set E) = affineSpan ℝ (A : Set E) :=
    fun q hq hgq => (hA.isBasisIn_of_card hn
      (by simp [insert_subset_iff, hq, he.mem (show i < n by omega), he.mem hk])
      (card_eq_three.2 ⟨q, e i, e k, fun h' => hgq (h' ▸ gi), fun h' => hgq (h' ▸ gk), hnik,
        rfl⟩)).span
  obtain ⟨C, hC, hGC, q, hq, hgq⟩ := hF.exists_neighbour
    (show ({e i, e k} : Finset E) ⊆ F by simp [insert_subset_iff, hi', hk']) hg0 hspan
    ⟨e (i + 1), he.mem (by omega), gneg _ (by omega) hik⟩
  obtain ⟨j, hj, rfl⟩ := mem_image.1 (he.image_eq.symm ▸ hC.subset hq)
  rw [mem_range] at hj
  have hj' : i < j ∧ j < k := by
    by_contra hne
    rcases (show j < i ∨ j = i ∨ j = k ∨ k < j by omega) with h' | h' | h' | h'
    · linarith [gpos j hj (Or.inl h')]
    · subst h'; linarith
    · subst h'; linarith
    · linarith [gpos j hj (Or.inr h')]
  have hCeq : C = {e i, e j, e k} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · simp only [insert_subset_iff, singleton_subset_iff] at hGC ⊢
      exact ⟨hGC.1, hq, hGC.2⟩
    · rw [hn C (hC.isBasisIn (hh C hC)), card_eq_three.2 ⟨e i, e j, e k, he.ne hj'.1 hj,
        hnik, he.ne hj'.2 hk, rfl⟩]
  refine ⟨j, ⟨hj'.1, hj'.2, hCeq ▸ hC⟩, fun j' hj₂ => ?_⟩
  have heq := hj₂.2.2.eq_of_same_side (hCeq ▸ hC) (G := {e i, e k})
    (by simp [insert_subset_iff]) (by simp [insert_subset_iff]) hg0 hspan
    (q := e j') (q' := e j) (by simp) (by simp) (gneg _ hj₂.1 hj₂.2.1) (gneg _ hj'.1 hj'.2)
  have : e j' ∈ ({e i, e j, e k} : Finset E) := heq ▸ by simp
  simp only [mem_insert, mem_singleton] at this
  rcases this with h' | h' | h'
  · exact absurd h'.symm (he.ne hj₂.1 (by omega))
  · exact he.injOn (by simp; omega) (by simp; omega) h'
  · exact absurd h' (he.ne hj₂.2.1 hk)

/-- A triangle within the ends of a triangle `i j k` is that one or lies within one of its two
sides. -/
theorem triangle_cases (hA : IsConvexPosition A) (hn : ∀ G, IsBasisIn A G → G.card = 3)
    (hh : IsSimplicial A h) {i j k a b c : ℕ} (hij : i < j) (hjk : j < k) (hk : k < n)
    (hT : IsFacet A h {e i, e j, e k}) (hab : a < b) (hbc : b < c) (hia : i ≤ a) (hck : c ≤ k)
    (hT' : IsFacet A h {e a, e b, e c}) : c ≤ j ∨ j ≤ a ∨ (a = i ∧ b = j ∧ c = k) := by
  by_contra hne
  push Not at hne
  obtain ⟨hcj, haj, hne⟩ := hne
  rcases eq_or_lt_of_le hia with rfl | hia'
  · rcases eq_or_lt_of_le hck with rfl | hck'
    · exact hne rfl ((he.existsUnique_triangle hA hn hh (by omega) hk
        ⟨_, hT, by simp, by simp⟩).unique ⟨hab, hbc, hT'⟩ ⟨hij, hjk, hT⟩) rfl
    · exact he.not_crossing hh hn hT' hT haj hcj hck' hk (by simp) (by simp) (by simp) (by simp)
  · exact he.not_crossing hh hn hT hT' hia' haj hcj (by omega) (by simp) (by simp) (by simp)
      (by simp)

/-- A triangle, with its vertices in increasing order. -/
theorem exists_eq_triangle (hh : IsSimplicial A h) (hn : ∀ G, IsBasisIn A G → G.card = 3)
    {F : Finset E} (hF : IsFacet A h F) :
    ∃ a b c, a < b ∧ b < c ∧ c < n ∧ F = {e a, e b, e c} := by
  set S := (range n).filter fun i => e i ∈ F with hS
  have hS3 : S.image e = F := by
    ext p
    simp only [hS, mem_image, mem_filter]
    refine ⟨by rintro ⟨i, ⟨-, hi⟩, rfl⟩; exact hi, fun hp => ?_⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.1 (he.image_eq.symm ▸ hF.subset hp)
    exact ⟨i, ⟨hi, hp⟩, rfl⟩
  have hcard : S.card = 3 := by
    rw [← hn F (hF.isBasisIn (hh F hF)), ← hS3,
      card_image_of_injOn (he.injOn.mono (coe_subset.2 (filter_subset _ _)))]
  obtain ⟨a, b, c, hab, hac, hbc, hSe⟩ := card_eq_three.1 hcard
  have hlt : ∀ x ∈ S, x < n := fun x hx => mem_range.1 (mem_filter.1 hx).1
  rw [hSe] at hlt hS3
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at hlt
  rw [image_insert, image_insert, image_singleton] at hS3
  subst hS3
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  · exact ⟨a, b, c, h1, h3, hlt.2.2, rfl⟩
  · exact ⟨a, c, b, h2, h3, hlt.2.1, by ext; simp; tauto⟩
  · omega
  · exact ⟨c, a, b, h2, h1, hlt.2.1, by ext; simp; tauto⟩
  · exact ⟨b, a, c, h1, h2, hlt.2.2, by ext; simp; tauto⟩
  · omega
  · exact ⟨b, c, a, h3, h2, hlt.1, by ext; simp; tauto⟩
  · exact ⟨c, b, a, h3, h1, hlt.1, by ext; simp; tauto⟩

end IsCyclicEnum

end SpineCalculus.Regular

end

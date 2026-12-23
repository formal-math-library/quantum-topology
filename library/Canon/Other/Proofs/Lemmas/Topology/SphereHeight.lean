import Canon.Other.Proofs.Lemmas.Topology.SphereSeparation
import Mathlib.Data.Set.Card

/-!
# Leaves of a height on the sphere

For a function on the sphere with finitely many critical points at distinct values, at which the
sides are as at non-degenerate critical points, two saddles and sides with one extremum each are
found without the tree of levels: among the parts of the sphere cut off behind the sides of
saddles a smallest one holds one critical point, by the connectedness of frontiers.

## Main definitions

* `Canon.Sphere2.IsSimpleHeight`: what is used of the critical points.
* `Canon.Sphere2.IsBranch`: a side of a saddle with two sides.

## Main statements

* `Canon.Sphere2.IsSimpleHeight.exists_two_leaves`
-/

noncomputable section

open Set Filter Function
open scoped Topology

namespace Canon.Sphere2

variable {h u v : Sphere2 → ℝ} {C : Set Sphere2}

/-- The component of `x` in the part above `c`. -/
abbrev upper (h : Sphere2 → ℝ) (c : ℝ) (x : Sphere2) : Set Sphere2 :=
  connectedComponentIn {y | c < h y} x

/-- At each point that is not a highest one nearby, the part above it nearby reaches it in each
component and reaches the level nearby; off `C` this part is there and lies in one component. -/
structure HasSimpleUpperSides (h : Sphere2 → ℝ) (C : Set Sphere2) : Prop where
  mem_closure : ∀ x ∉ C, x ∈ closure {y | h x < h y}
  unique : ∀ x ∉ C, ∀ y z, h x < h y → h x < h z → x ∈ closure (upper h (h x) y) →
    x ∈ closure (upper h (h x) z) → upper h (h x) y = upper h (h x) z
  nhds : ∀ x, x ∈ closure {y | h x < h y} → ∃ N ∈ 𝓝 x,
    (∀ y ∈ N, h y = h x → y ∈ closure (N ∩ {y | h x < h y})) ∧
      ∀ y ∈ N, h x < h y → x ∈ closure (upper h (h x) y)

/-- `W` is a side of `σ`: a component of the part above it that reaches it, another one reaching
it as well. -/
structure IsBranch (h : Sphere2 → ℝ) (σ : Sphere2) (W : Set Sphere2) : Prop where
  component : ∃ m, h σ < h m ∧ W = upper h (h σ) m
  mem_closure : σ ∈ closure W
  twin : ∃ y, y ∉ W ∧ h σ < h y ∧ σ ∈ closure (upper h (h σ) y)

/-- A height with critical set `C`: finitely many critical values, all distinct, simple sides
above and below, and at each critical point that is no extremum two sides above or two below. -/
structure IsSimpleHeight (h : Sphere2 → ℝ) (C : Set Sphere2) : Prop where
  continuous : Continuous h
  finite : C.Finite
  injOn : InjOn h C
  above : HasSimpleUpperSides h C
  below : HasSimpleUpperSides (-h) C
  twin : ∀ x ∈ C, x ∈ closure {y | h x < h y} → x ∈ closure {y | h y < h x} →
    (∃ W, IsBranch h x W) ∨ ∃ W, IsBranch (-h) x W

/-- A part above a level is open. -/
lemma isOpen_upper (hh : Continuous h) (c : ℝ) (x : Sphere2) : IsOpen (upper h c x) :=
  (isOpen_lt continuous_const hh).connectedComponentIn

/-- The closure of a part above a level is not below it. -/
lemma le_of_mem_closure_upper (hh : Continuous h) {c : ℝ} {x y : Sphere2}
    (hy : y ∈ closure (upper h c x)) : c ≤ h y :=
  closure_minimal (fun _ hz => (connectedComponentIn_subset {y | c < h y} x hz).le)
    (isClosed_le continuous_const hh) hy

/-- A point above the level in the closure of a part is in the part. -/
lemma mem_upper_of_mem_closure (hh : Continuous h) {c : ℝ} {x y : Sphere2}
    (hy : y ∈ closure (upper h c x)) (hc : c < h y) : y ∈ upper h c x :=
  closure_connectedComponentIn_inter_subset_of_isOpen (isOpen_lt continuous_const hh) x ⟨hy, hc⟩

/-- A lower level has larger parts. -/
lemma upper_mono {c d : ℝ} (hcd : c ≤ d) (x : Sphere2) : upper h d x ⊆ upper h c x :=
  connectedComponentIn_mono x fun _ hy => hcd.trans_lt hy

namespace IsBranch

variable {σ : Sphere2} {W : Set Sphere2}

/-- A side is open. -/
lemma isOpen (hb : IsBranch h σ W) (hh : Continuous h) : IsOpen W := by
  obtain ⟨m, -, rfl⟩ := hb.component
  exact isOpen_upper hh _ _

/-- A side is connected. -/
lemma isPreconnected (hb : IsBranch h σ W) : IsPreconnected W := by
  obtain ⟨m, -, rfl⟩ := hb.component
  exact isPreconnected_connectedComponentIn

/-- A side is above its saddle. -/
lemma lt_of_mem (hb : IsBranch h σ W) {x : Sphere2} (hx : x ∈ W) : h σ < h x := by
  obtain ⟨m, -, rfl⟩ := hb.component
  exact connectedComponentIn_subset {y | h σ < h y} m hx

/-- A saddle is off its sides. -/
lemma notMem (hb : IsBranch h σ W) : σ ∉ W := fun hσ => (hb.lt_of_mem hσ).false

/-- With a side comes another one, disjoint from it. -/
lemma exists_other (hb : IsBranch h σ W) : ∃ W', IsBranch h σ W' ∧ Disjoint W W' := by
  obtain ⟨m, hm, rfl⟩ := hb.component
  obtain ⟨y, hy, hσy, hc⟩ := hb.twin
  have hd : Disjoint (upper h (h σ) m) (upper h (h σ) y) := disjoint_left.2 fun z hz hz' =>
    hy (by rw [upper, connectedComponentIn_eq hz, ← connectedComponentIn_eq hz']
           exact mem_connectedComponentIn hσy)
  exact ⟨_, ⟨⟨y, hσy, rfl⟩, hc, m, fun h' => hd.notMem_of_mem_left (mem_connectedComponentIn hm) h',
    hm, hb.mem_closure⟩, hd⟩

end IsBranch

/-- The part of the sphere behind a side: what the other parts of its complement hold, and it. -/
def behind (σ : Sphere2) (W : Set Sphere2) : Set Sphere2 := (connectedComponentIn Wᶜ σ)ᶜ

section behind

variable {σ : Sphere2} {W : Set Sphere2}

/-- What is behind a side contains it. -/
lemma subset_behind : W ⊆ behind σ W := fun _ hx hx' => connectedComponentIn_subset _ _ hx' hx

/-- What is behind a side is open. -/
lemma isOpen_behind (hW : IsOpen W) : IsOpen (behind σ W) := by
  rw [behind, isOpen_compl_iff]
  rcases em (σ ∈ Wᶜ) with hσ | hσ
  · exact closure_subset_iff_isClosed.1
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hσ))
        (closure_minimal (connectedComponentIn_subset _ _) hW.isClosed_compl))
  · rw [connectedComponentIn_eq_empty hσ]; exact isClosed_empty

/-- A saddle is not behind its side. -/
lemma notMem_behind (hσ : σ ∉ W) : σ ∉ behind σ W := fun h => h (mem_connectedComponentIn hσ)

/-- Only the closure of a side bounds what is behind it. -/
lemma frontier_behind_subset (hW : IsOpen W) : frontier (behind σ W) ⊆ closure W \ W := by
  intro x hx
  rw [(isOpen_behind hW).frontier_eq] at hx
  refine ⟨by_contra fun hxW => ?_, fun h => hx.2 (subset_behind h)⟩
  have hnU : (closure W)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hxW
  obtain ⟨z, hzU, hz⟩ := mem_closure_iff_nhds.1 hx.1 _ (connectedComponentIn_mem_nhds hnU)
  have hUW : connectedComponentIn (closure W)ᶜ x ⊆ Wᶜ :=
    (connectedComponentIn_subset _ _).trans (compl_subset_compl.2 subset_closure)
  have hxC : x ∈ connectedComponentIn Wᶜ σ := not_not.1 hx.2
  exact hz (by rw [connectedComponentIn_eq hxC]
               exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
                 (mem_connectedComponentIn hxW) hUW hzU)

end behind

/-- On the frontier of what is behind a side the height is that of the saddle. -/
lemma IsBranch.eq_of_mem_frontier {σ : Sphere2} {W : Set Sphere2} (hb : IsBranch h σ W)
    (hh : Continuous h) {x : Sphere2} (hx : x ∈ frontier (behind σ W)) : h x = h σ := by
  obtain ⟨hc, hn⟩ := frontier_behind_subset (hb.isOpen hh) hx
  obtain ⟨m, -, rfl⟩ := hb.component
  exact ((le_of_mem_closure_upper hh hc).lt_or_eq.resolve_left
    fun h' => hn (mem_upper_of_mem_closure hh hc h')).symm

/-- A connected set that avoids a side and holds the saddle is not behind it. -/
lemma IsBranch.subset_component {σ : Sphere2} {W W' : Set Sphere2} (hb : IsBranch h σ W')
    (hd : Disjoint W W') (hW : σ ∉ W) : W' ⊆ connectedComponentIn Wᶜ σ := by
  have hp : IsPreconnected (insert σ W') :=
    hb.isPreconnected.subset_closure (subset_insert _ _)
      (insert_subset hb.mem_closure subset_closure)
  exact (subset_insert σ W').trans (hp.subset_connectedComponentIn (mem_insert _ _)
    (insert_subset hW fun x hx => hd.notMem_of_mem_right hx))

/-- What is behind two sides of one saddle is disjoint. -/
lemma IsBranch.disjoint_behind {σ : Sphere2} {W W' : Set Sphere2} (hb : IsBranch h σ W)
    (hb' : IsBranch h σ W') (hd : Disjoint W W') : Disjoint (behind σ W) (behind σ W') := by
  refine disjoint_left.2 fun x hx hx' => hx' ?_
  obtain ⟨w, hw, hW⟩ := hb.component
  have hwW : w ∈ W := hW ▸ mem_connectedComponentIn hw
  by_cases hxW : x ∈ W
  · exact hb.subset_component hd.symm hb'.notMem hxW
  have hHX : Disjoint (connectedComponentIn Wᶜ x) (connectedComponentIn Wᶜ σ) :=
    disjoint_left.2 fun z hz hz' => hx (by
      rw [connectedComponentIn_eq hz', ← connectedComponentIn_eq hz]
      exact mem_connectedComponentIn hxW)
  have hsub : W ∪ connectedComponentIn Wᶜ x ⊆ W'ᶜ := union_subset
    (fun z hz => hd.notMem_of_mem_left hz)
    fun z hz hz' => hHX.notMem_of_mem_left hz (hb'.subset_component hd hb.notMem hz')
  rw [connectedComponentIn_eq (hb.subset_component hd.symm hb'.notMem hwW)]
  exact (isPreconnected_union_connectedComponentIn_compl hb.isPreconnected x)
    |>.subset_connectedComponentIn (Or.inl hwW) hsub (Or.inr (mem_connectedComponentIn hxW))

namespace IsSimpleHeight

/-- The opposite height is simple as well. -/
lemma neg (hh : IsSimpleHeight h C) : IsSimpleHeight (-h) C where
  continuous := hh.continuous.neg
  finite := hh.finite
  injOn := fun _ hx _ hy e => hh.injOn hx hy (neg_injective e)
  above := hh.below
  below := by rw [neg_neg]; exact hh.above
  twin x hx h₁ h₂ := by
    rw [neg_neg]
    refine (hh.twin x hx ?_ ?_).symm
    · simpa using h₂
    · simpa using h₁

/-- A height and its opposite are the simple heights in question. -/
lemma of_eq_or_eq_neg (hh : IsSimpleHeight h C) (hu : u = h ∨ u = -h) : IsSimpleHeight u C := by
  rcases hu with rfl | rfl
  exacts [hh, hh.neg]

/-- Nothing nearby is as high as a point that nothing nearby exceeds. -/
lemma eventually_eq_of_le (hh : IsSimpleHeight h C) {x : Sphere2}
    (hx : x ∉ closure {y | h x < h y}) : ∀ᶠ y in 𝓝 x, h x ≤ h y → y = x := by
  filter_upwards [eventually_mem_nhds_iff.2 (isClosed_closure.isOpen_compl.mem_nhds hx),
    (hh.finite.subset sdiff_subset : (C \ {x}).Finite).isClosed.isOpen_compl.mem_nhds
      (fun h' => h'.2 rfl)] with y hy hyC hle
  have hnlt : ¬ h x < h y := fun hlt => mem_of_mem_nhds hy (subset_closure hlt)
  have he : h y = h x := le_antisymm (not_lt.1 hnlt) hle
  by_contra hne
  by_cases hyc : y ∈ C
  · exact hyC ⟨hyc, hne⟩
  · refine mem_of_mem_nhds hy ?_
    have := hh.above.mem_closure y hyc
    rwa [he] at this

/-- A point off `C` has no two sides. -/
lemma mem_of_isBranch (hh : IsSimpleHeight h C) {σ : Sphere2} {W : Set Sphere2}
    (hb : IsBranch h σ W) : σ ∈ C := by
  by_contra hσ
  obtain ⟨m, hm, rfl⟩ := hb.component
  obtain ⟨y, hy, hσy, hc⟩ := hb.twin
  exact hy (hh.above.unique σ hσ m y hm hσy hb.mem_closure hc ▸ mem_connectedComponentIn hσy)

/-- A part above a level holds a highest point, which is critical. -/
lemma exists_critical_mem (hh : IsSimpleHeight h C) {c : ℝ} {x : Sphere2} (hx : c < h x) :
    ∃ m ∈ C ∩ upper h c x, m ∉ closure {y | h m < h y} := by
  obtain ⟨m, hm, hmax⟩ := isClosed_closure.isCompact.exists_isMaxOn
    ⟨x, subset_closure (mem_connectedComponentIn hx : x ∈ upper h c x)⟩ hh.continuous.continuousOn
  have hxm : h x ≤ h m := hmax (subset_closure (mem_connectedComponentIn hx))
  have hmW := mem_upper_of_mem_closure hh.continuous hm (hx.trans_le hxm)
  have hn : m ∉ closure {y | h m < h y} := fun hcl => by
    obtain ⟨z, hz, hlt⟩ := mem_closure_iff.1 hcl _ (isOpen_upper hh.continuous c x) hmW
    exact (hmax (subset_closure hz) : h z ≤ h m).not_gt (show h m < h z from hlt)
  exact ⟨m, ⟨by_contra fun hC => hn (hh.above.mem_closure m hC), hmW⟩, hn⟩

/-- If two points in one part above a level are joined by nothing connected at height `s` or
more, their parts meet at a saddle below `s`. -/
lemma exists_branch_between (hh : IsSimpleHeight h C) {m y : Sphere2} {s c : ℝ} (hs : s ≤ h m)
    (hs' : s ≤ h y) (hy : y ∈ upper h c m)
    (hsep : ∀ K, IsPreconnected K → (∀ z ∈ K, s ≤ h z) → m ∈ K → y ∉ K) :
    ∃ τ, h τ < s ∧ τ ∈ upper h c m ∧ IsBranch h τ (upper h (h τ) m) ∧
      m ∈ upper h (h τ) m ∧ y ∉ upper h (h τ) m := by
  have hcm : c < h m :=
    (connectedComponentIn_nonempty_iff (F := {z | c < h z})).1 (⟨y, hy⟩ : (upper h c m).Nonempty)
  have hcs : c < s := by
    by_contra! hle
    exact hsep _ isPreconnected_connectedComponentIn
      (fun z hz => hle.trans (connectedComponentIn_subset {y | c < h y} m hz).le)
      (mem_connectedComponentIn hcm) hy
  set T : Set ℝ := {t | t < s ∧ y ∈ upper h t m}
  have hbdd : BddAbove T := ⟨s, fun t ht => ht.1.le⟩
  have hcT : c ∈ T := ⟨hcs, hy⟩
  set t₀ := sSup T
  have ht₀s : t₀ ≤ s := csSup_le ⟨c, hcT⟩ fun t ht => ht.1.le
  have hup : ∀ t ∈ T, ∃ t' ∈ T, t < t' := fun t ht => by
    have htm : t < h m :=
      (connectedComponentIn_nonempty_iff (F := {z | t < h z})).1
        (⟨y, ht.2⟩ : (upper h t m).Nonempty)
    obtain ⟨γ, hγ⟩ := (((isOpen_lt continuous_const hh.continuous).connectedComponentIn
      ).isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 htm)).joinedIn
      _ (mem_connectedComponentIn htm) _ ht.2
    obtain ⟨z, ⟨i, rfl⟩, hmin⟩ := (isCompact_range γ.continuous).exists_isMinOn (range_nonempty _)
      hh.continuous.continuousOn
    have hlt : t < min (h (γ i)) s :=
      lt_min (connectedComponentIn_subset {y | t < h y} m (hγ i)) ht.1
    refine ⟨(t + min (h (γ i)) s) / 2, ⟨by linarith [min_le_right (h (γ i)) s], ?_⟩, by linarith⟩
    refine (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩ ?_
      ⟨1, γ.target⟩
    rintro _ ⟨j, rfl⟩
    have : h (γ i) ≤ h (γ j) := hmin (mem_range_self j)
    show _ < h (γ j)
    linarith [min_le_left (h (γ i)) s]
  have ht₀T : t₀ ∉ T := fun h' => by
    obtain ⟨t', ht', hlt⟩ := hup _ h'
    exact (le_csSup hbdd ht').not_gt hlt
  have hct₀ : c < t₀ := (le_csSup hbdd hcT).lt_of_ne fun e => ht₀T (by
    rw [show t₀ = c from e.symm]; exact hcT)
  have hbelow : ∀ t < t₀, y ∈ upper h t m := fun t ht => by
    obtain ⟨t', ht', hlt⟩ := exists_lt_of_lt_csSup ⟨c, hcT⟩ ht
    exact upper_mono hlt.le m ht'.2
  -- the continuum joining the two points not below `t₀`
  let F : Ico c t₀ → Set Sphere2 := fun t => closure (upper h t m)
  have : Nonempty (Ico c t₀) := ⟨⟨c, le_rfl, hct₀⟩⟩
  have hFm : ∀ t, m ∈ F t := fun t =>
    subset_closure (mem_connectedComponentIn (t.2.2.trans_le (ht₀s.trans hs)))
  have hdir : Directed (· ⊇ ·) F := fun a b =>
    ⟨max a b, closure_mono (upper_mono (le_max_left (a : Ico c t₀) b) m),
      closure_mono (upper_mono (le_max_right (a : Ico c t₀) b) m)⟩
  set K := ⋂ t, F t
  have hKc : IsPreconnected K := by
    rw [isPreconnected_iff_subset_of_fully_disjoint_closed
      (isClosed_iInter fun t => isClosed_closure)]
    intro u w hu hw huw hd
    obtain ⟨U, U', hU, hU', hsU, hsU', hUU'⟩ :=
      SeparatedNhds.of_isCompact_isCompact hu.isCompact hw.isCompact hd
    obtain ⟨t, ht⟩ := exists_subset_nhds_of_compactSpace hdir (fun _ => isClosed_closure)
      (U := U ∪ U') fun x hx =>
        (hU.union hU').mem_nhds ((huw hx).imp (fun h' => hsU h') fun h' => hsU' h')
    rcases (isPreconnected_connectedComponentIn.closure : IsPreconnected (F t)).subset_or_subset
      hU hU' hUU' ht with h' | h'
    · exact Or.inl fun x hx => (huw hx).resolve_right fun hx' =>
        hUU'.notMem_of_mem_left (h' (mem_iInter.1 hx t)) (hsU' hx')
    · exact Or.inr fun x hx => (huw hx).resolve_left fun hx' =>
        hUU'.notMem_of_mem_right (h' (mem_iInter.1 hx t)) (hsU hx')
  have hK : ∀ z ∈ K, t₀ ≤ h z := fun z hz => le_of_forall_lt_imp_le_of_dense fun t ht =>
    (le_max_left t c).trans (le_of_mem_closure_upper hh.continuous
      (mem_iInter.1 hz ⟨max t c, le_max_right t c, max_lt ht hct₀⟩))
  have hmK : m ∈ K := mem_iInter.2 hFm
  have hyK : y ∈ K := mem_iInter.2 fun t => subset_closure (hbelow t t.2.2)
  have ht₀ : t₀ < s := ht₀s.lt_of_ne fun e => hsep K hKc (fun z hz => e ▸ hK z hz) hmK hyK
  have hyA : y ∉ upper h t₀ m := fun h' => ht₀T ⟨ht₀, h'⟩
  -- a point of the level where another part meets that of `m`
  suffices hτ : ∃ τ ∈ K, h τ = t₀ ∧ τ ∈ closure (upper h t₀ m) ∧
      ∃ z, z ∉ upper h t₀ m ∧ t₀ < h z ∧ τ ∈ closure (upper h t₀ z) by
    obtain ⟨τ, hτK, hτ, hτm, z, hz, hzt, hτz⟩ := hτ
    obtain ⟨t, ht⟩ := exists_between hct₀
    refine ⟨τ, hτ.trans_lt ht₀, ?_, ?_, ?_, hτ ▸ hyA⟩
    · exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (hFm ⟨t, ht.1.le, ht.2⟩)
        (fun w hw => ht.1.trans_le (le_of_mem_closure_upper hh.continuous hw))
        (mem_iInter.1 hτK ⟨t, ht.1.le, ht.2⟩)
    · rw [hτ]
      exact ⟨⟨m, hτ ▸ ht₀.trans_le hs, by rw [hτ]⟩, hτm, z, hz, hτ ▸ hzt, by rwa [hτ]⟩
    · exact mem_connectedComponentIn (hτ ▸ ht₀.trans_le hs)
  by_contra! hno
  have hloc : ∀ x ∈ K, x ∈ closure (upper h t₀ m) →
      ∀ᶠ z in 𝓝 x, z ∈ K → z ∈ closure (upper h t₀ m) := fun x hxK hx => by
    rcases (hK x hxK).lt_or_eq with hlt | heq
    · filter_upwards [(isOpen_upper hh.continuous t₀ m).mem_nhds
        (mem_upper_of_mem_closure hh.continuous hx hlt)] with z hz _ using subset_closure hz
    have hxc : x ∈ closure {w | h x < h w} :=
      closure_mono (fun w hw => heq ▸ connectedComponentIn_subset {w | t₀ < h w} m hw) hx
    obtain ⟨N, hN, hlev, hside⟩ := hh.above.nhds x hxc
    have hNA : N ∩ {w | h x < h w} ⊆ upper h t₀ m := fun w ⟨hwN, hw⟩ => by_contra fun hwA =>
      hno x hxK heq.symm hx w hwA (heq.trans_lt hw) (heq ▸ hside w hwN hw)
    filter_upwards [hN] with z hz hzK
    rcases (hK z hzK).lt_or_eq with hlt | heq'
    · exact subset_closure (hNA ⟨hz, heq ▸ hlt⟩)
    · exact closure_mono hNA (hlev z hz (heq'.symm.trans heq))
  have hsub : K ⊆ {x | ∀ᶠ z in 𝓝 x, z ∈ K → z ∈ closure (upper h t₀ m)} ∪
      (closure (upper h t₀ m))ᶜ := fun x hx =>
    (em (x ∈ closure (upper h t₀ m))).imp (hloc x hx) id
  have hmA : m ∈ closure (upper h t₀ m) :=
    subset_closure (mem_connectedComponentIn (ht₀.trans_le hs))
  rcases isPreconnected_iff_subset_of_disjoint.1 hKc _ _ isOpen_setOfPred_eventually_nhds
    isClosed_closure.isOpen_compl hsub (by
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨hx, hx', hx''⟩
      exact hx'' (Eventually.self_of_nhds hx' hx)) with h' | h'
  · exact hyA (mem_upper_of_mem_closure hh.continuous (Eventually.self_of_nhds (h' hyK) hyK)
      (ht₀.trans_le hs'))
  · exact h' hmK hmA

/-- Two highest points of one part above a level meet at a saddle in it. -/
lemma exists_branch_of_two_maxima (hh : IsSimpleHeight h C) {c : ℝ} {a b : Sphere2} (ha : a ∈ C)
    (hb : b ∈ C) (hne : a ≠ b) (hab : b ∈ upper h c a) (ha' : a ∉ closure {y | h a < h y})
    (hb' : b ∉ closure {y | h b < h y}) : ∃ τ ∈ upper h c a, ∃ W, IsBranch h τ W := by
  wlog hlt : h a < h b generalizing a b
  · have hba : a ∈ upper h c b := by
      rw [upper, ← connectedComponentIn_eq hab]
      exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨b, hab⟩)
    obtain ⟨τ, hτ, hW⟩ := this hb ha hne.symm hba hb' ha'
      ((not_lt.1 hlt).lt_of_ne fun e => hne (hh.injOn ha hb e.symm))
    rw [upper, ← connectedComponentIn_eq hab] at hτ
    exact ⟨τ, hτ, hW⟩
  obtain ⟨τ, -, hτ, hbr, -⟩ := hh.exists_branch_between le_rfl hlt.le hab fun K hK hKs haK hbK => by
    obtain ⟨U, hU, hUo, haU⟩ := _root_.eventually_nhds_iff.1 (hh.eventually_eq_of_le ha')
    rcases isPreconnected_iff_subset_of_disjoint.1 hK U {a}ᶜ hUo isClosed_singleton.isOpen_compl
      (fun z _ => (em (z = a)).imp (by rintro rfl; exact haU) id) (by
        rw [eq_empty_iff_forall_notMem]
        rintro z ⟨hzK, hzU, hza⟩
        exact hza (hU z hzU (hKs z hzK))) with h' | h'
    · exact hne (hU b (h' hbK) (hKs b hbK)).symm
    · exact h' haK rfl
  exact ⟨τ, hτ, _, hbr⟩

/-- Behind a side, a saddle has a side with less behind it. -/
lemma exists_behind_lt (hh : IsSimpleHeight h C) {σ τ : Sphere2} {W W₁ : Set Sphere2}
    (hb : IsBranch h σ W) (hτ : τ ∈ behind σ W) (hu : u = h ∨ u = -h) (hb₁ : IsBranch u τ W₁) :
    ∃ W', IsBranch u τ W' ∧ behind τ W' ⊆ behind σ W ∧
      (C ∩ behind τ W').ncard < (C ∩ behind σ W).ncard := by
  have hus := hh.of_eq_or_eq_neg hu
  have hBo := isOpen_behind (σ := σ) (hb.isOpen hh.continuous)
  obtain ⟨w, hw, hW⟩ := hb.component
  have hwW : w ∈ W := hW ▸ mem_connectedComponentIn hw
  have hBc : IsPreconnected (behind σ W) :=
    isPreconnected_compl_connectedComponentIn_compl hb.isPreconnected ⟨w, hwW⟩ σ
  have hXc : IsPreconnected (behind σ W)ᶜ := by
    rw [behind, compl_compl]
    exact isPreconnected_connectedComponentIn
  have hσB : σ ∈ (behind σ W)ᶜ := notMem_behind hb.notMem
  have hτC := hus.mem_of_isBranch hb₁
  have hlev : ∀ x ∈ frontier (behind σ W), u x = u σ := fun x hx => by
    rcases hu with rfl | rfl <;> simp [hb.eq_of_mem_frontier hh.continuous hx]
  obtain ⟨W₂, hb₂, hd⟩ := hb₁.exists_other
  have key : ∀ {A A' : Set Sphere2}, IsBranch u τ A → IsBranch u τ A' → Disjoint A A' →
      Disjoint A (frontier (behind σ W)) →
      ∃ W', IsBranch u τ W' ∧ behind τ W' ⊆ behind σ W := by
    intro A A' hA hA' hAA' hAF
    have hAB : A ⊆ behind σ W := by
      refine hA.isPreconnected.subset_left_of_subset_union hBo isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left subset_closure) (fun x hx => ?_) ?_
      · refine (em (x ∈ behind σ W)).imp id fun hn hcl => hAF.notMem_of_mem_left hx ?_
        rw [hBo.frontier_eq]
        exact ⟨hcl, hn⟩
      · obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hA.mem_closure _ hBo hτ
        exact ⟨z, hz', hz⟩
    have hXA : (behind σ W)ᶜ ⊆ connectedComponentIn Aᶜ σ :=
      hXc.subset_connectedComponentIn hσB (compl_subset_compl.2 hAB)
    by_cases hστ : σ ∈ connectedComponentIn Aᶜ τ
    · refine ⟨A, hA, compl_subset_comm.1 ?_⟩
      rwa [connectedComponentIn_eq hστ]
    refine ⟨A', hA', compl_subset_comm.1 fun x hx => ?_⟩
    have hA'X : A' ⊆ connectedComponentIn Aᶜ τ := hA'.subset_component hAA' hA.notMem
    obtain ⟨a, ha, hA'eq⟩ := hA.component
    have haA : a ∈ A := hA'eq ▸ mem_connectedComponentIn ha
    rw [connectedComponentIn_eq (hA.subset_component hAA'.symm hA'.notMem haA)]
    refine (isPreconnected_union_connectedComponentIn_compl hA.isPreconnected
      σ).subset_connectedComponentIn (Or.inl haA) ?_ (Or.inr (hXA hx))
    refine union_subset (fun z hz => hAA'.notMem_of_mem_left hz) fun z hz hz' => hστ ?_
    rw [connectedComponentIn_eq (hA'X hz'), ← connectedComponentIn_eq hz]
    exact mem_connectedComponentIn fun h' => hσB (hAB h')
  obtain ⟨W', hW', hsub⟩ : ∃ W', IsBranch u τ W' ∧ behind τ W' ⊆ behind σ W := by
    by_cases h₁ : Disjoint W₁ (frontier (behind σ W))
    · exact key hb₁ hb₂ hd h₁
    refine key hb₂ hb₁ hd.symm (disjoint_left.2 fun x hx hxF => ?_)
    obtain ⟨z, hz, hzF⟩ := not_disjoint_iff.1 h₁
    have hlt : u τ < u σ := hlev z hzF ▸ hb₁.lt_of_mem hz
    have hF : frontier (behind σ W) ⊆ W₁ := by
      obtain ⟨m, -, rfl⟩ := hb₁.component
      rw [upper, connectedComponentIn_eq hz]
      exact (isPreconnected_frontier hBo hBc hXc).subset_connectedComponentIn hzF
        fun y hy => hlt.trans_eq (hlev y hy).symm
    exact hd.notMem_of_mem_left (hF hxF) hx
  refine ⟨W', hW', hsub, ncard_lt_ncard ?_ (hh.finite.inter_of_left _)⟩
  exact ⟨fun x hx => ⟨hx.1, hsub hx.2⟩, fun h' => notMem_behind hW'.notMem (h' ⟨hτC, hτ⟩).2⟩

/-- Behind every side lies a side with one critical point. -/
lemma exists_leaf_behind (hh : IsSimpleHeight h C) {σ : Sphere2} {W : Set Sphere2}
    (hb : IsBranch h σ W) : ∃ u, (u = h ∨ u = -h) ∧
      ∃ τ A m, IsBranch u τ A ∧ C ∩ A = {m} ∧ A ⊆ behind σ W := by
  induction hn : (C ∩ behind σ W).ncard using Nat.strong_induction_on generalizing h σ W with
  | _ n ih =>
  subst hn
  have step : ∀ {u τ W₁}, (u = h ∨ u = -h) → IsBranch u τ W₁ → τ ∈ behind σ W →
      ∃ v, (v = h ∨ v = -h) ∧ ∃ τ' A m, IsBranch v τ' A ∧ C ∩ A = {m} ∧ A ⊆ behind σ W := by
    intro u τ W₁ hu hb₁ hτ
    obtain ⟨W', hW', hsub, hlt⟩ := hh.exists_behind_lt hb hτ hu hb₁
    obtain ⟨v, hv, τ', A, m, hA, hm, hAs⟩ := ih _ hlt (hh.of_eq_or_eq_neg hu) hW' rfl
    refine ⟨v, ?_, τ', A, m, hA, hm, hAs.trans hsub⟩
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp
  by_cases hbr : ∃ u, (u = h ∨ u = -h) ∧ ∃ τ ∈ behind σ W, ∃ W₁, IsBranch u τ W₁
  · obtain ⟨u, hu, τ, hτ, W₁, hb₁⟩ := hbr
    exact step hu hb₁ hτ
  have hWo := hb.isOpen hh.continuous
  have hσB : σ ∉ behind σ W := notMem_behind hb.notMem
  obtain ⟨w, hw, hW⟩ := hb.component
  -- nothing lowest is behind
  have hmin : ∀ μ ∈ behind σ W, μ ∈ closure {y | h y < h μ} := by
    intro μ hμ
    by_contra hμn
    refine hbr ⟨-h, Or.inr rfl, ?_⟩
    have hneg : μ ∉ closure {y | (-h) μ < (-h) y} := by simpa using hμn
    obtain ⟨c₀, hc₀⟩ := (isCompact_range hh.neg.continuous).bddBelow
    have huniv : {y | c₀ - 1 < (-h) y} = univ :=
      eq_univ_of_forall fun y => (sub_one_lt c₀).trans_le (hc₀ (mem_range_self y))
    have hy : σ ∈ upper (-h) (c₀ - 1) μ := by
      rw [upper, huniv, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
      exact mem_univ σ
    obtain ⟨τ, hτs, -, hbτ, hμτ, hστ⟩ := hh.neg.exists_branch_between (s := min ((-h) μ) ((-h) σ))
      (min_le_left _ _) (min_le_right _ _) hy fun K hK hKs hμK hσK => by
      rcases le_or_gt ((-h) σ) ((-h) μ) with hle | hlt
      · rw [min_eq_right hle] at hKs
        refine hμ ((hK.subset_connectedComponentIn hσK (fun z hz => ?_) :
          K ⊆ connectedComponentIn Wᶜ σ) hμK)
        intro hzW
        have h1 : -h σ ≤ -h z := hKs z hz
        linarith [hb.lt_of_mem hzW]
      · rw [min_eq_left hlt.le] at hKs
        obtain ⟨U, hU, hUo, hμU⟩ := _root_.eventually_nhds_iff.1
          (hh.neg.eventually_eq_of_le hneg)
        rcases isPreconnected_iff_subset_of_disjoint.1 hK U {μ}ᶜ hUo isClosed_singleton.isOpen_compl
          (fun z _ => (em (z = μ)).imp (by rintro rfl; exact hμU) id) (by
            rw [eq_empty_iff_forall_notMem]
            rintro z ⟨hzK, hzU, hzμ⟩
            exact hzμ (hU z hzU (hKs z hzK))) with h' | h'
        · exact hσB (hU σ (h' hσK) (hKs σ hσK) ▸ hμ)
        · exact h' hμK rfl
    refine ⟨τ, ?_, _, hbτ⟩
    have hτσ : -h τ < -h σ := hτs.trans_le (min_le_right _ _)
    have hσF : σ ∈ frontier (behind σ W) := by
      rw [(isOpen_behind hWo).frontier_eq]
      exact ⟨closure_mono subset_behind hb.mem_closure, hσB⟩
    have hFF : Disjoint (frontier (behind σ W)) (upper (-h) ((-h) τ) μ) := by
      rw [disjoint_left]
      intro z hz hz'
      refine hστ ?_
      rw [upper, connectedComponentIn_eq hz']
      refine (isPreconnected_frontier (isOpen_behind hWo)
        (isPreconnected_compl_connectedComponentIn_compl hb.isPreconnected
          ⟨w, hW ▸ mem_connectedComponentIn hw⟩ σ)
        (by rw [behind, compl_compl]; exact isPreconnected_connectedComponentIn)
        ).subset_connectedComponentIn hz (fun x hx => ?_) hσF
      show -h τ < -h x
      rw [hb.eq_of_mem_frontier hh.continuous hx]
      exact hτσ
    have hAB : upper (-h) ((-h) τ) μ ⊆ behind σ W :=
      hbτ.isPreconnected.subset_left_of_subset_union (isOpen_behind hWo)
        isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
        (fun x hx => (em (x ∈ behind σ W)).imp id fun hn hcl => hFF.notMem_of_mem_right hx
          (by rw [(isOpen_behind hWo).frontier_eq]; exact ⟨hcl, hn⟩))
        ⟨μ, hμτ, hμ⟩
    by_contra hτB
    have hτF : τ ∈ frontier (behind σ W) := by
      rw [(isOpen_behind hWo).frontier_eq]
      exact ⟨closure_mono hAB hbτ.mem_closure, hτB⟩
    exact hτσ.ne (by rw [hb.eq_of_mem_frontier hh.continuous hτF])
  have hWB : behind σ W = W := by
    refine subset_antisymm (fun x hx => by_contra fun hxW => ?_) subset_behind
    obtain ⟨μ, hμ, hmn⟩ := isClosed_closure.isCompact.exists_isMinOn
      ⟨x, subset_closure hx⟩ hh.continuous.continuousOn
    suffices hlt : h μ < h σ by
      have hμB : μ ∈ behind σ W := by_contra fun hn => hlt.ne (hb.eq_of_mem_frontier hh.continuous
        (by rw [(isOpen_behind hWo).frontier_eq]; exact ⟨hμ, hn⟩))
      obtain ⟨z, hz, hzlt⟩ := mem_closure_iff.1 (hmin μ hμB) _ (isOpen_behind hWo) hμB
      exact (hmn (subset_closure hz) : h μ ≤ h z).not_gt (show h z < h μ from hzlt)
    by_contra! hle
    -- the frontier of the side inside what is behind it
    obtain ⟨z, hzB, hz, hzW⟩ : ∃ z ∈ behind σ W, z ∈ closure W ∧ z ∉ W := by
      by_contra! hno
      have := (isPreconnected_compl_connectedComponentIn_compl hb.isPreconnected
        ⟨w, hW ▸ mem_connectedComponentIn hw⟩ σ : IsPreconnected (behind σ W))
      exact hxW (this.subset_of_closure_inter_subset hWo
        ⟨w, subset_behind (hW ▸ mem_connectedComponentIn hw), hW ▸ mem_connectedComponentIn hw⟩
        (fun z hz => hno z hz.2 hz.1) hx)
    have hzlev : h z = h σ := by
      subst hW
      exact ((le_of_mem_closure_upper hh.continuous hz).lt_or_eq.resolve_left
        fun h' => hzW (mem_upper_of_mem_closure hh.continuous hz h')).symm
    have hzC : z ∉ C := fun hzC => hσB (hh.injOn hzC (hh.mem_of_isBranch hb) hzlev ▸ hzB)
    have hzc : z ∈ closure {y | h y < h z} := by simpa using hh.below.mem_closure z hzC
    obtain ⟨y, hy, hlt⟩ := mem_closure_iff.1 hzc _ (isOpen_behind hWo) hzB
    exact ((hlt : h y < h z).trans_le (hzlev.le.trans hle)).not_ge (hmn (subset_closure hy))
  obtain ⟨m, ⟨hmC, hmW⟩, hmax⟩ := hh.exists_critical_mem hw
  refine ⟨h, Or.inl rfl, σ, W, m, hb, ?_, subset_behind⟩
  refine subset_antisymm (fun a ⟨haC, haW⟩ => ?_)
    (singleton_subset_iff.2 ⟨hmC, hW ▸ hmW⟩)
  by_contra hne
  have hext : ∀ x ∈ C ∩ W, x ∉ closure {y | h x < h y} := fun x hx hxc => by
    rcases hh.twin x hx.1 hxc (hmin x (subset_behind hx.2)) with ⟨W₁, h₁⟩ | ⟨W₁, h₁⟩
    exacts [hbr ⟨h, Or.inl rfl, x, subset_behind hx.2, W₁, h₁⟩,
      hbr ⟨-h, Or.inr rfl, x, subset_behind hx.2, W₁, h₁⟩]
  have hma : a ∈ upper h (h σ) m := by
    rw [upper, ← connectedComponentIn_eq hmW, ← upper, ← hW]
    exact haW
  obtain ⟨τ, hτ, W₁, h₁⟩ := hh.exists_branch_of_two_maxima hmC haC (Ne.symm hne) hma hmax
    (hext a ⟨haC, haW⟩)
  rw [upper, ← connectedComponentIn_eq hmW, ← upper, ← hW] at hτ
  exact hbr ⟨h, Or.inl rfl, τ, subset_behind hτ, W₁, h₁⟩

/-- With more than two critical points there are two disjoint sides with one critical point
each. -/
theorem exists_two_leaves (hh : IsSimpleHeight h C) (hC : 2 < C.ncard) :
    ∃ u u', (u = h ∨ u = -h) ∧ (u' = h ∨ u' = -h) ∧ ∃ σ σ' A A' m m',
      IsBranch u σ A ∧ IsBranch u' σ' A' ∧ C ∩ A = {m} ∧ C ∩ A' = {m'} ∧ Disjoint A A' := by
  obtain ⟨v, hv, σ, W, hb⟩ : ∃ v, (v = h ∨ v = -h) ∧ ∃ σ W, IsBranch v σ W := by
    by_contra! hno
    have hext : ∀ x ∈ C, x ∉ closure {y | h x < h y} ∨ x ∉ closure {y | h y < h x} := by
      intro x hx
      by_contra! hboth
      rcases hh.twin x hx hboth.1 hboth.2 with ⟨W, hW⟩ | ⟨W, hW⟩
      exacts [hno h (Or.inl rfl) x W hW, hno (-h) (Or.inr rfl) x W hW]
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := (two_lt_ncard_iff hh.finite).1 hC
    have pair : ∀ {u}, (u = h ∨ u = -h) → ∀ {x y}, x ∈ C → y ∈ C → x ≠ y →
        x ∉ closure {z | u x < u z} → y ∉ closure {z | u y < u z} → False := by
      intro u hu x y hx hy hxy hx' hy'
      have hus := hh.of_eq_or_eq_neg hu
      obtain ⟨c₀, hc₀⟩ := (isCompact_range hus.continuous).bddBelow
      have hy'' : y ∈ upper u (c₀ - 1) x := by
        rw [upper, show {z | c₀ - 1 < u z} = univ from eq_univ_of_forall fun z =>
          (sub_one_lt c₀).trans_le (hc₀ (mem_range_self z)), connectedComponentIn_univ,
          PreconnectedSpace.connectedComponent_eq_univ]
        exact mem_univ y
      obtain ⟨τ, -, W, hW⟩ := hus.exists_branch_of_two_maxima hx hy hxy hy'' hx' hy'
      exact hno u hu τ W hW
    have hl : ∀ {x}, x ∉ closure {y | h y < h x} → x ∉ closure {y | (-h) x < (-h) y} :=
      fun {x} hx => by simpa using hx
    rcases hext a ha with h1 | h1 <;> rcases hext b hb with h2 | h2 <;>
      rcases hext c hc with h3 | h3
    all_goals first
      | exact pair (Or.inl rfl) ha hb hab h1 h2
      | exact pair (Or.inl rfl) ha hc hac h1 h3
      | exact pair (Or.inl rfl) hb hc hbc h2 h3
      | exact pair (Or.inr rfl) ha hb hab (hl h1) (hl h2)
      | exact pair (Or.inr rfl) ha hc hac (hl h1) (hl h3)
      | exact pair (Or.inr rfl) hb hc hbc (hl h2) (hl h3)
  obtain ⟨W', hb', hd⟩ := hb.exists_other
  obtain ⟨u, hu, τ, A, m, hA, hm, hAs⟩ := (hh.of_eq_or_eq_neg hv).exists_leaf_behind hb
  obtain ⟨u', hu', τ', A', m', hA', hm', hAs'⟩ := (hh.of_eq_or_eq_neg hv).exists_leaf_behind hb'
  refine ⟨u, u', ?_, ?_, τ, τ', A, A', m, m', hA, hA', hm, hm',
    (hb.disjoint_behind hb' hd).mono hAs hAs'⟩
  · rcases hv with rfl | rfl <;> rcases hu with rfl | rfl <;> simp
  · rcases hv with rfl | rfl <;> rcases hu' with rfl | rfl <;> simp

end IsSimpleHeight

end Canon.Sphere2

end

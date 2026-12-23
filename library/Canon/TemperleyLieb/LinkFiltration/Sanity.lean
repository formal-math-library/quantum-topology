import Canon.TemperleyLieb.LinkFiltration
import Canon.Lemmas.TemperleyLieb.GeneratorAlgebra
import Canon.Lemmas.TemperleyLieb.GeneratorDiagram
import Canon.Lemmas.TemperleyLieb.LinkState

/-!
# Tests for the link-number filtration of the link module

The number of links of a link state is half the number of points that are not defects; it is
zero for the link state of the identity diagram and one for that of a generator, at most `n / 2`
in general, and every value up to `n / 2` is taken.

An element of the link module lies in `M_{n,p}` exactly when its coefficients vanish on the link
states with fewer than `p` links, and `M_{n,p}` is the span of the link states with at least `p`
links. The submodules decrease, `M_{n,0}` is the whole module, each `M_{n,p+1}` is strictly
smaller than `M_{n,p}` for `2 * p ≤ n`, and `M_{n,p}` is zero exactly for `2 * p > n`. The algebra
sends a link state with `p` links into `M_{n,p}`, and a generator sends the link state without
links into `M_{n,1}`. On two points the filtration is `0 ⊂ M_{2,1} ⊂ M_{2,0}`, with `M_{2,1}`
spanned by the link state with one link. On four points a generator sends a link state with one
link and two defects into `M_{4,2}`.
-/

namespace TemperleyLiebB.LinkFiltrationSanity

open Sum

universe u

/-! ### The number of links -/

section Links

variable {n : ℕ}

/-- The number of links is the number of points joined to a later point. -/
theorem links_eq (s : LinkState n) : s.links = (Finset.univ.filter fun j => j < s.1 j).card :=
  rfl

/-- A link state with `p` links has `n - 2 * p` defects. -/
theorem two_mul_links_add_card_defects (s : LinkState n) :
    2 * s.links + (Finset.univ.filter fun j => s.1 j = j).card = n := by
  obtain ⟨D, hD⟩ := s.2
  refine two_mul_card_lt_add_card_fixed fun j => ?_
  rw [← hD]
  exact topHalf_topHalf D.isPairing j

/-- A link state on `n` points has at most `n / 2` links. -/
theorem two_mul_links_le (s : LinkState n) : 2 * s.links ≤ n := by
  have := two_mul_links_add_card_defects s
  omega

/-- The link state of the identity diagram has no link. -/
theorem links_linkState_id : (Diagram.id n).linkState.links = 0 := by
  rw [links_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  exact lt_irrefl j

/-- The link state of a generator diagram has exactly one link. -/
theorem links_linkState_cupCap (i : ℕ) (h : i + 1 < n) :
    (Diagram.cupCap i h).linkState.links = 1 := by
  have hl : (Diagram.cupCap i h).linkState.1 ⟨i, Nat.lt_of_succ_lt h⟩ = ⟨i + 1, h⟩ :=
    topHalf_of_inr (cupCapPartner_inr_left i h)
  have hr : (Diagram.cupCap i h).linkState.1 ⟨i + 1, h⟩ = ⟨i, Nat.lt_of_succ_lt h⟩ :=
    topHalf_of_inr (cupCapPartner_inr_right i h)
  rw [links_eq, Finset.card_eq_one]
  refine ⟨⟨i, Nat.lt_of_succ_lt h⟩, ?_⟩
  ext j
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨-, hj⟩
    by_contra hne
    have h1 : (j : ℕ) ≠ i := fun e => hne (Fin.ext e)
    by_cases h2 : (j : ℕ) = i + 1
    · have e : j = ⟨i + 1, h⟩ := Fin.ext h2
      rw [e, hr, Fin.lt_def] at hj
      simp at hj
    · have e : (Diagram.cupCap i h).linkState.1 j = j :=
        topHalf_of_inl (cupCapPartner_inr_of_ne i h j h1 h2)
      rw [e] at hj
      exact lt_irrefl j hj
  · rintro rfl
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hl, Fin.lt_def]
    exact Nat.lt_succ_self i

/-- There is a diagram with `t` bottom and `n` top points without arcs between bottom points,
whenever `t ≤ n` and `n - t` is even. -/
theorem card_monicDiagram_pos : ∀ n t : ℕ, t ≤ n → Even (n - t) →
    0 < Fintype.card (MonicDiagram t n)
  | 0, t, ht, _ => by
    obtain rfl : t = 0 := Nat.le_zero.mp ht
    rw [MonicDiagram.card_self]
    exact Nat.one_pos
  | n + 1, 0, _, he => by
    rw [MonicDiagram.card_zero_succ]
    have hn : 1 ≤ n := by
      rcases n with _ | n
      · exact absurd he (by decide)
      · omega
    refine card_monicDiagram_pos n 1 hn ?_
    rw [Nat.even_sub hn]
    rw [Nat.sub_zero, Nat.even_add_one] at he
    simp [he]
  | n + 1, t + 1, ht, he => by
    rw [MonicDiagram.card_succ_succ]
    have h := card_monicDiagram_pos n t (Nat.le_of_succ_le_succ ht)
      (by rwa [Nat.succ_sub_succ] at he)
    omega

/-- **Every number of links up to `n / 2` occurs.** For `2 * p ≤ n` there is a link state on `n`
points with exactly `p` links: the top half of a diagram with `n - 2 * p` bottom points, all of
them joined to the top. -/
theorem exists_links_eq {p : ℕ} (h : 2 * p ≤ n) : ∃ s : LinkState n, s.links = p := by
  have hpos := card_monicDiagram_pos n (n - 2 * p) (Nat.sub_le _ _)
    (by rw [Nat.sub_sub_self h]; exact even_two_mul p)
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hpos
  let d : Diagram (n - 2 * p) n := x.1
  let s : LinkState n :=
    ⟨topHalf d.1, d.flip.comp d, funext (topHalf_stack_flipPartner d.isPairing)⟩
  refine ⟨s, ?_⟩
  have h1 := two_mul_links_add_card_defects s
  have h2 : (Finset.univ.filter fun j => s.1 j = j) =
      Finset.univ.filter fun j : Fin n => (d.1 (inr j)).isLeft = true :=
    Finset.filter_congr fun j _ => topHalf_eq_self_iff d.isPairing j
  have h3 : (Finset.univ.filter fun i : Fin (n - 2 * p) => (d.1 (inl i)).isRight = true) =
      Finset.univ := by
    refine Finset.filter_true_of_mem fun i _ => ?_
    obtain ⟨j, hj⟩ := x.2 i
    rw [hj]
    rfl
  rw [h2, card_inr_isLeft_eq d.isPairing, h3, Finset.card_univ, Fintype.card_fin] at h1
  omega

end Links

/-! ### The filtration -/

section Filtration

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

/-- **Membership.** A combination of link states lies in `M_{n,p}` exactly when its coefficients
vanish on the link states with fewer than `p` links. -/
theorem of_mem_linkFiltration_iff {p : ℕ} (v : LinkState n →₀ k) :
    linkModule.of k δ v ∈ linkFiltration k δ n p ↔ ∀ s : LinkState n, v s ≠ 0 → p ≤ s.links := by
  constructor
  · rintro ⟨w, hw, hwv⟩ s hs
    have e : w = v := hwv
    subst e
    exact hw (Finsupp.mem_support_iff.mpr hs)
  · intro h
    exact ⟨v, fun s hs => h s (Finsupp.mem_support_iff.mp hs), rfl⟩

/-- A link state lies in `M_{n,p}` exactly when it has at least `p` links. -/
theorem of_single_mem_linkFiltration_iff [Nontrivial k] {p : ℕ} (s : LinkState n) :
    linkModule.of k δ (Finsupp.single s 1) ∈ linkFiltration k δ n p ↔ p ≤ s.links := by
  rw [of_mem_linkFiltration_iff]
  constructor
  · intro h
    exact h s (by rw [Finsupp.single_eq_same]; exact one_ne_zero)
  · intro h s' hs'
    by_cases e : s' = s
    · rw [e]
      exact h
    · rw [Finsupp.single_eq_of_ne e] at hs'
      exact absurd rfl hs'

/-- **`M_{n,p}` is the linear span of the link states with at least `p` links.** -/
theorem mem_linkFiltration_iff_span {p : ℕ} (v : linkModule k δ n) :
    v ∈ linkFiltration k δ n p ↔
      ∃ w ∈ Submodule.span k
        ((fun s : LinkState n => Finsupp.single s (1 : k)) '' {s | p ≤ s.links}),
        linkModule.of k δ w = v := by
  rw [← Finsupp.supported_eq_span_single]
  rfl

/-- `M_{n,0}` is the whole link module. -/
theorem linkFiltration_zero : linkFiltration k δ n 0 = ⊤ := by
  refine eq_top_iff.mpr fun v _ => ?_
  exact (of_mem_linkFiltration_iff (δ := δ) (p := 0) v).mpr fun s _ => Nat.zero_le _

/-- **The submodules decrease**: `M_{n,q} ⊆ M_{n,p}` for `p ≤ q`. -/
theorem linkFiltration_antitone : Antitone (linkFiltration k δ n) := by
  rintro p q hpq _ ⟨w, hw, rfl⟩
  exact ⟨w, fun s hs => le_trans hpq (hw hs), rfl⟩

/-- Beyond `n / 2` the filtration is zero: no link state has more than `n / 2` links. -/
theorem linkFiltration_eq_bot {p : ℕ} (h : n < 2 * p) : linkFiltration k δ n p = ⊥ := by
  refine eq_bot_iff.mpr ?_
  rintro _ ⟨w, hw, rfl⟩
  have hw0 : w = 0 := by
    ext s
    by_contra hs
    have h1 : p ≤ s.links := hw (Finsupp.mem_support_iff.mpr hs)
    have h2 := two_mul_links_le s
    omega
  rw [hw0]
  exact zero_mem _

/-- **The filtration is strict**: for `2 * p ≤ n` a link state with exactly `p` links lies in
`M_{n,p}` and not in `M_{n,p+1}`. -/
theorem linkFiltration_succ_lt [Nontrivial k] {p : ℕ} (h : 2 * p ≤ n) :
    linkFiltration k δ n (p + 1) < linkFiltration k δ n p := by
  refine lt_of_le_of_ne (linkFiltration_antitone (Nat.le_succ p)) fun e => ?_
  obtain ⟨s, hs⟩ := exists_links_eq h
  have h1 : linkModule.of k δ (Finsupp.single s 1) ∈ linkFiltration k δ n p :=
    (of_single_mem_linkFiltration_iff s).mpr hs.ge
  rw [← e, of_single_mem_linkFiltration_iff] at h1
  omega

/-- `M_{n,p}` is zero exactly when `2 * p > n`: the filtration has `⌊n/2⌋ + 1` non-zero
steps. -/
theorem linkFiltration_eq_bot_iff [Nontrivial k] {p : ℕ} :
    linkFiltration k δ n p = ⊥ ↔ n < 2 * p := by
  refine ⟨fun e => ?_, linkFiltration_eq_bot⟩
  by_contra hn
  have h := linkFiltration_succ_lt (k := k) (δ := δ) (Nat.le_of_not_lt hn)
  rw [e] at h
  exact not_lt_bot h

/-- **The action never reduces the number of links.** The algebra sends a link state with `p`
links into `M_{n,p}`. -/
theorem smul_of_single_mem (x : TL k δ n) (s : LinkState n) :
    x • linkModule.of k δ (Finsupp.single s 1) ∈ linkFiltration k δ n s.links :=
  (linkFiltration k δ n s.links).smul_mem x
    ((of_mem_linkFiltration_iff _).mpr fun s' hs' => by
      by_cases e : s' = s
      · rw [e]
      · rw [Finsupp.single_eq_of_ne e] at hs'
        exact absurd rfl hs')

/-- **A generator closes two defects.** It sends the link state without links into `M_{n,1}`. -/
theorem gen_smul_of_linkState_id_mem (i : ℕ) (h : i + 1 < n) :
    TL.gen k δ i h • linkModule.of k δ (Finsupp.single (Diagram.id n).linkState 1) ∈
      linkFiltration k δ n 1 := by
  have e : TL.gen k δ i h • linkModule.of k δ (Finsupp.single (Diagram.id n).linkState 1) =
      linkModule.of k δ (Finsupp.single (Diagram.cupCap i h).linkState 1) := by
    rw [TL.gen_eq]
    change linkModule.of k δ (linkAct k δ n (TL.basis k δ n (Diagram.cupCap i h))
      (Finsupp.single (Diagram.id n).linkState 1)) = _
    rw [TL.basis_apply, linkAct_single_single, LinkState.concat_eq _ (Diagram.id n) rfl,
      Diagram.id_comp, Diagram.loops_id_left, pow_zero, mul_one, mul_one]
  rw [e, of_mem_linkFiltration_iff]
  intro s hs
  by_cases e' : s = (Diagram.cupCap i h).linkState
  · rw [e', links_linkState_cupCap]
  · rw [Finsupp.single_eq_of_ne e'] at hs
    exact absurd rfl hs

end Filtration

/-! ### Two points -/

section Values

/-- On two points the link state with one link lies in `M_{2,1}`. -/
theorem of_single_cupCap_mem_two :
    linkModule.of ℚ 2 (Finsupp.single
      (Diagram.cupCap (n := 2) 0 (Nat.lt_succ_self 1)).linkState 1) ∈ linkFiltration ℚ 2 2 1 :=
  (of_single_mem_linkFiltration_iff _).mpr (links_linkState_cupCap 0 _).ge

/-- On two points the link state with two defects does not lie in `M_{2,1}`. -/
theorem of_single_id_not_mem_two :
    linkModule.of ℚ 2 (Finsupp.single (Diagram.id 2).linkState 1) ∉ linkFiltration ℚ 2 2 1 := by
  rw [of_single_mem_linkFiltration_iff, links_linkState_id]
  exact Nat.not_succ_le_zero 0

/-- On two points `M_{2,0}` is the whole link module. -/
theorem linkFiltration_two_zero : linkFiltration ℚ 2 2 0 = ⊤ :=
  linkFiltration_zero

/-- On two points `M_{2,2}` is zero. -/
theorem linkFiltration_two_two : linkFiltration ℚ 2 2 2 = ⊥ :=
  linkFiltration_eq_bot (by decide)

/-- On two points the filtration is `0 ⊂ M_{2,1} ⊂ M_{2,0}`, with two strict steps. -/
theorem linkFiltration_two_chain :
    (⊥ : Submodule (TL ℚ 2 2) (linkModule ℚ 2 2)) < linkFiltration ℚ 2 2 1 ∧
      linkFiltration ℚ 2 2 1 < linkFiltration ℚ 2 2 0 :=
  ⟨bot_lt_iff_ne_bot.mpr fun e => by
      have := (linkFiltration_eq_bot_iff (k := ℚ) (δ := 2) (n := 2) (p := 1)).mp e
      omega,
    linkFiltration_succ_lt (by decide)⟩

/-- On four points the link state with the one link `0`–`1` does not lie in `M_{4,2}`. -/
theorem of_single_cupCap_not_mem_four :
    linkModule.of ℚ 2 (Finsupp.single (Diagram.cupCap (n := 4) 0 (by decide)).linkState 1) ∉
      linkFiltration ℚ 2 4 2 := by
  rw [of_single_mem_linkFiltration_iff, links_linkState_cupCap]
  decide

/-- **Two defects are closed at a time.** On four points the generator at the points `2`, `3`
sends the link state with the one link `0`–`1` into `M_{4,2}`: the two defects become a second
link. -/
theorem gen_smul_of_single_cupCap_mem_four :
    TL.gen ℚ 2 2 (show 2 + 1 < 4 by decide) •
        linkModule.of ℚ 2 (Finsupp.single (Diagram.cupCap (n := 4) 0 (by decide)).linkState 1) ∈
      linkFiltration ℚ 2 4 2 := by
  have e : TL.gen ℚ 2 2 (show 2 + 1 < 4 by decide) •
        linkModule.of ℚ 2 (Finsupp.single (Diagram.cupCap (n := 4) 0 (by decide)).linkState 1) =
      linkModule.of ℚ 2 (Finsupp.single ((Diagram.cupCap (n := 4) 0 (by decide)).comp
        (Diagram.cupCap 2 (by decide))).linkState
        (2 ^ (Diagram.cupCap (n := 4) 0 (by decide)).loops (Diagram.cupCap 2 (by decide)))) := by
    rw [TL.gen_eq]
    change linkModule.of ℚ 2 (linkAct ℚ 2 4 (TL.basis ℚ 2 4 (Diagram.cupCap 2 (by decide)))
      (Finsupp.single (Diagram.cupCap (n := 4) 0 (by decide)).linkState 1)) = _
    rw [TL.basis_apply, linkAct_single_single, LinkState.concat_eq _ _ rfl, mul_one, one_mul]
  rw [e, of_mem_linkFiltration_iff]
  intro s hs
  by_cases e' : s = ((Diagram.cupCap (n := 4) 0 (by decide)).comp
      (Diagram.cupCap 2 (by decide))).linkState
  · rw [e']
    decide
  · rw [Finsupp.single_eq_of_ne e'] at hs
    exact absurd rfl hs

end Values

end TemperleyLiebB.LinkFiltrationSanity

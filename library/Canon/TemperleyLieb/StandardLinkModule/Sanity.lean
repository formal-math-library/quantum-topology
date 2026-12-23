import Canon.TemperleyLieb.StandardLinkModule
import Canon.TemperleyLieb.LinkFiltration.Sanity
import Canon.TemperleyLieb.LinkModule.Sanity

/-!
# Tests for the standard modules as quotients of the link module

Every element of `V_{n,p}` is the coset of an element of `M_{n,p}`, and a coset is zero exactly
when the element lies in `M_{n,p+1}`. The cosets of the link states with exactly `p` links span
`V_{n,p}` and are linearly independent, so that they form a basis. The algebra acts on cosets
through its action on the link module: a diagram sends the coset of a link state with `p` links
to the coset of the glued link state, times `δ` for every closed loop, and to zero when the glued
link state has more than `p` links. `V_{n,p}` is zero for `2 * p > n` and not zero for
`2 * p ≤ n`.

On two points `V_{2,0}` is spanned by the coset of the link state with two defects, on which the
generator acts by zero, and `V_{2,1}` by the coset of the link state with one link, on which the
generator acts by `δ`. On three points the generators exchange the cosets of the two link states
with one link, as they do in the link module.
-/

namespace TemperleyLiebB.StandardLinkModuleSanity

open LinkFiltrationSanity LinkModuleSanity

universe u

section General

variable {k : Type u} [CommRing k] {δ : k} {n p : ℕ}

/-- Every element of `V_{n,p}` is the coset of an element of `M_{n,p}`. -/
theorem exists_mk_eq (x : standardLinkModule k δ n p) :
    ∃ (v : linkModule k δ n) (hv : v ∈ linkFiltration k δ n p),
      standardLinkModule.mk k δ v hv = x := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨v, hv, rfl⟩

/-- **The quotient by `M_{n,p+1}`.** The coset of an element of `M_{n,p}` is zero exactly when
the element lies in `M_{n,p+1}`. -/
theorem mk_eq_zero_iff (v : linkModule k δ n) (hv : v ∈ linkFiltration k δ n p) :
    standardLinkModule.mk k δ v hv = 0 ↔ v ∈ linkFiltration k δ n (p + 1) :=
  Submodule.Quotient.mk_eq_zero _

/-- Taking cosets is additive. -/
theorem mk_add (v w : linkModule k δ n) (hv : v ∈ linkFiltration k δ n p)
    (hw : w ∈ linkFiltration k δ n p) :
    standardLinkModule.mk k δ (v + w) ((linkFiltration k δ n p).add_mem hv hw) =
      standardLinkModule.mk k δ v hv + standardLinkModule.mk k δ w hw :=
  rfl

/-- **The algebra acts on cosets through its action on the link module.** -/
theorem smul_mk (x : TL k δ n) (v : linkModule k δ n) (hv : v ∈ linkFiltration k δ n p) :
    x • standardLinkModule.mk k δ v hv =
      standardLinkModule.mk k δ (x • v) ((linkFiltration k δ n p).smul_mem x hv) :=
  rfl

/-- Two elements of `M_{n,p}` have the same coset exactly when they differ by an element of
`M_{n,p+1}`. -/
theorem mk_eq_mk_iff (v w : linkModule k δ n) (hv : v ∈ linkFiltration k δ n p)
    (hw : w ∈ linkFiltration k δ n p) :
    standardLinkModule.mk k δ v hv = standardLinkModule.mk k δ w hw ↔
      v - w ∈ linkFiltration k δ n (p + 1) :=
  Submodule.Quotient.eq _

/-- **The cosets of the link states with exactly `p` links span `V_{n,p}`.** Every element is
the coset of a combination of link states with exactly `p` links. -/
theorem exists_eq_mk_of_links_eq (x : standardLinkModule k δ n p) :
    ∃ w : LinkState n →₀ k, (∀ s, w s ≠ 0 → s.links = p) ∧
      ∃ hw : linkModule.of k δ w ∈ linkFiltration k δ n p,
        x = standardLinkModule.mk k δ (linkModule.of k δ w) hw := by
  classical
  obtain ⟨v, hv, rfl⟩ := exists_mk_eq x
  let w₀ : LinkState n →₀ k := v
  have hw₀ : ∀ s, w₀ s ≠ 0 → p ≤ s.links := (of_mem_linkFiltration_iff (δ := δ) w₀).mp hv
  let w : LinkState n →₀ k := w₀.filter fun s => s.links = p
  have hpos : ∀ s, s.links = p → w s = w₀ s := fun s h => Finsupp.filter_apply_pos _ _ h
  have hneg : ∀ s, ¬ s.links = p → w s = 0 := fun s h => Finsupp.filter_apply_neg _ _ h
  have hw : ∀ s, w s ≠ 0 → s.links = p := by
    intro s hs
    by_contra h
    exact hs (hneg s h)
  have hmem : linkModule.of k δ w ∈ linkFiltration k δ n p :=
    (of_mem_linkFiltration_iff w).mpr fun s hs => (hw s hs).ge
  refine ⟨w, hw, hmem, ?_⟩
  rw [mk_eq_mk_iff]
  have e : v - linkModule.of k δ w = linkModule.of k δ (w₀ - w) := rfl
  rw [e, of_mem_linkFiltration_iff]
  intro s hs
  rw [Finsupp.sub_apply] at hs
  have h2 : s.links ≠ p := by
    intro h
    apply hs
    rw [hpos s h, sub_self]
  have h1 : w₀ s ≠ 0 := by
    intro h0
    apply hs
    rw [hneg s h2, h0, sub_zero]
  have h3 := hw₀ s h1
  omega

/-- **The cosets of the link states with exactly `p` links are linearly independent.** A
combination of such link states whose coset is zero is zero. -/
theorem eq_zero_of_mk_eq_zero (w : LinkState n →₀ k) (hw : ∀ s, w s ≠ 0 → s.links = p)
    (hmem : linkModule.of k δ w ∈ linkFiltration k δ n p)
    (h : standardLinkModule.mk k δ (linkModule.of k δ w) hmem = 0) : w = 0 := by
  rw [mk_eq_zero_iff, of_mem_linkFiltration_iff] at h
  ext s
  by_contra hs
  have h1 := hw s hs
  have h2 := h s hs
  omega

/-- **A diagram acts on the coset of a link state by gluing.** The coset of a link state is sent
to the coset of the glued link state, times `δ` to the number of closed loops. -/
theorem basis_smul_mk_single (d : Diagram n n) (s : LinkState n)
    (hs : linkModule.of k δ (Finsupp.single s 1) ∈ linkFiltration k δ n p)
    (hs' : linkModule.of k δ (Finsupp.single (s.concat d).1 (δ ^ (s.concat d).2)) ∈
      linkFiltration k δ n p) :
    TL.basis k δ n d • standardLinkModule.mk k δ (linkModule.of k δ (Finsupp.single s 1)) hs =
      standardLinkModule.mk k δ
        (linkModule.of k δ (Finsupp.single (s.concat d).1 (δ ^ (s.concat d).2))) hs' := by
  rw [smul_mk, mk_eq_mk_iff, basis_smul_of_single, one_mul, sub_self]
  exact zero_mem _

/-- **Gluing that creates a further link gives zero.** If the glued link state has more than `p`
links, the diagram sends the coset of the link state to zero. -/
theorem basis_smul_mk_single_eq_zero (d : Diagram n n) (s : LinkState n)
    (hs : linkModule.of k δ (Finsupp.single s 1) ∈ linkFiltration k δ n p)
    (h : p < (s.concat d).1.links) :
    TL.basis k δ n d • standardLinkModule.mk k δ (linkModule.of k δ (Finsupp.single s 1)) hs =
      0 := by
  rw [smul_mk, mk_eq_zero_iff, basis_smul_of_single, one_mul, of_mem_linkFiltration_iff]
  intro s' hs'
  by_cases e : s' = (s.concat d).1
  · rw [e]
    exact h
  · rw [Finsupp.single_eq_of_ne e] at hs'
    exact absurd rfl hs'

/-- Beyond `n / 2` the standard module is zero. -/
theorem subsingleton_of_lt (h : n < 2 * p) : Subsingleton (standardLinkModule k δ n p) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨v, hv, rfl⟩ := exists_mk_eq x
  obtain ⟨w, hw, rfl⟩ := exists_mk_eq y
  rw [linkFiltration_eq_bot h, Submodule.mem_bot] at hv hw
  subst hv
  subst hw
  rfl

/-- **`V_{n,p}` is not zero for `2 * p ≤ n`**: the coset of a link state with exactly `p` links
is not zero. -/
theorem exists_mk_ne_zero [Nontrivial k] (h : 2 * p ≤ n) :
    ∃ (s : LinkState n) (hs : linkModule.of k δ (Finsupp.single s 1) ∈ linkFiltration k δ n p),
      standardLinkModule.mk k δ (linkModule.of k δ (Finsupp.single s 1)) hs ≠ 0 := by
  obtain ⟨s, hs⟩ := exists_links_eq h
  refine ⟨s, (of_single_mem_linkFiltration_iff s).mpr hs.ge, ?_⟩
  rw [Ne, mk_eq_zero_iff, of_single_mem_linkFiltration_iff]
  omega

end General

/-! ### Two and three points -/

section Values

/-- On two points the generator sends the coset in `V_{2,0}` of the link state with two defects
to zero: gluing closes the two defects into a link. -/
theorem gen_smul_mk_defects_two
    (h : linkModule.of ℚ 2 (Finsupp.single (Diagram.id 2).linkState 1) ∈ linkFiltration ℚ 2 2 0) :
    TL.gen ℚ 2 0 (Nat.lt_succ_self 1) •
      standardLinkModule.mk ℚ 2 (linkModule.of ℚ 2 (Finsupp.single (Diagram.id 2).linkState 1)) h =
        0 := by
  rw [smul_mk, mk_eq_zero_iff, gen_smul_of_defects_two]
  exact of_single_cupCap_mem_two

/-- The coset in `V_{2,0}` of the link state with two defects is not zero. -/
theorem mk_defects_two_ne_zero
    (h : linkModule.of ℚ 2 (Finsupp.single (Diagram.id 2).linkState 1) ∈ linkFiltration ℚ 2 2 0) :
    standardLinkModule.mk ℚ 2 (linkModule.of ℚ 2 (Finsupp.single (Diagram.id 2).linkState 1)) h ≠
      0 := by
  rw [Ne, mk_eq_zero_iff]
  exact of_single_id_not_mem_two

/-- **`V_{2,0}` has rank one**: every element is a multiple of the coset of the link state with
two defects. -/
theorem exists_eq_mk_defects_two (x : standardLinkModule ℚ 2 2 0) :
    ∃ (c : ℚ) (h : linkModule.of ℚ 2 (Finsupp.single (Diagram.id 2).linkState c) ∈
        linkFiltration ℚ 2 2 0),
      x = standardLinkModule.mk ℚ 2
        (linkModule.of ℚ 2 (Finsupp.single (Diagram.id 2).linkState c)) h := by
  obtain ⟨w, hw, hmem, rfl⟩ := exists_eq_mk_of_links_eq x
  have e : w = Finsupp.single (Diagram.id 2).linkState (w (Diagram.id 2).linkState) := by
    ext s
    rcases linkState_two s with rfl | rfl
    · rw [Finsupp.single_eq_same]
    · have hne : (Diagram.cupCap (n := 2) 0 (Nat.lt_succ_self 1)).linkState ≠
          (Diagram.id 2).linkState := by decide
      rw [Finsupp.single_eq_of_ne hne]
      by_contra h
      have := hw _ h
      rw [links_linkState_cupCap] at this
      exact one_ne_zero this
  refine ⟨w (Diagram.id 2).linkState, e ▸ hmem, ?_⟩
  congr 1

/-- On two points the generator multiplies the coset in `V_{2,1}` of the link state with one
link by the loop value. -/
theorem gen_smul_mk_link_two
    (h : linkModule.of ℚ 2 (Finsupp.single
      (Diagram.cupCap (n := 2) 0 (Nat.lt_succ_self 1)).linkState 1) ∈ linkFiltration ℚ 2 2 1)
    (h' : linkModule.of ℚ 2 (Finsupp.single
      (Diagram.cupCap (n := 2) 0 (Nat.lt_succ_self 1)).linkState 2) ∈ linkFiltration ℚ 2 2 1) :
    TL.gen ℚ 2 0 (Nat.lt_succ_self 1) •
      standardLinkModule.mk ℚ 2 (linkModule.of ℚ 2 (Finsupp.single
        (Diagram.cupCap (n := 2) 0 (Nat.lt_succ_self 1)).linkState 1)) h =
      standardLinkModule.mk ℚ 2 (linkModule.of ℚ 2 (Finsupp.single
        (Diagram.cupCap (n := 2) 0 (Nat.lt_succ_self 1)).linkState 2)) h' := by
  rw [smul_mk, mk_eq_mk_iff, gen_smul_of_link_two, sub_self]
  exact zero_mem _

/-- The coset in `V_{2,1}` of the link state with one link is not zero. -/
theorem mk_link_two_ne_zero
    (h : linkModule.of ℚ 2 (Finsupp.single
      (Diagram.cupCap (n := 2) 0 (Nat.lt_succ_self 1)).linkState 1) ∈ linkFiltration ℚ 2 2 1) :
    standardLinkModule.mk ℚ 2 (linkModule.of ℚ 2 (Finsupp.single
      (Diagram.cupCap (n := 2) 0 (Nat.lt_succ_self 1)).linkState 1)) h ≠ 0 := by
  rw [Ne, mk_eq_zero_iff, of_single_mem_linkFiltration_iff, links_linkState_cupCap]
  decide

/-- **`V_{2,1}` has rank one**: every element is a multiple of the coset of the link state with
one link. -/
theorem exists_eq_mk_link_two (x : standardLinkModule ℚ 2 2 1) :
    ∃ (c : ℚ) (h : linkModule.of ℚ 2 (Finsupp.single
        (Diagram.cupCap (n := 2) 0 (Nat.lt_succ_self 1)).linkState c) ∈ linkFiltration ℚ 2 2 1),
      x = standardLinkModule.mk ℚ 2 (linkModule.of ℚ 2 (Finsupp.single
        (Diagram.cupCap (n := 2) 0 (Nat.lt_succ_self 1)).linkState c)) h := by
  obtain ⟨w, hw, hmem, rfl⟩ := exists_eq_mk_of_links_eq x
  have e : w = Finsupp.single (Diagram.cupCap (n := 2) 0 (Nat.lt_succ_self 1)).linkState
      (w (Diagram.cupCap (n := 2) 0 (Nat.lt_succ_self 1)).linkState) := by
    ext s
    rcases linkState_two s with rfl | rfl
    · have hne : (Diagram.id 2).linkState ≠
          (Diagram.cupCap (n := 2) 0 (Nat.lt_succ_self 1)).linkState := by decide
      rw [Finsupp.single_eq_of_ne hne]
      by_contra h
      have := hw _ h
      rw [links_linkState_id] at this
      exact zero_ne_one this
    · rw [Finsupp.single_eq_same]
  refine ⟨w (Diagram.cupCap (n := 2) 0 (Nat.lt_succ_self 1)).linkState, e ▸ hmem, ?_⟩
  congr 1

/-- On three points the generator at `0` sends the coset in `V_{3,1}` of the link state with the
link `1`–`2` to the coset of the link state with the link `0`–`1`. -/
theorem gen_zero_smul_mk_link_right
    (h : linkModule.of ℚ 2 (Finsupp.single
      (Diagram.cupCap (n := 3) 1 (by decide)).linkState 1) ∈ linkFiltration ℚ 2 3 1)
    (h' : linkModule.of ℚ 2 (Finsupp.single
      (Diagram.cupCap (n := 3) 0 (by decide)).linkState 1) ∈ linkFiltration ℚ 2 3 1) :
    TL.gen ℚ 2 0 (show 0 + 1 < 3 by decide) •
      standardLinkModule.mk ℚ 2 (linkModule.of ℚ 2 (Finsupp.single
        (Diagram.cupCap (n := 3) 1 (by decide)).linkState 1)) h =
      standardLinkModule.mk ℚ 2 (linkModule.of ℚ 2 (Finsupp.single
        (Diagram.cupCap (n := 3) 0 (by decide)).linkState 1)) h' := by
  rw [smul_mk, mk_eq_mk_iff, gen_zero_smul_of_link_right, sub_self]
  exact zero_mem _

end Values

end TemperleyLiebB.StandardLinkModuleSanity

import Canon.Published2.OrderedGroup.RelativelyConvex
import Canon.Lemmas.OrderedGroup.Cone
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Group.Action.End
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Algebra.Order.GroupWithZero.OrderIso
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for relatively convex subgroups

A subgroup is relatively convex exactly when it is left-orderable and its left cosets have an
invariant ordering. Stabilisers of order-preserving actions have such an ordering, and they need
not be normal: an example is the stabiliser of zero among the order-preserving bijections of the
rational numbers. The even numbers are not relatively convex in the integers.
-/

namespace Published2.OrderedGroup.RelativelyConvexTests

variable {G : Type*} [Group G] {C : Subgroup G}

/-- For a linear order the convex subsets are the order-connected ones. -/
theorem isConvex_lt_iff {α : Type*} [LinearOrder α] {S : Set α} :
    IsConvex (· < ·) S ↔ S.OrdConnected := by
  refine ⟨fun h => ⟨fun g hg k hk f hf => ?_⟩, fun h g hg k hk f hgf hfk =>
    h.out hg hk ⟨hgf.le, hfk.le⟩⟩
  rcases hf.1.eq_or_lt with rfl | hgf
  · exact hg
  · rcases hf.2.eq_or_lt with rfl | hfk
    exacts [hk, h g hg k hk f hgf hfk]

/-- Problem 2.9 of Clay and Rolfsen: of two subgroups that are convex for the same left ordering,
one contains the other. -/
theorem le_total_of_isConvex {r : G → G → Prop} (hr : Group.IsLeftOrdering r) {C D : Subgroup G}
    (hC : IsConvex r (C : Set G)) (hD : IsConvex r (D : Set G)) : C ≤ D ∨ D ≤ C := by
  obtain ⟨hr, hmul⟩ := hr
  have hinv {g : G} : r 1 g⁻¹ ↔ r g 1 := LeftInvariantOrder.one_lt_inv_iff hmul g
  by_contra! h
  obtain ⟨c, hc, hcD⟩ := SetLike.not_le_iff_exists.1 h.1
  obtain ⟨d, hd, hdC⟩ := SetLike.not_le_iff_exists.1 h.2
  wlog hc1 : r 1 c generalizing c
  · refine this c⁻¹ (inv_mem hc) (by simpa using hcD) (hinv.2 ?_)
    rcases trichotomous_of r 1 c with h | rfl | h
    exacts [absurd h hc1, absurd D.one_mem hcD, h]
  wlog hd1 : r 1 d generalizing d
  · refine this d⁻¹ (inv_mem hd) (by simpa using hdC) (hinv.2 ?_)
    rcases trichotomous_of r 1 d with h | rfl | h
    exacts [absurd h hd1, absurd C.one_mem hdC, h]
  rcases trichotomous_of r c d with h | rfl | h
  · exact hcD (hD 1 D.one_mem d hd c hc1 h)
  · exact hcD hd
  · exact hdC (hC 1 C.one_mem c hc d hd1 h)

/-- A subgroup whose left cosets have an invariant ordering contains every element that has a
non-trivial power in it. -/
theorem mem_of_pow_mem {s : G ⧸ C → G ⧸ C → Prop} (hs : IsCosetOrdering C s) {g : G} {n : ℕ}
    (hn : n ≠ 0) (hg : g ^ n ∈ C) : g ∈ C := by
  obtain ⟨hs, hmul⟩ := hs
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h0 : ((g ^ (n + 1) : G) : G ⧸ C) = (1 : G) := (QuotientGroup.eq.2 (by simpa using hg)).symm
  have hstep {a b : G} (h : s a b) : s (g * a : G) (g * b : G) := hmul g a b h
  rcases trichotomous_of s ((1 : G) : G ⧸ C) (g : G ⧸ C) with h | h | h
  · have key (k : ℕ) : s (1 : G) (g ^ (k + 1) : G) := by
      induction k with
      | zero => simpa using h
      | succ k ih => exact _root_.trans h (by simpa [pow_succ' g (k + 1)] using hstep ih)
    exact absurd (h0 ▸ key n) (irrefl _)
  · simpa using QuotientGroup.eq.1 h
  · have key (k : ℕ) : s (g ^ (k + 1) : G) (1 : G) := by
      induction k with
      | zero => simpa using h
      | succ k ih => exact _root_.trans (by simpa [pow_succ' g (k + 1)] using hstep ih) h
    exact absurd (h0 ▸ key n) (irrefl _)

/-- The left cosets of a convex subgroup of a left-ordered group have an invariant ordering, in
which `gC` is below `hC` when the cosets are different and `g` is below `h`. -/
theorem exists_isCosetOrdering {r : G → G → Prop} (hr : Group.IsLeftOrdering r)
    (hC : IsConvex r (C : Set G)) : ∃ s, IsCosetOrdering C s ∧
      ∀ g h : G, s g h ↔ (g : G ⧸ C) ≠ h ∧ r g h := by
  obtain ⟨hr, hmul⟩ := hr
  have hstep {g h : G} (f : G) (hgh : r g h) : r (f * g) (f * h) := hmul f g h hgh
  have h1 {g g' h : G} (hg : (g : G ⧸ C) = g') (hne : (g : G ⧸ C) ≠ h) (hgh : r g h) : r g' h := by
    rcases trichotomous_of r g' h with h' | rfl | h'
    · exact h'
    · exact absurd hg hne
    · exact absurd (QuotientGroup.eq.2 (hC 1 C.one_mem _ (QuotientGroup.eq.1 hg) _
        (by simpa using hstep g⁻¹ hgh) (hstep g⁻¹ h'))) hne
  have h2 {g h h' : G} (hh : (h : G ⧸ C) = h') (hne : (g : G ⧸ C) ≠ h) (hgh : r g h) : r g h' := by
    rcases trichotomous_of r g h' with h'' | rfl | h''
    · exact h''
    · exact absurd hh.symm hne
    · exact absurd (QuotientGroup.eq.2 (hC _ (QuotientGroup.eq.1 hh) 1 C.one_mem _
        (hstep h⁻¹ h'') (by simpa using hstep h⁻¹ hgh))) hne.symm
  have key (g h : G) : ((g : G ⧸ C) ≠ h ∧ r (g : G ⧸ C).out (h : G ⧸ C).out) ↔
      (g : G ⧸ C) ≠ h ∧ r g h := by
    refine and_congr_right fun hne => ⟨fun hgh => ?_, fun hgh => ?_⟩
    · exact h2 (QuotientGroup.out_eq' _) (by simpa using hne)
        (h1 (QuotientGroup.out_eq' _) (by simpa using hne) hgh)
    · exact h2 (QuotientGroup.out_eq' _).symm (by simpa using hne)
        (h1 (QuotientGroup.out_eq' _).symm hne hgh)
  refine ⟨fun x y => x ≠ y ∧ r x.out y.out, ⟨LeftInvariantOrder.isStrictTotalOrder_of _
    (fun _ h => h.1 rfl) (fun x y z hxy hyz => ⟨?_, _root_.trans hxy.2 hyz.2⟩)
    fun x y => ?_, fun f x y hxy => ?_⟩, key⟩
  · rintro rfl
    exact asymm_of r hxy.2 hyz.2
  · rcases trichotomous_of r x.out y.out with h | h | h
    · by_cases hxy : x = y
      exacts [Or.inr (Or.inl hxy), Or.inl ⟨hxy, h⟩]
    · exact Or.inr (Or.inl (Quotient.out_injective h))
    · by_cases hxy : x = y
      exacts [Or.inr (Or.inl hxy), Or.inr (Or.inr ⟨Ne.symm hxy, h⟩)]
  · induction x using QuotientGroup.induction_on with | _ g
    induction y using QuotientGroup.induction_on with | _ h
    rw [key] at hxy
    exact (key (f * g) (f * h)).2 ⟨fun h => hxy.1 (smul_left_cancel f h), hmul _ _ _ hxy.2⟩

/-- Problem 2.13 of Clay and Rolfsen: a subgroup is relatively convex exactly when it is
left-orderable and its left cosets have an invariant ordering. -/
theorem isRelativelyConvex_iff : IsRelativelyConvex (C : Set G) ↔
    Group.IsLeftOrderable C ∧ ∃ s, IsCosetOrdering C s := by
  refine ⟨fun ⟨r, hr, hC⟩ => ⟨⟨fun g h => r g h, LeftInvariantOrder.isStrictTotalOrder_of _
    (fun _ => hr.1.irrefl _) (fun _ _ _ => hr.1.trans _ _ _) fun g h => ?_,
    fun _ _ _ => hr.2 _ _ _⟩, (exists_isCosetOrdering hr hC).imp fun _ h => h.1⟩,
    fun ⟨⟨r, hr, hmulr⟩, s, hs, hmul⟩ => ?_⟩
  · have := hr.1
    simpa only [Subtype.ext_iff] using trichotomous_of r (g : G) h
  have hstep {g h : G} (f : G) (hgh : s g h) : s (f * g : G) (f * h : G) := hmul f g h hgh
  have hC {g : G} (hg : g ∈ C) : (g : G ⧸ C) = (1 : G) :=
    (QuotientGroup.eq.2 (by simpa using hg)).symm
  have hC' {g h : G} (hh : h ∈ C) : ((g * h : G) : G ⧸ C) = g := QuotientGroup.mk_mul_of_mem g hh
  have hone {g : G} (hg : s (1 : G) g) : g ∉ C := fun h => irrefl _ (hC h ▸ hg)
  let P : Set G := {g | s (1 : G) g ∨ ∃ h : g ∈ C, r 1 ⟨g, h⟩}
  obtain ⟨lt, hlt, hmullt, hltP⟩ := LeftInvariantOrder.exists_of_cone P
    (by
      rintro a (ha | ⟨ha, ha'⟩) b (hb | ⟨hb, hb'⟩)
      · exact Or.inl (_root_.trans ha (by simpa using hstep a hb))
      · exact Or.inl (by rwa [hC' hb])
      · exact Or.inl (by simpa [hC ha] using hstep a hb)
      · exact Or.inr ⟨mul_mem ha hb, LeftInvariantOrder.cone_mul hmulr ha' hb'⟩)
    (fun g => by
      by_cases hg : g ∈ C
      · have h := LeftInvariantOrder.cone_trichotomy hmulr ⟨g, hg⟩
        have h₁ : g ∈ P ↔ r 1 ⟨g, hg⟩ :=
          ⟨fun h => (h.resolve_left fun h => hone h hg).2, fun h => Or.inr ⟨hg, h⟩⟩
        have h₂ : g⁻¹ ∈ P ↔ r 1 (⟨g, hg⟩ : C)⁻¹ :=
          ⟨fun h => (h.resolve_left fun h => hone h (inv_mem hg)).2,
            fun h => Or.inr ⟨inv_mem hg, h⟩⟩
        rw [h₁, h₂]
        simpa [Subtype.ext_iff] using h
      · have h₁ : g ∈ P ↔ s (1 : G) g := ⟨fun h => h.resolve_right fun h => hg h.1, Or.inl⟩
        have h₂ : g⁻¹ ∈ P ↔ s g (1 : G) :=
          ⟨fun h => by simpa using hstep g (h.resolve_right fun h => hg (inv_mem_iff.1 h.1)),
            fun h => Or.inl (by simpa using hstep g⁻¹ h)⟩
        have hg1 : g ≠ 1 := fun h => hg (h ▸ C.one_mem)
        rw [h₁, h₂]
        rcases trichotomous_of s ((1 : G) : G ⧸ C) (g : G ⧸ C) with h | h | h
        · exact Or.inr (Or.inl ⟨hg1, h, asymm_of s h⟩)
        · exact absurd (by simpa using QuotientGroup.eq.1 h) hg
        · exact Or.inr (Or.inr ⟨hg1, asymm_of s h, h⟩))
  refine ⟨lt, ⟨hlt, hmullt⟩, fun g hg h hh f hgf hfh => ?_⟩
  rw [hltP] at hgf hfh
  by_contra hf
  have h₁ : s (1 : G) (g⁻¹ * f : G) :=
    hgf.resolve_right fun h => hf ((mul_mem_cancel_left (inv_mem hg)).1 h.1)
  have h₂ : s (1 : G) (f⁻¹ * h : G) :=
    hfh.resolve_right fun h => hf (inv_mem_iff.1 ((mul_mem_cancel_right hh).1 h.1))
  refine asymm_of s (a := ((1 : G) : G ⧸ C)) (b := (f : G ⧸ C)) ?_ ?_
  · simpa [hC hg] using hstep g h₁
  · simpa [hC hh] using hstep f h₂

/-- The kernel of a homomorphism to a left-orderable group is relatively convex if it is
left-orderable. -/
theorem isRelativelyConvex_ker {H : Type*} [Group H] (p : G →* H) (hK : Group.IsLeftOrderable p.ker)
    (hH : Group.IsLeftOrderable H) : IsRelativelyConvex (p.ker : Set G) := by
  obtain ⟨r, hr, hmul⟩ := hH
  have hp := QuotientGroup.kerLift_injective p
  refine isRelativelyConvex_iff.2 ⟨hK, fun x y => r (QuotientGroup.kerLift p x)
    (QuotientGroup.kerLift p y), LeftInvariantOrder.isStrictTotalOrder_of _ (fun _ => hr.irrefl _)
      (fun _ _ _ => hr.trans _ _ _) fun x y => ?_, fun f x y h => ?_⟩
  · simpa only [hp.eq_iff] using
      trichotomous_of r (QuotientGroup.kerLift p x) (QuotientGroup.kerLift p y)
  · induction x using QuotientGroup.induction_on with | _ x
    induction y using QuotientGroup.induction_on with | _ y
    simpa using hmul (p f) _ _ h

/-- In the group `ℤ × ℤ` the second factor is relatively convex: it is convex for the lexicographic
ordering. -/
theorem isRelativelyConvex_snd :
    IsRelativelyConvex ({x | x.1 = 1} : Set (Multiplicative ℤ × Multiplicative ℤ)) := by
  refine isRelativelyConvex_ker (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))
    ⟨fun x y => x.1.2 < y.1.2, LeftInvariantOrder.isStrictTotalOrder_of _ (fun _ => lt_irrefl _)
      (fun _ _ _ => lt_trans) fun x y => ?_, fun f x y h => mul_lt_mul_right h _⟩
    ⟨(· < ·), inferInstance, fun f x y h => mul_lt_mul_right h _⟩
  have hx : x.1.1 = 1 := x.2
  have hy : y.1.1 = 1 := y.2
  rcases lt_trichotomy x.1.2 y.1.2 with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (Subtype.ext (Prod.ext (hx.trans hy.symm) h)))
  · exact Or.inr (Or.inr h)

/-- A group acting on a linearly ordered set by order-preserving maps orders the left cosets of the
stabiliser of a point: `gC` is below `hC` when `g` takes the point below `h`. -/
theorem isCosetOrdering_stabilizer {X : Type*} [LinearOrder X] [MulAction G X]
    (hX : ∀ g : G, StrictMono (g • · : X → X)) (x : X) :
    IsCosetOrdering (MulAction.stabilizer G x) fun a b =>
      MulAction.ofQuotientStabilizer G x a < MulAction.ofQuotientStabilizer G x b := by
  refine ⟨LeftInvariantOrder.isStrictTotalOrder_of _ (fun _ => lt_irrefl _)
    (fun _ _ _ => lt_trans) fun a b => ?_, fun f a b h => ?_⟩
  · rcases lt_trichotomy (MulAction.ofQuotientStabilizer G x a)
      (MulAction.ofQuotientStabilizer G x b) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (MulAction.injective_ofQuotientStabilizer G x h))
    · exact Or.inr (Or.inr h)
  · simp only [MulAction.ofQuotientStabilizer_smul]
    exact hX f h

/-- An example with a subgroup that is not normal: the stabiliser of zero in the group of the
order-preserving bijections of the rational numbers. -/
theorem exists_isCosetOrdering_and_not_normal :
    (∃ s, IsCosetOrdering (MulAction.stabilizer (ℚ ≃o ℚ) (0 : ℚ)) s) ∧
      ¬ (MulAction.stabilizer (ℚ ≃o ℚ) (0 : ℚ)).Normal := by
  refine ⟨⟨_, isCosetOrdering_stabilizer (fun g => g.strictMono) 0⟩, fun h => ?_⟩
  have h1 := h.conj_mem (OrderIso.mulRight₀ (2 : ℚ) two_pos : ℚ ≃o ℚ)
    (by simp [MulAction.mem_stabilizer_iff]) (OrderIso.addRight (1 : ℚ))
  have h2 : (0 + -1 : ℚ) * 2 + 1 = 0 := h1
  norm_num at h2

/-- For the trivial subgroup the invariant orderings of the cosets are the left orderings of the
group. -/
theorem isCosetOrdering_bot_iff {s : G ⧸ (⊥ : Subgroup G) → G ⧸ (⊥ : Subgroup G) → Prop} :
    IsCosetOrdering ⊥ s ↔ Group.IsLeftOrdering fun g h : G => s g h := by
  have hmk : Function.Bijective ((↑) : G → G ⧸ (⊥ : Subgroup G)) :=
    ⟨fun g h e => inv_mul_eq_one.1 (Subgroup.mem_bot.1 (QuotientGroup.eq.1 e)),
      QuotientGroup.mk_surjective⟩
  refine ⟨fun ⟨hs, hmul⟩ => ⟨LeftInvariantOrder.isStrictTotalOrder_of _ (fun _ => irrefl _)
    (fun _ _ _ => _root_.trans) fun g h => ?_, fun f g h => hmul f g h⟩,
    fun ⟨hs, hmul⟩ => ⟨LeftInvariantOrder.isStrictTotalOrder_of _ ?_ ?_ ?_, ?_⟩⟩
  · simpa only [hmk.1.eq_iff] using trichotomous_of s (g : G ⧸ (⊥ : Subgroup G)) h
  · exact hmk.2.forall.2 hs.irrefl
  · exact hmk.2.forall₃.2 hs.trans
  · exact hmk.2.forall₂.2 fun g h => by
      simpa only [hmk.1.eq_iff] using trichotomous_of (fun g h : G => s g h) g h
  · exact fun f => hmk.2.forall₂.2 fun g h => hmul f g h

/-- The two cosets of the even numbers in the integers have no invariant ordering. -/
theorem not_isCosetOrdering_even :
    ¬ ∃ s, IsCosetOrdering (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))) s := by
  rintro ⟨s, hs⟩
  obtain ⟨n, hn⟩ := mem_of_pow_mem hs (g := Multiplicative.ofAdd (1 : ℤ)) two_ne_zero
    (Subgroup.mem_zpowers _)
  have h : n * 2 = 1 := congrArg Multiplicative.toAdd hn
  omega

/-- The even numbers are not relatively convex in the integers. -/
theorem not_isRelativelyConvex_even : ¬ IsRelativelyConvex
    (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)) : Set (Multiplicative ℤ)) :=
  fun h => not_isCosetOrdering_even (isRelativelyConvex_iff.1 h).2

end Published2.OrderedGroup.RelativelyConvexTests

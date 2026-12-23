import Canon.Topology.Knot.KhovanovRozansky.Cobordism.VerticalGluing

open OneCobordism

namespace TwoCobordism

section Perm

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The cycles of a permutation (its classes of points on one cycle, fixed points included) are
its nontrivial cycle factors and its fixed points.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem card_quotient_sameCycle (σ : Equiv.Perm α) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) =
      σ.cycleFactorsFinset.card + Nat.card (Function.fixedPoints σ) := by
  let F : α → {c // c ∈ σ.cycleFactorsFinset} ⊕ Function.fixedPoints σ := fun x =>
    if h : σ x = x then .inr ⟨x, h⟩
    else .inl ⟨σ.cycleOf x,
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (Equiv.Perm.mem_support.2 h)⟩
  have hF : ∀ x y, σ.SameCycle x y → F x = F y := by
    intro x y hxy
    by_cases hx : σ x = x
    · obtain rfl := hxy.eq_of_left hx
      rfl
    · have hy : ¬ σ y = y := fun hy => hx (hxy.apply_eq_self_iff.2 hy)
      simp only [F, hx, hy, dite_false, hxy.cycleOf_eq]
  let G : Quotient (Equiv.Perm.SameCycle.setoid σ) →
      {c // c ∈ σ.cycleFactorsFinset} ⊕ Function.fixedPoints σ :=
    Quotient.lift F hF
  have hG : Function.Bijective G := by
    constructor
    · intro q q' hqq'
      induction q using Quotient.inductionOn with
      | h x =>
        induction q' using Quotient.inductionOn with
        | h y =>
          change F x = F y at hqq'
          apply Quotient.sound
          change σ.SameCycle x y
          by_cases hx : σ x = x <;> by_cases hy : σ y = y <;>
            simp only [F, hx, hy, dite_true, dite_false, reduceCtorEq, Sum.inl.injEq,
              Sum.inr.injEq, Subtype.mk.injEq] at hqq'
          · have hxy : x = y := congrArg Subtype.val hqq'
            exact hxy ▸ Equiv.Perm.SameCycle.refl _ _
          · by_contra hn
            have h1 : σ.cycleOf x y = y := by
              rw [Equiv.Perm.cycleOf_apply, if_neg hn]
            rw [hqq', Equiv.Perm.cycleOf_apply_self] at h1
            exact hy h1
    · rintro (⟨c, hc⟩ | ⟨x, hx⟩)
      · obtain ⟨a, ha⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.1 hc).1.nonempty_support
        have hca : c = σ.cycleOf a := Equiv.Perm.cycle_is_cycleOf ha hc
        have has : σ a ≠ a :=
          Equiv.Perm.mem_support.1 (Equiv.Perm.mem_cycleFactorsFinset_support_le hc ha)
        refine ⟨Quotient.mk _ a, ?_⟩
        change F a = _
        simp only [F, has, dite_false, hca]
      · refine ⟨Quotient.mk _ x, ?_⟩
        change F x = _
        have hx' : σ x = x := hx
        simp only [F, hx', dite_true]
  rw [Nat.card_eq_of_bijective G hG, Nat.card_sum, Nat.card_eq_fintype_card (α := Subtype _),
    Fintype.card_coe]

/-- The sign of a permutation of `n` points with `z` cycles (fixed points included) is
`(-1) ^ (n + z)`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem sign_eq_neg_one_pow_card_quotient (σ : Equiv.Perm α) :
    ((Equiv.Perm.sign σ : ℤˣ) : ℤ) =
      (-1) ^ (Fintype.card α + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))) := by
  rw [card_quotient_sameCycle, Nat.card_eq_fintype_card (α := Function.fixedPoints σ),
    Equiv.Perm.card_fixedPoints, Equiv.Perm.sign_of_cycleType, Equiv.Perm.sum_cycleType,
    Equiv.Perm.cycleType_def, Multiset.card_map, Finset.card_val]
  have hs := σ.support.card_le_univ
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card α + (σ.cycleFactorsFinset.card +
      (Fintype.card α - σ.support.card)) =
      (σ.support.card + σ.cycleFactorsFinset.card) + 2 * k :=
    ⟨Fintype.card α - σ.support.card, by omega⟩
  rw [hk, pow_add (-1 : ℤ) _ (2 * k), pow_mul, neg_one_sq, one_pow, mul_one]
  push_cast
  ring

omit [Fintype α] [DecidableEq α] in
/-- If `(-1) ^ a = (-1) ^ b` in `ℤ` then `a + b` is even.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem even_add_of_neg_one_pow_eq {a b : ℕ} (h : (-1 : ℤ) ^ a = (-1) ^ b) : Even (a + b) := by
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · exact ha.add hb
  · rw [ha.neg_one_pow, hb.neg_one_pow] at h
    norm_num at h
  · rw [ha.neg_one_pow, hb.neg_one_pow] at h
    norm_num at h
  · exact ha.add_odd hb

/-- For permutations `σ`, `τ` of `n` points, the numbers of cycles of `σ`, `τ` and `τ σ` add up to
a number of the parity of `n`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem even_card_quotient_add (σ τ : Equiv.Perm α) :
    Even (Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) +
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid τ)) +
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (σ.trans τ))) + Nat.card α) := by
  have h := congrArg (fun u : ℤˣ => (u : ℤ)) (Equiv.Perm.sign_trans σ τ)
  simp only [Units.val_mul, sign_eq_neg_one_pow_card_quotient, ← pow_add] at h
  obtain ⟨r, hr⟩ := even_add_of_neg_one_pow_eq h
  rw [Nat.card_eq_fintype_card (α := α)]
  exact ⟨r - Fintype.card α, by omega⟩

omit [Fintype α] [DecidableEq α] in
/-- The cycles of a permutation `σ` on a set `p` that `σ` preserves are the cycles of its
restriction to `p`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem card_subtype_quotient_sameCycle (σ : Equiv.Perm α) {p : α → Prop}
    (hp : ∀ x, p (σ x) ↔ p x) (P : Quotient (Equiv.Perm.SameCycle.setoid σ) → Prop)
    (hP : ∀ x, P (Quotient.mk _ x) ↔ p x) :
    Nat.card {q // P q} =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (σ.subtypePerm hp))) := by
  let G : Quotient (Equiv.Perm.SameCycle.setoid (σ.subtypePerm hp)) → {q // P q} :=
    Quotient.lift (fun x => ⟨Quotient.mk _ x.1, (hP _).2 x.2⟩) fun x y h =>
      Subtype.ext (Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.1 h))
  have hG : Function.Bijective G := by
    constructor
    · intro q q' hqq'
      induction q using Quotient.inductionOn with
      | h x =>
        induction q' using Quotient.inductionOn with
        | h y =>
          have h := Quotient.exact (congrArg Subtype.val hqq')
          exact Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.2 h)
    · rintro ⟨q, hq⟩
      induction q using Quotient.inductionOn with
      | h x => exact ⟨Quotient.mk _ ⟨x, (hP x).1 hq⟩, rfl⟩
  exact (Nat.card_eq_of_bijective G hG).symm

omit [Fintype α] in
/-- Along a cycle of `ρ` that avoids `a` and `b`, the powers of `swap a b * ρ` agree with those
of `ρ`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem zpow_swap_mul_apply (ρ : Equiv.Perm α) {a b u : α} (ha : ¬ ρ.SameCycle u a)
    (hb : ¬ ρ.SameCycle u b) (k : ℤ) : ((Equiv.swap a b * ρ) ^ k) u = (ρ ^ k) u := by
  have hne : ∀ j : ℤ, (ρ ^ j) u ≠ a ∧ (ρ ^ j) u ≠ b := fun j =>
    ⟨fun h => ha ⟨j, h⟩, fun h => hb ⟨j, h⟩⟩
  induction k using Int.induction_on with
  | zero => rfl
  | succ i ih =>
    have h := hne (1 + i)
    rw [zpow_one_add, Equiv.Perm.mul_apply] at h
    rw [add_comm (i : ℤ) 1, zpow_one_add, zpow_one_add, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_of_ne_of_ne h.1 h.2
  | pred i ih =>
    rw [show (-(i : ℤ) - 1) = -1 + -(i : ℤ) by ring, zpow_add, zpow_add, zpow_neg_one,
      zpow_neg_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, Equiv.Perm.inv_eq_iff_eq,
      Equiv.Perm.mul_apply]
    have hw : ρ (ρ⁻¹ ((ρ ^ (-(i : ℤ))) u)) = (ρ ^ (-(i : ℤ))) u := Equiv.apply_symm_apply ρ _
    rw [hw]
    exact (Equiv.swap_apply_of_ne_of_ne (hne _).1 (hne _).2).symm

omit [Fintype α] in
/-- On a cycle of `ρ` that avoids `a` and `b`, the cycles of `swap a b * ρ` and of `ρ` agree.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem sameCycle_swap_mul_iff (ρ : Equiv.Perm α) {a b u v : α} (ha : ¬ ρ.SameCycle u a)
    (hb : ¬ ρ.SameCycle u b) : (Equiv.swap a b * ρ).SameCycle u v ↔ ρ.SameCycle u v :=
  ⟨fun ⟨k, hk⟩ => ⟨k, (zpow_swap_mul_apply ρ ha hb k).symm.trans hk⟩,
    fun ⟨k, hk⟩ => ⟨k, (zpow_swap_mul_apply ρ ha hb k).trans hk⟩⟩

omit [Fintype α] in
/-- The cycles of `ρ` other than those through `a` and `b` are cycles of `swap a b * ρ` other
than those through `a` and `b`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem card_avoid_le [Finite α] (ρ : Equiv.Perm α) (a b : α) :
    Nat.card {q : Quotient (Equiv.Perm.SameCycle.setoid ρ) //
        q ≠ Quotient.mk _ a ∧ q ≠ Quotient.mk _ b} ≤
      Nat.card {q : Quotient (Equiv.Perm.SameCycle.setoid (Equiv.swap a b * ρ)) //
        q ≠ Quotient.mk _ a ∧ q ≠ Quotient.mk _ b} := by
  have hout : ∀ (q : Quotient (Equiv.Perm.SameCycle.setoid ρ)) (x : α),
      q ≠ Quotient.mk _ x → ¬ ρ.SameCycle q.out x := fun q x hq h => hq (by
    rw [← Quotient.out_eq q]
    exact Quotient.sound h)
  let F : {q : Quotient (Equiv.Perm.SameCycle.setoid ρ) //
        q ≠ Quotient.mk _ a ∧ q ≠ Quotient.mk _ b} →
      {q : Quotient (Equiv.Perm.SameCycle.setoid (Equiv.swap a b * ρ)) //
        q ≠ Quotient.mk _ a ∧ q ≠ Quotient.mk _ b} := fun q =>
    ⟨Quotient.mk _ q.1.out,
      fun h => hout q.1 a q.2.1 ((sameCycle_swap_mul_iff ρ (hout q.1 a q.2.1)
        (hout q.1 b q.2.2)).1 (Quotient.exact h)),
      fun h => hout q.1 b q.2.2 ((sameCycle_swap_mul_iff ρ (hout q.1 a q.2.1)
        (hout q.1 b q.2.2)).1 (Quotient.exact h))⟩
  refine Nat.card_le_card_of_injective F fun q q' hqq' => Subtype.ext ?_
  have h := Quotient.exact (congrArg Subtype.val hqq')
  rw [← Quotient.out_eq q.1, ← Quotient.out_eq q'.1]
  exact Quotient.sound ((sameCycle_swap_mul_iff ρ (hout q.1 a q.2.1) (hout q.1 b q.2.2)).1 h)

omit [Fintype α] [DecidableEq α] in
/-- At most two cycles of `ρ` pass through `a` or `b`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem card_quotient_le_card_avoid_add_two [Finite α] (ρ : Equiv.Perm α) (a b : α) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid ρ)) ≤
      Nat.card {q : Quotient (Equiv.Perm.SameCycle.setoid ρ) //
        q ≠ Quotient.mk _ a ∧ q ≠ Quotient.mk _ b} + 2 := by
  classical
  let F : Quotient (Equiv.Perm.SameCycle.setoid ρ) →
      {q : Quotient (Equiv.Perm.SameCycle.setoid ρ) //
        q ≠ Quotient.mk _ a ∧ q ≠ Quotient.mk _ b} ⊕ Bool := fun q =>
    if ha : q = Quotient.mk _ a then .inr true
    else if hb : q = Quotient.mk _ b then .inr false else .inl ⟨q, ha, hb⟩
  let G : {q : Quotient (Equiv.Perm.SameCycle.setoid ρ) //
        q ≠ Quotient.mk _ a ∧ q ≠ Quotient.mk _ b} ⊕ Bool →
      Quotient (Equiv.Perm.SameCycle.setoid ρ) :=
    Sum.elim Subtype.val fun x => if x then Quotient.mk _ a else Quotient.mk _ b
  have hGF : Function.LeftInverse G F := fun q => by
    by_cases ha : q = Quotient.mk _ a
    · change G (if ha : q = Quotient.mk _ a then _ else _) = q
      rw [dif_pos ha]
      exact ha.symm
    · by_cases hb : q = Quotient.mk _ b
      · change G (if ha : q = Quotient.mk _ a then _ else _) = q
        rw [dif_neg ha, dif_pos hb]
        exact hb.symm
      · change G (if ha : q = Quotient.mk _ a then _ else _) = q
        rw [dif_neg ha, dif_neg hb]
        rfl
  have := Nat.card_le_card_of_injective F hGF.injective
  rwa [Nat.card_sum, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at this

omit [Fintype α] [DecidableEq α] in
/-- The cycle through `a`, besides those avoiding `a` and `b`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem card_avoid_add_one_le [Finite α] (ρ : Equiv.Perm α) (a b : α) :
    Nat.card {q : Quotient (Equiv.Perm.SameCycle.setoid ρ) //
        q ≠ Quotient.mk _ a ∧ q ≠ Quotient.mk _ b} + 1 ≤
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid ρ)) := by
  let F : Option {q : Quotient (Equiv.Perm.SameCycle.setoid ρ) //
      q ≠ Quotient.mk _ a ∧ q ≠ Quotient.mk _ b} → Quotient (Equiv.Perm.SameCycle.setoid ρ) :=
    fun o => o.elim (Quotient.mk _ a) Subtype.val
  have hF : Function.Injective F := by
    rintro (_ | ⟨q, hq⟩) (_ | ⟨q', hq'⟩) h
    · rfl
    · exact absurd h.symm hq'.1
    · exact absurd h hq.1
    · exact congrArg some (Subtype.ext h)
  have := Nat.card_le_card_of_injective F hF
  rwa [Nat.card_congr (Equiv.optionEquivSumPUnit.{0} _), Nat.card_sum,
    Nat.card_unique (α := PUnit.{1})] at this

omit [Fintype α] [DecidableEq α] in
/-- When `a` and `b` lie on different cycles of `ρ`, both those cycles, besides those avoiding
`a` and `b`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem card_avoid_add_two_le [Finite α] (ρ : Equiv.Perm α) {a b : α} (hab : ¬ ρ.SameCycle a b) :
    Nat.card {q : Quotient (Equiv.Perm.SameCycle.setoid ρ) //
        q ≠ Quotient.mk _ a ∧ q ≠ Quotient.mk _ b} + 2 ≤
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid ρ)) := by
  have hne : (Quotient.mk (Equiv.Perm.SameCycle.setoid ρ) a) ≠ Quotient.mk _ b :=
    fun h => hab (Quotient.exact h)
  let F : Option (Option {q : Quotient (Equiv.Perm.SameCycle.setoid ρ) //
      q ≠ Quotient.mk _ a ∧ q ≠ Quotient.mk _ b}) → Quotient (Equiv.Perm.SameCycle.setoid ρ) :=
    fun o => o.elim (Quotient.mk _ a) fun o' => o'.elim (Quotient.mk _ b) Subtype.val
  have hF : Function.Injective F := by
    rintro (_ | _ | ⟨q, hq⟩) (_ | _ | ⟨q', hq'⟩) h
    · rfl
    · exact absurd h hne
    · exact absurd h.symm hq'.1
    · exact absurd h.symm hne
    · rfl
    · exact absurd h.symm hq'.2
    · exact absurd h hq.1
    · exact absurd h hq.2
    · exact congrArg (some ∘ some) (Subtype.ext h)
  have := Nat.card_le_card_of_injective F hF
  rw [Nat.card_congr (Equiv.optionEquivSumPUnit.{0} _), Nat.card_sum,
    Nat.card_unique (α := PUnit.{1}), Nat.card_congr (Equiv.optionEquivSumPUnit.{0} _),
    Nat.card_sum, Nat.card_unique (α := PUnit.{1})] at this
  omega

/-- Multiplying by a transposition adds at most one cycle.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem card_quotient_swap_mul_le (ρ : Equiv.Perm α) (a b : α) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (Equiv.swap a b * ρ))) ≤
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid ρ)) + 1 := by
  have h1 := card_quotient_le_card_avoid_add_two (Equiv.swap a b * ρ) a b
  have h2 := card_avoid_le (Equiv.swap a b * ρ) a b
  rw [Equiv.swap_mul_self_mul] at h2
  have h3 := card_avoid_add_one_le ρ a b
  omega

/-- Multiplying by the transposition of two points on different cycles joins those cycles: one
cycle fewer.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem card_quotient_swap_mul_add_one (ρ : Equiv.Perm α) {a b : α} (hab : a ≠ b)
    (h : ¬ ρ.SameCycle a b) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (Equiv.swap a b * ρ))) + 1 =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid ρ)) := by
  have h1 := card_quotient_le_card_avoid_add_two (Equiv.swap a b * ρ) a b
  have h2 := card_avoid_le (Equiv.swap a b * ρ) a b
  rw [Equiv.swap_mul_self_mul] at h2
  have h3 := card_avoid_add_two_le ρ h
  have h4 := card_quotient_swap_mul_le (Equiv.swap a b * ρ) a b
  rw [Equiv.swap_mul_self_mul] at h4
  have hs := sign_eq_neg_one_pow_card_quotient (Equiv.swap a b * ρ)
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab, Units.val_mul, Units.val_neg,
    Units.val_one, sign_eq_neg_one_pow_card_quotient ρ] at hs
  have hne : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (Equiv.swap a b * ρ))) ≠
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid ρ)) := fun he => by
    rw [he] at hs
    have h0 : ((-1 : ℤ) ^ (Fintype.card α + Nat.card
        (Quotient (Equiv.Perm.SameCycle.setoid ρ)))) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact h0 (by linarith)
  omega

omit [Fintype α] [DecidableEq α] in
/-- An equivalence closure contained in another one.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem eqvGen_of_le_eqvGen {r r' : α → α → Prop} (h : ∀ u v, r' u v → Relation.EqvGen r u v)
    {u v : α} (huv : Relation.EqvGen r' u v) : Relation.EqvGen r u v := by
  induction huv with
  | rel u v h' => exact h u v h'
  | refl u => exact .refl u
  | symm u v _ ih => exact .symm _ _ ih
  | trans u v w _ _ ih ih' => exact .trans _ _ _ ih ih'

omit [Fintype α] [DecidableEq α] in
/-- Two relations with the same equivalence closure have equally many classes.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem card_quot_congr {r r' : α → α → Prop} (h : ∀ u v, r u v → Relation.EqvGen r' u v)
    (h' : ∀ u v, r' u v → Relation.EqvGen r u v) : Nat.card (Quot r) = Nat.card (Quot r') := by
  let F : Quot r → Quot r' := Quot.lift (Quot.mk r') fun u v huv => Quot.eqvGen_sound (h u v huv)
  refine Nat.card_eq_of_bijective F ⟨fun q q' hqq' => ?_, fun q => ?_⟩
  · induction q using Quot.ind with
    | mk u =>
      induction q' using Quot.ind with
      | mk v => exact Quot.eqvGen_sound (eqvGen_of_le_eqvGen h' (Quot.eqvGen_exact hqq'))
  · induction q using Quot.ind with
    | mk u => exact ⟨Quot.mk r u, rfl⟩

omit [Fintype α] [DecidableEq α] in
/-- Joining `x` to `y` removes at most one class.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem card_quot_le_card_quot_join_add_one [Finite α] (r : α → α → Prop) (x y : α) :
    Nat.card (Quot r) ≤ Nat.card (Quot fun u v => r u v ∨ (u = x ∧ v = y)) + 1 := by
  classical
  let r' : α → α → Prop := fun u v => r u v ∨ (u = x ∧ v = y)
  let C : α → Prop := fun w => Relation.EqvGen r w x ∨ Relation.EqvGen r w y
  have hC : ∀ u w, Relation.EqvGen r u w → C w → C u := fun u w huw hw =>
    hw.elim (fun h => .inl (.trans _ _ _ huw h)) fun h => .inr (.trans _ _ _ huw h)
  have hP : ∀ u v, Relation.EqvGen r' u v → Relation.EqvGen r u v ∨ (C u ∧ C v) := by
    intro u v huv
    induction huv with
    | rel u v h =>
      rcases h with h | ⟨rfl, rfl⟩
      · exact .inl (.rel _ _ h)
      · exact .inr ⟨.inl (.refl _), .inr (.refl _)⟩
    | refl u => exact .inl (.refl u)
    | symm u v _ ih => exact ih.elim (fun h => .inl (.symm _ _ h)) fun h => .inr ⟨h.2, h.1⟩
    | trans u v w _ _ ih ih' =>
      rcases ih with h1 | h1 <;> rcases ih' with h2 | h2
      · exact .inl (.trans _ _ _ h1 h2)
      · exact .inr ⟨hC u v h1 h2.1, h2.2⟩
      · exact .inr ⟨h1.1, hC w v (.symm _ _ h2) h1.2⟩
      · exact .inr ⟨h1.1, h2.2⟩
  let M : Quot r → Quot r' := Quot.lift (Quot.mk r') fun u v huv => Quot.sound (.inl huv)
  let F : Quot r → Option (Quot r') := fun q => if q = Quot.mk r y then none else some (M q)
  have hF : Function.Injective F := by
    intro q q' hqq'
    by_cases hq : q = Quot.mk r y <;> by_cases hq' : q' = Quot.mk r y
    · rw [hq, hq']
    · simp only [F, hq, hq', if_true, if_false, reduceCtorEq] at hqq'
    · simp only [F, hq, hq', if_true, if_false, reduceCtorEq] at hqq'
    · simp only [F, hq, hq', if_false, Option.some.injEq] at hqq'
      induction q using Quot.ind with
      | mk u =>
        induction q' using Quot.ind with
        | mk v =>
          have hny : ∀ w, Quot.mk r w ≠ Quot.mk r y → ¬ Relation.EqvGen r w y :=
            fun w hw h => hw (Quot.eqvGen_sound h)
          rcases hP u v (Quot.eqvGen_exact hqq') with h | ⟨hu, hv⟩
          · exact Quot.eqvGen_sound h
          · have hux := hu.resolve_right (hny u hq)
            have hvx := hv.resolve_right (hny v hq')
            exact Quot.eqvGen_sound (.trans _ _ _ hux (.symm _ _ hvx))
  have := Nat.card_le_card_of_injective F hF
  rwa [Nat.card_congr (Equiv.optionEquivSumPUnit.{0} _), Nat.card_sum,
    Nat.card_unique (α := PUnit.{1})] at this

omit [Fintype α] [DecidableEq α] in
/-- Points on one cycle of `π` are related by any equivalence that relates each point to its
image under `π`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem eqvGen_of_sameCycle {R : α → α → Prop} (π : Equiv.Perm α)
    (hR : ∀ w, Relation.EqvGen R w (π w)) {u v : α} (h : π.SameCycle u v) :
    Relation.EqvGen R u v := by
  obtain ⟨k, rfl⟩ := h
  induction k using Int.induction_on with
  | zero => exact .refl _
  | succ i ih =>
    rw [add_comm (i : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply]
    exact .trans _ _ _ ih (hR _)
  | pred i ih =>
    rw [show (-(i : ℤ) - 1) = -1 + -(i : ℤ) by ring, zpow_add, zpow_neg_one,
      Equiv.Perm.mul_apply]
    have h := hR (π⁻¹ ((π ^ (-(i : ℤ))) u))
    have hw : π (π⁻¹ ((π ^ (-(i : ℤ))) u)) = (π ^ (-(i : ℤ))) u := Equiv.apply_symm_apply π _
    rw [hw] at h
    exact .trans _ _ _ ih (.symm _ _ h)

omit [Fintype α] in
/-- If an equivalence relates each point to its image under `π`, and relates `x` to `y`, it
relates each point to its image under `swap x y * π`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem eqvGen_swap_mul_apply {R : α → α → Prop} (π : Equiv.Perm α) {x y : α}
    (hπ : ∀ w, Relation.EqvGen R w (π w)) (hxy : Relation.EqvGen R x y) (u : α) :
    Relation.EqvGen R u ((Equiv.swap x y * π) u) := by
  rw [Equiv.Perm.mul_apply]
  by_cases h1 : π u = x
  · rw [h1, Equiv.swap_apply_left]
    exact .trans _ _ _ (h1 ▸ hπ u) hxy
  · by_cases h2 : π u = y
    · rw [h2, Equiv.swap_apply_right]
      exact .trans _ _ _ (h2 ▸ hπ u) (.symm _ _ hxy)
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact hπ u

omit [DecidableEq α] in
/-- A permutation has at most as many cycles as points.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem card_quotient_le (π : Equiv.Perm α) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid π)) ≤ Fintype.card α := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective _ Quotient.mk_surjective

omit [DecidableEq α] in
/-- The identity has one cycle for each point.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem card_quotient_one :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm α))) = Fintype.card α := by
  rw [← Nat.card_eq_fintype_card]
  refine (Nat.card_eq_of_bijective (Quotient.mk _) ⟨fun u v h => ?_,
    Quotient.mk_surjective⟩).symm
  exact Equiv.Perm.sameCycle_one.1 (Quotient.exact h)

omit [Fintype α] [DecidableEq α] in
/-- The orbits of `σ` and the identity are the cycles of `σ`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem card_quot_gen_one [Finite α] (σ : Equiv.Perm α) :
    Nat.card (Quot fun u v : α => v = σ u ∨ v = (1 : Equiv.Perm α) u) =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) := by
  let F : (Quot fun u v : α => v = σ u ∨ v = (1 : Equiv.Perm α) u) →
      Quotient (Equiv.Perm.SameCycle.setoid σ) :=
    Quot.lift (Quotient.mk _) fun u v h => Quotient.sound (h.elim
      (fun h => h ▸ Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _))
      fun h => h ▸ Equiv.Perm.SameCycle.refl _ _)
  refine Nat.card_eq_of_bijective F ⟨fun q q' hqq' => ?_, fun q => ?_⟩
  · induction q using Quot.ind with
    | mk u =>
      induction q' using Quot.ind with
      | mk v =>
        exact Quot.eqvGen_sound (eqvGen_of_sameCycle σ (fun w => .rel _ _ (.inl rfl))
          (Quotient.exact hqq'))
  · induction q using Quotient.inductionOn with
    | h u => exact ⟨Quot.mk _ u, rfl⟩

/-- The genus inequality for hypermaps: for permutations `σ`, `τ` of `n` points, the numbers of
cycles of `σ`, `τ` and `τ σ` add up to at most `n + 2 m`, `m` the number of orbits of the group
that `σ` and `τ` generate (each orbit is a hypermap on a closed surface of genus `g ≥ 0`, with
`z(σ) + z(τ) + z(τ σ) = n_i + 2 - 2 g`).
The source states the transitive case; here the statement covers
every `σ`, `τ`, with bound `n + 2 m`, `m` the number of orbits.

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem card_quotient_add_le (σ τ : Equiv.Perm α) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) +
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid τ)) +
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (σ.trans τ))) ≤
      Fintype.card α + 2 * Nat.card (Quot fun u v : α => v = σ u ∨ v = τ u) := by
  suffices H : ∀ N, ∀ τ : Equiv.Perm α,
      Fintype.card α - Nat.card (Quotient (Equiv.Perm.SameCycle.setoid τ)) = N →
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) +
        Nat.card (Quotient (Equiv.Perm.SameCycle.setoid τ)) +
        Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (σ.trans τ))) ≤
        Fintype.card α + 2 * Nat.card (Quot fun u v : α => v = σ u ∨ v = τ u) from H _ τ rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro τ hN
    by_cases h1 : τ = 1
    · subst h1
      have hs : σ.trans (1 : Equiv.Perm α) = σ := Equiv.ext fun _ => rfl
      rw [hs, card_quotient_one, card_quot_gen_one]
      omega
    · obtain ⟨x, hx⟩ : ∃ x, τ x ≠ x := by
        by_contra h
        exact h1 (Equiv.ext fun u => by
          by_contra hu
          exact h ⟨u, hu⟩)
      obtain ⟨y, hy⟩ : ∃ y, y = τ x := ⟨_, rfl⟩
      have hxy : x ≠ y := fun h => hx (hy ▸ h).symm
      obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀, τ₀ = Equiv.swap x y * τ := ⟨_, rfl⟩
      have hτ : τ = Equiv.swap x y * τ₀ := by rw [hτ₀, Equiv.swap_mul_self_mul]
      have hfix : τ₀ x = x := by
        rw [hτ₀, Equiv.Perm.mul_apply, ← hy, Equiv.swap_apply_right]
      have hnc : ¬ τ₀.SameCycle x y := fun h => hxy (h.eq_of_left hfix)
      have hz : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid τ)) + 1 =
          Nat.card (Quotient (Equiv.Perm.SameCycle.setoid τ₀)) := by
        have := card_quotient_swap_mul_add_one τ₀ hxy hnc
        rwa [← hτ] at this
      have hzle := card_quotient_le τ₀
      have ih₀ := ih _ (by omega) τ₀ rfl
      have hπ : σ.trans τ = Equiv.swap x y * σ.trans τ₀ := by
        ext u
        simp only [Equiv.trans_apply, Equiv.Perm.mul_apply, hτ]
      have hm : Nat.card (Quot fun u v : α => v = σ u ∨ v = τ u) =
          Nat.card (Quot fun u v : α => (v = σ u ∨ v = τ₀ u) ∨ (u = x ∧ v = y)) := by
        refine card_quot_congr (fun u v huv => ?_) fun u v huv => ?_
        · rcases huv with rfl | rfl
          · exact .rel _ _ (.inl (.inl rfl))
          · rw [hτ]
            exact eqvGen_swap_mul_apply τ₀ (fun w => .rel _ _ (.inl (.inr rfl)))
              (.rel _ _ (.inr ⟨rfl, rfl⟩)) u
        · rcases huv with (rfl | rfl) | ⟨rfl, rfl⟩
          · exact .rel _ _ (.inl rfl)
          · rw [hτ₀]
            exact eqvGen_swap_mul_apply τ (fun w => .rel _ _ (.inr rfl))
              (.rel _ _ (.inr hy)) u
          · exact .rel _ _ (.inr hy)
      by_cases hc : Relation.EqvGen (fun u v : α => v = σ u ∨ v = τ₀ u) x y
      · have hm₀ : Nat.card (Quot fun u v : α => (v = σ u ∨ v = τ₀ u) ∨ (u = x ∧ v = y)) =
            Nat.card (Quot fun u v : α => v = σ u ∨ v = τ₀ u) := by
          refine card_quot_congr (fun u v huv => ?_) fun u v huv => .rel _ _ (.inl huv)
          rcases huv with huv | ⟨rfl, rfl⟩
          · exact .rel _ _ huv
          · exact hc
        have hl := card_quotient_swap_mul_le (σ.trans τ₀) x y
        rw [← hπ] at hl
        omega
      · have hnc' : ¬ Equiv.Perm.SameCycle (σ.trans τ₀) x y := fun h =>
          hc (eqvGen_of_sameCycle (σ.trans τ₀)
            (fun w => .trans w (σ w) _ (.rel _ _ (.inl rfl)) (.rel _ _ (.inr rfl))) h)
        have hl := card_quotient_swap_mul_add_one (σ.trans τ₀) hxy hnc'
        rw [← hπ] at hl
        have hj := card_quot_le_card_quot_join_add_one (fun u v : α => v = σ u ∨ v = τ₀ u) x y
        omega

end Perm

/-- A graph on `V` with edges `E` (edge `e` from `s e` to `t e`) has at least `#V - #E`
components.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem card_le_card_quot_add_card {V E : Type} [Finite V] [Finite E] (s t : E → V) :
    Nat.card V ≤ Nat.card (Quot fun u v => ∃ e, s e = u ∧ t e = v) + Nat.card E := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  have key : ∀ F : Finset E,
      Nat.card V ≤ Nat.card (Quot fun u v => ∃ e ∈ F, s e = u ∧ t e = v) + F.card := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      have h : Nat.card (Quot fun u v => ∃ e ∈ (∅ : Finset E), s e = u ∧ t e = v) =
          Nat.card V := by
        have h0 : ∀ u v, Relation.EqvGen (fun u v => ∃ e ∈ (∅ : Finset E), s e = u ∧ t e = v)
            u v → u = v := by
          intro u v h
          induction h with
          | rel u v h =>
            obtain ⟨e, he, -⟩ := h
            simp at he
          | refl => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
        exact (Nat.card_eq_of_bijective (Quot.mk _) ⟨fun u v huv =>
          h0 u v (Quot.eqvGen_exact huv), Quot.mk_surjective⟩).symm
      rw [h]
      simp
    | insert e F he ih =>
      have hj := card_quot_le_card_quot_join_add_one
        (fun u v => ∃ e ∈ F, s e = u ∧ t e = v) (s e) (t e)
      have hc : Nat.card (Quot fun u v => (∃ e ∈ F, s e = u ∧ t e = v) ∨ (u = s e ∧ v = t e)) =
          Nat.card (Quot fun u v => ∃ e' ∈ insert e F, s e' = u ∧ t e' = v) := by
        refine card_quot_congr (fun u v huv => .rel _ _ ?_) fun u v huv => .rel _ _ ?_
        · rcases huv with ⟨e', he', h⟩ | ⟨rfl, rfl⟩
          · exact ⟨e', Finset.mem_insert_of_mem he', h⟩
          · exact ⟨e, Finset.mem_insert_self _ _, rfl, rfl⟩
        · obtain ⟨e', he', h⟩ := huv
          rcases Finset.mem_insert.1 he' with rfl | he'
          · exact .inr ⟨h.1.symm, h.2.symm⟩
          · exact .inl ⟨e', he', h⟩
      rw [Finset.card_insert_of_notMem he]
      omega
  have h := key Finset.univ
  have hc : Nat.card (Quot fun u v => ∃ e ∈ (Finset.univ : Finset E), s e = u ∧ t e = v) =
      Nat.card (Quot fun u v => ∃ e, s e = u ∧ t e = v) :=
    card_quot_congr (fun u v ⟨e, _, h⟩ => .rel _ _ ⟨e, h⟩)
      fun u v ⟨e, h⟩ => .rel _ _ ⟨e, Finset.mem_univ _, h⟩
  rw [hc, Finset.card_univ, ← Nat.card_eq_fintype_card] at h
  exact h

variable {M N : OrientedZeroManifold}

/-- The boundary circles of `d ⇒ d'` with a property `p` are those among the circles of `d`, among
the circles of `d'`, and among the circles made of arcs.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem card_boundaryCircle_subtype {d d' : OneCobordism M N} (p : d.BoundaryCircle d' → Prop) :
    Nat.card {b // p b} = Nat.card {j // p (.inl j)} + Nat.card {j // p (.inr (.inl j))} +
      Nat.card {q // p (.inr (.inr q))} := by
  rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum, Nat.card_congr Equiv.subtypeSum,
    Nat.card_sum, add_assoc]

open Classical in
/-- Summed over the components with a property `R`, the Euler numbers `2 - 2 g - b` of a normal
form are `2 m - #(boundary circles on those components)` for an integer `m` at most the number of
those components (`m` is the sum of the `1 - g`).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem exists_finsum_euler {d d' : OneCobordism M N} (U : TwoCobordism d d')
    (R : U.Comp → Prop) :
    ∃ m : ℤ, (∑ᶠ k, if R k then U.euler k else 0) = 2 * m - Nat.card {b // R (U.comp b)} ∧
      m ≤ Nat.card {k // R k} := by
  let _ : Fintype U.Comp := Fintype.ofFinite _
  have hcard : (Nat.card {b // R (U.comp b)} : ℤ) =
      ∑ k, if R k then (Nat.card {b // U.comp b = k} : ℤ) else 0 := by
    let e : {b // R (U.comp b)} ≃ Σ k : {k // R k}, {b // U.comp b = k.1} :=
      (Equiv.sigmaSubtypeFiberEquivSubtype U.comp fun _ => Iff.rfl).symm
    rw [Nat.card_congr e, Nat.card_sigma, Nat.cast_sum, ← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun k => by simp)
      (fun k => (Nat.card {b // U.comp b = k} : ℤ))).symm
  refine ⟨∑ k, if R k then 1 - (U.genus k : ℤ) else 0, ?_, ?_⟩
  · rw [finsum_eq_sum_of_fintype, hcard, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · unfold TwoCobordism.euler
      ring
    · ring
  · calc (∑ k, if R k then 1 - (U.genus k : ℤ) else 0) ≤ ∑ k, if R k then (1 : ℤ) else 0 :=
          Finset.sum_le_sum fun k _ => by
            split_ifs
            · have := (U.genus k).cast_nonneg (α := ℤ)
              linarith
            · exact le_rfl
      _ = Nat.card {k // R k} := by
          rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

variable {c c' c'' : OneCobordism M N} (S : TwoCobordism c c') (T : TwoCobordism c' c'')

omit S T in
/-- The closing permutation of `c ∪ c̄''` is that of `c ∪ c̄'` followed by that of `c' ∪ c̄''`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem closing_trans_closing : (c.closing c').trans (c'.closing c'') = c.closing c'' :=
  Equiv.ext fun t => by simp only [closing, Equiv.trans_apply, Equiv.apply_symm_apply]

/-- The piece of `S` and the piece of `T` on the arc of `c'` with tail `t` lie on one glued
component.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem glueMap_arc_eq (t : Tail M N) :
    glueMap S T (.inl (S.comp (.inr (.inr (Quotient.mk _ t))))) =
      glueMap S T (.inr (T.comp (.inr (.inr (Quotient.mk _ t))))) :=
  Quot.sound ⟨.inl t, rfl, rfl⟩

/-- The piece of `S` and the piece of `T` on a circle of `c'` lie on one glued component.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem glueMap_circle_eq (j : Fin c'.circles) :
    glueMap S T (.inl (S.comp (.inr (.inl j)))) = glueMap S T (.inr (T.comp (.inl j))) :=
  Quot.sound ⟨.inr j, rfl, rfl⟩

/-- On a glued component `K`: the circles made of arcs that lie on `K` as boundary circles of `S`,
of `T` and of the glued surface, together with the arcs of `c'` on `K`, are even in number (the
sign of `σ₂ σ₁` restricted to the tails on `K`).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem even_card_arcCircles (K : GluedComp S T) :
    Even (Nat.card {q // glueMap S T (.inl (S.comp (.inr (.inr q)))) = K} +
      Nat.card {q // glueMap S T (.inr (T.comp (.inr (.inr q)))) = K} +
      Nat.card {q // glueBoundary S T (.inr (.inr q)) = K} +
      Nat.card {t : Tail M N //
        glueMap S T (.inl (S.comp (.inr (.inr (Quotient.mk _ t))))) = K}) := by
  classical
  let p : Tail M N → Prop := fun t =>
    glueMap S T (.inl (S.comp (.inr (.inr (Quotient.mk _ t))))) = K
  have h1 : ∀ t, p (c.closing c' t) ↔ p t := fun t => by
    have h : (Quotient.mk (Equiv.Perm.SameCycle.setoid (c.closing c')) (c.closing c' t)) =
        Quotient.mk _ t :=
      Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))
    simp only [p, h]
  have h2 : ∀ t, p (c'.closing c'' t) ↔ p t := fun t => by
    have h : (Quotient.mk (Equiv.Perm.SameCycle.setoid (c'.closing c''))
        (c'.closing c'' t)) = Quotient.mk _ t :=
      Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))
    simp only [p, glueMap_arc_eq, h]
  have h3 : ∀ t, p (c.closing c'' t) ↔ p t := fun t => by
    simp only [p, glueMap_closing]
  have hz1 := card_subtype_quotient_sameCycle (c.closing c') h1
    (fun q => glueMap S T (.inl (S.comp (.inr (.inr q)))) = K) fun _ => Iff.rfl
  have hz2 := card_subtype_quotient_sameCycle (c'.closing c'') h2
    (fun q => glueMap S T (.inr (T.comp (.inr (.inr q)))) = K) fun t => by
      simp only [p, glueMap_arc_eq]
  have hz3 := card_subtype_quotient_sameCycle (c.closing c'') h3
    (fun q => glueBoundary S T (.inr (.inr q)) = K) fun _ => Iff.rfl
  have e : ((c.closing c').subtypePerm h1).trans ((c'.closing c'').subtypePerm h2) =
      (c.closing c'').subtypePerm h3 :=
    Equiv.ext fun t => Subtype.ext (by
      change (c'.closing c'') (c.closing c' t.1) = c.closing c'' t.1
      rw [← closing_trans_closing (c := c) (c' := c') (c'' := c''), Equiv.trans_apply])
  have key := even_card_quotient_add ((c.closing c').subtypePerm h1)
    ((c'.closing c'').subtypePerm h2)
  rw [e, ← hz1, ← hz2, ← hz3] at key
  exact key

/-- On every glued component `K` of `S : c ⇒ c'` glued to `T : c' ⇒ c''`, the number `2 - b - χ`
(`b` the boundary circles that `K` carries, `χ` its Euler number) is even: the parity half of the
existence of the glued genus `(2 - b - χ) / 2`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem even_two_sub_card_sub_gluedEuler (K : GluedComp S T) :
    Even ((2 : ℤ) - Nat.card {b // glueBoundary S T b = K} - gluedEuler S T K) := by
  obtain ⟨mS, hS, -⟩ := exists_finsum_euler S (fun k => glueMap S T (.inl k) = K)
  obtain ⟨mT, hT, -⟩ := exists_finsum_euler T (fun k => glueMap S T (.inr k) = K)
  have hE : gluedEuler S T K =
      (2 * mS - Nat.card {b // glueMap S T (.inl (S.comp b)) = K}) +
      (2 * mT - Nat.card {b // glueMap S T (.inr (T.comp b)) = K}) -
      Nat.card {t : Tail M N //
        glueMap S T (.inl (S.comp (.inr (.inr (Quotient.mk _ t))))) = K} := by
    rw [gluedEuler, finsum_sum_split]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hS, hT]
  have hK := card_boundaryCircle_subtype (fun b => glueBoundary S T b = K)
  have hSb := card_boundaryCircle_subtype (fun b => glueMap S T (.inl (S.comp b)) = K)
  have hTb := card_boundaryCircle_subtype (fun b => glueMap S T (.inr (T.comp b)) = K)
  have hc' : Nat.card {j : Fin c'.circles // glueMap S T (.inl (S.comp (.inr (.inl j)))) = K} =
      Nat.card {j : Fin c'.circles // glueMap S T (.inr (T.comp (.inl j))) = K} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun j => by rw [glueMap_circle_eq])
  have hc : Nat.card {j : Fin c.circles // glueBoundary S T (.inl j) = K} =
      Nat.card {j : Fin c.circles // glueMap S T (.inl (S.comp (.inl j))) = K} := rfl
  have hc'' : Nat.card {j : Fin c''.circles // glueBoundary S T (.inr (.inl j)) = K} =
      Nat.card {j : Fin c''.circles // glueMap S T (.inr (T.comp (.inr (.inl j)))) = K} := rfl
  obtain ⟨r, hr⟩ := even_card_arcCircles S T K
  refine ⟨1 - mS - mT +
    Nat.card {j : Fin c'.circles // glueMap S T (.inl (S.comp (.inr (.inl j)))) = K} + r -
    Nat.card {q // glueBoundary S T (.inr (.inr q)) = K}, ?_⟩
  rw [hE]
  omega

/-- `S` and `T` have a vertical gluing as soon as every glued component satisfies `χ ≤ 2 - b`
(the genus inequality, stated here as a hypothesis and proved below as `gluedEuler_le`): with the
parity `even_two_sub_card_sub_gluedEuler`, `2 - b - χ` is then twice a natural number.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem exists_isVerticalGluing_of_le
    (h : ∀ K : GluedComp S T, gluedEuler S T K ≤ 2 - Nat.card {b // glueBoundary S T b = K}) :
    ∃ U : TwoCobordism c c'', S.IsVerticalGluing T U := by
  refine (exists_isVerticalGluing_iff S T).2 fun K => ?_
  obtain ⟨r, hr⟩ := even_two_sub_card_sub_gluedEuler S T K
  have hK := h K
  have hr0 : 0 ≤ r := by omega
  refine ⟨r.toNat, ?_⟩
  rw [Int.toNat_of_nonneg hr0]
  omega

/-- The genus inequality on a glued component `K`: `χ ≤ 2 - b`. On `K` the pieces have
`χ ≤ 2 - (their boundary circles)`; the rest is the genus inequality for hypermaps
(`card_quotient_add_le`) for the closing permutations on the tails lying on `K`, and the count of
components of the graph whose vertices are the pieces on `K` and the orbits of those tails, and
whose edges are the circles of `c'` on `K` and the cycles of the closing permutations on `K` (it
is connected, since `K` is).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem gluedEuler_le (K : GluedComp S T) :
    gluedEuler S T K ≤ 2 - Nat.card {b // glueBoundary S T b = K} := by
  classical
  let p : Tail M N → Prop := fun t =>
    glueMap S T (.inl (S.comp (.inr (.inr (Quotient.mk _ t))))) = K
  have h1 : ∀ t, p (c.closing c' t) ↔ p t := fun t => by
    have h : (Quotient.mk (Equiv.Perm.SameCycle.setoid (c.closing c')) (c.closing c' t)) =
        Quotient.mk _ t :=
      Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))
    simp only [p, h]
  have h2 : ∀ t, p (c'.closing c'' t) ↔ p t := fun t => by
    have h : (Quotient.mk (Equiv.Perm.SameCycle.setoid (c'.closing c''))
        (c'.closing c'' t)) = Quotient.mk _ t :=
      Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))
    simp only [p, glueMap_arc_eq, h]
  have h3 : ∀ t, p (c.closing c'' t) ↔ p t := fun t => by
    simp only [p, glueMap_closing]
  have hz1 := card_subtype_quotient_sameCycle (c.closing c') h1
    (fun q => glueMap S T (.inl (S.comp (.inr (.inr q)))) = K) fun _ => Iff.rfl
  have hz2 := card_subtype_quotient_sameCycle (c'.closing c'') h2
    (fun q => glueMap S T (.inr (T.comp (.inr (.inr q)))) = K) fun t => by
      simp only [p, glueMap_arc_eq]
  have hz3 := card_subtype_quotient_sameCycle (c.closing c'') h3
    (fun q => glueBoundary S T (.inr (.inr q)) = K) fun _ => Iff.rfl
  have e : ((c.closing c').subtypePerm h1).trans ((c'.closing c'').subtypePerm h2) =
      (c.closing c'').subtypePerm h3 :=
    Equiv.ext fun t => Subtype.ext (by
      change (c'.closing c'') (c.closing c' t.1) = c.closing c'' t.1
      rw [← closing_trans_closing (c := c) (c' := c') (c'' := c''), Equiv.trans_apply])
  have hH := card_quotient_add_le ((c.closing c').subtypePerm h1)
    ((c'.closing c'').subtypePerm h2)
  rw [e] at hH
  let τ₁ := (c.closing c').subtypePerm h1
  let τ₂ := (c'.closing c'').subtypePerm h2
  let Piece := {x : S.Comp ⊕ T.Comp // glueMap S T x = K}
  let Cls := Quot fun u v : {t // p t} => v = τ₁ u ∨ v = τ₂ u
  let sPiece : Quotient (Equiv.Perm.SameCycle.setoid τ₁) → Piece :=
    Quotient.lift (fun u => ⟨.inl (S.comp (.inr (.inr (Quotient.mk _ u.1)))), u.2⟩)
      fun u v h => Subtype.ext (by
        change Sum.inl (S.comp (.inr (.inr (Quotient.mk _ u.1)))) =
          Sum.inl (S.comp (.inr (.inr (Quotient.mk _ v.1))))
        rw [Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.1 h)])
  let tPiece : Quotient (Equiv.Perm.SameCycle.setoid τ₂) → Piece :=
    Quotient.lift (fun u => ⟨.inr (T.comp (.inr (.inr (Quotient.mk _ u.1)))),
        (glueMap_arc_eq S T u.1).symm.trans u.2⟩)
      fun u v h => Subtype.ext (by
        change Sum.inr (T.comp (.inr (.inr (Quotient.mk _ u.1)))) =
          Sum.inr (T.comp (.inr (.inr (Quotient.mk _ v.1))))
        rw [Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.1 h)])
  let sCls : Quotient (Equiv.Perm.SameCycle.setoid τ₁) → Cls :=
    Quotient.lift (Quot.mk _) fun u v h =>
      Quot.eqvGen_sound (eqvGen_of_sameCycle τ₁ (fun w => .rel _ _ (.inl rfl)) h)
  let tCls : Quotient (Equiv.Perm.SameCycle.setoid τ₂) → Cls :=
    Quotient.lift (Quot.mk _) fun u v h =>
      Quot.eqvGen_sound (eqvGen_of_sameCycle τ₂ (fun w => .rel _ _ (.inr rfl)) h)
  let Edge := {j : Fin c'.circles // glueMap S T (.inl (S.comp (.inr (.inl j)))) = K} ⊕
    Quotient (Equiv.Perm.SameCycle.setoid τ₁) ⊕ Quotient (Equiv.Perm.SameCycle.setoid τ₂)
  let src : Edge → Piece ⊕ Cls := Sum.elim (fun j => .inl ⟨.inl (S.comp (.inr (.inl j.1))), j.2⟩)
    (Sum.elim (fun q => .inl (sPiece q)) fun q => .inl (tPiece q))
  let tgt : Edge → Piece ⊕ Cls := Sum.elim
    (fun j => .inl ⟨.inr (T.comp (.inl j.1)), (glueMap_circle_eq S T j.1).symm.trans j.2⟩)
    (Sum.elim (fun q => .inr (sCls q)) fun q => .inr (tCls q))
  have hG := card_le_card_quot_add_card src tgt
  have hpiece : ∀ x y : S.Comp ⊕ T.Comp, Relation.EqvGen (GlueRel S T) x y →
      ∀ (hx : glueMap S T x = K) (hy : glueMap S T y = K),
      Relation.EqvGen (fun u v => ∃ e, src e = u ∧ tgt e = v) (.inl ⟨x, hx⟩) (.inl ⟨y, hy⟩) := by
    intro x y hxy
    induction hxy with
    | rel x y h =>
      intro hx hy
      obtain ⟨q, rfl, rfl⟩ := h
      rcases q with t | j
      · have ht : p t := hx
        exact .trans _ (.inr (Quot.mk _ ⟨t, ht⟩)) _
          (.rel _ _ ⟨.inr (.inl (Quotient.mk _ ⟨t, ht⟩)), rfl, rfl⟩)
          (.symm _ _ (.rel _ _ ⟨.inr (.inr (Quotient.mk _ ⟨t, ht⟩)), rfl, rfl⟩))
      · exact .rel _ _ ⟨.inl ⟨j, hx⟩, rfl, rfl⟩
    | refl x => exact fun _ _ => .refl _
    | symm x y _ ih => exact fun hx hy => .symm _ _ (ih hy hx)
    | trans x y z hxy _ ih ih' =>
      intro hx hz
      have hy : glueMap S T y = K := ((glueMap_eq_iff S T x y).2 hxy).symm.trans hx
      exact .trans _ _ _ (ih hx hy) (ih' hy hz)
  obtain ⟨x0, hx0⟩ := glueMap_surjective S T K
  have hall : ∀ v : Piece ⊕ Cls,
      Relation.EqvGen (fun u v => ∃ e, src e = u ∧ tgt e = v) v (.inl ⟨x0, hx0⟩) := by
    rintro (⟨x, hx⟩ | cl)
    · exact hpiece x x0 ((glueMap_eq_iff S T x x0).1 (hx.trans hx0.symm)) hx hx0
    · induction cl using Quot.ind with
      | mk u =>
        exact .trans _ _ _ (.symm _ _ (.rel _ _ ⟨.inr (.inl (Quotient.mk _ u)), rfl, rfl⟩))
          (hpiece _ _ ((glueMap_eq_iff S T _ _).1 (u.2.trans hx0.symm)) _ hx0)
  have hone : Nat.card (Quot fun u v => ∃ e, src e = u ∧ tgt e = v) ≤ 1 := by
    have := Nat.card_le_card_of_surjective
      (fun _ : Unit => Quot.mk (fun u v => ∃ e, src e = u ∧ tgt e = v) (.inl ⟨x0, hx0⟩))
      fun q => by
        induction q using Quot.ind with
        | mk v => exact ⟨(), (Quot.eqvGen_sound (hall v)).symm⟩
    rwa [Nat.card_unique (α := Unit)] at this
  have hV : Nat.card (Piece ⊕ Cls) = Nat.card {k : S.Comp // glueMap S T (.inl k) = K} +
      Nat.card {k : T.Comp // glueMap S T (.inr k) = K} + Nat.card Cls := by
    rw [Nat.card_sum, Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  have hEd : Nat.card Edge =
      Nat.card {j : Fin c'.circles // glueMap S T (.inl (S.comp (.inr (.inl j)))) = K} +
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid τ₁)) +
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid τ₂)) := by
    rw [Nat.card_sum, Nat.card_sum, add_assoc]
  obtain ⟨mS, hS, hmS⟩ := exists_finsum_euler S (fun k => glueMap S T (.inl k) = K)
  obtain ⟨mT, hT, hmT⟩ := exists_finsum_euler T (fun k => glueMap S T (.inr k) = K)
  have hE : gluedEuler S T K =
      (2 * mS - Nat.card {b // glueMap S T (.inl (S.comp b)) = K}) +
      (2 * mT - Nat.card {b // glueMap S T (.inr (T.comp b)) = K}) -
      Nat.card {t : Tail M N //
        glueMap S T (.inl (S.comp (.inr (.inr (Quotient.mk _ t))))) = K} := by
    rw [gluedEuler, finsum_sum_split]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hS, hT]
  have hK := card_boundaryCircle_subtype (fun b => glueBoundary S T b = K)
  have hSb := card_boundaryCircle_subtype (fun b => glueMap S T (.inl (S.comp b)) = K)
  have hTb := card_boundaryCircle_subtype (fun b => glueMap S T (.inr (T.comp b)) = K)
  have hc' : Nat.card {j : Fin c'.circles // glueMap S T (.inl (S.comp (.inr (.inl j)))) = K} =
      Nat.card {j : Fin c'.circles // glueMap S T (.inr (T.comp (.inl j))) = K} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun j => by rw [glueMap_circle_eq])
  have hc : Nat.card {j : Fin c.circles // glueBoundary S T (.inl j) = K} =
      Nat.card {j : Fin c.circles // glueMap S T (.inl (S.comp (.inl j))) = K} := rfl
  have hc'' : Nat.card {j : Fin c''.circles // glueBoundary S T (.inr (.inl j)) = K} =
      Nat.card {j : Fin c''.circles // glueMap S T (.inr (T.comp (.inr (.inl j)))) = K} := rfl
  have ha : Fintype.card {t // p t} = Nat.card {t : Tail M N //
      glueMap S T (.inl (S.comp (.inr (.inr (Quotient.mk _ t))))) = K} :=
    (Nat.card_eq_fintype_card).symm
  have l1 : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid τ₁)) =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid ((c.closing c').subtypePerm h1))) := rfl
  have l2 : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid τ₂)) =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid ((c'.closing c'').subtypePerm h2))) := rfl
  have l3 : Nat.card Cls = Nat.card (Quot fun u v => v = ((c.closing c').subtypePerm h1) u ∨
      v = ((c'.closing c'').subtypePerm h2) u) := rfl
  rw [hE]
  omega

/-- Every pair of normal forms `S : c ⇒ c'`, `T : c' ⇒ c''` has a vertical gluing: on each glued
component `2 - b - χ` is even (`even_two_sub_card_sub_gluedEuler`) and not negative
(`gluedEuler_le`).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem exists_isVerticalGluing : ∃ U : TwoCobordism c c'', S.IsVerticalGluing T U :=
  exists_isVerticalGluing_of_le S T (gluedEuler_le S T)

/-- The constructed composite of any two normal forms is a vertical gluing of them.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem isVerticalGluing_composite : S.IsVerticalGluing T (composite S T) :=
  (isVerticalGluing_composite_iff S T).2 (exists_isVerticalGluing S T)

omit S T in
/-- Composition of classes is associative.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem compClass_assoc {c₀ c₁ c₂ c₃ : OneCobordism M N} (φ : TwoCobordismClass c₀ c₁)
    (ψ : TwoCobordismClass c₁ c₂) (χ : TwoCobordismClass c₂ c₃) :
    compClass (compClass φ ψ) χ = compClass φ (compClass ψ χ) :=
  compClass_assoc_of_glues (fun S T => exists_isVerticalGluing S T) φ ψ χ

end TwoCobordism

namespace KhovanovRozansky

open TwoCobordism

variable {I : Type} [Fintype I] {s : I → ℤˣ} {hs : IsBalanced s}

/-- The category `Cob_{I,s}`: objects the oriented one-dimensional manifolds `N` with boundary `I`
whose orientation induces `s` (`OneManifold I s hs`); morphisms from `N₀` to `N₁` the oriented
surfaces with boundary `N₀ ∪ -N₁ ∪ I × [0, 1]` and corners `I × {0} ⊔ I × {1}`, up to
diffeomorphism rel boundary (`TwoCobordismClass N₀ N₁`); the identity the cylinder `N × [0, 1]`;
composition gluing along the common object (the class of the constructed composite, a vertical
gluing of any representatives). The page prints no quotient, identity or composition law; these
and the normal forms are the library's model.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
The page prints objects and morphisms only; the quotient rel boundary, cylinder identity and
gluing composition are the library's.
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
noncomputable instance category : CategoryTheory.Category.{1} (OneManifold I s hs) where
  Hom N₀ N₁ := TwoCobordismClass N₀ N₁
  id N := Quot.mk _ (TwoCobordism.cylinder N)
  comp φ ψ := compClass φ ψ
  id_comp φ := compClass_cylinder_left φ
  comp_id φ := compClass_cylinder_right φ
  assoc φ ψ χ := compClass_assoc φ ψ χ

/-- The identity of `N` in `Cob_{I,s}` is the class of the cylinder `N × [0, 1]`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem id_eq_cylinder (N : OneManifold I s hs) :
    CategoryTheory.CategoryStruct.id N = (Quot.mk _ (TwoCobordism.cylinder N) :
      TwoCobordismClass N N) :=
  rfl

/-- The composite in `Cob_{I,s}` of the classes of `S` and `T` is the class of any vertical gluing
`U` of `S` and `T` (the standing relation `TwoCobordism.IsVerticalGluing`).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).

Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem comp_mk_of_isVerticalGluing {N₀ N₁ N₂ : OneManifold I s hs} {S : TwoCobordism N₀ N₁}
    {T : TwoCobordism N₁ N₂} {U : TwoCobordism N₀ N₂} (h : S.IsVerticalGluing T U) :
    CategoryTheory.CategoryStruct.comp (obj := OneManifold I s hs)
      (Quot.mk _ S : TwoCobordismClass N₀ N₁) (Quot.mk _ T : TwoCobordismClass N₁ N₂) =
      (Quot.mk _ U : TwoCobordismClass N₀ N₂) :=
  compClass_mk S T h

end KhovanovRozansky

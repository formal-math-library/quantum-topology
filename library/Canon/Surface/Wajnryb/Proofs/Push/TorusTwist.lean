/-
The twist round the torus of the first two curves lies among the pushes and the first twist.
-/
import Canon.Surface.Wajnryb.Proofs.Push.Normalise

/-!
# The torus of the first two curves

Write `N` for the normaliser of the pushes and the first twist and `Y` for the twist round all
holes.  The hyperelliptic relation says that the turn `f` carries `x 3 A (x 3)⁻¹`, for a conjugate
`A` of `Y` that braids with `x 3` and commutes with `f`, into `N`.  Hence `f (x 3) f⁻¹` and so the
other circle lie in `N`; the move of the second push by the other circle then puts
`D = (x 1 x 2) ^ 6` among the pushes and the powers of `x 1`.

## Main results

* `Surface.Wajnryb.Relations.torusTwist_mem`
-/

namespace Surface.Wajnryb

variable {G : Type*} [Group G] {g : ℕ} {x : ℕ → G}

/-- The product `x 4 * x 5 * ⋯ * x n` along the chain. -/
private def tailUp (x : ℕ → G) (n : ℕ) : G := ((List.range' 4 (n - 3)).map x).prod

/-- The product `x n * ⋯ * x 5 * x 4` down the chain. -/
private def tailDown (x : ℕ → G) (n : ℕ) : G := ((List.range' 4 (n - 3)).map x).reverse.prod

namespace Relations

variable (R : Relations g x)
include R

/-- The product down and up the chain through the turn. -/
private theorem down_mul_up : downWord g x * upWord g x =
    tailDown x (2 * g) * x 3 * flipWord x * x 3 * tailUp x (2 * g) := by
  have := R.three_le
  have e : List.range' 1 (2 * g) = [1, 2, 3] ++ List.range' 4 (2 * g - 3) := by
    conv_lhs => rw [show 2 * g = 3 + (2 * g - 3) by omega]
    rw [← List.range'_append_1]
    rfl
  simp only [downWord, upWord, tailDown, tailUp, e, List.reverse_append, List.prod_append,
    List.map_cons, List.reverse_cons, List.nil_append, List.cons_append, List.prod_cons,
    List.prod_nil, mul_one, flipWord, mul_assoc]

/-- The third twist carried along the chain is the last one carried back. -/
private theorem tailUp_conj_three : ∀ {n : ℕ}, 3 ≤ n → n ≤ 2 * g →
    (tailUp x n)⁻¹ * x 3 * tailUp x n = ((List.range' 3 (n - 3)).map x).prod * x n *
      (((List.range' 3 (n - 3)).map x).prod)⁻¹ := by
  intro n h3
  induction n, h3 using Nat.le_induction with
  | base => simp [tailUp]
  | succ n hn ih =>
    intro hg
    set V := ((List.range' 3 (n - 3)).map x).prod with hV
    have hT : tailUp x (n + 1) = tailUp x n * x (n + 1) := by
      simp [tailUp, show n + 1 - 3 = n - 3 + 1 by omega, List.range'_concat,
        show 4 + (n - 3) = n + 1 by omega]
    have hV' : ((List.range' 3 (n + 1 - 3)).map x).prod = V * x n := by
      simp [hV, show n + 1 - 3 = n - 3 + 1 by omega, List.range'_concat,
        show 3 + (n - 3) = n by omega]
    have hc : Commute (x (n + 1)) V := Commute.list_prod_right _ _ fun y hy => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hi
      exact (R.comm i (n + 1) (by omega) (by omega) hg).symm
    calc (tailUp x (n + 1))⁻¹ * x 3 * tailUp x (n + 1)
        = (x (n + 1))⁻¹ * ((tailUp x n)⁻¹ * x 3 * tailUp x n) * x (n + 1) := by rw [hT]; group
      _ = ((x (n + 1))⁻¹ * V) * x n * (V⁻¹ * x (n + 1)) := by rw [ih (by omega)]; group
      _ = V * (x n * x (n + 1) * (x n)⁻¹) * V⁻¹ := by
        rw [conj_eq_inv_conj_of_braid (R.braid n (by omega) hg), hc.inv_left.eq,
          ← hc.inv_right.eq]
        group
      _ = _ := by rw [hV']; group

/-- The twist round three or more holes normalises the pushes and commutes with the turn. -/
private theorem holesWord_mem {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ g) : holesWord x j ∈
    Subgroup.normalizer (pushGroup g x ⊔ Subgroup.zpowers (x 1) : Subgroup G) ⊓
      Subgroup.centralizer {flipWord x} := by
  have := R.three_le
  set S := Subgroup.normalizer (pushGroup g x ⊔ Subgroup.zpowers (x 1) : Subgroup G) ⊓
    Subgroup.centralizer {flipWord x} with hS
  have mk : ∀ {a : G}, a ∈ Subgroup.normalizer
      (pushGroup g x ⊔ Subgroup.zpowers (x 1) : Subgroup G) → Commute (flipWord x) a → a ∈ S :=
    fun ha hc => ⟨ha, Subgroup.mem_centralizer_singleton_iff.2 hc.eq.symm⟩
  have h1S : x 1 ∈ S := mk (Subgroup.le_normalizer (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)))
    R.flipWord_one.1
  have h0N : x 0 ∈ Subgroup.normalizer
      (pushGroup g x ⊔ Subgroup.zpowers (x 1) : Subgroup G) := by
    rw [show x 0 = (pushWord x 0)⁻¹ * x 3 by simp [pushWord]]
    exact mul_mem (inv_mem (Subgroup.le_normalizer (pushWord_mem (k := 0) (by omega))))
      (R.chain_mem_normalizer le_rfl (by omega))
  have h0S : x 0 ∈ S := mk h0N (R.commute_flipWord (.inl rfl) (by omega))
  have hiS : ∀ i, 4 ≤ i → i ≤ 2 * g → x i ∈ S := fun i hi hig =>
    mk (R.chain_mem_normalizer (by omega) hig) (R.commute_flipWord (.inr (.inr hi)) hig)
  have h3S : holesWord x 3 ∈ S := by
    rw [holesWord_three]
    refine mk ?_ R.commute_flipWord_circles.2
    rw [show lanternWord x 2 = (x 1 * x 3 * x 5)⁻¹ * (x 0 * lanternWord x 1 * lanternWord x 0) by
      rw [R.lantern]; group]
    have h : ∀ i, 3 ≤ i → i ≤ 5 → x i ∈ Subgroup.normalizer
        (pushGroup g x ⊔ Subgroup.zpowers (x 1) : Subgroup G) :=
      fun i hi hi' => R.chain_mem_normalizer hi (by omega)
    have hk : skipMover x ∈ Subgroup.normalizer
        (pushGroup g x ⊔ Subgroup.zpowers (x 1) : Subgroup G) :=
      mul_mem (mul_mem (mul_mem (h 4 (by omega) (by omega)) (h 5 (by omega) le_rfl))
        (h 3 le_rfl (by omega))) (h 4 (by omega) (by omega))
    exact mul_mem (inv_mem (mul_mem (mul_mem h1S.1 (h 3 le_rfl (by omega)))
      (h 5 (by omega) le_rfl))) (mul_mem (mul_mem h0N
        (mul_mem (mul_mem hk h0N) (inv_mem hk))) R.shift_mem_normalizer)
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j by omega) with rfl | rfl | rfl | h4
    · simpa [holesWord] using h1S
    · simpa [holesWord] using h0S
    · exact h3S
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
      rw [holesWord]
      have i2 := ih (m + 2) (by omega) (by omega) (by omega)
      have i1 := ih (m + 1) (by omega) (by omega) (by omega)
      have hm : ∀ a, a ≤ 6 → (fun a => if a = 0 then holesWord x (m + 2) else if a = 1 then
          holesWord x (m + 1) else x (2 * m + a)) a ∈ S := fun a ha => by
        dsimp only
        split_ifs
        exacts [i2, i1, hiS _ (by omega) (by omega)]
      set y : ℕ → G := fun a => if a = 0 then holesWord x (m + 2) else if a = 1 then
        holesWord x (m + 1) else x (2 * m + a)
      have h := fun a ha => hm a ha
      have hw : widenMover y ∈ S := by
        simp only [widenMover]
        repeat' first
          | exact h _ (by omega)
          | exact inv_mem (h _ (by omega))
          | apply mul_mem
      exact mul_mem (mul_mem hw i2) (inv_mem hw)

/-- **The torus twist.** If the twist round all holes commutes with the chain between the third
and the last member and braids with the last, then the twist round the torus of the first two
curves lies among the pushes and the powers of the first twist. -/
theorem torusTwist_mem (hcomm : ∀ i, 3 ≤ i → i + 1 ≤ 2 * g → Commute (x i) (holesWord x g))
    (hbraid : x (2 * g) * holesWord x g * x (2 * g) =
      holesWord x g * x (2 * g) * holesWord x g) :
    (x 1 * x 2) ^ 6 ∈ pushGroup g x ⊔ Subgroup.zpowers (x 1) := by
  have := R.three_le
  set N := Subgroup.normalizer ((pushGroup g x ⊔ Subgroup.zpowers (x 1) : Subgroup G) : Set G)
  set f := flipWord x
  set Y := holesWord x g with hY
  set Q := tailUp x (2 * g) with hQ
  set A := Q * Y * Q⁻¹ with hA
  obtain ⟨hYN, hYf⟩ := R.holesWord_mem (j := g) (by omega) le_rfl
  have hfY : Commute f Y := (Subgroup.mem_centralizer_singleton_iff.1 hYf).symm
  have hi : ∀ i, 3 ≤ i → i ≤ 2 * g → x i ∈ N := fun i h h' => R.chain_mem_normalizer h h'
  have hQN : Q ∈ N := list_prod_mem (fun y hy => by
    obtain ⟨i, hi', rfl⟩ := List.mem_map.1 hy
    obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hi'
    exact hi i (by omega) (by omega))
  have hQsN : tailDown x (2 * g) ∈ N := list_prod_mem (fun y hy => by
    obtain ⟨i, hi', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hy)
    obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hi'
    exact hi i (by omega) (by omega))
  have hfQ : Commute f Q := Commute.list_prod_right _ _ fun y hy => by
    obtain ⟨i, hi', rfl⟩ := List.mem_map.1 hy
    obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hi'
    exact R.commute_flipWord (.inr (.inr h1)) (by omega)
  have hfA : Commute f A := (hfQ.mul_right hfY).mul_right hfQ.inv_right
  have hAN : A ∈ N := mul_mem (mul_mem hQN hYN) (inv_mem hQN)
  -- the braid of `x 3` with `A`
  have hb : x 3 * A * x 3 = A * x 3 * A := by
    set V := ((List.range' 3 (2 * g - 3)).map x).prod
    have hVY : Commute V Y := (Commute.list_prod_right _ _ fun y hy => by
      obtain ⟨i, hi', rfl⟩ := List.mem_map.1 hy
      obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hi'
      exact (hcomm i h1 (by omega)).symm).symm
    have e := braid_conj hbraid (Q * V)
    rwa [show Q * V * x (2 * g) * (Q * V)⁻¹ = x 3 by
        calc _ = Q * (V * x (2 * g) * V⁻¹) * Q⁻¹ := by group
          _ = _ := by rw [← R.tailUp_conj_three (by omega) le_rfl, ← hQ]; group,
      show Q * V * Y * (Q * V)⁻¹ = A by
        calc _ = Q * (V * Y * V⁻¹) * Q⁻¹ := by group
          _ = _ := by rw [hVY.eq, mul_inv_cancel_right]] at e
  -- the turn carries the third twist into the normaliser
  have hT : f * x 3 * f⁻¹ ∈ N := by
    have h : tailDown x (2 * g) * x 3 * f * x 3 * Q * Y =
        Y * (tailDown x (2 * g) * x 3 * f * x 3 * Q) := by
      have e := R.commute_hyper.eq
      rw [R.down_mul_up] at e
      exact e
    have hB : f * (x 3 * A * (x 3)⁻¹) * f⁻¹ =
        (x 3)⁻¹ * (tailDown x (2 * g))⁻¹ * Y * tailDown x (2 * g) * x 3 := by
      calc _ = (x 3)⁻¹ * (tailDown x (2 * g))⁻¹ * (tailDown x (2 * g) * x 3 * f * x 3 * Q * Y) *
            (f * x 3 * Q)⁻¹ := by rw [hA]; group
        _ = _ := by rw [h]; group
    have e : x 3 = A * (x 3 * A * (x 3)⁻¹) * A⁻¹ := by
      calc x 3 = x 3 * A * x 3 * (x 3)⁻¹ * A⁻¹ := by group
        _ = A * x 3 * A * (x 3)⁻¹ * A⁻¹ := by rw [hb]
        _ = _ := by group
    rw [show f * x 3 * f⁻¹ = A * (f * (x 3 * A * (x 3)⁻¹) * f⁻¹) * A⁻¹ by
      conv_lhs => rw [e]
      calc _ = (f * A) * (x 3 * A * (x 3)⁻¹) * (f * A)⁻¹ := by group
        _ = _ := by rw [hfA.eq]; group, hB]
    exact mul_mem (mul_mem hAN (mul_mem (mul_mem (mul_mem (mul_mem (inv_mem (hi 3 le_rfl
      (by omega))) (inv_mem hQsN)) hYN) hQsN) (hi 3 le_rfl (by omega)))) (inv_mem hAN)
  -- so the other circle is there
  have h0 : x 0 ∈ N := by
    have := (R.holesWord_mem (j := 2) (by omega) (by omega)).1
    simpa [holesWord] using this
  set w := x 4 * x 3 * (f * x 3 * f⁻¹) * x 4
  have hz : otherWord x = w * x 0 * w⁻¹ := by
    have c4 : Commute f (x 4) := R.commute_flipWord (i := 4) (.inr (.inr le_rfl)) (by omega)
    have c0 : Commute f (x 0) := R.commute_flipWord (i := 0) (.inl rfl) (by omega)
    calc otherWord x = x 4 * x 3 * (f * x 3) * x 4 * x 0 * (x 4 * x 3 * (f * x 3) * x 4)⁻¹ := by
          simp only [otherWord, otherMover, f, flipWord]; group
      _ = x 4 * x 3 * (f * x 3 * f⁻¹) * ((f * x 4) * x 0 * (f * x 4)⁻¹) *
          (x 4 * x 3 * (f * x 3 * f⁻¹))⁻¹ := by group
      _ = x 4 * x 3 * (f * x 3 * f⁻¹) * (x 4 * (f * x 0 * f⁻¹) * (x 4)⁻¹) *
          (x 4 * x 3 * (f * x 3 * f⁻¹))⁻¹ := by rw [c4.eq]; group
      _ = _ := by rw [c0.eq]; simp only [w]; group
  have hw : w ∈ N := mul_mem (mul_mem (mul_mem (hi 4 (by omega) (by omega))
    (hi 3 le_rfl (by omega))) hT) (hi 4 (by omega) (by omega))
  have hzN : otherWord x ∈ N := hz ▸ mul_mem (mul_mem hw h0) (inv_mem hw)
  -- and the torus twist among the pushes
  set P := pushGroup g x ⊔ Subgroup.zpowers (x 1)
  have p := fun k hk => pushWord_mem (g := g) (x := x) (k := k) hk
  have h1P : x 1 ∈ P := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  have hm : otherWord x * pushWord x 1 * (otherWord x)⁻¹ ∈ P :=
    (Subgroup.mem_normalizer_iff.1 hzN _).1 (p 1 (by omega))
  rw [R.otherWord_conj_pushWord_one] at hm
  have ha : x 1 * x 1 * ((x 1 * x 2) ^ 6)⁻¹ ∈ P := by
    have := mul_mem (mul_mem (inv_mem (p 1 (by omega))) hm) (p 0 (by omega))
    simpa [mul_assoc] using this
  simpa [mul_assoc] using mul_mem (inv_mem ha) (mul_mem h1P h1P)

end Relations

end Surface.Wajnryb

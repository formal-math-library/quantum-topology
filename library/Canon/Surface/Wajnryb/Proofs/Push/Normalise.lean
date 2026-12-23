/-
The words keeping the first curve normalise the pushes and the first twist.
-/
import Canon.Surface.Wajnryb.Proofs.Push.Flip
import Canon.Surface.Wajnryb.Proofs.Push.LastBraid
import Canon.Surface.Wajnryb.Proofs.Push.PairPush

/-!
# The words keeping the curve normalise the pushes

Each twist about a member of the chain moves a push to a product of pushes, and so do the circle
and the other circle, up to powers of the first twist. For the twist round `c 3`, `c 5` the
lantern shows that it commutes with the product of the pushes along `c 5` and `c 3` and that the
push along `c 6` carries it to the twist round three holes. Hence the words keeping the first
curve normalise the group of the pushes and the first twist.

## Main statements

* `Surface.Wajnryb.Relations.pushWord_moves`: the moves of neighbouring pushes along the chain.
* `Surface.Wajnryb.Relations.conj_mem_pushGroup_sup`: the normalisation.
-/

open Braid

namespace Surface.Wajnryb

variable {G : Type*} [Group G] {g : ℕ} {x : ℕ → G}

private theorem braid_chain_four :
    let S : Fin 4 → BraidGroup 5 := fun i => BraidGroup.σ i
    let J := S 3 * S 2 * S 1 * S 0 * S 0 * S 1 * S 2 * S 3
    S 3 * (J * (S 0 * S 1 * S 2) ^ 4) = J * (S 0 * S 1 * S 2) ^ 4 * S 3 := by
  refine braid_eq_of_reducedAction ?_
  decide +kernel

private theorem braid_chain_three :
    let a : BraidGroup 4 := BraidGroup.σ 0
    let b : BraidGroup 4 := BraidGroup.σ 1
    let c : BraidGroup 4 := BraidGroup.σ 2
    let f := b * a * a * b
    (a * b * c) ^ 4 = c * f * c * (f * (a * a)) ∧ f * c * f * c = c * f * c * f := by
  constructor <;> refine braid_eq_of_reducedAction ?_ <;> decide +kernel

/-- The pushes lie among the pushes and the powers of the first twist. -/
theorem pushWord_mem {k : ℕ} (hk : k < 2 * (g - 1)) :
    pushWord x k ∈ pushGroup g x ⊔ Subgroup.zpowers (x 1) :=
  Subgroup.mem_sup_left (Subgroup.subset_closure ⟨k, hk, rfl⟩)

namespace Relations

variable (R : Relations g x)
include R

/-- A twist commutes with the pushes along curves that it misses and along its own. -/
theorem commute_pushWord {i : ℕ} :
    ∀ {k : ℕ}, k < 2 * (g - 1) → 3 ≤ i → i ≤ 2 * g → i + 1 ≠ k + 3 → i ≠ k + 4 →
      Commute (x i) (pushWord x k)
  | 0, _, hi, hig, _, hi4 =>
    (R.commute (i := i) (j := 3) (by omega) hig (by omega) (by have := R.three_le; omega)
      (by omega) (by omega)).mul_right (R.comm_zero i (by omega) (by omega) hig).symm.inv_right
  | k + 1, hk, hi, hig, h1, h2 => by
    have hc : ∀ j, 1 ≤ j → j ≤ 2 * g → i + 1 ≠ j → j + 1 ≠ i → Commute (x i) (x j) :=
      fun j hj hj' a b => R.commute (by omega) hig hj hj' a b
    show Commute (x i) (x (k + 3) * x (k + 4) * pushWord x k * (x (k + 3) * x (k + 4))⁻¹)
    refine commute_conj_of ?_
    rcases eq_or_ne i (k + 4) with rfl | hne
    · rw [conj_inv_mul_of_braid (R.braid (k + 3) (by omega) (by omega))]
      exact commute_pushWord (i := k + 3) (by omega) (by omega) (by omega) (by omega) (by omega)
    rcases eq_or_ne i (k + 2) with rfl | hne2
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      show Commute _ (x (m + 3) * x (m + 4) * pushWord x m * (x (m + 3) * x (m + 4))⁻¹)
      refine commute_conj_of ?_
      have b1 : x (m + 3) * x (m + 4) * x (m + 3) = x (m + 4) * x (m + 3) * x (m + 4) :=
        R.braid (m + 3) (by omega) (by omega)
      have b2 : x (m + 4) * x (m + 5) * x (m + 4) = x (m + 5) * x (m + 4) * x (m + 5) :=
        R.braid (m + 4) (by omega) (by omega)
      have c1 : Commute (x (m + 3)) (x (m + 5)) := R.comm _ _ (by omega) (by omega) (by omega)
      have e : (x (m + 3) * x (m + 4))⁻¹ * ((x (m + 1 + 3) * x (m + 1 + 4))⁻¹ * x (m + 1 + 2) *
          (x (m + 1 + 3) * x (m + 1 + 4))) * (x (m + 3) * x (m + 4)) = x (m + 5) := by
        rw [show m + 1 + 2 = m + 3 from rfl, show m + 1 + 3 = m + 4 from rfl,
          show m + 1 + 4 = m + 5 from rfl]
        calc _ = (x (m + 3) * x (m + 4))⁻¹ * (x (m + 5))⁻¹ *
              ((x (m + 4))⁻¹ * x (m + 3) * x (m + 4)) * x (m + 5) * (x (m + 3) * x (m + 4)) := by
              group
          _ = (x (m + 3) * x (m + 4))⁻¹ * (x (m + 5))⁻¹ * x (m + 3) * x (m + 4) *
              ((x (m + 3))⁻¹ * x (m + 5) * x (m + 3)) * x (m + 4) := by
              rw [← conj_eq_inv_conj_of_braid b1]; group
          _ = (x (m + 3) * x (m + 4))⁻¹ * (x (m + 5))⁻¹ * x (m + 3) *
              (x (m + 4) * x (m + 5) * x (m + 4)) := by
              rw [mul_assoc (x (m + 3))⁻¹, ← c1.eq, inv_mul_cancel_left]; group
          _ = (x (m + 3) * x (m + 4))⁻¹ * (x (m + 5))⁻¹ * (x (m + 3) * x (m + 5)) * x (m + 4) *
              x (m + 5) := by rw [b2]; group
          _ = _ := by rw [c1.eq]; group
      rw [e]
      exact commute_pushWord (i := m + 5) (by omega) (by omega) (by omega) (by omega) (by omega)
    · have h3 := hc (k + 3) (by omega) (by omega) (by omega) (by omega)
      have h4 := hc (k + 4) (by omega) (by omega) (by omega) (by omega)
      rw [mul_assoc, (h3.mul_right h4).eq, inv_mul_cancel_left]
      exact commute_pushWord (i := i) (by omega) hi hig (by omega) (by omega)

/-- **The moves of neighbouring pushes along the chain.** -/
theorem pushWord_moves :
    ∀ {k : ℕ}, k + 1 < 2 * (g - 1) →
      x (k + 4) * pushWord x k * (x (k + 4))⁻¹ = pushWord x (k + 1) * pushWord x k ∧
      (x (k + 4))⁻¹ * pushWord x k * x (k + 4) = (pushWord x (k + 1))⁻¹ * pushWord x k ∧
      x (k + 3) * pushWord x (k + 1) * (x (k + 3))⁻¹ =
        pushWord x (k + 1) * (pushWord x k)⁻¹ ∧
      (x (k + 3))⁻¹ * pushWord x (k + 1) * x (k + 3) = pushWord x (k + 1) * pushWord x k
  | 0, _ => by
    have := R.three_le
    show x 4 * pushWord x 0 * (x 4)⁻¹ = pushWord x 1 * pushWord x 0 ∧
      (x 4)⁻¹ * pushWord x 0 * x 4 = (pushWord x 1)⁻¹ * pushWord x 0 ∧
      x 3 * pushWord x 1 * (x 3)⁻¹ = pushWord x 1 * (pushWord x 0)⁻¹ ∧
      (x 3)⁻¹ * pushWord x 1 * x 3 = pushWord x 1 * pushWord x 0
    have hb : x 3 * x 4 * x 3 = x 4 * x 3 * x 4 := R.braid 3 (by omega) (by omega)
    have hb0 : x 0 * (x 4)⁻¹ * (x 0)⁻¹ = (x 4)⁻¹ * (x 0)⁻¹ * x 4 := by
      have := congrArg Inv.inv (conj_eq_inv_conj_of_braid R.braid_zero)
      simpa [mul_assoc] using this
    have h30 : Commute (x 3) (x 0) := (R.comm_zero 3 (by omega) (by omega) (by omega)).symm
    have def1 : pushWord x 1 = x 3 * x 4 * pushWord x 0 * (x 3 * x 4)⁻¹ := rfl
    have hp : Commute (x 3) (pushWord x 0) := (Commute.refl (x 3)).mul_right h30.inv_right
    have a : x 4 * pushWord x 0 * (x 4)⁻¹ = pushWord x 1 * pushWord x 0 :=
      calc _ = x 4 * x 3 * x 4 * (x 4 * x 0 * x 4)⁻¹ := by
            simp [pushWord, mul_assoc]
        _ = x 4 * x 3 * x 4 * (x 0)⁻¹ * (x 4)⁻¹ * (x 0)⁻¹ := by rw [← R.braid_zero]; group
        _ = _ := by rw [← hb]; simp [pushWord, mul_assoc]
    have d : (x 3)⁻¹ * pushWord x 1 * x 3 = pushWord x 1 * pushWord x 0 := by
      rw [← a, def1]; group
    refine ⟨a, ?_, ?_, d⟩
    · calc _ = (x 4)⁻¹ * x 3 * x 4 * ((x 4)⁻¹ * (x 0)⁻¹ * x 4) := by simp [pushWord, mul_assoc]
        _ = x 3 * x 4 * (x 3)⁻¹ * (x 0 * (x 4)⁻¹ * (x 0)⁻¹) := by
            rw [← conj_eq_inv_conj_of_braid hb, ← hb0]
        _ = x 3 * x 4 * ((x 3)⁻¹ * x 0) * (x 4)⁻¹ * (x 0)⁻¹ := by group
        _ = _ := by rw [h30.inv_left.eq, def1]; simp [pushWord, mul_assoc]
    · rw [eq_mul_inv_iff_mul_eq]
      calc x 3 * pushWord x 1 * (x 3)⁻¹ * pushWord x 0
          = x 3 * (pushWord x 1 * pushWord x 0) * (x 3)⁻¹ := by
            rw [mul_assoc _ (x 3)⁻¹, hp.inv_left.eq]; group
        _ = pushWord x 1 := by rw [← d]; group
  | k + 1, hk => by
    obtain ⟨a, b, c, d⟩ := pushWord_moves (k := k) (by omega)
    set V := x (k + 3) * x (k + 4) * x (k + 5)
    have b3 : x (k + 3) * x (k + 4) * x (k + 3) = x (k + 4) * x (k + 3) * x (k + 4) :=
      R.braid (k + 3) (by omega) (by omega)
    have b4 : x (k + 4) * x (k + 5) * x (k + 4) = x (k + 5) * x (k + 4) * x (k + 5) :=
      R.braid (k + 4) (by omega) (by omega)
    have c35 : Commute (x (k + 3)) (x (k + 5)) := R.comm _ _ (by omega) (by omega) (by omega)
    have v3 : MulAut.conj V (x (k + 3)) = x (k + 4) := by
      simp only [MulAut.conj_apply, V]
      calc _ = x (k + 3) * x (k + 4) * (x (k + 5) * x (k + 3) * (x (k + 5))⁻¹) *
            (x (k + 3) * x (k + 4))⁻¹ := by group
        _ = _ := by rw [← c35.eq, mul_inv_cancel_right, conj_mul_of_braid b3]
    have v4 : MulAut.conj V (x (k + 4)) = x (k + 5) := by
      simp only [MulAut.conj_apply, V]
      calc _ = x (k + 3) * (x (k + 4) * x (k + 5) * x (k + 4) * (x (k + 4) * x (k + 5))⁻¹) *
            (x (k + 3))⁻¹ := by group
        _ = _ := by rw [conj_mul_of_braid b4, c35.eq, mul_inv_cancel_right]
    have p0 : MulAut.conj V (pushWord x k) = pushWord x (k + 1) := by
      have h := R.commute_pushWord (i := k + 5) (k := k) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      simp only [MulAut.conj_apply, V, pushWord]
      calc _ = x (k + 3) * x (k + 4) * (x (k + 5) * pushWord x k * (x (k + 5))⁻¹) *
            (x (k + 3) * x (k + 4))⁻¹ := by group
        _ = _ := by rw [h.eq, mul_inv_cancel_right]
    have p1 : MulAut.conj V (pushWord x (k + 1)) = pushWord x (k + 2) := by
      have h := R.commute_pushWord (i := k + 3) (k := k + 2) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      simp only [MulAut.conj_apply, V]
      calc _ = x (k + 3) * pushWord x (k + 2) * (x (k + 3))⁻¹ := by
            simp [pushWord, mul_assoc]
        _ = _ := by rw [h.eq, mul_inv_cancel_right]
    have ea := congrArg (MulAut.conj V) a
    have eb := congrArg (MulAut.conj V) b
    have ec := congrArg (MulAut.conj V) c
    have ed := congrArg (MulAut.conj V) d
    simp only [map_mul, map_inv, v3, v4, p0, p1] at ea eb ec ed
    exact ⟨ea, eb, ec, ed⟩

/-- A word keeping the curve that moves the pushes among pushes and powers of the first twist in
both directions normalises them. -/
theorem mem_normalizer_push {u : G} (hu : u ∈ keepGroup g x)
    (h : ∀ k, k < 2 * (g - 1) →
      u * pushWord x k * u⁻¹ ∈ pushGroup g x ⊔ Subgroup.zpowers (x 1) ∧
        u⁻¹ * pushWord x k * u ∈ pushGroup g x ⊔ Subgroup.zpowers (x 1)) :
    u ∈ Subgroup.normalizer (pushGroup g x ⊔ Subgroup.zpowers (x 1) : Subgroup G) := by
  set N := pushGroup g x ⊔ Subgroup.zpowers (x 1)
  have key : ∀ v ∈ keepGroup g x, (∀ k, k < 2 * (g - 1) → v * pushWord x k * v⁻¹ ∈ N) →
      ∀ n ∈ N, v * n * v⁻¹ ∈ N := fun v hv hk => by
    suffices N ≤ N.comap (MulAut.conj v).toMonoidHom from fun n hn => this hn
    refine sup_le ((Subgroup.closure_le _).2 ?_) (Subgroup.zpowers_le.2 ?_)
    · rintro _ ⟨k, hk', rfl⟩; exact hk k hk'
    · show v * x 1 * v⁻¹ ∈ N
      rw [← (R.commute_one_curveGroup (keepGroup_le_curveGroup hv)).eq, mul_inv_cancel_right]
      exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  rw [Subgroup.mem_normalizer_iff]
  refine fun n => ⟨key u hu (fun k hk => (h k hk).1) n, fun hn => ?_⟩
  simpa [mul_assoc] using key u⁻¹ (inv_mem hu) (fun k hk => by simpa using (h k hk).2) _ hn

/-- The twists about the members of the chain from the third on normalise the pushes. -/
theorem chain_mem_normalizer {i : ℕ} (hi : 3 ≤ i) (hig : i ≤ 2 * g) :
    x i ∈ Subgroup.normalizer (pushGroup g x ⊔ Subgroup.zpowers (x 1) : Subgroup G) := by
  refine R.mem_normalizer_push (mem_keepGroup hi hig) fun k hk => ?_
  have hm := fun j hj => pushWord_mem (g := g) (x := x) (k := j) hj
  by_cases h4 : i = k + 4
  · subst h4
    obtain ⟨a, b, -, -⟩ := R.pushWord_moves (k := k) (by omega)
    rw [a, b]
    exact ⟨mul_mem (hm _ (by omega)) (hm _ hk), mul_mem (inv_mem (hm _ (by omega))) (hm _ hk)⟩
  by_cases h2 : i + 1 = k + 3
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain rfl : i = j + 3 := by omega
    obtain ⟨-, -, c, d⟩ := R.pushWord_moves (k := j) hk
    rw [c, d]
    exact ⟨mul_mem (hm _ hk) (inv_mem (hm _ (by omega))), mul_mem (hm _ hk) (hm _ (by omega))⟩
  have hc := R.commute_pushWord hk hi hig h2 h4
  rw [hc.eq, mul_inv_cancel_right, hc.inv_left.eq, inv_mul_cancel_right]
  exact ⟨hm _ hk, hm _ hk⟩

/-- An element commuting with `x (k + 4)` carries the push `k + 1` among the pushes once it
does so for the push `k`. -/
theorem conj_pushWord_succ {u : G} {k : ℕ} (hk : k + 1 < 2 * (g - 1))
    (hu : Commute u (x (k + 4)))
    (h : u * pushWord x k * u⁻¹ ∈ pushGroup g x ⊔ Subgroup.zpowers (x 1)) :
    u * pushWord x (k + 1) * u⁻¹ ∈ pushGroup g x ⊔ Subgroup.zpowers (x 1) := by
  have e : u * pushWord x (k + 1) * u⁻¹ = x (k + 4) * (u * pushWord x k * u⁻¹) * (x (k + 4))⁻¹ *
      (u * pushWord x k * u⁻¹)⁻¹ := by
    calc _ = u * x (k + 4) * pushWord x k * ((x (k + 4))⁻¹ * u⁻¹) *
          (u * pushWord x k * u⁻¹)⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq]
          have := (R.pushWord_moves hk).1
          simp only [mul_assoc, inv_mul_cancel_left] at this ⊢
          rw [← mul_assoc (pushWord x (k + 1)), ← this]
          simp only [mul_assoc]
      _ = _ := by rw [hu.eq, ← hu.inv_inv.eq]; group
  rw [e]
  exact mul_mem ((Subgroup.mem_normalizer_iff.1
    (R.chain_mem_normalizer (i := k + 4) (by omega) (by omega)) _).1 h) (inv_mem h)

/-- The twist round three holes commutes with those round `c 1, c 5` and `c 3, c 5`. -/
theorem commute_widen_lantern :
    Commute (lanternWord x 2) (lanternWord x 1) ∧ Commute (lanternWord x 2) (lanternWord x 0) := by
  have := R.three_le
  have h : ∀ i, i ≤ 5 → Commute (lanternWord x 2) (x i) := fun i hi =>
    (R.commute_widen (.inl hi) (by omega)).symm
  have hs : Commute (lanternWord x 2) (skipMover x) :=
    (((h 4 (by omega)).mul_right (h 5 le_rfl)).mul_right (h 3 (by omega))).mul_right
      (h 4 (by omega))
  have ht : Commute (lanternWord x 2) (shiftMover x) :=
    ((((h 2 (by omega)).mul_right (h 3 (by omega))).mul_right (h 1 (by omega))).mul_right
      (h 2 (by omega))).mul_right hs
  exact ⟨(hs.mul_right (h 0 (by omega))).mul_right hs.inv_right,
    (ht.mul_right (h 0 (by omega))).mul_right ht.inv_right⟩

/-- The lantern read cyclically. -/
theorem lantern_rotate :
    Commute (x 0) (lanternWord x 1 * lanternWord x 0) ∧
      Commute (lanternWord x 0) (x 0 * lanternWord x 1) := by
  have := R.three_le
  have hK : ∀ u, Commute u (x 1) → Commute u (x 3) → Commute u (x 5) →
      Commute u (lanternWord x 2) → Commute u (x 0 * lanternWord x 1 * lanternWord x 0) :=
    fun u a b c d => by rw [R.lantern]; exact ((a.mul_right b).mul_right c).mul_right d
  have z := hK _ (R.comm_zero 1 le_rfl (by omega) (by omega))
    (R.comm_zero 3 (by omega) (by omega) (by omega))
    (R.comm_zero 5 (by omega) (by omega) (by omega))
    (R.commute_widen (i := 0) (.inl (by omega)) (by omega))
  have e := hK _ (R.commute_shift (i := 1) (.inl rfl) (by omega)).symm
    (R.commute_shift (i := 3) (by omega) (by omega)).symm
    (R.commute_shift (i := 5) (by omega) (by omega)).symm R.commute_widen_lantern.2.symm
  constructor
  · have := z.eq
    simp only [mul_assoc] at this
    simpa [Commute, SemiconjBy, mul_assoc] using mul_left_cancel this
  · have := e.eq
    simp only [← mul_assoc] at this
    have := mul_right_cancel this
    simpa [Commute, SemiconjBy, mul_assoc] using this

/-- **The push along the sixth curve carries the twist round `c 3, c 5` to that round three
holes.** -/
theorem pushWord_three_conj :
    (pushWord x 3)⁻¹ * lanternWord x 0 * pushWord x 3 = lanternWord x 2 := by
  have := R.three_le
  set E := lanternWord x 0
  set F := lanternWord x 1
  set W := lanternWord x 2
  have p3 : pushWord x 3 = x 5 * x 6 * (x 5 * F⁻¹) * (x 5 * x 6)⁻¹ := by
    show x 5 * x 6 * pushWord x 2 * (x 5 * x 6)⁻¹ = _
    rw [R.pushWord_two]
  have c5F : Commute (x 5) F := R.commute_skip (by omega) (by omega)
  have c5E : Commute (x 5) E := R.commute_shift (by omega) (by omega)
  have bE := conj_eq_inv_conj_of_braid (R.braid_shift (i := 6) (.inr rfl)).symm
  have bW := conj_eq_inv_conj_of_braid (R.braid_widen).symm
  set K := x 1 * x 3 * x 5 * W with hK
  have hFE : F * E = (x 0)⁻¹ * K := by
    rw [hK, ← R.lantern]; group
    rfl
  have fixW : (x 5)⁻¹ * (F * E) * x 6 * (F * E)⁻¹ * x 5 = W * x 6 * W⁻¹ := by
    have c5W : Commute (x 5) W := R.commute_widen (.inl le_rfl) (by omega)
    have c1 : Commute (x 1) (x 5 * (W * x 6 * W⁻¹) * (x 5)⁻¹) := by
      have a := R.comm 1 5 le_rfl (by omega) (by omega)
      have b : Commute (x 1) W := R.commute_widen (.inl (by omega)) (by omega)
      exact (a.mul_right ((b.mul_right (R.comm 1 6 le_rfl (by omega) (by omega))).mul_right
        b.inv_right)).mul_right a.inv_right
    have c3 : Commute (x 3) (x 5 * (W * x 6 * W⁻¹) * (x 5)⁻¹) := by
      have a := R.comm 3 5 (by omega) (by omega) (by omega)
      have b : Commute (x 3) W := R.commute_widen (.inl (by omega)) (by omega)
      exact (a.mul_right ((b.mul_right (R.comm 3 6 (by omega) (by omega) (by omega))).mul_right
        b.inv_right)).mul_right a.inv_right
    have c0 : Commute (x 0) (x 5 * (W * x 6 * W⁻¹) * (x 5)⁻¹) := by
      have a := R.comm_zero 5 (by omega) (by omega) (by omega)
      have b : Commute (x 0) W := R.commute_widen (.inl (by omega)) (by omega)
      exact (a.mul_right ((b.mul_right (R.comm_zero 6 (by omega) (by omega) (by omega))).mul_right
        b.inv_right)).mul_right a.inv_right
    calc _ = (x 5)⁻¹ * (((x 0)⁻¹ * (x 1 * x 3)) * (x 5 * (W * x 6 * W⁻¹) * (x 5)⁻¹) *
          ((x 0)⁻¹ * (x 1 * x 3))⁻¹) * x 5 := by rw [hFE, hK]; group
      _ = _ := by
          rw [(c0.inv_left.mul_left (c1.mul_left c3)).eq, mul_inv_cancel_right]; group
  calc (pushWord x 3)⁻¹ * E * pushWord x 3
      = x 5 * x 6 * (F * (x 5)⁻¹ * (x 6)⁻¹ * ((x 5)⁻¹ * E * x 5) * x 6 * x 5 * F⁻¹) *
          (x 5 * x 6)⁻¹ := by rw [p3]; group
    _ = x 5 * x 6 * ((F * (x 5)⁻¹) * ((x 6)⁻¹ * E * x 6) * (x 5 * F⁻¹)) * (x 5 * x 6)⁻¹ := by
        rw [mul_assoc (x 5)⁻¹, ← c5E.eq, inv_mul_cancel_left]; group
    _ = x 5 * x 6 * ((x 5)⁻¹ * (F * E) * x 6 * (F * E)⁻¹ * x 5) * (x 5 * x 6)⁻¹ := by
        rw [← bE, ← c5F.inv_left.eq, c5F.inv_right.eq]; simp only [E]; group
    _ = x 5 * x 6 * (W * x 6 * W⁻¹) * (x 5 * x 6)⁻¹ := by rw [fixW]
    _ = x 5 * W * (x 5)⁻¹ := by rw [bW]; group; rfl
    _ = _ := by
        rw [show Commute (x 5) W from R.commute_widen (.inl le_rfl) (by omega) |>.eq,
          mul_inv_cancel_right]

/-- The twist round `c 3, c 5` normalises the pushes. -/
theorem shift_mem_normalizer :
    lanternWord x 0 ∈
      Subgroup.normalizer (pushGroup g x ⊔ Subgroup.zpowers (x 1) : Subgroup G) := by
  have := R.three_le
  set E := lanternWord x 0
  set F := lanternWord x 1
  set N := pushGroup g x ⊔ Subgroup.zpowers (x 1)
  obtain ⟨hz, hE⟩ := R.lantern_rotate
  have c5F : Commute (x 5) F := R.commute_skip (by omega) (by omega)
  have c3F : Commute (x 3) F := R.commute_skip (by omega) (by omega)
  have c35 : Commute (x 3) (x 5) := R.comm 3 5 (by omega) (by omega) (by omega)
  have c05 : Commute (x 0) (x 5) := R.comm_zero 5 (by omega) (by omega) (by omega)
  have c03 : Commute (x 0) (x 3) := R.comm_zero 3 (by omega) (by omega) (by omega)
  have c3E : Commute E (x 3) := (R.commute_shift (i := 3) (by omega) (by omega)).symm
  have c5E : Commute E (x 5) := (R.commute_shift (i := 5) (by omega) (by omega)).symm
  set A := pushWord x 2 * pushWord x 0 with hA
  have hA' : A = x 5 * x 3 * (x 0 * F)⁻¹ := by
    rw [hA, R.pushWord_two]
    show x 5 * F⁻¹ * (x 3 * (x 0)⁻¹) = _
    rw [mul_assoc (x 5), ← mul_assoc F⁻¹, ← c3F.inv_right.eq]; group
  have hEA : Commute E A := by
    rw [hA']; exact (c5E.mul_right c3E).mul_right hE.inv_right
  have h0 : E * pushWord x 0 * E⁻¹ = A * pushWord x 0 * A⁻¹ := by
    have e : E * (x 0)⁻¹ * E⁻¹ = F⁻¹ * (x 0)⁻¹ * F := by
      calc _ = E * ((x 0)⁻¹ * (F * E)⁻¹) * F := by group
        _ = E * ((F * E)⁻¹ * (x 0)⁻¹) * F := by rw [hz.inv_inv.eq]
        _ = _ := by group
    have l : E * pushWord x 0 * E⁻¹ = x 3 * (E * (x 0)⁻¹ * E⁻¹) := by
      show E * (x 3 * (x 0)⁻¹) * E⁻¹ = _
      rw [← mul_assoc E, c3E.eq]; group
    have r : A * pushWord x 0 * A⁻¹ =
        x 5 * (F⁻¹ * x 3) * (x 0)⁻¹ * F * (x 5)⁻¹ := by
      rw [hA, R.pushWord_two]; simp [pushWord, mul_assoc]; rfl
    rw [l, e, r, ← c3F.inv_right.eq]
    calc x 3 * (F⁻¹ * (x 0)⁻¹ * F)
        = (x 3 * (F⁻¹ * (x 0)⁻¹ * F)) * x 5 * (x 5)⁻¹ := by group
      _ = x 5 * (x 3 * (F⁻¹ * (x 0)⁻¹ * F)) * (x 5)⁻¹ := by
          rw [((c35.symm.mul_right ((c5F.inv_right.mul_right c05.symm.inv_right).mul_right
            c5F))).eq]
      _ = _ := by group
  have h0' : E⁻¹ * pushWord x 0 * E = A⁻¹ * pushWord x 0 * A := by
    calc E⁻¹ * pushWord x 0 * E = E⁻¹ * (A⁻¹ * (A * pushWord x 0 * A⁻¹) * A) * E := by group
      _ = (E⁻¹ * A⁻¹ * E) * pushWord x 0 * (E⁻¹ * A * E) := by rw [← h0]; group
      _ = _ := by
          rw [mul_assoc E⁻¹, ← hEA.inv_right.eq, inv_mul_cancel_left, mul_assoc E⁻¹, ← hEA.eq,
            inv_mul_cancel_left]
  have hW : lanternWord x 2 = (x 1)⁻¹ * A⁻¹ * E := by
    rw [R.widen_eq, hA']
    have h1 : Commute (x 1)⁻¹ ((x 3)⁻¹ * (x 5)⁻¹) :=
      ((R.comm 1 3 le_rfl (by omega) (by omega)).inv_inv).mul_right
        (R.comm 1 5 le_rfl (by omega) (by omega)).inv_inv
    have h03 : Commute (x 0 * F) (x 3)⁻¹ := (c03.mul_left c3F.symm).inv_right
    have h05 : Commute (x 0 * F) (x 5)⁻¹ := (c05.mul_left c5F.symm).inv_right
    calc (x 1 * x 3 * x 5)⁻¹ * (x 0 * F * E)
        = (x 5)⁻¹ * (x 3)⁻¹ * (x 1)⁻¹ * (x 0 * F) * E := by group
      _ = (x 1)⁻¹ * ((x 3)⁻¹ * (x 5)⁻¹ * (x 0 * F)) * E := by
          rw [← c35.inv_inv.eq, ← h1.eq]; group
      _ = _ := by rw [← (h03.mul_right h05).eq]; group
  have h3 : E * pushWord x 3 * E⁻¹ = pushWord x 3 * ((x 1)⁻¹ * A⁻¹) := by
    calc _ = pushWord x 3 * ((pushWord x 3)⁻¹ * E * pushWord x 3) * E⁻¹ := by group
      _ = _ := by rw [R.pushWord_three_conj, hW]; group
  have h3' : E⁻¹ * pushWord x 3 * E = pushWord x 3 * (A * x 1) := by
    have hc : Commute E ((x 1)⁻¹ * A⁻¹) :=
      (R.commute_shift (i := 1) (.inl rfl) (by omega)).symm.inv_right.mul_right hEA.inv_right
    calc _ = E⁻¹ * (pushWord x 3 * ((x 1)⁻¹ * A⁻¹)) * (E * ((x 1)⁻¹ * A⁻¹)⁻¹) := by
          rw [hc.inv_right.eq]; group
      _ = _ := by rw [← h3]; group
  have p := fun k hk => pushWord_mem (g := g) (x := x) (k := k) hk
  have hAN : A ∈ N := mul_mem (p 2 (by omega)) (p 0 (by omega))
  have h1N : x 1 ∈ N := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  have main : ∀ u, (∀ j, 4 ≤ j → j ≠ 6 → j ≤ 2 * g → Commute u (x j)) →
      u * pushWord x 0 * u⁻¹ ∈ N → u * pushWord x 3 * u⁻¹ ∈ N →
      ∀ k, k < 2 * (g - 1) → u * pushWord x k * u⁻¹ ∈ N := by
    intro u hu b0 b3 k
    induction k with
    | zero => exact fun _ => b0
    | succ k ih =>
      intro hk
      rcases eq_or_ne k 2 with rfl | hk2
      · exact b3
      · exact R.conj_pushWord_succ hk (hu _ (by omega) (by omega) (by omega)) (ih (by omega))
  have hcE : ∀ j, 4 ≤ j → j ≠ 6 → j ≤ 2 * g → Commute E (x j) := fun j h4 h6 hj =>
    (R.commute_shift (by omega) hj).symm
  refine R.mem_normalizer_push lanternWord_zero_mem_keepGroup fun k hk =>
    ⟨main E hcE ?_ ?_ k hk, ?_⟩
  · rw [h0]; exact mul_mem (mul_mem hAN (p 0 (by omega))) (inv_mem hAN)
  · rw [h3]; exact mul_mem (p 3 (by omega)) (mul_mem (inv_mem h1N) (inv_mem hAN))
  · simpa using main E⁻¹ (fun j a b c => (hcE j a b c).inv_left)
      (by rw [inv_inv, h0']; exact mul_mem (mul_mem (inv_mem hAN) (p 0 (by omega))) hAN)
      (by rw [inv_inv, h3']; exact mul_mem (p 3 (by omega)) (mul_mem hAN h1N)) k hk

/-- The other circle braids with the fourth twist. -/
theorem braid_otherWord_four :
    x 4 * otherWord x * x 4 = otherWord x * x 4 * otherWord x := by
  have := R.three_le
  set φ := R.chainHom 0 4 (by omega) with hφ
  have e := congrArg φ braid_chain_four
  simp [hφ, map_mul, map_pow, chainHom_σ] at e
  set C := (x 1 * x 2 * x 3) ^ 4
  have e' : x 4 * (otherMover x * C) = otherMover x * C * x 4 := by
    simpa [C, otherMover, mul_assoc] using e
  have c0C : Commute (x 0) C := R.commute_zero_chain
  have h := braid_conj R.braid_zero (otherMover x * C)
  rw [show otherMover x * C * x 0 * (otherMover x * C)⁻¹ = otherWord x by
      rw [mul_assoc (otherMover x), ← c0C.eq, otherWord]; group,
    show otherMover x * C * x 4 * (otherMover x * C)⁻¹ = x 4 by
      rw [← e', mul_inv_cancel_right]] at h
  exact h.symm

/-- **The move of the second push by the other circle.** -/
theorem otherWord_conj_pushWord_one :
    otherWord x * pushWord x 1 * (otherWord x)⁻¹ =
      pushWord x 1 * (x 1 * x 1 * ((x 1 * x 2) ^ 6)⁻¹) * (pushWord x 0)⁻¹ := by
  have := R.three_le
  obtain ⟨hC, hF⟩ := braid_chain_three
  set φ := R.chainHom 0 3 (by omega) with hφ
  have eC := congrArg φ hC
  have eF := congrArg φ hF
  simp [hφ, map_mul, map_pow, chainHom_σ] at eC eF
  set f := flipWord x with hf
  obtain ⟨hf1, hf2⟩ := R.flipWord_one
  have eC' : (x 1 * x 2 * x 3) ^ 4 = x 3 * f * x 3 * (f * (x 1 * x 1)) := by
    simpa [hf, flipWord, mul_assoc] using eC
  have eF' : f * x 3 * f * x 3 = x 3 * f * x 3 * f := by
    simpa [hf, flipWord, mul_assoc] using eF
  set z := otherWord x
  set W := f * (x 1 * x 1)
  have c30 : Commute (x 3) (x 0) := (R.comm_zero 3 (by omega) (by omega) (by omega)).symm
  have c13 : Commute (x 1) (x 3) := R.comm 1 3 le_rfl (by omega) (by omega)
  have c14 : Commute (x 1) (x 4) := R.comm 1 4 le_rfl (by omega) (by omega)
  have cf4 : Commute f (x 4) := R.commute_flipWord (.inr (.inr le_rfl)) (by omega)
  have cW4 : Commute W (x 4) := cf4.mul_left (c14.mul_left c14)
  have hzC : z = (x 0)⁻¹ * (x 3 * f * x 3 * W) := by rw [← eC']; exact R.otherWord_eq
  have hp0z : (pushWord x 0)⁻¹ * z = f * x 3 * W := by
    show (x 3 * (x 0)⁻¹)⁻¹ * z = _
    rw [hzC, c30.inv_right.eq]; group
  have hY : (pushWord x 1)⁻¹ * z * pushWord x 1 = f⁻¹ * x 3 * f := by
    have hz4 : (x 4)⁻¹ * ((x 3)⁻¹ * z * x 3) * x 4 = z * x 4 * z⁻¹ := by
      have c : Commute (x 3) z := (R.commute_otherWord (i := 3) (by omega) (by omega)
        (by omega)).symm
      rw [mul_assoc (x 3)⁻¹, ← c.eq, inv_mul_cancel_left]
      exact (conj_eq_inv_conj_of_braid (R.braid_otherWord_four).symm).symm
    have hb : x 3 * x 4 * x 3 = x 4 * x 3 * x 4 := R.braid 3 (by omega) (by omega)
    calc _ = x 3 * x 4 * ((pushWord x 0)⁻¹ * ((x 4)⁻¹ * ((x 3)⁻¹ * z * x 3) * x 4) *
          pushWord x 0) * (x 3 * x 4)⁻¹ := by simp [pushWord, mul_assoc]
      _ = x 3 * x 4 * ((pushWord x 0)⁻¹ * z * x 4 * ((pushWord x 0)⁻¹ * z)⁻¹) *
          (x 3 * x 4)⁻¹ := by rw [hz4]; group
      _ = x 3 * x 4 * (f * x 3) * (W * x 4 * W⁻¹) * (f * x 3)⁻¹ * (x 3 * x 4)⁻¹ := by
          rw [hp0z]; group
      _ = x 3 * (x 4 * f) * (x 3 * x 4 * (x 3)⁻¹) * (x 4 * f)⁻¹ * (x 3)⁻¹ := by
          rw [cW4.eq, mul_inv_cancel_right]; group
      _ = x 3 * f * (x 4 * x 3 * x 4) * (x 3)⁻¹ * (x 4 * f)⁻¹ * (x 3)⁻¹ := by
          rw [← cf4.eq]; group
      _ = x 3 * f * x 3 * f⁻¹ * (x 3)⁻¹ := by rw [← hb, ← cf4.eq]; group
      _ = f⁻¹ * (f * x 3 * f * x 3) * f⁻¹ * (x 3)⁻¹ := by group
      _ = f⁻¹ * (x 3 * f * x 3 * f) * f⁻¹ * (x 3)⁻¹ := by rw [eF']
      _ = f⁻¹ * x 3 * f * (x 3 * (x 3)⁻¹) := by group
      _ = _ := by simp
  have hrhs : x 1 * x 1 * ((x 1 * x 2) ^ 6)⁻¹ * ((pushWord x 0)⁻¹ * z) = f⁻¹ * x 3 * f := by
    rw [hp0z, ← hf2, ← hf]
    have a : Commute (x 1 * x 1) f⁻¹ := (hf1.symm.mul_left hf1.symm).inv_right
    have b : Commute (x 1 * x 1) (x 3) := c13.mul_left c13
    calc _ = (x 1 * x 1)⁻¹ * f⁻¹ * (x 3 * W) := by group
      _ = f⁻¹ * ((x 1 * x 1)⁻¹ * x 3 * W) := by rw [a.inv_left.eq]; group
      _ = f⁻¹ * x 3 * ((x 1 * x 1)⁻¹ * f * (x 1 * x 1)) := by
          rw [b.inv_left.eq]; simp only [W]; group
      _ = _ := by rw [(hf1.symm.mul_left hf1.symm).inv_left.eq, inv_mul_cancel_right]
  calc z * pushWord x 1 * z⁻¹
      = pushWord x 1 * ((pushWord x 1)⁻¹ * z * pushWord x 1) * z⁻¹ := by group
    _ = _ := by rw [hY, ← hrhs]; group

/-- The other circle normalises the pushes. -/
theorem otherWord_mem_normalizer
    (hD : (x 1 * x 2) ^ 6 ∈ pushGroup g x ⊔ Subgroup.zpowers (x 1)) :
    otherWord x ∈ Subgroup.normalizer (pushGroup g x ⊔ Subgroup.zpowers (x 1) : Subgroup G) := by
  have := R.three_le
  set z := otherWord x
  set N := pushGroup g x ⊔ Subgroup.zpowers (x 1)
  set a := x 1 * x 1 * ((x 1 * x 2) ^ 6)⁻¹ with ha
  have z1 := R.commute_otherWord (i := 1) le_rfl (by omega) (by omega)
  have z2 := R.commute_otherWord (i := 2) (by omega) (by omega) (by omega)
  have hza : Commute z a := (z1.mul_right z1).mul_right ((z1.mul_right z2).pow_right 6).inv_right
  have hz0 : Commute z (pushWord x 0) :=
    (R.commute_otherWord (by omega) (by omega) (by omega)).mul_right
      R.commute_zero_otherWord.symm.inv_right
  have h1 := R.otherWord_conj_pushWord_one
  have h1' : z⁻¹ * pushWord x 1 * z = pushWord x 1 * pushWord x 0 * a⁻¹ := by
    calc _ = z⁻¹ * (z * pushWord x 1 * z⁻¹ * (a * (pushWord x 0)⁻¹)⁻¹) * z := by
          rw [h1, ← ha]; group
      _ = pushWord x 1 * (z⁻¹ * (pushWord x 0 * a⁻¹) * z) := by group
      _ = _ := by
          rw [mul_assoc z⁻¹, ← (hz0.mul_right hza.inv_right).eq, inv_mul_cancel_left]; group
  have p := fun k hk => pushWord_mem (g := g) (x := x) (k := k) hk
  have h1N : x 1 ∈ N := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  have haN : a ∈ N := mul_mem (mul_mem h1N h1N) (inv_mem hD)
  have main : ∀ u, (∀ j, 5 ≤ j → j ≤ 2 * g → Commute u (x j)) →
      u * pushWord x 0 * u⁻¹ ∈ N → u * pushWord x 1 * u⁻¹ ∈ N →
      ∀ k, k < 2 * (g - 1) → u * pushWord x k * u⁻¹ ∈ N := by
    intro u hu b0 b1 k
    induction k with
    | zero => exact fun _ => b0
    | succ k ih =>
      intro hk
      rcases eq_or_ne k 0 with rfl | hk0
      · exact b1
      · exact R.conj_pushWord_succ hk (hu _ (by omega) (by omega)) (ih (by omega))
  refine R.mem_normalizer_push otherWord_mem_keepGroup fun k hk => ⟨main z
    (fun j h5 hj => R.commute_otherWord (by omega) (by omega) hj) ?_ ?_ k hk, ?_⟩
  · rw [hz0.eq, mul_inv_cancel_right]; exact p 0 (by omega)
  · rw [h1]; exact mul_mem (mul_mem (p 1 (by omega)) haN) (inv_mem (p 0 (by omega)))
  · simpa using main z⁻¹
      (fun j h5 hj => (R.commute_otherWord (by omega) (by omega) hj).inv_left)
      (by rw [hz0.inv_left.eq, mul_inv_cancel_right]; exact p 0 (by omega))
      (by rw [inv_inv, h1']
          exact mul_mem (mul_mem (p 1 (by omega)) (p 0 (by omega))) (inv_mem haN))
      k hk

/-- **The words keeping the first curve normalise the pushes and the first twist.** -/
theorem conj_mem_pushGroup_sup
    (hD : (x 1 * x 2) ^ 6 ∈ pushGroup g x ⊔ Subgroup.zpowers (x 1)) {u n : G}
    (hu : u ∈ keepGroup g x) (hn : n ∈ pushGroup g x ⊔ Subgroup.zpowers (x 1)) :
    u * n * u⁻¹ ∈ pushGroup g x ⊔ Subgroup.zpowers (x 1) := by
  have := R.three_le
  have h : keepGroup g x ≤
      Subgroup.normalizer (pushGroup g x ⊔ Subgroup.zpowers (x 1) : Subgroup G) := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ((rfl | rfl | rfl | rfl) | ⟨i, ⟨h3, h4⟩, rfl⟩)
    · exact Subgroup.le_normalizer (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
    · rw [show x 0 = (pushWord x 0)⁻¹ * x 3 by simp [pushWord]]
      exact mul_mem (inv_mem (Subgroup.le_normalizer (pushWord_mem (k := 0) (by omega))))
        (R.chain_mem_normalizer le_rfl (by omega))
    · exact R.otherWord_mem_normalizer hD
    · exact R.shift_mem_normalizer
    · exact R.chain_mem_normalizer h3 h4
  exact (Subgroup.mem_normalizer_iff.1 (h hu) n).1 hn

end Relations

end Surface.Wajnryb

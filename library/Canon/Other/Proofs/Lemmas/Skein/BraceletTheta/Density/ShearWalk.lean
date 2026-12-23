import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.Spots
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Int.Interval
import Mathlib.GroupTheory.OrderOfElement

/-!
# Walks of shear coordinates

An integer on each edge of a gluing glues the rows of strands on its faces with that shift: a
walker stands on a side with an integer place, leaves the face over the next side if the place is
non-negative and over the previous one if it is negative, and adds the integer of the edge that it
crosses to its place. It stops at the boundary. On a gluing without cycles of corners a fan has
finitely many faces, so for any integers `x` the places of endless walks are bounded and such walks
are periodic. If `K` is a multiple of all their periods, then the integers `K x + 1` and `K x - 1`
have no endless periodic walk: reduced modulo `K` the walk is one of `x` whose place moves by one
after every `K` steps.

## Main results

* `Canon.TriangleGluing.exists_forall_not_periodic`
-/

noncomputable section

open Function

namespace Canon.TriangleGluing

variable {E F : Type*} (G : TriangleGluing E F)

/-- The side over which a walker leaves its face. -/
def shearExit (p : (F × Fin 3) × ℤ) : F × Fin 3 :=
  if 0 ≤ p.2 then nextSide p.1 else prevSide p.1

/-- One step of a walk with shears `x`: over the exit to the glued side, the place moved by the
shear of the edge. -/
def shearStep (x : E → ℤ) (p : (F × Fin 3) × ℤ) : (F × Fin 3) × ℤ :=
  (G.glueSide (shearExit p), p.2 + x (G.side (shearExit p).1 (shearExit p).2))

/-- The first `k` steps of the walk from `p` cross interior edges. -/
def WalksFor (x : E → ℤ) (k : ℕ) (p : (F × Fin 3) × ℤ) : Prop :=
  ∀ i < k, ¬G.IsBoundarySide (shearExit ((G.shearStep x)^[i] p))

variable {G} {x : E → ℤ}

lemma WalksFor.mono {k l : ℕ} {p : (F × Fin 3) × ℤ} (h : G.WalksFor x k p) (hl : l ≤ k) :
    G.WalksFor x l p :=
  fun i hi => h i (hi.trans_le hl)

lemma WalksFor.iterate {k l : ℕ} {p : (F × Fin 3) × ℤ} (h : G.WalksFor x (l + k) p) :
    G.WalksFor x k ((G.shearStep x)^[l] p) := fun i hi => by
  rw [← iterate_add_apply, add_comm]
  exact h (l + i) (by omega)

/-- The place after `i` steps differs by at most `i` times a bound on the shears. -/
lemma abs_iterate_shearStep_sub_le {M : ℤ} (hM : ∀ e, |x e| ≤ M) (p : (F × Fin 3) × ℤ) (i : ℕ) :
    |((G.shearStep x)^[i] p).2 - p.2| ≤ i * M := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply', show (G.shearStep x ((G.shearStep x)^[i] p)).2 - p.2 =
      (((G.shearStep x)^[i] p).2 - p.2) + x _ from by simp [shearStep]; ring]
    refine (abs_add_le _ _).trans ?_
    push_cast
    linarith [hM (G.side (shearExit ((G.shearStep x)^[i] p)).1
      (shearExit ((G.shearStep x)^[i] p)).2)]

variable [Finite F]

/-- Along a fan the corners follow each other, so without cycles of corners no fan is endless:
a walker cannot turn to the same side of its face more often than there are sides. -/
lemma exists_isBoundarySide_turn (hc : ∀ k, ¬Relation.TransGen G.NextCorner k k)
    (turn : F × Fin 3 → F × Fin 3) (hturn : turn = nextSide ∨ turn = prevSide)
    (h : F × Fin 3) :
    ∃ i ≤ Nat.card (F × Fin 3), G.IsBoundarySide (turn ((G.glueSide ∘ turn)^[i] h)) := by
  by_contra hne
  push Not at hne
  set w : ℕ → F × Fin 3 := fun i => turn ((G.glueSide ∘ turn)^[i] h) with hw
  have hstep : ∀ i, w (i + 1) = turn (G.glueSide (w i)) := fun i => by
    simp only [hw, iterate_succ_apply', comp_apply]
  have hint : ∀ i ≤ Nat.card (F × Fin 3), G.glueSide (w i) ≠ w i := fun i hi e =>
    hne i hi (glueSide_eq_self_iff.1 e)
  obtain ⟨i, j, hij, e⟩ : ∃ i j : Fin (Nat.card (F × Fin 3) + 1), i < j ∧ w i = w j := by
    have : Fintype (F × Fin 3) := Fintype.ofFinite _
    obtain ⟨i, j, hne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Nat.card (F × Fin 3) + 1) => w i) (by simp [Nat.card_eq_fintype_card])
    rcases lt_or_gt_of_ne hne with h' | h'
    exacts [⟨i, j, h', e⟩, ⟨j, i, h', e.symm⟩]
  have chain : ∀ (r : F × Fin 3 → F × Fin 3 → Prop) (v : ℕ → F × Fin 3),
      (∀ l < (j : ℕ), r (v l) (v (l + 1))) → Relation.TransGen r (v i) (v j) := by
    intro r v hr
    have key : ∀ d, (i : ℕ) + (d + 1) ≤ j → Relation.TransGen r (v i) (v (i + (d + 1))) := by
      intro d hd
      induction d with
      | zero => exact .single (hr i (by omega))
      | succ d ih => exact (ih (by omega)).tail (hr _ (by omega))
    have := key (j - i - 1) (by omega)
    rwa [show (i : ℕ) + (j - i - 1 + 1) = j by omega] at this
  rcases hturn with rfl | rfl
  · refine hc (prevSide (w i)) ?_
    have hN : ∀ l < (j : ℕ), G.NextCorner (prevSide (w (l + 1))) (prevSide (w l)) := fun l hl => by
      rw [hstep, prevSide_nextSide]
      refine ⟨?_, ?_⟩
      · show G.side (nextSide (prevSide (w l))).1 (nextSide (prevSide (w l))).2 = _
        rw [nextSide_prevSide, side_glueSide]
      · show nextSide (prevSide (w l)) ≠ _
        rw [nextSide_prevSide]
        exact (hint l (by omega)).symm
    have := chain (fun a b => G.NextCorner b a) (fun l => prevSide (w l)) hN
    simp only [← e] at this
    exact Relation.transGen_swap.1 this
  · refine hc (w i) ?_
    have hN : ∀ l < (j : ℕ), G.NextCorner (w l) (w (l + 1)) := fun l hl => by
      rw [hstep]
      refine ⟨?_, ?_⟩
      · show G.side (nextSide (prevSide (G.glueSide (w l)))).1
          (nextSide (prevSide (G.glueSide (w l)))).2 = _
        rw [nextSide_prevSide, side_glueSide]
      · show nextSide (prevSide (G.glueSide (w l))) ≠ _
        rw [nextSide_prevSide]
        exact hint l (by omega)
    have := chain G.NextCorner w hN
    rwa [← e] at this

/-- A walk of more steps than there are sides has a small place. -/
lemma WalksFor.abs_le (hc : ∀ k, ¬Relation.TransGen G.NextCorner k k) {M : ℤ}
    (hM : ∀ e, |x e| ≤ M) {p : (F × Fin 3) × ℤ}
    (hp : G.WalksFor x (Nat.card (F × Fin 3) + 1) p) :
    |p.2| ≤ Nat.card (F × Fin 3) * M := by
  by_contra hbig
  push Not at hbig
  set N := Nat.card (F × Fin 3)
  obtain ⟨turn, hturn, hexit⟩ : ∃ turn : F × Fin 3 → F × Fin 3,
      (turn = nextSide ∨ turn = prevSide) ∧
        ∀ i ≤ N, shearExit ((G.shearStep x)^[i] p) = turn ((G.shearStep x)^[i] p).1 := by
    have key : ∀ i ≤ N, (0 ≤ ((G.shearStep x)^[i] p).2 ↔ 0 ≤ p.2) := fun i hi => by
      have h₁ := abs_iterate_shearStep_sub_le (G := G) hM p i
      have h₂ : (i : ℤ) * M ≤ N * M := by
        rcases le_or_gt 0 M with h | h
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) h
        · have := (abs_nonneg _).trans (hM (G.side p.1.1 p.1.2))
          omega
      rw [_root_.abs_le] at h₁
      rcases le_or_gt 0 p.2 with h | h
      · rw [abs_of_nonneg h] at hbig
        constructor <;> intro <;> omega
      · rw [abs_of_neg h] at hbig
        constructor <;> intro <;> omega
    rcases le_or_gt 0 p.2 with h | h
    · exact ⟨_, .inl rfl, fun i hi => if_pos ((key i hi).2 h)⟩
    · exact ⟨_, .inr rfl, fun i hi => if_neg fun h' => not_le.2 h ((key i hi).1 h')⟩
  have hfst : ∀ i ≤ N, ((G.shearStep x)^[i] p).1 = (G.glueSide ∘ turn)^[i] p.1 := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ← ih (by omega), shearStep,
        hexit i (by omega), comp_apply]
  obtain ⟨i, hi, hb⟩ := exists_isBoundarySide_turn hc turn hturn p.1
  exact hp i (by omega) (by rwa [hexit i hi, hfst i hi])

omit [Finite F] in
/-- A step over an interior edge determines where it started. -/
lemma shearStep_injective {p q : (F × Fin 3) × ℤ} (h : G.shearStep x p = G.shearStep x q) :
    p = q := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [shearStep] at h₁ h₂
  have he := involutive_glueSide.injective h₁
  rw [he] at h₂
  have hz : p.2 = q.2 := by linarith
  refine Prod.ext ?_ hz
  unfold shearExit at he
  rw [hz] at he
  split_ifs at he
  · simpa using congrArg prevSide he
  · simpa using congrArg nextSide he

/-- Endless walks are periodic with one common period, and walks of that length are endless. -/
theorem exists_period [Fintype E] (hc : ∀ k, ¬Relation.TransGen G.NextCorner k k) (x : E → ℤ) :
    ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ K, 0 < K → K₀ ∣ K → ∀ p, G.WalksFor x (K - 1) p →
      (G.shearStep x)^[K] p = p := by
  classical
  have : Fintype (F × Fin 3) := Fintype.ofFinite _
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ e, |x e| ≤ M :=
    ⟨∑ e, |x e|, fun e => Finset.single_le_sum (fun e _ => abs_nonneg (x e)) (Finset.mem_univ e)⟩
  set N := Nat.card (F × Fin 3)
  let W : Finset ((F × Fin 3) × ℤ) := Finset.univ ×ˢ Finset.Icc (-(N * M : ℤ)) (N * M)
  let P : Set ((F × Fin 3) × ℤ) := {p | ∀ k, G.WalksFor x k p}
  have hPW : P ⊆ W := fun p hp => by
    have := WalksFor.abs_le hc hM (hp (N + 1))
    simpa [W, N] using _root_.abs_le.1 this
  have hPfin : P.Finite := W.finite_toSet.subset hPW
  have : Fintype P := hPfin.fintype
  have hmaps : ∀ p ∈ P, G.shearStep x p ∈ P := fun p hp k => by
    simpa using WalksFor.iterate (l := 1) (hp (1 + k))
  let f : P → P := fun p => ⟨_, hmaps p.1 p.2⟩
  have hf : Bijective f := (Finite.injective_iff_bijective).1 fun p q e =>
    Subtype.ext (shearStep_injective (congrArg Subtype.val e))
  let π : Equiv.Perm P := Equiv.ofBijective f hf
  refine ⟨orderOf π * (W.card + N + 2), Nat.mul_pos (orderOf_pos π) (by omega),
    fun K hK hdvd p hp => ?_⟩
  have hlong : W.card + N + 2 ≤ K := Nat.le_of_dvd hK ((dvd_mul_left _ _).trans hdvd)
  have hW : ∀ i, i ≤ W.card → (G.shearStep x)^[i] p ∈ W := fun i hi => by
    have := WalksFor.abs_le hc hM
      ((hp.mono (show i + (N + 1) ≤ K - 1 by omega)).iterate)
    simpa [W, N] using _root_.abs_le.1 this
  obtain ⟨i, j, hij, e⟩ : ∃ i j : Fin (W.card + 1), i < j ∧
      (G.shearStep x)^[i] p = (G.shearStep x)^[j] p := by
    obtain ⟨i, j, hne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (W.card + 1) => (⟨_, hW i (by omega)⟩ : W)) (by simp)
    rcases lt_or_gt_of_ne hne with h' | h'
    exacts [⟨i, j, h', congrArg Subtype.val e⟩, ⟨j, i, h', (congrArg Subtype.val e).symm⟩]
  have hper : IsPeriodicPt (G.shearStep x) (j - i) p := by
    refine Function.Injective.iterate (f := G.shearStep x) (fun _ _ => shearStep_injective) i ?_
    rw [← iterate_add_apply, show (i : ℕ) + (j - i) = j by omega, e]
  have hpP : p ∈ P := fun k l _ => by
    rw [← hper.iterate_mod_apply]
    exact hp _ ((Nat.mod_lt _ (by omega)).trans_le (by omega))
  have hpow : ∀ k, ((π ^ k) ⟨p, hpP⟩ : P).1 = (G.shearStep x)^[k] p := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, iterate_succ_apply', ← ih]
      rfl
  rw [← hpow, orderOf_dvd_iff_pow_eq_one.1 ((dvd_mul_right _ _).trans hdvd)]
  rfl

/-- **The shears `K x ± 1` have no loop.** There is `K₀` such that for its multiples `K` no
periodic walk of `K x + δ`, `δ = ±1`, crosses interior edges only. -/
theorem exists_forall_not_periodic [Fintype E] (hc : ∀ k, ¬Relation.TransGen G.NextCorner k k)
    (x : E → ℤ) :
    ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ K, 0 < K → K₀ ∣ K → ∀ δ : ℤ, δ = 1 ∨ δ = -1 →
      ∀ p n, 0 < n → (G.shearStep fun e => K * x e + δ)^[n] p = p →
        ¬G.WalksFor (fun e => K * x e + δ) n p := by
  obtain ⟨K₀, hK₀, hper⟩ := exists_period hc x
  refine ⟨K₀, hK₀, fun K hK hdvd δ hδ p n hn hp hw => ?_⟩
  set y : E → ℤ := fun e => K * x e + δ
  have hw' : ∀ i, ¬G.IsBoundarySide (shearExit ((G.shearStep y)^[i] p)) := fun i => by
    rw [← IsPeriodicPt.iterate_mod_apply hp]
    exact hw _ (Nat.mod_lt _ hn)
  -- the place of the walker is `K` times its level plus its count, counted against `δ`
  let lift : (F × Fin 3) × ℤ → ℕ → (F × Fin 3) × ℤ := fun q i =>
    (q.1, K * q.2 + if δ = 1 then (i : ℤ) else K - 1 - i)
  have hexit : ∀ q i, i < K → shearExit (lift q i) = shearExit q := fun q i hi => by
    have h : 0 ≤ (lift q i).2 ↔ 0 ≤ q.2 := by
      simp only [lift]
      constructor
      · intro h
        by_contra hq
        have : (K : ℤ) * q.2 ≤ K * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
        split_ifs at h <;> omega
      · intro hq
        have : 0 ≤ (K : ℤ) * q.2 := by positivity
        split_ifs <;> omega
    simp only [shearExit, h]
    rfl
  have hstep : ∀ q i, i + 1 < K →
      G.shearStep y (lift q i) = lift (G.shearStep x q) (i + 1) := fun q i hi => by
    rw [shearStep, hexit q i (by omega)]
    simp only [lift, shearStep, y, Prod.mk.injEq, true_and]
    rcases hδ with rfl | rfl <;> simp <;> ring
  have hwrap : ∀ q, G.shearStep y (lift q (K - 1)) =
      lift ((G.shearStep x q).1, (G.shearStep x q).2 + δ) 0 := fun q => by
    rw [shearStep, hexit q (K - 1) (by omega)]
    simp only [lift, shearStep, y, Prod.mk.injEq, true_and, Nat.cast_zero]
    rcases hδ with rfl | rfl <;> simp [Nat.cast_sub hK] <;> ring
  -- every `K` steps from count zero the level moves by `δ`
  have hround : ∀ q, (∀ i, ¬G.IsBoundarySide (shearExit ((G.shearStep y)^[i] (lift q 0)))) →
      (G.shearStep y)^[K] (lift q 0) = lift (q.1, q.2 + δ) 0 := fun q hq => by
    have hi : ∀ i, i < K → (G.shearStep y)^[i] (lift q 0) = lift ((G.shearStep x)^[i] q) i := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih => rw [iterate_succ_apply', ih (by omega), hstep _ _ hi, iterate_succ_apply']
    have hx : (G.shearStep x)^[K] q = q := hper K hK hdvd q fun i hi' => by
      have := hq i
      rwa [hi i (by omega), hexit _ _ (by omega)] at this
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    rw [iterate_succ_apply', hi k (by omega)]
    have := hwrap ((G.shearStep x)^[k] q)
    simp only [Nat.add_sub_cancel] at this
    rw [this, ← iterate_succ_apply' (f := G.shearStep x), hx]
  -- some step of the walk has count zero
  obtain ⟨j, q, hjq⟩ : ∃ j q, (G.shearStep y)^[j] p = lift q 0 := by
    obtain ⟨q, i, hi, hpi⟩ : ∃ q i, i < K ∧ p = lift q i := by
      have h₀ := Int.emod_nonneg p.2 (show (K : ℤ) ≠ 0 by omega)
      have h₁ := Int.emod_lt_of_pos p.2 (show (0 : ℤ) < K by omega)
      have h₂ := Int.mul_ediv_add_emod p.2 K
      refine ⟨(p.1, p.2 / K), if δ = 1 then (p.2 % K).toNat else (K - 1 - p.2 % K).toNat, ?_, ?_⟩
      · split_ifs <;> omega
      · refine Prod.ext rfl ?_
        simp only [lift]
        split_ifs <;> omega
    have h : ∀ d, ∀ q i, i + d + 1 = K →
        ∃ q', (G.shearStep y)^[d + 1] (lift q i) = lift q' 0 := fun d => by
      induction d with
      | zero =>
        intro q i hi
        obtain rfl : i = K - 1 := by omega
        exact ⟨_, hwrap q⟩
      | succ d ih =>
        intro q i hi
        rw [iterate_succ_apply, hstep _ _ (by omega)]
        exact ih _ _ (by omega)
    subst hpi
    obtain ⟨q', hq'⟩ := h (K - i - 1) q i (by omega)
    exact ⟨_, q', hq'⟩
  have hall : ∀ i, ¬G.IsBoundarySide (shearExit ((G.shearStep y)^[i] (lift q 0))) := fun i => by
    rw [← hjq, ← iterate_add_apply]
    exact hw' _
  have hmany : ∀ t : ℕ, (G.shearStep y)^[t * K] (lift q 0) = lift (q.1, q.2 + t * δ) 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.succ_mul, add_comm, iterate_add_apply, ih,
        hround _ fun i => by rw [← ih, ← iterate_add_apply]; exact hall _]
      simp only [lift, Prod.mk.injEq, true_and]
      push_cast
      ring
  have hback : (G.shearStep y)^[n * K] (lift q 0) = lift q 0 := by
    rw [← hjq]
    exact ((show IsPeriodicPt (G.shearStep y) n p from hp).apply_iterate j).mul_const K
  have := congrArg Prod.snd ((hmany n).symm.trans hback)
  simp only [lift, add_left_inj, mul_eq_mul_left_iff] at this
  rcases hδ with rfl | rfl <;> omega

/-- The place of a spot as a walker has it: negative on the strands of the corner before. -/
def shearPlace (c : F × Fin 3 → ℕ) (q : Spot c) : (F × Fin 3) × ℤ :=
  (q.1, (q.2 : ℤ) - c (prevSide q.1))

omit [Finite F] in
/-- A strand leaves a spot over the exit side of its place, to the opposite place. -/
lemma shearPlace_otherEnd (c : F × Fin 3 → ℕ) (q : Spot c) :
    shearPlace c (otherEnd c q) = (shearExit (shearPlace c q), -1 - (shearPlace c q).2) := by
  obtain ⟨⟨⟨k, j⟩, b⟩, rfl⟩ := (bijective_strandEnd c).2 q
  rw [otherEnd_strandEnd]
  have := j.2
  cases b
  · have hs : ¬(c k + c (prevSide k) - 1 - (j : ℕ) : ℕ) < c (prevSide k) := by omega
    refine Prod.ext ?_ ?_
    · show nextSide k = shearExit (k, ((c k + c (prevSide k) - 1 - j : ℕ) : ℤ) - c (prevSide k))
      rw [shearExit, if_pos (by omega)]
    · show ((j : ℕ) : ℤ) - c (prevSide (nextSide k)) = -1 - (_ - _)
      simp [strandEnd]
      omega
  · refine Prod.ext ?_ ?_
    · show k = shearExit (nextSide k, ((j : ℕ) : ℤ) - c (prevSide (nextSide k)))
      rw [shearExit, prevSide_nextSide, if_neg (by omega)]
    · show ((c k + c (prevSide k) - 1 - (j : ℕ) : ℕ) : ℤ) - c (prevSide k) = -1 - (_ - _)
      simp [strandEnd]
      omega

end Canon.TriangleGluing

end

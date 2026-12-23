import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StrandShift
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.RacahContiguous

/-!
# Trivalent vertices of strands

In an algebra with a shift, cup and cap, three bundles of strands carrying idempotents meet in a
fork or in a merge, with the split `a = x + y`, `b = y + z`, `c = x + z` of `TL.vertexUp`.

## Main definitions

* `Canon.StrandShift.fork`, `Canon.StrandShift.merge`

## Main results

* `Canon.StrandShift.projection_mul_fork_raise`, `Canon.StrandShift.projection_mul_fork_lower`: a
  strand moves between the bundles of a fork.
* `Canon.StrandShift.projection_mul_fork_close`: closing the innermost arc of a fork.
* `Canon.StrandShift.projection_mul_sh_arcCap_mul_fork`: a merge is a bent fork.
-/

noncomputable section

namespace Canon.StrandShift

variable {K : Type*} [Field K] (q : Kˣ) {δ : K} {A : Type*} [Ring A] [Algebra K A]
  (S : StrandShift δ A)

/-- The vertex from `x + z` strands to the bundles of `x + y` and of `y + z` strands. -/
def fork (x y z : ℕ) : A :=
  S.projection q (x + y) * S.sh (x + y) (S.projection q (y + z)) * S.sh x (S.arcCup y) *
    S.projection q (x + z)

/-- The vertex from the bundles of `x + y` and of `y + z` strands to `x + z` strands. -/
def merge (x y z : ℕ) : A :=
  S.projection q (x + z) * S.sh x (S.arcCap y) *
    (S.projection q (x + y) * S.sh (x + y) (S.projection q (y + z)))

theorem fork_eq {x y z a b c : ℕ} (ha : x + y = a) (hb : y + z = b) (hc : x + z = c) :
    S.fork q x y z =
      S.projection q a * S.sh a (S.projection q b) * S.sh x (S.arcCup y) * S.projection q c := by
  subst ha hb hc
  rfl

theorem merge_eq {x y z a b c : ℕ} (ha : x + y = a) (hb : y + z = b) (hc : x + z = c) :
    S.merge q x y z =
      S.projection q c * S.sh x (S.arcCap y) *
        (S.projection q a * S.sh a (S.projection q b)) := by
  subst ha hb hc
  rfl

theorem op_fork (x y z : ℕ) : S.op.fork q x y z = .op (S.merge q x y z) := by
  rw [fork, op_projection, op_projection, op_projection, op_arcCup, op_sh, op_sh, merge,
    S.projection_comm q (S.projection q (y + z)) le_rfl, MulOpposite.op_mul, MulOpposite.op_mul,
    MulOpposite.op_mul]
  simp only [mul_assoc]

theorem op_merge (x y z : ℕ) : S.op.merge q x y z = .op (S.fork q x y z) := by
  rw [merge, op_projection, op_projection, op_projection, op_arcCap, op_sh, op_sh, fork,
    S.projection_comm q (S.projection q (y + z)) le_rfl, MulOpposite.op_mul, MulOpposite.op_mul,
    MulOpposite.op_mul]
  simp only [mul_assoc]

variable {q} (hδ : δ = -qInt q 2) {r : ℕ} (hq : ∀ d : ℕ, 0 < d → d < r → qInt q d ≠ 0)
include hδ hq

theorem projection_mul_fork {x y z a : ℕ} (ha : x + y = a) (h : a < r) :
    S.projection q a * S.fork q x y z = S.fork q x y z := by
  rw [S.fork_eq q ha rfl rfl]
  simp only [← mul_assoc, S.projection_mul_self hδ hq h]

theorem sh_projection_mul_fork {x y z a b : ℕ} (ha : x + y = a) (hb : y + z = b) (h : b < r) :
    S.sh a (S.projection q b) * S.fork q x y z = S.fork q x y z := by
  rw [S.fork_eq q ha hb rfl]
  simp only [← mul_assoc]
  rw [← S.projection_comm q _ le_rfl, mul_assoc (S.projection q a), ← map_mul,
    S.projection_mul_self hδ hq h]

/-- The last strand of the right bundle moves to the left one. -/
theorem projection_succ_mul_fork {x y z : ℕ} (ha : x + y + 1 < r) (hb : y + z + 1 < r)
    (hc : x + z + 1 < r) :
    S.projection q (x + y + 1) * S.sh (x + y + 1) (S.projection q (y + z)) *
        S.fork q x y (z + 1) =
      (qInt q (z + 1 : ℕ) / qInt q (y + z + 1 : ℕ)) • S.fork q (x + 1) y z := by
  induction y generalizing x z with
  | zero =>
    simp only [add_zero, zero_add] at *
    rw [S.fork_eq q (add_zero x) (zero_add (z + 1)) rfl,
      S.fork_eq q (add_zero (x + 1)) (zero_add z) (show x + 1 + z = x + (z + 1) by omega),
      arcCup_zero, map_one, map_one, mul_one, mul_one, div_self (hq _ (by omega) hb), one_smul]
    set R := S.projection q (x + 1) * S.sh (x + 1) (S.projection q z)
    have hR : R * S.projection q x = R := by
      rw [mul_assoc, ← S.projection_comm q _ (by omega), ← mul_assoc,
        S.projection_mul_projection hδ hq ha (by omega)]
    have hR' : R * S.sh (x + 1) (S.projection q z) = R := by
      rw [mul_assoc, ← map_mul, S.projection_mul_self hδ hq (by omega)]
    simp only [← mul_assoc, hR]
    rw [S.projection_succ hδ hq hb, map_add, map_smul, mul_add, add_mul, map_mul, map_mul, map_mul,
      ← sh_succ, hR', mul_smul_comm, smul_mul_assoc]
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · simp [qInt, qNat]
    · simp only [mul_assoc]
      rw [S.sh_mul_projection hδ hq (by omega) (by omega),
        S.sh_cap_mul_projection hδ hq (by omega) (by omega)]
      simp
  | succ y ih =>
    rw [S.fork_eq q rfl rfl rfl,
      S.fork_eq q (show x + 1 + (y + 1) = x + (y + 1) + 1 by omega) rfl
        (show x + 1 + z = x + (z + 1) by omega),
      show y + 1 + (z + 1) = y + 1 + z + 1 by omega]
    set R := S.projection q (x + (y + 1) + 1) * S.sh (x + (y + 1) + 1) (S.projection q (y + 1 + z))
      with hRdef
    set c := x + (y + 1) with hc'
    set P' := S.sh (c + 1) (S.projection q (y + 1 + z)) with hP'
    have hswap : R = P' * S.projection q (c + 1) := S.projection_comm q _ le_rfl
    have hR : R * S.projection q c = R := by
      rw [hswap, mul_assoc, S.projection_mul_projection hδ hq ha (by omega)]
    have hR' : R * P' = R := by
      rw [hRdef, mul_assoc, ← map_mul, S.projection_mul_self hδ hq (by omega)]
    have hR1 : R * S.projection q (x + y) = R := by
      rw [hswap, mul_assoc, S.projection_mul_projection hδ hq ha (by omega)]
    have hkill : R * S.sh (x + y) S.cup = 0 := by
      rw [hswap, mul_assoc, S.projection_mul_sh_cup hδ hq ha (by omega), mul_zero]
    have hcap : S.sh c S.cap * (P' * S.sh (x + y) S.cup) =
        S.sh (x + y) (S.projection q (y + 1 + z)) := by
      rw [hP', S.sh_mul_sh_cup _ (i := x + y) (j := 0) (by omega), ← mul_assoc,
        show c = x + y + 1 by omega, sh_succ_cap_mul_sh_cup, one_mul, add_zero]
    have hleft : R * S.sh c S.cup *
        (S.projection q (x + y + 1) * S.sh (x + y + 1) (S.projection q (y + z))) =
          R * S.sh c S.cup := by
      rw [show x + y + 1 = c by omega, mul_assoc, ← mul_assoc (S.sh c S.cup),
        ← S.projection_comm q S.cup le_rfl, mul_assoc (S.projection q c),
        show S.sh c S.cup * S.sh c (S.projection q (y + z)) =
            S.sh (c + 2) (S.projection q (y + z)) * S.sh c S.cup by
          rw [S.sh_mul_sh_cup _ (i := c) (j := 0) rfl, add_zero],
        ← mul_assoc, ← mul_assoc, hR,
        hRdef, mul_assoc (S.projection q _), sh_succ' S (c + 1), ← sh_succ' S (c + 1),
        S.sh_projection_mul_sh hδ hq (by omega) (by omega) (by omega)]
    have hcupfork : R * S.sh (x + (y + 1)) S.cup * (S.sh (x + 1) (S.arcCup y)) =
        R * S.sh (x + 1) (S.arcCup (y + 1)) := by
      rw [arcCup_succ, map_mul, S.sh_sh (show x + 1 + y = x + (y + 1) by omega), mul_assoc]
    simp only [← mul_assoc, hR]
    rw [S.projection_succ hδ hq hb, map_add, map_smul, mul_add, add_mul, add_mul, map_mul, map_mul,
      map_mul, ← sh_succ, ← hP', hR', mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      arcCup_succ S y, map_mul, S.sh_sh (show x + y = x + y from rfl)]
    simp only [← mul_assoc, hR', hkill, zero_mul, zero_add]
    rw [mul_assoc (R * S.sh c S.cup), mul_assoc (R * S.sh c S.cup),
      mul_assoc (S.sh c S.cap), hcap]
    have hfork : R * S.sh c S.cup * S.sh (x + y) (S.projection q (y + 1 + z)) *
        S.sh x (S.arcCup y) * S.projection q (x + (z + 1)) =
          R * S.sh c S.cup * S.fork q x y (z + 1) := by
      rw [S.fork_eq q rfl (show y + (z + 1) = y + 1 + z by omega) rfl]
      simp only [← mul_assoc]
      rw [mul_assoc R (S.sh c S.cup) (S.projection q (x + y)),
        ← S.projection_comm q S.cup (by omega), ← mul_assoc, hR1]
    rw [mul_assoc (R * S.sh c S.cup), mul_assoc (R * S.sh c S.cup),
      ← mul_assoc, ← mul_assoc, hfork, ← hleft, mul_assoc (R * S.sh c S.cup),
      ih (by omega) (by omega) (by omega), mul_smul_comm, smul_smul,
      S.fork_eq q (show x + 1 + y = x + y + 1 by omega) rfl (show x + 1 + z = x + (z + 1) by omega),
      ← mul_assoc, ← mul_assoc, hleft, ← arcCup_succ, ← hcupfork]
    refine congrArg (· • _) ?_
    rw [show y + z + 1 = y + 1 + z by omega]
    have := hq (y + 1 + z) (by omega) (by omega)
    field_simp

/-- The left bundle cannot grow when no strand runs from the right one to the bottom. -/
theorem projection_succ_mul_fork_zero {x y : ℕ} (hy : 0 < y) (ha : x + y + 1 < r) :
    S.projection q (x + y + 1) * S.fork q x y 0 = 0 := by
  rw [S.fork_eq q rfl (add_zero y) (add_zero x)]
  simp only [← mul_assoc]
  rw [S.projection_mul_projection hδ hq ha (by omega),
    mul_assoc (S.projection q (x + y + 1)) (S.sh (x + y) _), ← S.sh_sh (rfl : x + y = x + y),
    ← map_mul, ← S.projection_mul_arcCup hδ hq (by omega), map_mul, ← mul_assoc,
    S.projection_mul_sh hδ hq ha (by omega)]
  obtain ⟨y, rfl⟩ : ∃ w, y = w + 1 := ⟨y - 1, by omega⟩
  rw [arcCup_succ, map_mul, S.sh_sh rfl, ← mul_assoc,
    S.projection_mul_sh_cup hδ hq ha (by omega), zero_mul, zero_mul]

/-- The right bundle cannot grow when no strand runs from the left one to the bottom. -/
theorem sh_projection_succ_mul_fork_zero {y z : ℕ} (hb : y + z + 2 < r) :
    S.projection q y * S.sh y (S.projection q (y + z + 2)) * S.fork q 0 (y + 1) z = 0 := by
  rw [S.fork_eq q (zero_add (y + 1)) rfl (zero_add z),
    S.projection_comm q (S.projection q (y + 1 + z)) (le_refl (y + 1)), sh_zero]
  simp only [mul_assoc]
  rw [← mul_assoc (S.projection q (y + 1)) (S.arcCup _), S.projection_mul_arcCup hδ hq (by omega)]
  simp only [← mul_assoc]
  rw [mul_assoc (S.projection q y), S.sh_projection_mul_sh hδ hq hb (by omega) (by omega),
    mul_assoc (S.projection q y), S.sh_projection_mul_sh hδ hq hb (by omega) (by omega),
    arcCup_succ, ← mul_assoc, mul_assoc (S.projection q y),
    S.sh_projection_mul_sh_cup hδ hq hb (by omega) (by omega)]
  simp

/-- The first strand of the left bundle moves to the right one. -/
theorem sh_projection_succ_mul_fork {x y z : ℕ} (ha : x + y + 1 < r) (hb : y + z + 1 < r)
    (hc : x + z + 1 < r) :
    S.projection q (x + y) * S.sh (x + y) (S.projection q (y + z + 1)) *
        S.fork q (x + 1) y z =
      (qInt q (x + 1 : ℕ) / qInt q (x + y + 1 : ℕ)) • S.fork q x y (z + 1) := by
  induction y generalizing x z with
  | zero =>
    simp only [add_zero, zero_add] at *
    rw [S.fork_eq q (add_zero (x + 1)) (zero_add z) rfl,
      S.fork_eq q (add_zero x) (zero_add (z + 1)) (show x + (z + 1) = x + 1 + z by omega),
      arcCup_zero, map_one, map_one, mul_one, mul_one, div_self (hq _ (by omega) ha), one_smul,
      S.projection_comm q (S.projection q z) (le_refl (x + 1))]
    set R := S.projection q x * S.sh x (S.projection q (z + 1)) with hR
    have hR₁ : R * S.sh (x + 1) (S.projection q z) = R := by
      rw [hR, mul_assoc, S.sh_projection_mul_sh hδ hq hb (by omega) (by omega)]
    have hR₂ : R * S.projection q x = R := by
      rw [hR, mul_assoc, ← S.projection_comm q _ le_rfl, ← mul_assoc,
        S.projection_mul_self hδ hq (by omega)]
    simp only [← mul_assoc, hR₁]
    rw [projection_succ', mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    simp only [← mul_assoc, hR₂]
    rcases x with - | x
    · simp [qInt, qNat]
    · simp only [Nat.add_sub_cancel, mul_assoc]
      rw [S.projection_mul_projection' hδ hq (by omega) (by omega),
        S.sh_cap_mul_projection hδ hq (by omega) (by omega)]
      simp
  | succ y ih =>
    set n := x + (y + 1) with hn
    rw [S.fork_eq q (show x + 1 + (y + 1) = n + 1 by omega) rfl rfl,
      S.projection_comm q (S.projection q (y + 1 + z)) (le_refl (n + 1))]
    set R := S.projection q n * S.sh n (S.projection q (y + 1 + z + 1)) with hR
    have hR₁ : R * S.sh (n + 1) (S.projection q (y + 1 + z)) = R := by
      rw [hR, mul_assoc, S.sh_projection_mul_sh hδ hq hb (by omega) (by omega)]
    have hR₂ : ∀ m ≤ n, R * S.projection q m = R := fun m hm => by
      rw [hR, mul_assoc, ← S.projection_comm q _ hm, ← mul_assoc,
        S.projection_mul_projection hδ hq (by omega) hm]
    have hkill : R * S.sh n S.cup = 0 := by
      rw [hR, mul_assoc, S.sh_projection_mul_sh_cup hδ hq hb (by omega) (by omega), mul_zero]
    have harc : S.sh (x + 1) (S.arcCup (y + 1)) = S.sh n S.cup * S.sh (x + 1) (S.arcCup y) := by
      rw [arcCup_succ, map_mul, S.sh_sh (show x + 1 + y = n by omega)]
    have harc' : S.sh x (S.arcCup (y + 1)) = S.sh (x + y) S.cup * S.sh x (S.arcCup y) := by
      rw [arcCup_succ, map_mul, S.sh_sh rfl]
    have habs : R * S.sh (x + y) S.cup * S.sh (x + y + 1) (S.projection q (y + z)) =
        R * S.sh (x + y) S.cup := by
      rw [mul_assoc, show S.sh (x + y) S.cup * S.sh (x + y + 1) (S.projection q (y + z)) =
          S.sh (x + y + 3) (S.projection q (y + z)) * S.sh (x + y) S.cup from
          (S.sh_mul_sh_cup _ (i := x + y) (j := 1) rfl).symm, ← mul_assoc, hR,
        mul_assoc (S.projection q n), S.sh_projection_mul_sh hδ hq hb (by omega) (by omega)]
    have hleft : R * S.sh (x + y) S.cup *
        (S.projection q (x + y) * S.sh (x + y) (S.projection q (y + z + 1))) =
          R * S.sh (x + y) S.cup := by
      rw [← mul_assoc, mul_assoc R, ← S.projection_comm q S.cup le_rfl, ← mul_assoc,
        hR₂ _ (by omega), mul_assoc, show S.sh (x + y) S.cup *
          S.sh (x + y) (S.projection q (y + z + 1)) =
            S.sh (x + y + 2) (S.projection q (y + z + 1)) * S.sh (x + y) S.cup from
          (S.sh_mul_sh_cup _ (i := x + y) (j := 0) rfl).symm, ← mul_assoc, hR,
        mul_assoc (S.projection q n), S.sh_projection_mul_sh hδ hq hb (by omega) (by omega)]
    have hcap : S.sh (x + y) S.cap * (S.projection q n * S.sh n S.cup) = S.projection q n := by
      rw [S.projection_comm q S.cup le_rfl, ← mul_assoc, show n = x + y + 1 by omega,
        sh_cap_mul_sh_cup_succ, one_mul]
    simp only [← mul_assoc, hR₁]
    rw [projection_succ', show n - 1 = x + y by omega, mul_add, add_mul, add_mul, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, harc]
    simp only [← mul_assoc, hR₂ n le_rfl, hkill, zero_mul, zero_add]
    rw [mul_assoc (R * S.sh (x + y) S.cup) (S.sh (x + y) S.cap) (S.projection q n),
      mul_assoc (R * S.sh (x + y) S.cup), mul_assoc (S.sh (x + y) S.cap), hcap]
    have hfork : R * S.sh (x + y) S.cup * S.projection q n * S.sh (x + 1) (S.arcCup y) *
        S.projection q (x + 1 + z) = R * S.sh (x + y) S.cup * S.fork q (x + 1) y z := by
      rw [S.fork_eq q (show x + 1 + y = n by omega) rfl rfl,
        S.projection_comm q (S.projection q (y + z)) le_rfl]
      simp only [← mul_assoc]
      rw [show n = x + y + 1 by omega, habs]
    rw [hfork, ← hleft, mul_assoc (R * S.sh (x + y) S.cup), ih (by omega) (by omega) (by omega),
      mul_smul_comm, smul_smul,
      S.fork_eq q (show x + y = x + y from rfl) (show y + (z + 1) = y + z + 1 by omega)
        (show x + (z + 1) = x + 1 + z by omega),
      S.fork_eq q (show x + (y + 1) = n from rfl) (show y + 1 + (z + 1) = y + 1 + z + 1 by omega)
        (show x + (z + 1) = x + 1 + z by omega), ← hR, harc']
    simp only [← mul_assoc]
    rw [mul_assoc (R * S.sh (x + y) S.cup) (S.projection q (x + y)), hleft]
    refine congrArg (· • _) ?_
    rw [show x + y + 1 = n by omega]
    have := hq n (by omega) (by omega)
    field_simp

omit hδ hq in
theorem qInt_mul_sub_qInt_mul (x y z : ℕ) :
    qInt q (x + y + 2 : ℕ) * qInt q (y + z + 1 : ℕ) - qInt q (z : ℕ) * qInt q (x + 1 : ℕ) =
      qInt q (y + 1 : ℕ) * qInt q (x + y + z + 2 : ℕ) := by
  have h := RobertsDouble.qInt_add_mul_qInt_add_self q (x + 1 : ℕ) z (y + 1 : ℕ)
  rw [show ((x + 1 : ℕ) : ℤ) + (y + 1 : ℕ) = (x + y + 2 : ℕ) by omega,
    show (z : ℤ) + (y + 1 : ℕ) = (y + z + 1 : ℕ) by omega,
    show ((x + 1 : ℕ) : ℤ) + z + (y + 1 : ℕ) = (x + y + z + 2 : ℕ) by omega] at h
  linear_combination h

/-- Closing the innermost arc of a fork. -/
theorem projection_mul_sh_cap_mul_fork {x y z : ℕ} (ha : x + y + 1 < r) (hb : y + z + 1 < r)
    (hc : x + z < r) :
    S.projection q (x + y) * S.sh (x + y) (S.projection q (y + z)) * S.sh (x + y) S.cap *
        S.fork q x (y + 1) z =
      -(qInt q (y + 1 : ℕ) * qInt q (x + y + z + 2 : ℕ) /
          (qInt q (x + y + 1 : ℕ) * qInt q (y + z + 1 : ℕ))) • S.fork q x y z := by
  set R := S.projection q (x + y) * S.sh (x + y) (S.projection q (y + z)) with hR
  set n := x + y + 1 with hn
  have hR₁ : R * S.projection q (x + y) = R := by
    rw [hR, mul_assoc, ← S.projection_comm q _ le_rfl, ← mul_assoc,
      S.projection_mul_self hδ hq (by omega)]
  have hR₂ : R * S.sh (x + y) S.cap * S.sh (n + 1) (S.projection q (y + z)) =
      R * S.sh (x + y) S.cap := by
    rw [mul_assoc, S.sh_cap_mul_sh _ (j := 0) (show x + y + 0 + 2 = n + 1 by omega), add_zero,
      ← mul_assoc, hR, mul_assoc (S.projection q _), ← map_mul,
      S.projection_mul_self hδ hq (by omega)]
  have hT : S.sh n S.cap * S.sh (n + 1) (S.projection q (y + z)) * S.projection q n *
      S.sh (x + y) S.cup =
        S.projection q n * S.sh (x + y) (S.projection q (y + z)) := by
    rw [mul_assoc _ (S.sh (n + 1) _), ← S.projection_comm q _ (show n ≤ n + 1 by omega),
      ← mul_assoc, ← S.projection_comm q S.cap le_rfl, mul_assoc, mul_assoc,
      S.sh_mul_sh_cup _ (j := 0) (show x + y + 0 + 2 = n + 1 by omega), add_zero,
      ← mul_assoc (S.sh n S.cap), hn, sh_succ_cap_mul_sh_cup, one_mul]
  have hzig : S.sh (x + y) S.cap * S.sh n S.cup = 1 := S.sh_cap_mul_sh_cup_succ _
  have hPn : S.projection q n * S.sh (x + y) (S.projection q (y + z)) * S.sh x (S.arcCup y) *
      S.projection q (x + z) = S.projection q n * S.fork q x y z := by
    rw [S.fork_eq q rfl rfl rfl]
    simp only [← mul_assoc]
    rw [S.projection_mul_projection hδ hq ha (by omega)]
  have hRn : (qInt q (y + z : ℕ) / qInt q (y + z + 1 : ℕ)) •
      (R * (S.projection q n * S.fork q x y z)) =
        (qInt q (z : ℕ) * qInt q (x + 1 : ℕ) / (qInt q (y + z + 1 : ℕ) * qInt q n)) •
          S.fork q x y z := by
    rcases z with - | z
    · rcases Nat.eq_zero_or_pos y with rfl | hy
      · simp [qInt, qNat]
      · rw [hn, S.projection_succ_mul_fork_zero hδ hq hy ha]
        simp [qInt, qNat]
    · have hR₃ : R * S.sh n (S.projection q (y + z)) = R := by
        rw [hR, mul_assoc, S.sh_projection_mul_sh hδ hq (by omega) (by omega) (by omega)]
      rw [← hR₃, mul_assoc R, ← mul_assoc (S.sh n _), ← S.projection_comm q _ le_rfl, hn,
        S.projection_succ_mul_fork hδ hq ha (by omega) (by omega), mul_smul_comm, ← hn, hR,
        show y + (z + 1) = y + z + 1 from rfl,
        S.sh_projection_succ_mul_fork hδ hq ha (by omega) (by omega), smul_smul, smul_smul]
      refine congrArg (· • _) ?_
      have := hq (y + z + 1) (by omega) (by omega)
      rw [hn]
      field_simp
  rw [S.fork_eq q (show x + (y + 1) = n from rfl) (show y + 1 + z = y + z + 1 by omega) rfl,
    arcCup_succ, map_mul, S.sh_sh rfl, S.projection_comm q (S.projection q (y + z + 1)) le_rfl,
    S.projection_succ hδ hq hb, map_add, map_smul, map_mul, map_mul, map_mul, ← sh_succ]
  simp only [← mul_assoc, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hR₂]
  rw [mul_assoc (R * S.sh (x + y) S.cap) (S.projection q n) (S.sh (x + y) S.cup),
    mul_assoc R (S.sh (x + y) S.cap), ← mul_assoc (S.sh (x + y) S.cap), hn,
    S.sh_cap_mul_projection_succ_mul_sh_cup hδ hq ha, ← hn, mul_smul_comm, hR₁,
    mul_assoc R (S.sh (x + y) S.cap) (S.sh n S.cup), hzig, mul_one,
    mul_assoc (R * S.sh n S.cap) _ (S.projection q n),
    mul_assoc (R * S.sh n S.cap) _ (S.sh (x + y) S.cup), mul_assoc R (S.sh n S.cap),
    ← mul_assoc (S.sh n S.cap), ← mul_assoc (S.sh n S.cap), hT, mul_assoc R, mul_assoc R, hPn,
    smul_mul_assoc, smul_mul_assoc, show R * S.sh x (S.arcCup y) * S.projection q (x + z) =
      S.fork q x y z from rfl]
  have key := qInt_mul_sub_qInt_mul (q := q) x y z
  have hn0 := hq n (by omega) ha
  have hb0 := hq (y + z + 1) (by omega) hb
  rw [hRn, ← add_smul]
  refine congrArg (· • _) ?_
  rw [show n + 1 = x + y + 2 by omega]
  field_simp
  linear_combination -key

/-- A fork without arcs is an idempotent. -/
theorem fork_zero {x z : ℕ} (h : x + z < r) : S.fork q x 0 z = S.projection q (x + z) := by
  rw [S.fork_eq q (add_zero x) (zero_add z) rfl, arcCup_zero, map_one, mul_one, mul_assoc,
    S.sh_mul_projection hδ hq h (by omega), S.projection_mul_projection' hδ hq h (by omega)]

theorem sh_cap_mul_fork_zero {i x z : ℕ} (h : x + z < r) (hi : i + 2 ≤ x + z) :
    S.sh i S.cap * S.fork q x 0 z = 0 := by
  rw [S.fork_zero hδ hq h, S.sh_cap_mul_projection hδ hq h hi]

/-- A merge is a fork with its right bundle bent down. -/
theorem projection_mul_sh_arcCap_mul_fork {x y z a b c : ℕ} (ha : x + y = a) (hb : y + z = b)
    (hc : x + z = c) (h : b < r) (h' : c < r) :
    S.projection q c * S.sh c (S.arcCap b) * S.fork q x z y = S.merge q x y z := by
  rw [S.fork_eq q hc (show z + y = b by omega) ha, S.merge_eq q ha hb hc]
  simp only [← mul_assoc]
  rw [mul_assoc (S.projection q c) _ (S.projection q c), ← S.projection_comm q _ le_rfl,
    ← mul_assoc]
  rw [S.projection_mul_self hδ hq h', mul_assoc (S.projection q c), ← map_mul,
      S.arcCap_mul_projection hδ hq h, map_mul, S.sh_sh rfl, mul_assoc (S.projection q c),
      mul_assoc (S.sh c _),
      show S.sh (c + b) (S.projection q b) * S.sh x (S.arcCup z) =
        S.sh x (S.arcCup z) * S.sh a (S.projection q b) from
        (((isHom_arcCup S z).sh x).comm _ (j := y) (by omega) (by omega)).symm,
      ← mul_assoc (S.sh c _), ← S.sh_sh (show x + z = c from hc), ← map_mul, ← hb,
      S.sh_arcCap_add_mul_arcCup, hb, ← mul_assoc, mul_assoc (S.projection q c * _),
      mul_assoc (S.projection q c * _) (S.projection q a), S.projection_comm q _ le_rfl]

/-- An arc splits off a merge. -/
theorem merge_succ (x y z : ℕ) (ha : x + y + 1 < r) (hb : y + z + 1 < r) :
    S.merge q x (y + 1) z = S.merge q x y z * S.sh (x + y) S.cap *
      (S.projection q (x + y + 1) * S.sh (x + y + 1) (S.projection q (y + z + 1))) := by
  rw [S.merge_eq q (show x + (y + 1) = x + y + 1 from rfl)
      (show y + 1 + z = y + z + 1 by omega) rfl, S.merge_eq q rfl rfl rfl, arcCap_succ, map_mul,
    S.sh_sh rfl]
  simp only [← mul_assoc]
  rw [mul_assoc (S.projection q (x + z) * S.sh x _ * S.projection q (x + y)) _ (S.sh (x + y) S.cap),
    show S.sh (x + y) (S.projection q (y + z)) * S.sh (x + y) S.cap =
      S.sh (x + y) S.cap * S.sh (x + y + 2) (S.projection q (y + z)) from
      (S.sh_cap_mul_sh _ (j := 0) rfl).symm]
  simp only [← mul_assoc]
  rw [mul_assoc _ (S.projection q (x + y)) (S.sh (x + y) S.cap), S.projection_comm q S.cap le_rfl,
    ← mul_assoc, mul_assoc _ (S.projection q (x + y)) (S.sh (x + y + 2) _),
    S.projection_comm q _ (show x + y ≤ x + y + 2 by omega), ← mul_assoc,
    mul_assoc _ (S.projection q (x + y)) (S.projection q (x + y + 1)),
    S.projection_mul_projection' hδ hq ha (by omega), mul_assoc _ (S.sh (x + y + 2) _),
    ← S.projection_comm q _ (show x + y + 1 ≤ x + y + 2 by omega), ← mul_assoc,
    mul_assoc _ (S.sh (x + y + 2) _), S.sh_mul_sh_projection hδ hq hb (by omega) (by omega)]

/-- An arc splits off a fork. -/
theorem fork_succ (x y z : ℕ) (ha : x + y + 1 < r) (hb : y + z + 1 < r) :
    S.fork q x (y + 1) z =
      S.sh (x + y + 1) (S.projection q (y + z + 1)) * S.projection q (x + y + 1) *
        S.sh (x + y) S.cup * S.fork q x y z := by
  have h := S.op.merge_succ hδ hq x y z ha hb
  rw [op_merge, op_merge, show S.op.cap = MulOpposite.op S.cup from rfl, op_projection,
      op_projection,
    op_sh, op_sh] at h
  simpa [mul_assoc] using congrArg MulOpposite.unop h

theorem merge_mul_projections {x y z a b : ℕ} (ha : x + y = a) (hb : y + z = b) (h : a < r)
    (h' : b < r) :
    S.merge q x y z * S.projection q a * S.sh a (S.projection q b) = S.merge q x y z := by
  rw [S.merge_eq q ha hb rfl, mul_assoc, mul_assoc,
    show S.projection q a * S.sh a (S.projection q b) *
        (S.projection q a * S.sh a (S.projection q b)) =
      S.projection q a * S.sh a (S.projection q b) from ?_]
  rw [mul_assoc, ← mul_assoc (S.sh a _) (S.projection q a), ← S.projection_comm q _ le_rfl,
    mul_assoc (S.projection q a), ← map_mul, S.projection_mul_self hδ hq h', ← mul_assoc,
    S.projection_mul_self hδ hq h]

theorem merge_mul_projection {x y z a b : ℕ} (ha : x + y = a) (hb : y + z = b) (h : a < r)
    (h' : b < r) : S.merge q x y z * S.sh a (S.projection q b) = S.merge q x y z := by
  conv_lhs => rw [← S.merge_mul_projections hδ hq ha hb h h']
  rw [mul_assoc, ← map_mul, S.projection_mul_self hδ hq h',
    S.merge_mul_projections hδ hq ha hb h h']

omit hδ hq in
theorem isHom_arc_strands (x y z : ℕ) :
    S.IsHom (x + z) (x + y + (y + z)) (S.sh x (S.arcCup y)) := by
  intro g
  exact ((isHom_arcCup S y).sh x).comm g (j := z) rfl (by omega)

omit hδ hq in
theorem isHom_fork {x y z a b c : ℕ} (ha : x + y = a) (hb : y + z = b) (hc : x + z = c) :
    S.IsHom c (a + b) (S.fork q x y z) := by
  subst ha hb hc
  exact ((((isHom_projection q S (x + y)).stable (y + z)).mul
    ((isHom_projection q S (y + z)).sh (x + y))).mul (S.isHom_arc_strands x y z)).mul
      (isHom_projection q S (x + z))

omit hδ hq in
theorem isHom_merge {x y z a b c : ℕ} (ha : x + y = a) (hb : y + z = b) (hc : x + z = c) :
    S.IsHom (a + b) c (S.merge q x y z) := by
  subst ha hb hc
  have h : S.IsHom (x + y + (y + z)) (x + z) (S.sh x (S.arcCap y)) := fun g =>
    ((isHom_arcCap S y).sh x).comm g (j := z) (by omega) rfl
  exact ((isHom_projection q S (x + z)).mul h).mul
    (((isHom_projection q S (x + y)).stable (y + z)).mul
      ((isHom_projection q S (y + z)).sh (x + y)))

/-- A strand moves from the right bundle to the left one, in every case. -/
theorem projection_mul_fork_raise {x y z c a : ℕ} (hc : x + y = c) (ha : y + z = a + 1)
    (h₁ : c + 1 < r) (h₂ : a + 1 < r) (h₃ : x + z < r) :
    S.projection q (c + 1) * S.sh (c + 1) (S.projection q a) * S.fork q x y z =
      (qInt q (z : ℕ) / qInt q (a + 1 : ℕ)) • S.fork q (x + 1) y (z - 1) := by
  subst hc
  rcases z with - | z
  · rw [S.projection_comm q _ le_rfl, mul_assoc,
      S.projection_succ_mul_fork_zero hδ hq (by omega) h₁]
    simp [qInt, qNat]
  · obtain rfl : a = y + z := by omega
    exact S.projection_succ_mul_fork hδ hq h₁ h₂ (by omega)

/-- A strand moves from the left bundle to the right one, in every case. -/
theorem projection_mul_fork_lower {x y z c a : ℕ} (hc : x + y = c + 1) (ha : y + z = a)
    (h₁ : c + 1 < r) (h₂ : a + 1 < r) (h₃ : x + z < r) :
    S.projection q c * S.sh c (S.projection q (a + 1)) * S.fork q x y z =
      (qInt q (x : ℕ) / qInt q (c + 1 : ℕ)) • S.fork q (x - 1) y (z + 1) := by
  subst ha
  rcases x with - | x
  · obtain rfl : y = c + 1 := by omega
    rw [show c + 1 + z + 1 = c + z + 2 by omega,
      S.sh_projection_succ_mul_fork_zero hδ hq (by omega)]
    simp [qInt, qNat]
  · obtain rfl : c = x + y := by omega
    exact S.sh_projection_succ_mul_fork hδ hq h₁ h₂ (by omega)

/-- A cap closes two bundles of a fork, in every case. -/
theorem projection_mul_fork_close {x y z c a : ℕ} (hc : x + y = c + 1) (ha : y + z = a + 1)
    (h₁ : c + 1 < r) (h₂ : a + 1 < r) (h₃ : x + z < r) :
    S.projection q c * S.sh c (S.projection q a) * S.sh c S.cap * S.fork q x y z =
      -(qInt q (y : ℕ) * qInt q (x + y + z + 1 : ℕ) /
          (qInt q (c + 1 : ℕ) * qInt q (a + 1 : ℕ))) • S.fork q x (y - 1) z := by
  rcases y with - | y
  · rw [mul_assoc, S.sh_cap_mul_fork_zero hδ hq h₃ (by omega)]
    simp [qInt, qNat]
  · obtain rfl : c = x + y := by omega
    obtain rfl : a = y + z := by omega
    rw [show x + (y + 1) + z + 1 = x + y + z + 2 by omega]
    exact S.projection_mul_sh_cap_mul_fork hδ hq h₁ h₂ h₃

end Canon.StrandShift

end

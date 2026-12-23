import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.StrandVertex
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.TetrahedralRecurrence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TetrahedralSymmetry
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The values of the trihedral and of the tetrahedral network

In an algebra of strands with loop value `-[2]`, the closure of a fork followed by a merge is the
trihedral coefficient, and the closure of two forks followed by two merges along the edges of a
tetrahedron is the tetrahedral coefficient: one strand less at a corner gives the recursion that
the coefficient satisfies.

## Main results

* `Canon.StrandShift.arcCap_mul_theta_mul_arcCup`
* `Canon.StrandShift.thetaClosure_eq_thetaCoefficient`
* `Canon.StrandShift.tetrahedronClosure_eq_tetrahedralCoefficient`
-/

noncomputable section

namespace Canon.StrandShift

open RobertsDouble

variable {K : Type*} [Field K] (q : Kˣ) {δ : K} {A : Type*} [Ring A] [Algebra K A]
  (S : StrandShift δ A)

/-- The fork with the colours `a`, `b` above and `c` below. -/
def forkOf (a b c : ℕ) : A :=
  S.fork q ((a + c - b) / 2) ((a + b - c) / 2) ((b + c - a) / 2)

/-- The merge with the colours `a`, `b` below and `c` above. -/
def mergeOf (a b c : ℕ) : A :=
  S.merge q ((a + c - b) / 2) ((a + b - c) / 2) ((b + c - a) / 2)

/-- The closure of the tetrahedral network with the edges `i`, `j`, `k`, `l`, `m`, `n`. -/
def netClosure (i j k l m n : ℕ) : A :=
  S.arcCap k *
    (S.mergeOf q i j k * (S.mergeOf q m n i * S.sh m (S.forkOf q n j l)) * S.forkOf q m l k) *
      S.arcCup k

theorem forkOf_eq {x y z a b c : ℕ} (ha : x + y = a) (hb : y + z = b) (hc : x + z = c) :
    S.forkOf q a b c = S.fork q x y z := by
  subst ha hb hc
  rw [forkOf]
  congr 1 <;> omega

theorem mergeOf_eq {x y z a b c : ℕ} (ha : x + y = a) (hb : y + z = b) (hc : x + z = c) :
    S.mergeOf q a b c = S.merge q x y z := by
  subst ha hb hc
  rw [mergeOf]
  congr 1 <;> omega

variable {q} (hδ : δ = -qInt q 2) {r : ℕ} (hq : ∀ d : ℕ, 0 < d → d < r → qInt q d ≠ 0)
include hδ hq

theorem merge_mul_fork {x y z : ℕ} (ha : x + y < r) (hb : y + z < r) (hc : x + z + 1 < r) :
    S.merge q x y z * S.fork q x y z =
      ((-1) ^ y * (qFactorial q x * qFactorial q y * qFactorial q z *
          qFactorial q (x + y + z + 1)) /
        (qFactorial q (x + y) * qFactorial q (y + z) * qFactorial q (x + z + 1))) •
        S.projection q (x + z) := by
  have hf : ∀ {n}, n < r → qFactorial q n ≠ 0 := fun h => qFactorial_ne_zero_of_lt q hq h
  induction y with
  | zero =>
    rw [S.merge_eq q (add_zero x) (zero_add z) rfl, S.fork_zero hδ hq (by omega), arcCap_zero,
      map_one, mul_one, mul_assoc, mul_assoc, S.sh_mul_projection hδ hq (by omega) (by omega),
      S.projection_mul_projection' hδ hq (by omega) (by omega),
      S.projection_mul_self hδ hq (by omega)]
    have := hf (n := x) (by omega)
    have := hf (n := z) (by omega)
    have := hf hc
    rw [show qFactorial q 0 = 1 by simp [qFactorial], add_zero, zero_add]
    convert (one_smul K _).symm using 2
    field_simp
  | succ y ih =>
    have hm : S.merge q x y z * S.sh (x + y) S.cap * S.fork q x (y + 1) z =
        S.merge q x y z * (S.projection q (x + y) * S.sh (x + y) (S.projection q (y + z)) *
          S.sh (x + y) S.cap * S.fork q x (y + 1) z) := by
      simp only [← mul_assoc]
      rw [S.merge_mul_projections hδ hq rfl rfl (by omega) (by omega)]
    rw [S.merge_succ hδ hq x y z (by omega) (by omega), mul_assoc, mul_assoc (S.projection q _),
      S.sh_projection_mul_fork hδ hq (show x + (y + 1) = x + y + 1 from rfl)
        (show y + 1 + z = y + z + 1 by omega) (by omega),
      S.projection_mul_fork hδ hq (show x + (y + 1) = x + y + 1 from rfl) (by omega), hm,
      S.projection_mul_sh_cap_mul_fork hδ hq (by omega) (by omega) (by omega), mul_smul_comm,
      ih (by omega) (by omega), smul_smul]
    refine congrArg (· • _) ?_
    rw [show x + (y + 1) = x + y + 1 from rfl, show y + 1 + z = y + z + 1 by omega,
      show x + y + 1 + z + 1 = x + y + z + 1 + 1 by omega, qFactorial_add_one q y,
      qFactorial_add_one q (x + y), qFactorial_add_one q (y + z),
      qFactorial_add_one q (x + y + z + 1)]
    have := hf (n := x + y) (by omega)
    have := hf (n := y + z) (by omega)
    have := hf hc
    have h₁ := hq (x + y + 1) (by omega) (by omega)
    have h₂ := hq (y + z + 1) (by omega) (by omega)
    push_cast at *
    field_simp
    ring_nf

/-- The closure of a fork followed by a merge is the trihedral coefficient. -/
theorem arcCap_mul_theta_mul_arcCup {x y z : ℕ} (ha : x + y < r) (hb : y + z < r)
    (hc : x + z + 1 < r) :
    S.arcCap (x + z) * (S.merge q x y z * S.fork q x y z) * S.arcCup (x + z) =
      thetaCoefficient q (x + y) (y + z) (x + z) • 1 := by
  rw [S.merge_mul_fork hδ hq ha hb hc, mul_smul_comm, smul_mul_assoc,
    S.arcCap_mul_projection_mul_arcCup hδ hq (by omega), smul_smul]
  refine congrArg (· • _) ?_
  rw [thetaCoefficient, show (x + y + (y + z) + (x + z)) / 2 = y + (x + z) by omega,
    show (x + y + (y + z) - (x + z)) / 2 = y by omega,
    show (y + z + (x + z) - (x + y)) / 2 = z by omega,
    show (x + z + (x + y) - (y + z)) / 2 = x by omega,
    show y + (x + z) + 1 = x + y + z + 1 by omega, qFactorial_add_one q (x + z), pow_add]
  have h := hq (x + z + 1) (by omega) hc
  push_cast at *
  field_simp
  ring_nf

/-- A merge bent and raised by one strand. -/
theorem projection_mul_sh_cap_mul_merge {x y z d c e : ℕ} (hd : x + y = d) (hc : y + z = c)
    (he : x + z = e + 1) (hc' : c < r) (he' : e + 1 < r) :
    S.projection q e * S.sh e S.cap * S.merge q x y z =
      S.projection q e * S.sh e (S.arcCap (c + 1)) * S.fork q x z y := by
  rw [← S.projection_mul_sh_arcCap_mul_fork hδ hq hd hc he hc' he',
    S.projection_comm q (S.arcCap c) le_rfl, mul_assoc (S.sh (e + 1) _),
    S.projection_mul_fork hδ hq he he', ← mul_assoc, sh_succ, mul_assoc (S.projection q e),
    ← map_mul, ← arcCap_succ']

/-- The corner step on the merge, when the middle colour rises. -/
theorem merge_raise {x y z d c e : ℕ} (hd : x + y = d) (hc : y + z = c)
    (he : x + z = e + 1) (hd' : d + 1 < r) (hc' : c + 1 < r) (he' : e + 1 < r) :
    S.projection q e * S.sh e S.cap * S.merge q x y z * S.sh d (S.projection q (c + 1)) =
      (qInt q (x : ℕ) / qInt q (e + 1 : ℕ)) • S.merge q (x - 1) (y + 1) z := by
  have hP : S.projection q e * S.projection q e = S.projection q e :=
    S.projection_mul_self hδ hq (by omega)
  rw [S.projection_mul_sh_cap_mul_merge hδ hq hd hc he (by omega) he', mul_assoc,
    (S.isHom_fork he (show z + y = c by omega) hd).comm (S.projection q (c + 1)) (j := 0)
      (i := d) (k := e + 1 + c) rfl rfl,
    show e + 1 + c = e + (c + 1) by omega, ← mul_assoc, ← S.sh_sh (rfl : e + (c + 1) = _),
    mul_assoc (S.projection q e), ← map_mul, ← S.arcCap_mul_projection hδ hq hc', map_mul,
    ← mul_assoc, ← hP, mul_assoc (S.projection q e) (S.projection q e),
    S.projection_comm q (S.arcCap (c + 1)) le_rfl, ← mul_assoc, mul_assoc _ (S.projection q e),
    mul_assoc _ (S.projection q e * _),
    S.projection_mul_fork_lower hδ hq he (show z + y = c by omega) he' hc' (by omega),
    mul_smul_comm]
  rcases x with - | x
  · simp [qInt, qNat]
  · rw [Nat.add_sub_cancel,
      S.projection_mul_sh_arcCap_mul_fork hδ hq (show x + (y + 1) = d by omega)
        (show y + 1 + z = c + 1 by omega) (show x + z = e by omega) hc' (by omega)]

/-- The corner step on the merge, when the middle colour falls. -/
theorem merge_lower {x y z d c e : ℕ} (hd : x + y = d) (hc : y + z = c + 1)
    (he : x + z = e + 1) (hd' : d + 1 < r) (hc' : c + 1 < r) (he' : e + 1 < r) :
    S.projection q e * S.sh e S.cap * S.merge q x y z * S.sh (d + c) S.cup *
        S.sh d (S.projection q c) =
      -(qInt q (z : ℕ) * qInt q (x + y + z + 1 : ℕ) /
          (qInt q (e + 1 : ℕ) * qInt q (c + 1 : ℕ))) • S.merge q x y (z - 1) := by
  have hP : S.projection q e * S.projection q e = S.projection q e :=
    S.projection_mul_self hδ hq (by omega)
  have hU := S.isHom_fork (q := q) he (show z + y = c + 1 by omega) hd
  have harc : S.arcCap (c + 1 + 1) * S.sh (c + 1 + 1 + c) S.cup *
      S.sh (c + 1 + 1) (S.projection q c) =
        S.arcCap c * (S.projection q c * S.cap) := by
    rw [S.arcCap_mul_sh_cup_right (i := c) (j := 0) rfl, sh_zero, add_zero, mul_assoc,
      ← sh_zero S S.cap, S.sh_cap_mul_sh _ (j := c) (by omega), zero_add, sh_zero, ← mul_assoc,
      ← S.arcCap_mul_projection hδ hq (by omega), mul_assoc]
  rw [S.projection_mul_sh_cap_mul_merge hδ hq hd hc he (by omega) he',
    mul_assoc _ (S.fork q x z y), hU.comm S.cup (j := c) rfl rfl, ← mul_assoc,
    mul_assoc _ (S.fork q x z y),
    hU.comm (S.projection q c) (i := d) (j := 0) (k := e + 1 + (c + 1)) rfl rfl, ← mul_assoc,
    show e + 1 + (c + 1) + c = e + (c + 1 + 1 + c) by omega,
    show e + 1 + (c + 1) = e + (c + 1 + 1) by omega,
    ← S.sh_sh (rfl : e + (_ + c) = _),
    ← S.sh_sh (rfl : e + (c + 1 + 1) = _), mul_assoc (S.projection q e), ← map_mul,
    mul_assoc (S.projection q e), ← map_mul, harc, map_mul, map_mul, ← mul_assoc, ← hP,
    mul_assoc (S.projection q e) (S.projection q e),
    S.projection_comm q (S.arcCap c) le_rfl, ← mul_assoc, ← mul_assoc,
    mul_assoc _ (S.projection q e) (S.sh e (S.projection q c)), mul_assoc _ _ (S.sh e S.cap),
    mul_assoc _ _ (S.fork q x z y),
    S.projection_mul_fork_close hδ hq he (show z + y = c + 1 by omega) he' hc' (by omega),
    mul_smul_comm, show x + z + y + 1 = x + y + z + 1 by omega]
  rcases z with - | z
  · simp [qInt, qNat]
  · rw [Nat.add_sub_cancel,
      S.projection_mul_sh_arcCap_mul_fork hδ hq hd (show y + z = c by omega)
        (show x + z = e by omega) (by omega) (by omega)]

/-- One strand less at a corner of two vertices. -/
theorem corner_step {x y z x' y' z' d c e a : ℕ} (hd : x + y = d) (hc : y + z = c)
    (he : x + z = e + 1) (hc₂ : x' + y' = c) (ha : y' + z' = a + 1) (hd' : d + 1 < r)
    (hc' : c + 1 < r) (he' : e + 1 < r) (ha' : a + 1 < r) (hb' : x' + z' < r) :
    S.projection q e * S.sh e (S.projection q a) * S.sh e S.cap *
        (S.merge q x y z * S.sh d (S.fork q x' y' z')) =
      (qInt q (x : ℕ) * qInt q (z' : ℕ) / (qInt q (e + 1 : ℕ) * qInt q (a + 1 : ℕ))) •
          (S.merge q (x - 1) (y + 1) z * S.sh d (S.fork q (x' + 1) y' (z' - 1))) -
        (qInt q (z : ℕ) * qInt q (y' : ℕ) * qInt q (x + y + z + 1 : ℕ) *
            qInt q (x' + y' + z' + 1 : ℕ) /
          (qInt q (e + 1 : ℕ) * qInt q (a + 1 : ℕ) * qInt q (c : ℕ) * qInt q (c + 1 : ℕ))) •
          (S.merge q x y (z - 1) * S.sh d (S.fork q x' (y' - 1) z')) := by
  set D := S.projection q e * S.sh e S.cap * S.merge q x y z with hD
  set U := S.sh (c + 1) (S.projection q a) * S.fork q x' y' z' with hU
  have hUc : S.projection q c * U = U := by
    rw [hU, ← mul_assoc, S.projection_comm q _ (by omega), mul_assoc,
      S.projection_mul_fork hδ hq hc₂ (by omega)]
  have hDc : D * S.sh d (S.projection q c) = D := by
    rw [hD, mul_assoc, S.merge_mul_projection hδ hq hd hc (by omega) (by omega)]
  have hLHS : S.projection q e * S.sh e (S.projection q a) * S.sh e S.cap *
      (S.merge q x y z * S.sh d (S.fork q x' y' z')) = D * S.sh d U := by
    rw [mul_assoc (S.projection q e), show S.sh e (S.projection q a) * S.sh e S.cap =
        S.sh e S.cap * S.sh (e + 2) (S.projection q a) from
        (S.sh_cap_mul_sh _ (j := 0) rfl).symm, ← mul_assoc (_ * _), mul_assoc (S.projection q e),
      mul_assoc (S.sh e S.cap), ← (S.isHom_merge hd hc he).comm _ (j := 1) rfl rfl,
      ← S.sh_sh (show d + (c + 1) = d + c + 1 from rfl), hU, map_mul, hD]
    simp only [← mul_assoc]
  have hexp : D * S.sh d U = D * S.sh d (S.projection q (c + 1)) * S.sh d
      (S.projection q (c + 1) * U) - (qInt q c / qInt q (c + 1 : ℕ)) •
        (D * S.sh (d + (c - 1)) S.cup * S.sh d (S.projection q (c - 1)) *
          S.sh d (S.projection q (c - 1) * S.sh (c - 1) S.cap * U)) := by
    have h1 : D * S.sh (d + (c - 1)) S.cup * S.sh d (S.projection q (c - 1)) *
        S.sh d (S.projection q (c - 1) * S.sh (c - 1) S.cap * U) =
        D * S.sh d (S.projection q c * S.sh (c - 1) S.cup *
          (S.sh (c - 1) S.cap * S.projection q c) * U) := by
      have hPP : S.projection q (c - 1) * (S.projection q c * U) = S.projection q c * U := by
        rw [← mul_assoc, S.projection_mul_projection' hδ hq (by omega) (by omega)]
      have hcc : S.projection q (c - 1) * (S.projection q (c - 1) * S.sh (c - 1) S.cap * U) =
          S.sh (c - 1) S.cap * U := by
        rw [S.projection_comm q S.cap le_rfl, mul_assoc, ← mul_assoc (S.projection q (c - 1)),
          S.projection_comm q S.cap le_rfl, mul_assoc, ← hUc, hPP, hPP]
      rw [mul_assoc _ (S.sh d (S.projection q (c - 1))), ← map_mul, hcc, ← S.sh_sh rfl,
        mul_assoc, ← map_mul, mul_assoc (_ * _) _ U, mul_assoc (S.sh (c - 1) S.cap), hUc,
        mul_assoc (S.projection q c)]
      simp only [map_mul, ← mul_assoc, hDc]
    have h2 : S.projection q (c + 1) * (S.projection q (c + 1) * U) = S.projection q (c + 1)
      * U := by
      rw [← mul_assoc, S.projection_mul_self hδ hq hc']
    rw [h1, mul_assoc D (S.sh d (S.projection q (c + 1))), ← map_mul, h2, ← mul_smul_comm,
      ← map_smul, ← mul_sub, ← map_sub, ← smul_mul_assoc, ← sub_mul, projection_succ',
      add_sub_cancel_right, hUc]
  rw [hLHS, hexp]
  have hraise : D * S.sh d (S.projection q (c + 1)) * S.sh d (S.projection q (c + 1) * U) =
      (qInt q (x : ℕ) * qInt q (z' : ℕ) / (qInt q (e + 1 : ℕ) * qInt q (a + 1 : ℕ))) •
        (S.merge q (x - 1) (y + 1) z * S.sh d (S.fork q (x' + 1) y' (z' - 1))) := by
    rw [hD, S.merge_raise hδ hq hd hc he hd' hc' he', hU, ← mul_assoc,
      S.projection_mul_fork_raise hδ hq hc₂ ha hc' ha' hb', map_smul, smul_mul_smul_comm]
    refine congrArg (· • _) ?_
    field_simp
  rw [hraise]
  refine congrArg₂ (· - ·) rfl ?_
  rcases c with - | c
  · obtain rfl : z = 0 := by omega
    simp [qInt, qNat]
  simp only [Nat.add_sub_cancel]
  have hclose : S.projection q c * S.sh c S.cap * U =
      -(qInt q (y' : ℕ) * qInt q (x' + y' + z' + 1 : ℕ) /
          (qInt q (c + 1 : ℕ) * qInt q (a + 1 : ℕ))) • S.fork q x' (y' - 1) z' := by
    rw [← S.projection_mul_fork_close hδ hq hc₂ ha (by omega) ha' hb', hU, ← mul_assoc,
      mul_assoc (S.projection q c) (S.sh c S.cap),
      S.sh_cap_mul_sh _ (j := 0) (show c + 0 + 2 = c + 1 + 1 by omega), add_zero, ← mul_assoc]
  rw [hD, S.merge_lower hδ hq hd hc he hd' (by omega) he', hclose, map_smul, smul_mul_smul_comm,
    smul_smul]
  refine congrArg (· • _) ?_
  have h₁ := hq (c + 1) (by omega) (by omega)
  have h₂ := hq (c + 1 + 1) (by omega) hc'
  have h₃ := hq (e + 1) (by omega) he'
  have h₄ := hq (a + 1) (by omega) ha'
  field_simp

/-- A merge without arcs is an idempotent. -/
theorem merge_zero {x z : ℕ} (h : x + z < r) : S.merge q x 0 z = S.projection q (x + z) := by
  rw [S.merge_eq q (add_zero x) (zero_add z) rfl, arcCap_zero, map_one, mul_one, ← mul_assoc,
    S.projection_mul_projection hδ hq h (by omega), S.projection_mul_sh hδ hq h (by omega)]

/-- A strand moves round the tetrahedron when the first two colours share none. -/
theorem move_step {x y z x' y' z' d c e a k : ℕ} (hd : x + y = d) (hc : y + z = c + 1)
    (he : x + z = e) (hc₂ : x' + y' = c) (ha : y' + z' = a) (hk : e + (a + 1) = k)
    (hd' : d < r) (hk' : k < r) (hc' : c + 1 < r) :
    S.projection q k * (S.merge q x y z * S.sh d (S.fork q x' (y' + 1) z')) =
      (qInt q (y : ℕ) / qInt q (c + 1 : ℕ)) •
        (S.projection q k * (S.merge q (x + 1) (y - 1) z * S.sh d (S.fork q x' y' z'))) := by
  have hU := S.isHom_fork (q := q) he (show z + y = c + 1 by omega) hd
  have hM := S.isHom_merge (q := q) hd hc he
  have h₀ : S.projection q k * S.merge q x y z * S.sh d (S.sh (c + 1) (S.projection q (a + 1))) =
      S.projection q k * S.merge q x y z := by
    rw [S.sh_sh rfl, mul_assoc, hM.comm _ (i := d + (c + 1)) (j := 0) (k := e) rfl rfl, ← mul_assoc,
      S.projection_mul_sh hδ hq hk' (by omega)]
  have h₁ : S.merge q x y z * S.sh (d + c) S.cup * S.sh d (S.projection q c) =
      S.projection q e * S.sh (e + 1) (S.arcCap c) * S.sh (e + 1) (S.projection q c) *
        S.fork q x z y := by
    have harc : S.arcCap (c + 1) * S.sh (c + 1 + c) S.cup * S.sh (c + 1) (S.projection q c) =
        S.shift (S.arcCap c * S.projection q c) := by
      rw [show c + 1 + c = 2 * c + 1 by omega, S.arcCap_succ_mul_sh_cup, sh_succ', ← map_mul,
        S.arcCap_mul_projection hδ hq (by omega)]
    rw [← S.projection_mul_sh_arcCap_mul_fork hδ hq hd hc he hc' (by omega),
      mul_assoc _ (S.fork q x z y), hU.comm S.cup (j := c) rfl rfl, ← mul_assoc,
      mul_assoc _ (S.fork q x z y),
      hU.comm (S.projection q c) (i := d) (j := 0) (k := e + (c + 1)) rfl rfl, ← mul_assoc,
      show e + (c + 1) + c = e + (c + 1 + c) by omega, ← S.sh_sh (rfl : e + (_ + c) = _),
      ← S.sh_sh (rfl : e + (c + 1) = _), mul_assoc (S.projection q e), ← map_mul,
      mul_assoc (S.projection q e), ← map_mul, harc, ← sh_succ, map_mul, ← mul_assoc]
  rw [S.fork_succ hδ hq x' y' z' (by omega) (by omega), hc₂, ha, map_mul, map_mul, map_mul]
  simp only [← mul_assoc]
  rw [h₀, mul_assoc (S.projection q k) (S.merge q x y z),
    S.merge_mul_projection hδ hq hd hc hd' hc',
    ← S.projection_mul_fork hδ hq hc₂ (by omega), map_mul, ← mul_assoc, S.sh_sh rfl,
    mul_assoc (S.projection q k) (S.merge q x y z), mul_assoc (S.projection q k) (_ * _), h₁]
  simp only [← mul_assoc]
  rw [S.projection_mul_projection hδ hq hk' (by omega),
    ← S.projection_mul_projection hδ hq hk' (show e + 1 ≤ k by omega),
    mul_assoc (S.projection q k) (S.projection q (e + 1)),
    S.projection_comm q (S.arcCap c) le_rfl, ← mul_assoc, mul_assoc _ (S.projection q (e + 1)),
    mul_assoc _ (S.projection q (e + 1) * _),
    S.projection_mul_fork_raise hδ hq he (show z + y = c + 1 by omega) (by omega) hc' (by omega),
    mul_smul_comm, smul_mul_assoc]
  rcases y with - | y
  · simp [qInt, qNat]
  · rw [Nat.add_sub_cancel, ← S.projection_mul_sh_arcCap_mul_fork hδ hq
        (show x + 1 + y = d by omega) (show y + z = c by omega) (show x + 1 + z = e + 1 by omega)
        (by omega) (by omega)]
    simp only [← mul_assoc]
    rw [mul_assoc _ (S.sh d (S.projection q c)) (S.sh d _), ← map_mul,
      S.projection_mul_fork hδ hq hc₂ (by omega),
      mul_assoc _ (S.projection q (e + 1)) (S.projection q (e + 1)),
      S.projection_mul_self hδ hq (by omega),
      S.projection_mul_projection hδ hq hk' (show e + 1 ≤ k by omega)]

/-- The network with two corners without shared strands is a trihedral one. -/
theorem base_step {x y z a : ℕ} (hb : y + (z + a) < r) (hk : x + (z + a) < r) :
    S.projection q (x + (z + a)) *
          (S.merge q x y z * S.sh (x + y) (S.projection q (y + (z + a)))) *
        S.fork q x y (z + a) =
      S.merge q x y (z + a) * S.fork q x y (z + a) := by
  rw [S.merge_eq q rfl rfl rfl, S.merge_eq q rfl rfl rfl]
  simp only [← mul_assoc]
  rw [S.projection_mul_projection hδ hq hk (by omega),
    mul_assoc _ (S.sh (x + y) _) (S.fork q _ _ _),
    S.sh_projection_mul_fork hδ hq rfl rfl hb]
  simp only [mul_assoc]
  congr 2
  rw [S.sh_projection_mul_fork hδ hq rfl rfl hb]
  congr 1
  conv_lhs => rw [← S.sh_projection_mul_fork hδ hq rfl rfl hb, ← mul_assoc, ← map_mul,
    S.projection_mul_projection' hδ hq hb (by omega), S.sh_projection_mul_fork hδ hq rfl rfl hb]

/-- A strand is peeled off a vertex between two others. -/
theorem merge_peel {x₀ y₀ z₀ x y z x' y' z' e a m n : ℕ} (hx₀ : x₀ + y₀ = e)
    (hy₀ : y₀ + z₀ = a) (hd : x + y = m) (hc : y + z = n) (he : x + z = e + 1)
    (hc₂ : x' + y' = n) (ha : y' + z' = a + 1) (he' : e + 1 < r) (ha' : a + 1 < r) :
    S.merge q x₀ (y₀ + 1) z₀ * (S.merge q x y z * S.sh m (S.fork q x' y' z')) =
      S.merge q x₀ y₀ z₀ * (S.projection q e * S.sh e (S.projection q a) * S.sh e S.cap *
        (S.merge q x y z * S.sh m (S.fork q x' y' z'))) := by
  have hK : S.projection q (e + 1) * S.sh (e + 1) (S.projection q (a + 1)) *
      (S.merge q x y z * S.sh m (S.fork q x' y' z')) =
        S.merge q x y z * S.sh m (S.fork q x' y' z') := by
    rw [mul_assoc, ← mul_assoc (S.sh (e + 1) _),
      ← (S.isHom_merge hd hc he).comm _ (j := 0) rfl rfl, add_zero, ← S.sh_sh rfl,
      mul_assoc (S.merge q x y z), ← map_mul,
      S.sh_projection_mul_fork hδ hq hc₂ ha (by omega), ← mul_assoc]
    congr 1
    rw [S.merge_eq q hd hc he]
    simp only [← mul_assoc, S.projection_mul_self hδ hq (show e + 1 < r by omega)]
  rw [S.merge_succ hδ hq _ _ _ (by omega) (by omega), hx₀, hy₀, mul_assoc, hK]
  simp only [← mul_assoc]
  rw [S.merge_mul_projections hδ hq hx₀ hy₀ (by omega) (by omega)]

theorem netClosure_recurrence {i j k l m n : ℕ} (hr : 2 ≤ r)
    (h : IsAdmissibleSextuple r i j k l m n) (hk : k < i + j) :
    S.netClosure q i j k l m n =
      (qInt q ((i + m - n) / 2 : ℕ) * qInt q ((j + l - n) / 2 : ℕ) / (qInt q i * qInt q j)) •
          S.netClosure q (i - 1) (j - 1) k l m (n + 1) -
        (qInt q ((n + i - m) / 2 : ℕ) * qInt q ((n + j - l) / 2 : ℕ) *
              qInt q (((i + m + n) / 2 : ℕ) + 1) * qInt q (((j + l + n) / 2 : ℕ) + 1) /
            (qInt q i * qInt q j * qInt q n * qInt q ((n : ℤ) + 1))) •
          S.netClosure q (i - 1) (j - 1) k l m (n - 1) := by
  obtain ⟨⟨⟨hi, hj, hk'⟩, t₁, ⟨w₁, p₁⟩, s₁⟩, ⟨⟨-, hl, hn⟩, t₂, ⟨w₂, p₂⟩, s₂⟩,
    ⟨⟨-, hm, -⟩, t₃, ⟨w₃, p₃⟩, s₃⟩, ⟨-, t₄, ⟨w₄, p₄⟩, s₄⟩⟩ := h
  obtain ⟨e, rfl⟩ : ∃ e, i = e + 1 := ⟨i - 1, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
  obtain ⟨x₀, y₀, z₀, hx₀, hy₀, hz₀⟩ :
      ∃ x y z, x + y = e ∧ y + z = a ∧ x + z = k :=
    ⟨(e + k - a) / 2, (e + a - k) / 2, (a + k - e) / 2, by omega, by omega, by omega⟩
  obtain ⟨x, y, z, hd, hc, he⟩ : ∃ x y z, x + y = m ∧ y + z = n ∧ x + z = e + 1 :=
    ⟨(m + (e + 1) - n) / 2, (m + n - (e + 1)) / 2, (n + (e + 1) - m) / 2, by omega, by omega,
      by omega⟩
  obtain ⟨x', y', z', hc₂, ha, hb'⟩ :
      ∃ x y z, x + y = n ∧ y + z = a + 1 ∧ x + z = l :=
    ⟨(n + l - (a + 1)) / 2, (n + (a + 1) - l) / 2, (a + 1 + l - n) / 2, by omega, by omega,
      by omega⟩
  have hstep := S.corner_step hδ hq hd hc he hc₂ ha (by omega) (by omega) (by omega) (by omega)
    (show x' + z' < r by omega)
  rw [netClosure, S.forkOf_eq q hc₂ ha hb', S.mergeOf_eq q hd hc he,
    S.mergeOf_eq q (show x₀ + (y₀ + 1) = e + 1 by omega) (show y₀ + 1 + z₀ = a + 1 by omega) hz₀,
    S.merge_peel hδ hq hx₀ hy₀ hd hc he hc₂ ha (by omega) (by omega),
    ← S.mergeOf_eq q hx₀ hy₀ hz₀, hstep,
    show (e + 1 + m - n) / 2 = x by omega, show (a + 1 + l - n) / 2 = z' by omega,
    show (n + (e + 1) - m) / 2 = z by omega, show (n + (a + 1) - l) / 2 = y' by omega,
    show (e + 1 + m + n) / 2 = x + y + z by omega,
    show (a + 1 + l + n) / 2 = x' + y' + z' by omega, Nat.add_sub_cancel, Nat.add_sub_cancel]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  refine congrArg₂ (· - ·) ?_ ?_
  · rcases Nat.eq_zero_or_pos x with hx | hx
    · simp [hx, qInt, qNat]
    rcases Nat.eq_zero_or_pos z' with hz | hz
    · simp [hz, qInt, qNat]
    rw [netClosure, S.mergeOf_eq q (show x - 1 + (y + 1) = m by omega)
      (show y + 1 + z = n + 1 by omega) (show x - 1 + z = e by omega),
      S.forkOf_eq q (show x' + 1 + y' = n + 1 by omega) (show y' + (z' - 1) = a by omega)
      (show x' + 1 + (z' - 1) = l by omega)]
    simp only [mul_assoc]
  · rcases Nat.eq_zero_or_pos z with hz | hz
    · simp [hz, qInt, qNat]
    rcases Nat.eq_zero_or_pos y' with hy | hy
    · simp [hy, qInt, qNat]
    rw [netClosure, S.mergeOf_eq q hd (show y + (z - 1) = n - 1 by
        rw [← Nat.add_sub_assoc hz, hc])
      (show x + (z - 1) = e by rw [← Nat.add_sub_assoc hz, he, Nat.add_sub_cancel]),
        S.forkOf_eq q (show x' + (y' - 1) = n - 1 by omega)
      (show y' - 1 + z' = a by omega) hb']
    simp only [mul_assoc]
    push_cast
    rfl

theorem netClosure_move {i j k l m n : ℕ} (hr : 2 ≤ r)
    (h : IsAdmissibleSextuple r i j k l m n) (hk : k = i + j) (hl : l < j + n) :
    S.netClosure q i j k l m n = (qInt q ((m + n - i) / 2 : ℕ) / qInt q n) •
      S.netClosure q (i + 1) (j - 1) k l m (n - 1) := by
  obtain ⟨⟨⟨hi, hj, hk'⟩, t₁, ⟨w₁, p₁⟩, s₁⟩, ⟨⟨-, hl', hn⟩, t₂, ⟨w₂, p₂⟩, s₂⟩,
    ⟨⟨-, hm, -⟩, t₃, ⟨w₃, p₃⟩, s₃⟩, ⟨-, t₄, ⟨w₄, p₄⟩, s₄⟩⟩ := h
  obtain ⟨c, rfl⟩ : ∃ c, n = c + 1 := ⟨n - 1, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
  obtain ⟨x, y, z, hd, hc, he⟩ : ∃ x y z, x + y = m ∧ y + z = c + 1 ∧ x + z = i :=
    ⟨(m + i - (c + 1)) / 2, (m + (c + 1) - i) / 2, (c + 1 + i - m) / 2, by omega, by omega,
      by omega⟩
  obtain ⟨x', y', z', hc₂, ha, hb'⟩ : ∃ x y z, x + y = c ∧ y + z = a ∧ x + z = l :=
    ⟨(c + 1 + l - (a + 1)) / 2, (c + a - l) / 2, (a + 1 + l - (c + 1)) / 2, by omega,
      by omega, by omega⟩
  subst hk
  rw [netClosure, S.mergeOf_eq q (add_zero i) (zero_add (a + 1)) rfl,
    S.merge_zero hδ hq (by omega), S.mergeOf_eq q hd hc he,
    S.forkOf_eq q (show x' + (y' + 1) = c + 1 by omega) (show y' + 1 + z' = a + 1 by omega) hb',
    S.move_step hδ hq hd hc he hc₂ ha rfl (by omega) (by omega) (by omega),
    show (m + (c + 1) - i) / 2 = y by omega, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    Nat.add_sub_cancel, Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos y with hy | hy
  · simp [hy, qInt, qNat]
  rw [netClosure, S.mergeOf_eq q (add_zero (i + 1)) (zero_add a)
    (show i + 1 + a = i + (a + 1) by omega), S.merge_zero hδ hq (by omega),
    S.mergeOf_eq q (show x + 1 + (y - 1) = m by omega) (show y - 1 + z = c by omega)
      (show x + 1 + z = i + 1 by omega), S.forkOf_eq q hc₂ ha hb',
    show i + 1 + a = i + (a + 1) by omega]

theorem netClosure_theta {i j k l m n : ℕ} (hr : 2 ≤ r)
    (h : IsAdmissibleSextuple r i j k l m n) (hk : k = i + j) (hl : l = j + n) :
    S.netClosure q i j k l m n = thetaCoefficient q k l m • 1 := by
  obtain ⟨⟨⟨hi, hj, hk'⟩, t₁, ⟨w₁, p₁⟩, s₁⟩, ⟨⟨-, hl', hn⟩, t₂, ⟨w₂, p₂⟩, s₂⟩,
    ⟨⟨-, hm, -⟩, t₃, ⟨w₃, p₃⟩, s₃⟩, ⟨-, t₄, ⟨w₄, p₄⟩, s₄⟩⟩ := h
  obtain ⟨x, y, z, hd, hc, he⟩ : ∃ x y z, x + y = m ∧ y + z = n ∧ x + z = i :=
    ⟨(m + i - n) / 2, (m + n - i) / 2, (n + i - m) / 2, by omega, by omega, by omega⟩
  subst hd hc he
  obtain rfl : k = x + (z + j) := by omega
  obtain rfl : l = y + (z + j) := by omega
  have hperm : thetaCoefficient q (x + (z + j)) (y + (z + j)) (x + y) =
      thetaCoefficient q (x + y) (y + (z + j)) (x + (z + j)) :=
    (thetaCoefficient_comp_perm q ![x + (z + j), y + (z + j), x + y] (Equiv.swap 0 2)).symm.trans
      (by simp [Equiv.swap_apply_def])
  rw [netClosure, S.mergeOf_eq q (add_zero (x + z)) (zero_add j)
    (show x + z + j = x + (z + j) by omega),
    S.merge_zero hδ hq (by omega), S.mergeOf_eq q rfl rfl rfl,
    S.forkOf_eq q (add_zero (y + z)) (zero_add j) (show y + z + j = y + (z + j) by omega),
    S.fork_zero hδ hq (by omega), S.forkOf_eq q rfl rfl rfl,
    show x + z + j = x + (z + j) by omega, show y + z + j = y + (z + j) by omega,
    S.base_step hδ hq (by omega) (by omega),
    S.arcCap_mul_theta_mul_arcCup hδ hq (by omega) (by omega) (by omega), hperm]

/-- The closed tetrahedral network has the tetrahedral coefficient as its value. -/
theorem netClosure_eq_tetrahedralCoefficient (hr : 2 ≤ r) {i j k l m n : ℕ}
    (h : IsAdmissibleSextuple r i j k l m n) :
    S.netClosure q i j k l m n = tetrahedralCoefficient q i j k l m n • 1 := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_)
  have H : φ (S.netClosure q i j k l m n) + (1 - φ 1) * tetrahedralCoefficient q i j k l m n =
      tetrahedralCoefficient q i j k l m n := by
    refine eq_tetrahedralCoefficient q hq
      (fun i j k l m n =>
        φ (S.netClosure q i j k l m n) + (1 - φ 1) * tetrahedralCoefficient q i j k l m n)
      (fun i j k l m n h hk => ?_)
      (eq_tetrahedralCoefficient_of_eq q hq _ (fun i j k l m n h hk hl => ?_)
        fun i j k l m n h hk hl => ?_) i j k l m n h
    · simp only [S.netClosure_recurrence hδ hq hr h hk, map_sub, map_smul, smul_eq_mul]
      rw [tetrahedralCoefficient_recurrence q hq h hk]
      ring
    · simp only [S.netClosure_move hδ hq hr h hk hl, map_smul, smul_eq_mul]
      rw [tetrahedralCoefficient_move q hq h hk hl]
      ring
    · simp only [S.netClosure_theta hδ hq hr h hk hl, map_smul, smul_eq_mul]
      rw [tetrahedralCoefficient_eq_theta q hq h hk hl]
      ring
  rw [map_sub, map_smul, smul_eq_mul]
  linear_combination H

/-- The closed trihedral network has the trihedral coefficient as its value. -/
theorem thetaClosure_eq_thetaCoefficient (hr : 2 ≤ r) {a b c : ℕ}
    (h : IsAdmissibleTriple r a b c) :
    S.arcCap c * (S.mergeOf q a b c * S.forkOf q a b c) * S.arcCup c =
      thetaCoefficient q a b c • 1 := by
  obtain ⟨⟨ha, hb, hc⟩, t, ⟨w, p⟩, s⟩ := h
  obtain ⟨x, y, z, rfl, rfl, rfl⟩ : ∃ x y z, x + y = a ∧ y + z = b ∧ x + z = c :=
    ⟨(a + c - b) / 2, (a + b - c) / 2, (b + c - a) / 2, by omega, by omega, by omega⟩
  rw [S.mergeOf_eq q rfl rfl rfl, S.forkOf_eq q rfl rfl rfl]
  exact S.arcCap_mul_theta_mul_arcCup hδ hq (by omega) (by omega) (by omega)

/-- The value of the closed tetrahedral network in the edge order of `tetrahedralWeight`. -/
theorem tetrahedronClosure_eq_tetrahedralCoefficient (hr : 2 ≤ r) {a b c d e f : ℕ}
    (h : IsAdmissibleSextuple r a b c d e f) :
    S.arcCap f *
        (S.mergeOf q e a f * (S.mergeOf q d c e * S.sh d (S.forkOf q c a b)) * S.forkOf q d b f) *
          S.arcCup f =
      tetrahedralCoefficient q a b c d e f • 1 := by
  have h' : IsAdmissibleSextuple r e a f b d c := by
    simp only [IsAdmissibleSextuple, IsAdmissibleTriple, Nat.even_iff] at h ⊢
    omega
  let g : Fin 4 → Fin 4 → ℕ := ![![0, a, b, f], ![a, 0, c, e], ![b, c, 0, d], ![f, e, d, 0]]
  let π : Equiv.Perm (Fin 4) := ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩
  have hperm : tetrahedralCoefficient q e a f b d c = tetrahedralCoefficient q a b c d e f := by
    simpa [g, π] using
      tetrahedralCoefficient_perm q (e := g) (by intro u v; fin_cases u <;> fin_cases v <;> rfl) π
  rw [← hperm]
  exact S.netClosure_eq_tetrahedralCoefficient hδ hq hr h'

/-- The network read from top to bottom has the same value. -/
theorem tetrahedronClosure_reflect_eq_tetrahedralCoefficient (hr : 2 ≤ r) {a b c d e f : ℕ}
    (h : IsAdmissibleSextuple r a b c d e f) :
    S.arcCap f *
        (S.mergeOf q d b f * (S.sh d (S.mergeOf q c a b) * S.forkOf q d c e) * S.forkOf q e a f) *
          S.arcCup f =
      tetrahedralCoefficient q a b c d e f • 1 := by
  have h' := congrArg MulOpposite.unop
    (S.op.tetrahedronClosure_eq_tetrahedralCoefficient hδ hq hr h)
  simpa [forkOf, mergeOf, op_fork, op_merge, op_arcCap, op_arcCup, op_sh, mul_assoc] using h'

end Canon.StrandShift

end

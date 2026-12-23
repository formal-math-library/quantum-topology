import Canon.Braid.ExponentSum
import Canon.Lemmas.Links2.PuiseuxBraid.Basic
import Canon.Lemmas.Links2.PuiseuxBraid.Power
import Canon.Published2.Puiseux.Braid

/-!
# Tests for the braid of a system of Puiseux roots

* Every system of roots has a braid, its braids are one conjugacy class, and their permutation is
  the inverse of the monodromy.
* The singularity `y² = x ^ k` has the `k`-th power of the generator of the braid group on two
  strands: the closed braid is the trefoil for the cusp `y² = x³`, and the inverse power is not a
  braid of the cusp.
* The node `y² = x²` written over `x = t` has the same braid.
* Roots that start at different points have the trivial braid.
-/

namespace Published2.PuiseuxBraidSanity

open Braid Puiseux Filter Topology

variable {m : ℕ}

/-- The braids of a system of roots are the conjugates of one of them. -/
theorem exists_hasBraid_iff_isConj (S : RootSystem m) :
    ∃ β, ∀ β' : BraidGroup m, S.HasBraid β' ↔ IsConj β β' := by
  obtain ⟨β, h, -⟩ := S.exists_hasBraid
  exact ⟨β, fun _ ↦ h.iff_isConj⟩

/-- The permutation of the braid is the inverse of the monodromy, up to conjugacy. -/
theorem isConj_monodromy {S : RootSystem m} {β : BraidGroup m} (h : S.HasBraid β) :
    IsConj S.monodromy (BraidGroup.toPerm m β)⁻¹ := by
  obtain ⟨β', h', hm⟩ := S.exists_hasBraid
  have h1 := (BraidGroup.toPerm m).map_isConj (h'.iff_isConj.1 h)
  obtain ⟨c, hc⟩ := isConj_iff.1 h1
  exact hm.trans (isConj_iff.2 ⟨c, by rw [← hc]; group⟩)

/-- The singularity `y² = x ^ k` has the roots `± t ^ k` over `x = t²`. Its braid is the `k`-th
power of the generator. -/
theorem hasBraid_pow {S : RootSystem 2} {k : ℕ} (hN : S.denominator = 2)
    (hS : ∀ i t, S.root i t = (-1) ^ (i : ℕ) * t ^ k) : S.HasBraid (BraidGroup.σ 0 ^ k) := by
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h := ClosedGeometricBraid.represents_mul_exp k (pow_pos hr k)
  rw [zpow_natCast] at h
  convert h using 5 with i θ
  rw [hS, hN, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

/-- The braid of the cusp `y² = x³` is not that of the mirror image. -/
theorem not_hasBraid_cusp {S : RootSystem 2} (hN : S.denominator = 2)
    (hS : ∀ i t, S.root i t = (-1) ^ (i : ℕ) * t ^ 3) : ¬ S.HasBraid (BraidGroup.σ 0 ^ 3)⁻¹ := by
  rw [(hasBraid_pow hN hS).iff_isConj]
  intro h
  have h1 := isConj_iff_eq.1 ((BraidGroup.exponentSum 2).map_isConj h)
  rw [map_inv, map_pow, BraidGroup.exponentSum, BraidGroup.lift_σ] at h1
  exact absurd h1 (by decide)

/-- The node `y² = x²` has the roots `± t` over `x = t`. Its braid is the full twist. -/
theorem hasBraid_node {S : RootSystem 2} (hN : S.denominator = 1)
    (hS : ∀ i t, S.root i t = (-1) ^ (i : ℕ) * t) : S.HasBraid (BraidGroup.σ 0 ^ 2) := by
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h := ClosedGeometricBraid.represents_mul_exp 2 hr
  rw [zpow_ofNat] at h
  convert h using 5 with i θ
  rw [hS, hN]
  push_cast
  ring_nf

/-- Roots that start at different points have the trivial braid. -/
theorem hasBraid_one {S : RootSystem m} (h : Function.Injective fun i ↦ S.root i 0) : S.HasBraid 1 :=
  RootSystem.hasBraid_one h

end Published2.PuiseuxBraidSanity

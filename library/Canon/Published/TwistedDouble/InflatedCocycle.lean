/-
The standard 3-cocycle of a cyclic group and its inflations.
-/
import Canon.GroupCohomology.Cocycle3
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.ZMod.Basic

/-!
# The standard 3-cocycle of a cyclic group and its inflations

For `n ≥ 1` the group of classes of 3-cocycles of `ℤ/n` with values in `ℂˣ` is cyclic of order
`n`. A generator is the class of
`κ (j, k, l) = exp (2 π i / n² · [l] ([j] + [k] - [j + k]))`, with `[m]` the representative of a
residue `m` in `0, …, n - 1`.

A homomorphism `π : G →* Q` pulls a 3-cocycle of `Q` back to `G`; for the projection to a quotient
group this is the inflation of the cocycle. The twisted doubles of Mignard and Schauenburg have as
their twists the inflations of the powers of `κ`.

## Main definitions

* `Published.TwistedDouble.cyclicCocycle n`: the cocycle `κ`.
* `Published.TwistedDouble.inflation π ω`: the cocycle `ω` of `Q`, pulled back along `π : G →* Q`.
* `Published.TwistedDouble.inflatedCocycle π u`: the inflation of `κ ^ u` along `π : G →* ℤ/n`.
-/

noncomputable section

open Complex groupCohomology

namespace Published.TwistedDouble

section Cyclic

variable (n : ℕ) [NeZero n]

/-- The carry of the addition of two residues, on the representatives in `0, …, n - 1`: the natural
number `c` with `[j] + [k] = [j + k] + n c`. -/
theorem exists_carry (j k : ZMod n) : ∃ c : ℕ, j.val + k.val = (j + k).val + n * c :=
  ⟨(j.val + k.val) / n, by rw [ZMod.val_add]; exact (Nat.mod_add_div _ _).symm⟩

/-- The value `exp (z / n² · [l] ([j] + [k] - [j + k]))` is the power of `exp (z / n)` with
exponent the product of `[l]` and the carry of `j` and `k`. -/
theorem exp_eq_pow_carry (z : ℂ) (j k l : ZMod n) {c : ℕ}
    (hc : j.val + k.val = (j + k).val + n * c) :
    exp (z / n ^ 2 * (l.val * (j.val + k.val - (j + k).val))) = exp (z / n) ^ (l.val * c) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have h : (j.val : ℂ) + k.val = (j + k).val + n * c := by exact_mod_cast hc
  rw [← exp_nat_mul, h]
  congr 1
  push_cast
  field_simp
  ring

/-- For `exp z = 1` the function `(j, k, l) ↦ exp (z / n² · [l] ([j] + [k] - [j + k]))` is a
3-cocycle of the cyclic group of order `n`. -/
theorem isMulCocycle₃_exp {z : ℂ} (hz : exp z = 1) :
    IsMulCocycle₃B fun j k l : Multiplicative (ZMod n) =>
      Units.mk0 (exp (z / n ^ 2 *
        (l.toAdd.val * (j.toAdd.val + k.toAdd.val - (j.toAdd + k.toAdd).val)))) (exp_ne_zero _) := by
  intro a b c d
  ext
  simp only [Units.val_mul, Units.val_mk0, toAdd_mul]
  obtain ⟨r, hr⟩ := exists_carry n a.toAdd b.toAdd
  obtain ⟨s, hs⟩ := exists_carry n (a.toAdd + b.toAdd) c.toAdd
  obtain ⟨t, ht⟩ := exists_carry n b.toAdd c.toAdd
  obtain ⟨u, hu⟩ := exists_carry n a.toAdd (b.toAdd + c.toAdd)
  obtain ⟨v, hv⟩ := exists_carry n c.toAdd d.toAdd
  have h1 : exp (z / n) ^ n = 1 := by
    rw [← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne n)), hz]
  have hcarry : r + s = u + t := by
    refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne n)) ?_
    rw [add_assoc] at hs
    rw [mul_add, mul_add]
    omega
  have key : c.toAdd.val * r + d.toAdd.val * u + d.toAdd.val * t =
      d.toAdd.val * s + (c.toAdd + d.toAdd).val * r + n * (v * r) := by
    calc _ = c.toAdd.val * r + d.toAdd.val * (u + t) := by ring
      _ = (c.toAdd.val + d.toAdd.val) * r + d.toAdd.val * s := by rw [← hcarry]; ring
      _ = _ := by rw [hv]; ring
  rw [exp_eq_pow_carry n _ _ _ _ hr, exp_eq_pow_carry n _ _ _ _ hs, exp_eq_pow_carry n _ _ _ _ ht,
    exp_eq_pow_carry n _ _ _ _ hu, exp_eq_pow_carry n _ _ _ _ hr, ← pow_add, ← pow_add, ← pow_add,
    key, pow_add _ _ (n * _), pow_mul _ n, h1, one_pow, mul_one]

/-- The standard 3-cocycle `κ` of the cyclic group `ℤ/n` with values in `ℂˣ`:
`κ (j, k, l) = exp (2 π i / n² · [l] ([j] + [k] - [j + k]))`, where `[m]` is the representative of
the residue `m` in `0, …, n - 1`.

See more: mignard-schauenburg-modular-categories-are p.6
Convention: `n` is any positive integer, in the source an odd prime; the group is written multiplicatively. -/
def cyclicCocycle : mulCocycles₃ (Multiplicative (ZMod n)) ℂˣ :=
  ⟨fun j k l => Units.mk0 (exp (2 * Real.pi * I / n ^ 2 *
      (l.toAdd.val * (j.toAdd.val + k.toAdd.val - (j.toAdd + k.toAdd).val)))) (exp_ne_zero _),
    mem_mulCocycles₃.2 (isMulCocycle₃_exp n exp_two_pi_mul_I)⟩

end Cyclic

section Inflation

variable {G Q M : Type*} [Group G] [Group Q] [CommGroup M]

/-- The pullback `(a, b, c) ↦ ω (π a, π b, π c)` of a 3-cocycle `ω` of a group `Q` along a
homomorphism `π : G →* Q`. For the projection of `G` to a quotient group `Q` it is the *inflation*
of `ω` to `G`.

See more: mignard-schauenburg-modular-categories-are p.3
Convention: the homomorphism need not be surjective; in the source it is the projection to a quotient. -/
def inflation (π : G →* Q) (ω : mulCocycles₃ Q M) : mulCocycles₃ G M :=
  ⟨fun a b c => ω.1 (π a) (π b) (π c), mem_mulCocycles₃.2 fun a b c d => by
    simpa only [map_mul] using mem_mulCocycles₃.1 ω.2 (π a) (π b) (π c) (π d)⟩

end Inflation

/-- The inflation `ω^u` to a group `G` of the power `κ ^ u` of the standard 3-cocycle of the cyclic
group of order `n`, along a homomorphism from `G` to this group. For a semidirect product
`G = ℤ/q ⋊ ℤ/p` and its projection to `ℤ/p` these are the twists of the categories `Vec_G^(ω^u)` of
Mignard and Schauenburg.

See more: mignard-schauenburg-modular-categories-are p.3
See more: mignard-schauenburg-modular-categories-are p.6
Convention: the exponent `u` is any integer and the homomorphism need not be surjective; in the source `u` runs from `0` to `p - 1`. -/
def inflatedCocycle {n : ℕ} [NeZero n] {G : Type*} [Group G] (π : G →* Multiplicative (ZMod n))
    (u : ℤ) : mulCocycles₃ G ℂˣ :=
  inflation π (cyclicCocycle n ^ u)

end Published.TwistedDouble

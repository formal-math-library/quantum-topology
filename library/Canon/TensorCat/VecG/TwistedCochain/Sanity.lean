/-
Tests for 2-cochains on subgroups.
-/
import Canon.Lemmas.TensorCat.VecG.SmallCocycles
import Canon.TensorCat.VecG.TwistedCochain
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for twisted and cohomologous 2-cochains

* The condition `dψ = ω|_L`: the trivial cochain for `ω = 1`; for the non-trivial 3-cocycle of
  the group with two elements no cochain on the whole group and the trivial one on the trivial
  subgroup; the direction of the coboundary on the group with three elements; for `ω = 1` the
  2-cocycle equation; it is kept on passing to a cohomologous cochain.
* Cohomologous cochains: an equivalence relation, an example and a non-example over `ℚ`.
* For the trivial action these are Mathlib's multiplicative 2-cocycles and 2-coboundaries.
-/

namespace TensorCat

namespace VecG

namespace TwistedCochainSanity

open SmallCocycles

section Cochains

variable {k : Type} [Field k] {G : Type} [Group G]

/-- For `ω = 1` the trivial cochain is twisted on every subgroup. -/
theorem isTwistedCochain_one (L : Subgroup G) :
    IsTwistedCochain (1 : groupCohomology.mulCocycles₃ G kˣ) L 1 := by
  intro a b c
  simp

/-- For `ω = 1` the condition is the equation of a 2-cocycle with trivial action. -/
theorem isTwistedCochain_one_iff (L : Subgroup G) (ψ : L → L → kˣ) :
    IsTwistedCochain (1 : groupCohomology.mulCocycles₃ G kˣ) L ψ ↔
      ∀ a b c : L, ψ b c * ψ a (b * c) = ψ (a * b) c * ψ a b := by
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun c => ?_
  simp [mul_comm (ψ (a * b) c), eq_comm]

/-- No cochain on the whole group with two elements trivializes the sign cocycle. -/
theorem not_isTwistedCochain_sign₂
    (ψ : (⊤ : Subgroup (Multiplicative (ZMod 2))) → (⊤ : Subgroup (Multiplicative (ZMod 2))) → ℚˣ) :
    ¬ IsTwistedCochain sign₂ ⊤ ψ := by
  intro h
  have hne : gen₂ ≠ 1 := by decide
  have hsq : gen₂ * gen₂ = 1 := by decide
  let x : (⊤ : Subgroup (Multiplicative (ZMod 2))) := ⟨gen₂, trivial⟩
  have hx : ψ x x * ψ 1 x = -1 * (ψ x x * ψ x 1) := by
    have hxx : x * x = 1 := Subtype.ext hsq
    have := h x x x
    rw [hxx] at this
    simpa [sign₂, x] using this
  have hl : ψ 1 x = ψ 1 1 := by
    have h' := h 1 1 x
    simp [sign₂, x, hne.symm] at h'
    exact h'.symm
  have hr : ψ x 1 = ψ 1 1 := by
    have h' := h x 1 1
    simp [sign₂, x, hne.symm, mul_comm] at h'
    exact h' 
  rw [hl, hr] at hx
  have hv := congrArg Units.val hx
  simp only [Units.val_mul, Units.val_neg, neg_one_mul] at hv
  have h0 : (ψ x x : ℚ) * ψ 1 1 ≠ 0 := mul_ne_zero (ψ x x).ne_zero (ψ 1 1).ne_zero
  exact h0 (by linarith)

/-- The same cocycle is trivialized on the trivial subgroup: only its values there matter. -/
theorem isTwistedCochain_sign₂_bot :
    IsTwistedCochain sign₂ (⊥ : Subgroup (Multiplicative (ZMod 2))) 1 := by
  intro a b c
  have ha : (a : Multiplicative (ZMod 2)) = 1 := Subgroup.mem_bot.mp a.2
  have h1 : gen₂ ≠ 1 := by decide
  simp [sign₂, ha, h1.symm]

/-- The direction of the coboundary: `lopsided` trivializes its coboundary. -/
theorem isTwistedCochain_lopsidedTop : IsTwistedCochain boundary₃ ⊤ lopsidedTop := by
  intro a b c
  simp only [boundary₃, lopsidedTop, Subgroup.coe_mul, inv_mul_cancel_right]

/-- The direction of the coboundary: the inverse of `lopsided` does not. -/
theorem not_isTwistedCochain_inv_lopsidedTop :
    ¬ IsTwistedCochain boundary₃ ⊤ fun a b => (lopsidedTop a b)⁻¹ := by
  intro h
  have hx := h ⟨gen₃, trivial⟩ ⟨gen₃, trivial⟩ ⟨gen₃ * gen₃, trivial⟩
  have hv := congrArg Units.val hx
  have e : gen₃ * (gen₃ * gen₃) = 1 := by decide
  have n1 : gen₃ ≠ gen₃ * gen₃ := by decide
  have n2 : gen₃ * gen₃ ≠ gen₃ := by decide
  have n3 : (1 : Multiplicative (ZMod 3)) ≠ gen₃ * gen₃ := by decide
  simp [boundary₃, lopsidedTop, lopsided, e, n1, n2, n3] at hv
  norm_num at hv

/-- A twisted cochain need not be normalized: a constant is one for `ω = 1`. -/
theorem isTwistedCochain_const (L : Subgroup G) (r : kˣ) :
    IsTwistedCochain (1 : groupCohomology.mulCocycles₃ G kˣ) L fun _ _ => r := by
  intro a b c
  simp

end Cochains

section Cohomologous

variable {L : Type} [Group L] {M : Type} [CommGroup M] {ψ ψ' ψ'' : L → L → M}

/-- Every cochain is cohomologous to itself. -/
theorem isCohomologousCochain_refl (ψ : L → L → M) : IsCohomologousCochain ψ ψ :=
  ⟨fun _ => 1, fun a b => by simp⟩

/-- The relation is symmetric. -/
theorem isCohomologousCochain_symm (h : IsCohomologousCochain ψ ψ') :
    IsCohomologousCochain ψ' ψ := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun a => (c a)⁻¹, fun a b => ?_⟩
  calc ψ a b * (c (a * b))⁻¹ = (c a)⁻¹ * (c b)⁻¹ * (c a * c b * ψ a b) * (c (a * b))⁻¹ := by
        rw [← mul_inv, inv_mul_cancel_left]
    _ = _ := by rw [← hc a b]; simp [mul_assoc]

/-- The relation is transitive. -/
theorem isCohomologousCochain_trans (h : IsCohomologousCochain ψ ψ')
    (h' : IsCohomologousCochain ψ' ψ'') : IsCohomologousCochain ψ ψ'' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := h'
  refine ⟨fun a => c a * d a, fun a b => ?_⟩
  calc ψ'' a b * (c (a * b) * d (a * b)) = d a * d b * (ψ' a b * c (a * b)) := by
        rw [← mul_assoc (d a * d b), ← hd a b]; simp [mul_comm, mul_left_comm]
    _ = _ := by rw [hc a b]; simp [mul_comm, mul_left_comm]

/-- On the group with two elements over `ℚ` the cochain that is `4` at the pair of generators
and `1` elsewhere is cohomologous to the trivial one. -/
theorem isCohomologousCochain_four :
    IsCohomologousCochain (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℚˣ)
      fun a b => if a = gen₂ ∧ b = gen₂ then Units.mk0 4 four_ne_zero else 1 := by
  refine ⟨fun a => if a = gen₂ then Units.mk0 2 two_ne_zero else 1, fun a b => ?_⟩
  have key : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = gen₂ := by decide
  have h1 : gen₂ ≠ 1 := by decide
  have h2 : gen₂ * gen₂ = 1 := by decide
  rcases key a with rfl | rfl <;> rcases key b with rfl | rfl <;>
    simp [h1.symm, h2, Units.ext_iff] <;> norm_num

/-- The cochain that is `-1` at the pair of generators and `1` elsewhere is not: `-1` is no
square in `ℚ`. -/
theorem not_isCohomologousCochain_neg :
    ¬ IsCohomologousCochain (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℚˣ)
      fun a b => if a = gen₂ ∧ b = gen₂ then -1 else 1 := by
  rintro ⟨c, hc⟩
  have h1 : gen₂ ≠ 1 := by decide
  have h2 : gen₂ * gen₂ = 1 := by decide
  have e1 := congrArg Units.val (hc 1 1)
  have e2 := congrArg Units.val (hc gen₂ gen₂)
  simp [h1.symm, h2] at e1 e2
  rw [e1, Units.val_one] at e2
  nlinarith [mul_self_nonneg (c gen₂ : ℚ)]

variable {k : Type} [Field k] {G : Type} [Group G]

/-- A cochain cohomologous to a twisted one is twisted. -/
theorem IsTwistedCochain.of_isCohomologousCochain {ω : groupCohomology.mulCocycles₃ G kˣ}
    {L : Subgroup G} {ψ ψ' : L → L → kˣ} (h : IsTwistedCochain ω L ψ)
    (hc : IsCohomologousCochain ψ ψ') : IsTwistedCochain ω L ψ' := by
  obtain ⟨c, hc⟩ := hc
  intro x y z
  have e : ∀ x y : L, ψ' x y = c x * c y * ψ x y * (c (x * y))⁻¹ := fun x y =>
    eq_mul_inv_iff_mul_eq.mpr (hc x y)
  have := h x y z
  apply Additive.ofMul.injective
  apply_fun Additive.ofMul at this
  simp only [e, mul_assoc x y z, ofMul_mul, ofMul_inv] at this ⊢
  grind

end Cohomologous

section Link

/-- For `ω = 1` and the trivial action, twisted cochains are Mathlib's 2-cocycles. -/
theorem isTwistedCochain_one_iff_isMulCocycle₂ {k : Type} [Field k] {G : Type} [Group G]
    (L : Subgroup G) (ψ : L → L → kˣ) :
    IsTwistedCochain (1 : groupCohomology.mulCocycles₃ G kˣ) L ψ ↔
      letI : SMul L kˣ := ⟨fun _ x => x⟩
      groupCohomology.IsMulCocycle₂ (Function.uncurry ψ) := by
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun c => ?_
  simp [mul_comm (ψ (a * b) c), Function.uncurry]
  rfl

/-- For the trivial action, cohomologous cochains differ by one of Mathlib's 2-coboundaries. -/
theorem isCohomologousCochain_iff_isMulCoboundary₂ {L M : Type} [Group L] [CommGroup M]
    (ψ ψ' : L → L → M) :
    IsCohomologousCochain ψ ψ' ↔
      letI : SMul L M := ⟨fun _ x => x⟩
      groupCohomology.IsMulCoboundary₂ fun p : L × L => ψ' p.1 p.2 / ψ p.1 p.2 := by
  refine exists_congr fun c => forall_congr' fun a => forall_congr' fun b => ?_
  change _ ↔ c b / c (a * b) * c a = ψ' a b / ψ a b
  rw [div_mul_eq_mul_div, mul_comm (c b), div_eq_div_iff_mul_eq_mul, eq_comm]

end Link

end TwistedCochainSanity

end VecG

end TensorCat

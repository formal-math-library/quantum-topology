import Canon.RepresentationTheory.Smooth.TwistedOrbitalIntegral
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Subgroup.Centralizer

namespace TwistedOrbitalIntegralSanity

open MulAut

/-- The symmetric group `S₃`. -/
abbrev S3 := Equiv.Perm (Fin 3)

/-- The transposition `s = (0 1)`. -/
def s : S3 := Equiv.swap 0 1

/-- The 3-cycle `c = (0 1)(1 2)`. -/
def c : S3 := Equiv.swap 0 1 * Equiv.swap 1 2

/-- The involution `Θ₂ = Int(s)` of `S₃`. -/
def Θ₂ : MulAut S3 := MulAut.conj s

/-- The order-3 automorphism `Θ₃ = Int(c)` of `S₃`. -/
def Θ₃ : MulAut S3 := MulAut.conj c

/-- The cyclic group of order 3, multiplicatively. -/
abbrev C3 := Multiplicative (Fin 3)

/-- `Θ₂² = 1`. -/
instance factΘ₂ : Fact (Θ₂ ^ 2 = 1) :=
  ⟨by rw [Θ₂, ← map_pow, show s ^ 2 = 1 by decide, map_one]⟩

/-- `Θ₃³ = 1`. -/
instance factΘ₃ : Fact (Θ₃ ^ 3 = 1) :=
  ⟨by rw [Θ₃, ← map_pow, show c ^ 3 = 1 by decide, map_one]⟩

/-- For `σ = id` the twisted centraliser of `γ` is Mathlib's centraliser of `γ`. -/
theorem twistedCentralizer_one {G : Type*} [Group G] (γ : G) :
    Subgroup.twistedCentralizer 1 γ = Subgroup.centralizer {γ} := by
  ext x
  rw [Subgroup.mem_centralizer_singleton_iff]
  show (1 : MulAut G) x = MulAut.conj γ x ↔ _
  rw [MulAut.one_apply, MulAut.conj_apply, eq_mul_inv_iff_mul_eq]

/-- In `S₃`, for `σ = Int(c)` the `σ`-twisted centraliser of `c` is all of `S₃` (every `g`
satisfies `σ(g)⁻¹ c g = c`), although the centraliser of `c` is `⟨c⟩`. -/
theorem twistedCentralizer_conj_self : Subgroup.twistedCentralizer Θ₃ c = ⊤ :=
  MonoidHom.eqLocus_same _

/-- In `C₃` with `σ` the inversion, `C_γσ = {g : g² = 1} = ⊥` for every `γ`. -/
theorem twistedCentralizer_inv_eq_bot (γ : C3) :
    Subgroup.twistedCentralizer (MulEquiv.inv C3) γ = ⊥ := by
  refine eq_bot_iff.2 fun x hx => Subgroup.mem_bot.2 ?_
  have h : x⁻¹ = γ * x * γ⁻¹ := hx
  rw [mul_inv_cancel_comm] at h
  clear hx
  revert x
  decide

/-- `C_γσ` is the equaliser of `x ↦ γ⁻¹ σ(x) γ` and the identity (Getz–Hahn's convention;
Arthur's `G_{σγ}` is the equaliser of `x ↦ γ σ(x) γ⁻¹` and the identity). -/
theorem twistedCentralizer_eq_eqLocus {G : Type*} [Group G] (σ : MulAut G) (γ : G) :
    Subgroup.twistedCentralizer σ γ =
      MonoidHom.eqLocus (MulAut.conj γ⁻¹ * σ).toMonoidHom (MonoidHom.id G) := by
  ext x
  show σ x = MulAut.conj γ x ↔ (MulAut.conj γ⁻¹ * σ) x = x
  rw [MulAut.mul_apply, MulAut.conj_apply, MulAut.conj_apply, inv_inv]
  constructor
  · intro h
    rw [h]
    simp [mul_assoc]
  · intro h
    calc σ x = γ * (γ⁻¹ * σ x * γ) * γ⁻¹ := by simp [mul_assoc]
      _ = γ * x * γ⁻¹ := by rw [h]

/-- The twisted 2-cycle `(c, c)` for `Θ₂`: `c Θ₂(c) = c c⁻¹ = 1`. -/
def cc : TwistedCycle Θ₂ 2 := ⟨![c, c], by decide⟩

/-- The twisted 3-cycle `(c s c⁻¹, s, 1)` for `Θ₃`. -/
def y3 : TwistedCycle Θ₃ 3 := ⟨![c * s * c⁻¹, s, 1], by decide⟩

/-- `(c, c⁻¹)` is not a `Θ₂`-twisted 2-cycle (`c Θ₂(c⁻¹) = c² ≠ 1`), although its untwisted
product is `1`. -/
theorem not_exists_twistedCycle_c_cinv :
    ¬ ∃ g : TwistedCycle Θ₂ 2, g.toFun = ![c, c⁻¹] := by
  rintro ⟨g, hg⟩
  have h := g.prod_eq_one
  rw [hg] at h
  revert h
  decide

/-- Twisted conjugation: `c · (c, c) = (c c Θ₂(c)⁻¹, …) = (1, 1)` (plain conjugation would give
`(c, c)`). -/
theorem smul_cc : (c • cc).toFun = ![1, 1] := by
  funext i
  show c * cc.toFun i * (Θ₂ c)⁻¹ = ![1, 1] i
  revert i
  decide

/-- The generator `ofAdd 1` of `P = ℤ/3`, as an element of `TwistedCycle.Rotation Θ₃ 3`. -/
def rot3 : TwistedCycle.Rotation Θ₃ 3 :=
  TwistedCycle.Rotation.ofMultiplicative (Multiplicative.ofAdd 1)

/-- The generator of `P = ℤ/3` (acting through `TwistedCycle.Rotation`) sends `(c s c⁻¹, s, 1)`
to `(s, 1, c s c⁻¹)`. -/
theorem ofAdd_one_smul_y3 : (rot3 • y3).toFun = ![s, 1, c * s * c⁻¹] := by
  funext i
  show y3.toFun (i + 1) = ![s, 1, c * s * c⁻¹] i
  revert i
  decide

/-- The basepoint `(1, …, 1)` of `X`. -/
def basepoint {G : Type*} [Group G] (Θ : MulAut G) (p : ℕ) : TwistedCycle Θ p :=
  ⟨fun _ => 1, by simp⟩

/-- The stabiliser of the basepoint `(1, …, 1)` under twisted conjugation is `G^Θ` (`p ≠ 0`). -/
theorem smul_basepoint_eq_iff {G : Type*} [Group G] (Θ : MulAut G) (p : ℕ) [NeZero p]
    [Fact (Θ ^ p = 1)] (x : G) : x • basepoint Θ p = basepoint Θ p ↔ Θ x = x := by
  constructor
  · intro h
    have h0 := congrFun (congrArg TwistedCycle.toFun h) 0
    change x * 1 * (Θ x)⁻¹ = 1 at h0
    rw [mul_one, mul_inv_eq_one] at h0
    exact h0.symm
  · intro h
    ext i
    show x * 1 * (Θ x)⁻¹ = 1
    rw [h, mul_one, mul_inv_cancel]

end TwistedOrbitalIntegralSanity


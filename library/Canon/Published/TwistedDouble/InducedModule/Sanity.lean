/-
Tests for the modules over the twisted double induced from centralizers.
-/
import Canon.Lemmas.Links.TwistedDouble.Dimension
import Canon.Lemmas.Links.TwistedDouble.InducedIso
import Canon.Lemmas.Links.TwistedDouble.LineRep
import Canon.Published.TwistedDouble.InducedModule
import Mathlib

/-!
# Tests for induced modules over the twisted quantum double

* The component of degree `g` of the module induced from `V` is `V`, the components whose degree is
  not conjugate to `g` vanish, and the dimension is the number of conjugates of `g` times that of `V`.
* The module induced from an irreducible representation is simple.
* The semion: for the nontrivial 3-cocycle of the group of order two, the module induced from the
  projective representation in which the generator `s` acts as `i` has dimension one, and `e (s, s)`
  acts on it as `i`.
-/

namespace Published.TwistedDouble

namespace InducedModuleSanity

open CategoryTheory FurtherTheory.TwistedDouble groupCohomology Multiplicative RepresentationTheory
  TwistedQuantumDouble

section General

variable {k G : Type} [Field k] [Group G] [Fintype G] [DecidableEq G] {ω : G × G × G → kˣ}
  (hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)) (g : G)
  (V : TwistedFDRep.Obj.{0, 0, 0} k (Subgroup.centralizer {g}) (stabilizerCocycle ω g))

/-- Property. The component of degree `g` of the module induced from `V` is `V`. -/
theorem stabilizerRep_inducedModule : Nonempty (stabilizerRep (inducedModule g V hω) g ≅ V) :=
  ⟨stabilizerRepInducedIso hω g V⟩

/-- Property. The components whose degree is not conjugate to `g` vanish. -/
theorem component_inducedModule_of_not_isConj {h : G} (hh : ¬IsConj g h) :
    component (inducedModule g V hω) h = ⊥ := by
  by_contra h0
  exact hh (isConj_of_component_ne_bot h0)

/-- Value. The dimension of the induced module is the number of conjugates of `g` times the dimension
of `V`. -/
theorem finrank_inducedModule_eq : Module.finrank k (inducedModule g V hω).carrier =
    Nat.card (conjugatesOf g) * Module.finrank k V.V :=
  finrank_inducedModule hω g V

/-- Property. The module induced from an irreducible projective representation is simple. -/
theorem simple_inducedModule_of_simple (hV : Simple V) : Simple (inducedModule g V hω) :=
  simple_inducedModule

end General

section Semion

/-- The signs in the complex numbers. -/
noncomputable def signUnits : ℤˣ →* ℂˣ :=
  Units.map (Int.castRingHom ℂ : ℤ →* ℂ)

/-- The sign of a triple in the group of order two: `-1` at the triple of generators. -/
def sign (t : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) : ℤˣ :=
  if t = (ofAdd 1, ofAdd 1, ofAdd 1) then -1 else 1

/-- The nontrivial 3-cocycle of the group of order two, with the value `-1` at the generators. -/
noncomputable def orderTwo
    (t : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) : ℂˣ :=
  signUnits (sign t)

theorem orderTwo_isNormalized : IsNormalizedMulCocycle₃ fun a b c => orderTwo (a, b, c) := by
  have h₁ : ∀ a b c d : Multiplicative (ZMod 2), sign (a * b, c, d) * sign (a, b, c * d) =
      sign (a, b, c) * sign (a, b * c, d) * sign (b, c, d) := by
    decide
  have h₂ : ∀ a b : Multiplicative (ZMod 2), sign (a, 1, b) = 1 := by
    decide
  constructor
  · intro a b c d
    simpa only [orderTwo, map_mul] using congrArg signUnits (h₁ a b c d)
  · intro a b
    simpa only [orderTwo, map_one] using congrArg signUnits (h₂ a b)

/-- The scalars `1` and `i` of the two elements of the group of order two. -/
noncomputable def semionScalar (x : Multiplicative (ZMod 2)) : ℂˣ :=
  if x = 1 then 1 else Units.mk0 Complex.I Complex.I_ne_zero

theorem semionScalar_mul (x y : Subgroup.centralizer {(ofAdd 1 : Multiplicative (ZMod 2))}) :
    semionScalar x * semionScalar y =
      stabilizerCocycle orderTwo (ofAdd 1) x y * semionScalar (x * y) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  have h (x : Multiplicative (ZMod 2)) : x = 1 ∨ x = ofAdd 1 := by
    revert x
    decide
  have h1 : signUnits (-1) = -1 := by ext; simp [signUnits]
  have h2 : (1 : Multiplicative (ZMod 2)) ≠ ofAdd 1 := by decide
  have h3 : ofAdd (1 : ZMod 2) * ofAdd 1 = 1 := by decide
  ext
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;>
    simp [semionScalar, stabilizerCocycle, orderTwo, sign, h1, h2, h2.symm, h3]

/-- The projective representation of dimension one of the group of order two in which the generator
acts as `i`. -/
noncomputable def semionRep : TwistedFDRep.Obj.{0, 0, 0} ℂ
    (Subgroup.centralizer {(ofAdd 1 : Multiplicative (ZMod 2))})
    (stabilizerCocycle orderTwo (ofAdd 1)) :=
  lineRep (fun x => semionScalar x) semionScalar_mul

/-- Value. The semion has dimension one. -/
theorem finrank_semion :
    Module.finrank ℂ (inducedModule (ofAdd 1) semionRep orderTwo_isNormalized).carrier = 1 := by
  have h : conjugatesOf (ofAdd 1 : Multiplicative (ZMod 2)) = {ofAdd 1} :=
    Set.ext fun x => isConj_iff_eq.trans eq_comm
  rw [finrank_inducedModule, h, Nat.card_unique, one_mul]
  exact Module.finrank_self ℂ

/-- Value. On the semion `e (s, s)` acts as `i`, for the generator `s`. -/
theorem op_semion (f : inducedModule (ofAdd 1) semionRep orderTwo_isNormalized) :
    (inducedModule (ofAdd 1) semionRep orderTwo_isNormalized).op (ofAdd 1) (ofAdd 1) f =
      Complex.I • f := by
  refine Subtype.ext (funext fun x => ?_)
  have h := ρ_apply f ⟨ofAdd 1, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩ x
  rw [theta_self_comm, mul_comm x⁻¹, inv_mul_cancel_right, mul_comm _ x] at h
  rw [op_inducedModule_apply, if_pos (by rw [mul_comm x, mul_inv_cancel_right]), ← h]
  rfl

end Semion

end InducedModuleSanity

end Published.TwistedDouble

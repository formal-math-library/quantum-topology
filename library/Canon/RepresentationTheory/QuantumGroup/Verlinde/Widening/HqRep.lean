import Canon.RepresentationTheory.QuantumGroup.Verlinde
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

namespace QuantumGroup.HqRepWidening

open CategoryTheory

/-- `7` is prime, so that `ZMod 7` is a field.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered.
Catalogue: rt-def-indecomposable-objects-v-m1-m2-c-q. -/
instance factPrimeSeven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- `q = 2` in `(ZMod 7)ˣ`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered.
Catalogue: rt-def-indecomposable-objects-v-m1-m2-c-q. -/
def qTwo : (ZMod 7)ˣ := Units.mk0 2 (by decide)

/-- The object `V_{1,0}` of `C_q` over `ZMod 7` with `q = 2`: `(ZMod 7)²` with `g = diag(1, 2)`,
`E e₀ = e₁`, `E e₁ = 0`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered.
Catalogue: rt-def-indecomposable-objects-v-m1-m2-c-q. -/
def vOneZero : HqRep (ZMod 7) qTwo :=
  HqRep.jordanBlock qTwo 1 0 zero_le_one

/-- The named instance is not degenerate: `V_{1,0}` over `ZMod 7` is two-dimensional, `E` acts on
it by a nonzero map, and its identity morphism in `C_q` is not the zero morphism.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered.
Catalogue: rt-def-indecomposable-objects-v-m1-m2-c-q. -/
theorem vOneZero_nondegenerate :
    Module.finrank (ZMod 7) vOneZero.V = 2 ∧ vOneZero.E ≠ 0 ∧ (𝟙 vOneZero : vOneZero ⟶ _) ≠ 0 := by
  let x : vOneZero.V := fun i => if (i : ℕ) = 0 then (1 : ZMod 7) else 0
  have hE : vOneZero.E x ⟨1, by decide⟩ = 1 := by
    show (if 0 < 1 then (if (0 : ℕ) = 0 then (1 : ZMod 7) else 0) else 0) = 1
    simp
  refine ⟨Module.finrank_fin_fun (ZMod 7), fun h0 => ?_, fun h0 => ?_⟩
  · have h1 := congrFun (LinearMap.congr_fun h0 x) ⟨1, by decide⟩
    exact one_ne_zero (hE.symm.trans h1)
  · have h1 := congrFun (LinearMap.congr_fun (congrArg Subtype.val h0) x) ⟨0, by decide⟩
    exact one_ne_zero h1

/-- `ZMod 7` is not of characteristic `0` (`7 = 0` in it); the assumption on the ground field fails
at this instance.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered.
Catalogue: rt-def-indecomposable-objects-v-m1-m2-c-q. -/
theorem not_charZero_zmod_seven : ¬ CharZero (ZMod 7) := fun h => by
  have h7 : ((7 : ℕ) : ZMod 7) = ((0 : ℕ) : ZMod 7) := by decide
  exact absurd (h.cast_injective h7) (by norm_num)

end QuantumGroup.HqRepWidening

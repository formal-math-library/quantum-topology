/-
Tests of the action of the even part of a Lie superalgebra on the homogeneous parts.
-/
import Canon.Lemmas.LieSuper.Duflo.Gl11
import Canon.Lemmas.LieSuper.Kac.Defs
import Canon.Published2.LieSuper.PartAction

/-!
# Tests of the action of the even part

The action is a representation, the bracket of two odd elements is equivariant for it, and in
`gl(1|1)` the even element `N` acts on the odd part with the eigenvalues `1` and `-1`.
-/

namespace Published2.LieSuper.PartActionSanity

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- **Value.** An even element acts by the bracket. -/
theorem coe_partAction (g : LieSuperalgebraB R L) (i : ZMod 2) (x : g.part 0) (y : g.part i) :
    (partAction g i x y : L) = g.bracket x y :=
  rfl

/-- **Property.** The action is a representation: `[x, x']` acts as the commutator of the actions of
`x` and `x'`. -/
theorem partAction_bracket {K : Type*} [Field K] [Module K L] (g : LieSuperalgebraB K L) (i : ZMod 2)
    (x x' : g.part 0) :
    partAction g i (partAction g 0 x x') =
      partAction g i x * partAction g i x' - partAction g i x' * partAction g i x :=
  LinearMap.ext fun y => Subtype.ext
    (eq_sub_of_add_eq (g.bracket_bracket_of_mem_part_zero x.2 x' y).symm)

/-- **Property.** The bracket of two odd elements is equivariant: `[x, [y, z]]` is the sum of
`[[x, y], z]` and `[y, [x, z]]`. -/
theorem bracket_partAction {K : Type*} [Field K] [Module K L] (g : LieSuperalgebraB K L)
    (x : g.part 0) (y z : g.part 1) :
    g.bracket x (g.bracket y z) =
      g.bracket (partAction g 1 x y) z + g.bracket y (partAction g 1 x z) :=
  g.bracket_bracket_of_mem_part_zero x.2 y z

/-- **Example.** In `gl(1|1)` the element `N` multiplies `ψ⁺` by `1` and `ψ⁻` by `-1`. -/
theorem partAction_gl11 :
    let g := _root_.LieSuper.Duflo.gl11 ℚ
    let N : g.part 0 := ⟨![0, 1, 0, 0], _root_.LieSuper.Duflo.mem_gl11_part_zero.2 ⟨rfl, rfl⟩⟩
    let ψ : g.part 1 := ⟨![0, 0, 1, 0], _root_.LieSuper.Duflo.mem_gl11_part_one.2 ⟨rfl, rfl⟩⟩
    let ψ' : g.part 1 := ⟨![0, 0, 0, 1], _root_.LieSuper.Duflo.mem_gl11_part_one.2 ⟨rfl, rfl⟩⟩
    partAction g 1 N ψ = ψ ∧ partAction g 1 N ψ' = -ψ' := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩ <;>
    refine (_root_.LieSuper.Duflo.gl11_bracket_apply _ _).trans ?_ <;> ext i <;> fin_cases i <;> simp

end Published2.LieSuper.PartActionSanity

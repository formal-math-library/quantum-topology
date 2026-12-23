import Canon.Published3.Seifert.RelatorBlock
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Tests for the blocks of the long relator

* The long relator is the product of its blocks.
* The letters of the blocks, which form reduced words; for the torus the relator is one block.
* The signs of the generators multiply to `1` along every block.
-/

namespace Published3.Seifert.RelatorBlockTests

open FreeGroup (of)

variable {g r : ℕ}

/-- The long relator is the product of the blocks of the cone points and of the surface. -/
theorem orbifoldWord_eq_prod (orientable : Bool) : orbifoldWord g r orientable =
    (List.ofFn fun i => relatorBlock orientable (.inl i)).prod *
      (List.ofFn fun j => relatorBlock orientable (.inr j)).prod := by
  cases orientable <;> simp [orbifoldWord, relatorBlock, pow_two]

/-- The block of a cone point is one letter. -/
theorem relatorBlock_inl (orientable : Bool) (i : Fin r) :
    relatorBlock (g := g) orientable (.inl i) = FreeGroup.mk [(.a i, true)] := by
  cases orientable <;> rfl

/-- The block of a handle has the letters `u, v, u⁻¹, v⁻¹`. -/
theorem relatorBlock_handle (j : Fin g) : relatorBlock (r := r) true (.inr j) =
    FreeGroup.mk [(.u j, true), (.v j, true), (.u j, false), (.v j, false)] :=
  rfl

/-- The block of a crosscap has the letters `v, v`. -/
theorem relatorBlock_crosscap (j : Fin g) : relatorBlock (r := r) false (.inr j) =
    FreeGroup.mk [(.v j, true), (.v j, true)] :=
  rfl

/-- No block is trivial. -/
theorem relatorBlock_ne_one (orientable : Bool) (x : Fin r ⊕ Fin g) :
    relatorBlock orientable x ≠ 1 := by
  intro h
  -- permutations of three things: a swap for `a` and `u`, a rotation for `v`
  let f : Generator g r orientable → Equiv.Perm (Fin 3) := fun y =>
    match y with
    | .a _ => Equiv.swap 0 1
    | .u _ => Equiv.swap 0 1
    | .v _ => finRotate 3
  have h1 := congrArg (FreeGroup.lift f) h
  cases orientable <;> cases x <;>
    simp only [relatorBlock, map_mul, map_inv, map_one, FreeGroup.lift_apply_of, f] at h1 <;>
    exact absurd h1 (by decide)

/-- Along every block the signs of the generators multiply to `1`. -/
theorem lift_sign_relatorBlock (orientable : Bool) (x : Fin r ⊕ Fin g) :
    FreeGroup.lift Generator.sign (relatorBlock orientable x) = 1 := by
  cases orientable <;> cases x <;> simp [relatorBlock, Generator.sign]

/-- The torus has one block, which is its relator. -/
theorem torus : orbifoldWord 1 0 true = relatorBlock true (.inr 0) := by
  simp [orbifoldWord_eq_prod]

end Published3.Seifert.RelatorBlockTests

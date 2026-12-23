/-
Prym representations of automorphisms of groups.
-/
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.RepresentationTheory.Basic

/-!
# Prym representations

A character `χ` of the fundamental group `G` of a surface, with values in the units of a ring `R`,
gives a covering with the fundamental group `χ.ker`.  The automorphisms of `G` that preserve `χ`
lift to this covering and act on its first cohomology.  For a sign character the covering is double,
and the classes that the exchange of the two sheets multiplies by `-1` are the lattice of the Prym
variety.

## Main definitions

* `Published2.Prym.stabilizer χ`: the automorphisms that preserve the character `χ`.
* `Published2.Prym.isotypicPart χ`: the classes on which the covering group acts by `χ`.
* `Published2.Prym.representation χ`: the action on these classes.
-/

namespace Published2.Prym

variable {G R : Type*} [Group G] [CommRing R]

/-- The automorphisms of the group `G` that preserve the character `χ`.

See more: standard textbooks -/
def stabilizer (χ : G →* Rˣ) : Subgroup (MulAut G) where
  carrier := {φ | ∀ x, χ (φ x) = χ x}
  one_mem' _ := rfl
  mul_mem' h h' x := (h _).trans (h' x)
  inv_mem' {φ} h x := by rw [← h (φ⁻¹ x), MulAut.apply_inv_self]

/-- An element of the stabilizer preserves the character. -/
theorem apply_eq {χ : G →* Rˣ} (φ : stabilizer χ) (x : G) : χ (φ.1 x) = χ x := φ.2 x

/-- The *`χ`-isotypic part* of the first cohomology with coefficients in `R` of the covering with
the fundamental group `χ.ker`: the homomorphisms `f` from this group to `R` that are multiplied by
`χ t` when their argument is conjugated by `t`.

See more: standard textbooks
Convention: the covering transformation of `t` acts on cohomology by pull-back, that is by `f ↦ (x ↦ f (t * x * t⁻¹))`; for the inverse action these classes are the part of `χ⁻¹`. -/
def isotypicPart (χ : G →* Rˣ) : Submodule R (Additive χ.ker →+ R) where
  carrier := {f | ∀ (t : G) (x : χ.ker),
    f (.ofMul (MulAut.conjNormal t x)) = χ t * f (.ofMul x)}
  add_mem' h h' t x := by simp [h t x, h' t x, mul_add]
  zero_mem' := by simp
  smul_mem' r f h t x := by simp [h t x, mul_left_comm]

/-- The lift of an automorphism that preserves `χ` to the covering: its restriction to `χ.ker`. -/
def lift {χ : G →* Rˣ} (φ : stabilizer χ) : χ.ker →* χ.ker :=
  (φ.1.toMonoidHom.comp χ.ker.subtype).codRestrict χ.ker fun x => (apply_eq φ x).trans x.2

/-- The **Prym representation** of the character `χ`: the automorphisms that preserve `χ` act on the
`χ`-isotypic part of the first cohomology of the covering.  The automorphism `φ` sends the class `f`
to `f ∘ φ⁻¹`.

See more: standard textbooks -/
def representation (χ : G →* Rˣ) : Representation R (stabilizer χ) (isotypicPart χ) where
  toFun φ :=
    { toFun f := ⟨f.1.comp (lift φ⁻¹).toAdditive, fun t x => by
        have h : lift φ⁻¹ (MulAut.conjNormal t x) = MulAut.conjNormal (φ⁻¹.1 t) (lift φ⁻¹ x) :=
          Subtype.ext (by simp [lift])
        exact (congrArg (fun y => f.1 (.ofMul y)) h).trans <| (f.2 _ _).trans <|
          congrArg (fun u : Rˣ => u.1 * f.1 (.ofMul (lift φ⁻¹ x))) (apply_eq φ⁻¹ t)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := rfl
  map_mul' φ ψ := by
    ext f x
    exact congrArg (fun y => f.1 (.ofMul y)) (Subtype.ext (by simp [lift]))

end Published2.Prym

import Canon.RepresentationTheory.RegularAlgebra
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for the regular algebra of a group

The action, unit and product of `Rep.regularAlgebra`, its dimension for a finite group, its
invariants, and the translate of a delta function.
-/

namespace Rep.RegularAlgebraTests

open CategoryTheory MonoidalCategory MonObj
attribute [local instance] Rep.regularAlgebraMonObj

universe u

variable (k : Type u) [CommRing k] (G : Type u) [Group G]

/-- The group acts by left translation of the argument: `(g • f) x = f (g⁻¹ x)`. -/
theorem regularAlgebra_ρ_apply (g x : G) (f : G → k) :
    (regularAlgebra k G).X.ρ g f x = f (g⁻¹ * x) :=
  rfl

/-- The unit `k → Fun(G)` sends `c` to the constant function `c`; in particular `1 ↦ 1`. -/
theorem regularAlgebra_one_apply (c : k) (x : G) :
    (η[(regularAlgebra k G).X]).hom c x = c := by
  change (Algebra.linearMap k (G → k)) c x = c
  simp

/-- The product `Fun(G) ⊗ Fun(G) → Fun(G)` is the pointwise product of functions. -/
theorem regularAlgebra_mul_apply (f f' : G → k) (x : G) :
    (μ[(regularAlgebra k G).X]).hom (f ⊗ₜ[k] f') x = f x * f' x := by
  change (LinearMap.mul' k (G → k)) (f ⊗ₜ[k] f') x = f x * f' x
  simp

/-- The regular algebra is commutative. -/
theorem regularAlgebra_mul_comm (f f' : G → k) :
    (μ[(regularAlgebra k G).X]).hom (f ⊗ₜ[k] f') = (μ[(regularAlgebra k G).X]).hom (f' ⊗ₜ[k] f) := by
  funext x
  rw [regularAlgebra_mul_apply, regularAlgebra_mul_apply, mul_comm]

/-- Translating the delta function at `x` by `g` gives the delta function at `g x`. -/
theorem regularAlgebra_ρ_single [DecidableEq G] (g x : G) :
    (regularAlgebra k G).X.ρ g (Pi.single x 1) = Pi.single (g * x) 1 := by
  funext t
  rw [regularAlgebra_ρ_apply, Pi.single_apply, Pi.single_apply]
  exact if_congr inv_mul_eq_iff_eq_mul rfl rfl

/-- The invariant functions are the constants: `G` permutes its own points transitively. -/
theorem regularAlgebra_invariant_iff (f : G → k) :
    (∀ g, (regularAlgebra k G).X.ρ g f = f) ↔ ∃ c : k, f = fun _ => c := by
  refine ⟨fun h => ⟨f 1, funext fun x => ?_⟩, ?_⟩
  · have hx := congrFun (h x⁻¹) 1
    rw [regularAlgebra_ρ_apply, inv_inv, _root_.mul_one] at hx
    exact hx
  · rintro ⟨c, rfl⟩ g
    rfl

/-- For a finite group over a field the regular algebra is finite-dimensional, of dimension the
order of the group: it is an algebra in the category of finite-dimensional representations. -/
theorem finrank_regularAlgebra (F : Type u) [Field F] [Finite G] :
    Module.Finite F (regularAlgebra F G).X.V ∧
      Module.finrank F (regularAlgebra F G).X.V = Nat.card G := by
  have : Fintype G := Fintype.ofFinite G
  refine ⟨inferInstanceAs (Module.Finite F (G → F)), ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact Module.finrank_fintype_fun_eq_card F

/-- For the trivial group the regular algebra is the ground ring: evaluation at the point is
injective. -/
theorem regularAlgebra_punit_injective :
    Function.Injective fun f : (regularAlgebra k PUnit.{u + 1}).X.V => f PUnit.unit :=
  fun _ _ h => funext fun _ => h

/-- The delta function at the identity is not invariant under a non-trivial group element, over
a non-trivial ring: the action is not trivial. -/
theorem regularAlgebra_ρ_single_ne [Nontrivial k] [DecidableEq G] {g : G} (hg : g ≠ 1) :
    (regularAlgebra k G).X.ρ g (Pi.single 1 1) ≠ Pi.single 1 1 := by
  rw [regularAlgebra_ρ_single, _root_.mul_one]
  intro h
  have h1 := congrFun h 1
  rw [Pi.single_apply, Pi.single_apply, if_neg hg.symm, if_pos rfl] at h1
  exact zero_ne_one h1

end Rep.RegularAlgebraTests

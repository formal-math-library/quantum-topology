/-
The Lie algebra of a Poisson structure at a zero.
-/
import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.RingTheory.Ideal.Cotangent

/-!
# The cotangent Lie algebra of a Poisson structure at a zero

Where a Poisson structure vanishes, its linear part makes the cotangent space a Lie algebra.

## Main definitions

* `Published3.CotangentLieAlgebra P ε h`: the cotangent space at the point `ε` with this bracket.
* `Published3.CotangentLieAlgebra.mk`: the differential of a function that vanishes at `ε`.
-/

noncomputable section

namespace Published3

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- The **cotangent Lie algebra** of the Poisson scheme `Spec A` over `k` at a point `ε` where the
Poisson structure vanishes: the cotangent space `𝔪/𝔪²`, `𝔪 = ker ε`, with the bracket
`[df, dg] = d{f, g}`.  At the unit of a Poisson algebraic group it is the dual Lie algebra.

See more: standard textbooks -/
@[nolint unusedArguments]
def CotangentLieAlgebra (P : PoissonAlgebra k A) (ε : A →ₐ[k] k)
    (_h : ∀ f g, ε (P.bracket f g) = 0) : Type _ :=
  (RingHom.ker ε).Cotangent

namespace CotangentLieAlgebra

variable (P : PoissonAlgebra k A) (ε : A →ₐ[k] k) (h : ∀ f g, ε (P.bracket f g) = 0)

instance : AddCommGroup (CotangentLieAlgebra P ε h) :=
  inferInstanceAs (AddCommGroup (RingHom.ker ε).Cotangent)

instance : Module k (CotangentLieAlgebra P ε h) :=
  inferInstanceAs (Module k (RingHom.ker ε).Cotangent)

/-- The differential at the point `ε` of a function that vanishes there. -/
def mk : RingHom.ker ε →ₗ[k] CotangentLieAlgebra P ε h :=
  (RingHom.ker ε).toCotangent.restrictScalars k

/-- The differential of the bracket of two functions that vanish at the point. -/
def functionBracket : RingHom.ker ε →ₗ[k] RingHom.ker ε →ₗ[k] CotangentLieAlgebra P ε h :=
  LinearMap.mk₂ k (fun f g => mk P ε h ⟨P.bracket f g, h f g⟩)
    (fun f f' g => (congrArg _ (Subtype.ext (by simp))).trans (map_add (mk P ε h) _ _))
    (fun c f g => (congrArg _ (Subtype.ext (by simp))).trans (map_smul (mk P ε h) c _))
    (fun f g g' => (congrArg _ (Subtype.ext (by simp))).trans (map_add (mk P ε h) _ _))
    (fun c f g => (congrArg _ (Subtype.ext (by simp))).trans (map_smul (mk P ε h) c _))

theorem functionBracket_self (f : RingHom.ker ε) : functionBracket P ε h f f = 0 :=
  (congrArg (mk P ε h) (Subtype.ext (P.bracket_self f))).trans (map_zero _)

theorem functionBracket_mul_right (f g g' : RingHom.ker ε) :
    functionBracket P ε h f (g * g') = 0 := by
  refine (Ideal.toCotangent_eq_zero _ _).2 ?_
  change P.bracket f (g * g') ∈ _
  rw [P.leibniz, pow_two]
  exact add_mem (Ideal.mul_mem_mul (h f g) g'.2) (Ideal.mul_mem_mul g.2 (h f g'))

theorem functionBracket_mul_left (f f' g : RingHom.ker ε) :
    functionBracket P ε h (f * f') g = 0 := by
  have h1 := functionBracket_self P ε h (f * f' + g)
  rwa [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, functionBracket_self,
    functionBracket_self, functionBracket_mul_right, zero_add, zero_add, add_zero] at h1

/-- The bracket of the cotangent space as a bilinear map. -/
def bracket : CotangentLieAlgebra P ε h →ₗ[k] CotangentLieAlgebra P ε h →ₗ[k]
    CotangentLieAlgebra P ε h :=
  Ideal.Cotangent.lift
    (Ideal.Cotangent.lift (functionBracket P ε h).flip fun g g' =>
      LinearMap.ext fun f => functionBracket_mul_right P ε h f g g').flip
    fun f f' => LinearMap.ext fun v => by
      obtain ⟨g, rfl⟩ := Ideal.toCotangent_surjective _ v
      exact functionBracket_mul_left P ε h f f' g

instance : LieRing (CotangentLieAlgebra P ε h) where
  bracket u v := bracket P ε h u v
  add_lie u u' v := by simp
  lie_add u v v' := by simp
  lie_self u := by
    obtain ⟨f, rfl⟩ := Ideal.toCotangent_surjective _ u
    exact functionBracket_self P ε h f
  leibniz_lie u v w := by
    obtain ⟨f, rfl⟩ := Ideal.toCotangent_surjective _ u
    obtain ⟨f', rfl⟩ := Ideal.toCotangent_surjective _ v
    obtain ⟨g, rfl⟩ := Ideal.toCotangent_surjective _ w
    exact (congrArg (mk P ε h) (Subtype.ext (P.jacobi f f' g))).trans (map_add (mk P ε h) _ _)

instance : LieAlgebra k (CotangentLieAlgebra P ε h) where
  lie_smul c u v := map_smul (bracket P ε h u) c v

end CotangentLieAlgebra

end Published3

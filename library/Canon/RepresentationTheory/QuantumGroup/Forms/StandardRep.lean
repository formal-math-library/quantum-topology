/-
The standard two-dimensional representation of the quantum group of `sl₂`.
-/
import Canon.RepresentationTheory.QuantumGroup.Forms.UqAt
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The standard representation of `U_q(sl₂)`

For a unit `q` of a commutative ring `k`, the algebra `QuantumGroup.Uqsl2 q` acts on `k²`: in the
basis `v₀ = (1, 0)`, `v₁ = (0, 1)` the generator `K` is diagonal with entries `q`, `q⁻¹`, and
`E`, `F` are the two elementary nilpotent matrices.

## Main definitions

* `QuantumGroup.Uqsl2.standardMatrix`: the matrices of `E`, `F`, `K`, `K⁻¹`.
* `QuantumGroup.Uqsl2.standardRep`: the representation, an algebra map into the endomorphisms
  of `Fin 2 → k`.

The values on the basis, the irreducibility over a field and the value of the Casimir element
are proved in `Canon.RepresentationTheory.QuantumGroup.Forms.StandardRep.Sanity`.
-/

noncomputable section

universe u

namespace QuantumGroup

namespace Uqsl2

variable {k : Type u} [CommRing k] (q : kˣ)

/-- The matrices by which the generators of `U_q(sl₂)` act on `k²` in the basis `v₀`, `v₁`:
`E` has the single entry `1` in row `0`, column `1`, `F` the single entry `1` in row `1`,
column `0`, and `K`, `K⁻¹` are diagonal with entries `q, q⁻¹` and `q⁻¹, q`. -/
def standardMatrix : Gen Unit → Matrix (Fin 2) (Fin 2) k
  | .E _ => !![0, 1; 0, 0]
  | .F _ => !![0, 0; 1, 0]
  | .K _ => !![(q : k), 0; 0, ((q⁻¹ : kˣ) : k)]
  | .Kinv _ => !![((q⁻¹ : kˣ) : k), 0; 0, (q : k)]

/-- The standard two-dimensional representation `V` of `U_q(sl₂)`: the algebra map from
`U_q(sl₂)` to the endomorphisms of `k²` under which, for the basis `v₀ = (1, 0)`, `v₁ = (0, 1)`,
`K v₀ = q v₀`, `K v₁ = q⁻¹ v₁`, `E v₀ = 0`, `E v₁ = v₀`, `F v₀ = v₁` and `F v₁ = 0`.

See more: khovanov-functor-valued-tangles p.2
See more: gjs-finiteness-skein-modules p.17
Convention: `V` is the space `Fin 2 → k` of columns with `v₀ = ![1, 0]` and `v₁ = ![0, 1]`, and the module structure is given as the algebra map to its endomorphisms; `k` may be any commutative ring and `q` any unit of it, the field with `q` not a root of unity being a special case. -/
def standardRep : Uqsl2 q →ₐ[k] Module.End k (Fin 2 → k) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) k ≃ₐ[k] _).toAlgHom.comp <|
    RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (standardMatrix q), by
      have h1 : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := q.mul_inv
      have h2 : ((q⁻¹ : kˣ) : k) * (q : k) = 1 := q.inv_mul
      intro x y h
      cases h with
      | K_Kinv i => simp [standardMatrix, Matrix.one_fin_two, h1]
      | Kinv_K i => simp [standardMatrix, Matrix.one_fin_two, h2]
      | K_K i j => simp [standardMatrix]
      | K_E i j =>
        simp [standardMatrix, Matrix.smul_of]
        linear_combination (-(q : k)) * h1
      | K_F i j =>
        simp [standardMatrix, Matrix.smul_of]
        linear_combination (-((q⁻¹ : kˣ) : k)) * h2
      | E_F i => simp [standardMatrix, Matrix.smul_of]
      | E_F_ne i j h => exact absurd (Subsingleton.elim i j) h
      | serre_E i j h => exact absurd (Subsingleton.elim i j) h
      | serre_F i j h => exact absurd (Subsingleton.elim i j) h⟩

end Uqsl2

end QuantumGroup

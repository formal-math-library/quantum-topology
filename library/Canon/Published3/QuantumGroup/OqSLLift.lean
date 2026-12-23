/-
Algebra homomorphisms from the quantum coordinate ring of SL(n).
-/
import Canon.Published3.QuantumGroup.SLPoint
import Canon.QuantumGroup.OqSL
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Algebra homomorphisms from the quantum coordinate ring of `SL(n)`

The algebra homomorphisms from the quantum coordinate ring `O_q(SL_n)` to an algebra `B` are the
points of the quantum group `SL_q(n)` over `B`.

## Main definitions

* `Published3.OqSL.lift q n B`: the bijection between the points and the homomorphisms.
* `Published3.OqSL.restrictCentre q n`: the restriction of functions to the centre of `SL_q(n)`.
-/

universe u v

namespace Published3

open QuantumGroup

variable {R : Type u} [CommRing R] (q : Rˣ) (n : ℕ) (B : Type v) [Ring B] [Algebra R B]

/-- The **universal property of the quantum coordinate ring** `O_q(SL_n)`: a point `X` of the
quantum group `SL_q(n)` over an algebra `B` gives the algebra homomorphism `O_q(SL_n) → B` that
sends the generator `x i j` to the entry `X i j`.  This is a bijection between the points over `B`
and the algebra homomorphisms; its inverse sends a homomorphism to the matrix of the images of the
generators.

Original citation: Klimyk, Schmüdgen, Quantum Groups and Their Representations.
See more: standard notion (Lê and Sikora, Stated SL(n)-skein modules and algebras, arXiv:2201.00045, §2.5;
Baker, Notes on Hopf algebras over fields) -/
def OqSL.lift :
    {X : Fin n → Fin n → B // IsQuantumSLPoint q X} ≃ ((OqSL R q n).1 →ₐ[R] B) where
  toFun X := QuantumGroup.OqSL.lift X.1 (rel_iff.2 ⟨X.2.isQMatrix, X.2.qdet_eq_one⟩)
  invFun f := ⟨fun i j => f (OqSL.x i j), OqSL.isQMatrix_x.map f,
    (map_qdet f q _).symm.trans ((congrArg f OqSL.qdet_x).trans (map_one f))⟩
  left_inv _ := Subtype.ext <| funext₂ fun i j => OqSL.lift_x _ _ i j
  right_inv _ := OqSL.hom_ext fun i j => OqSL.lift_x _ _ i j

/-- The **restriction to the centre** of the quantum group `SL_q(n)`: the algebra homomorphism from
`O_q(SL_n)` to the group algebra of `ℤ/n` that sends the generator `x i j` to the generator of the
group if `i = j` and to `0` otherwise.  The group algebra of `ℤ/n` is the coordinate ring of the
group of `n`-th roots of unity, which are the scalar matrices in `SL_q(n)`.

Original citation: Parshall, Wang, Quantum linear groups.
See more: standard notion (Jaramillo, Quantized coordinate rings of the unipotent radicals of the standard
Borel subgroups in SL_{n+1}, arXiv:1310.7539, Sections 1 and 3.2) -/
noncomputable def OqSL.restrictCentre : (OqSL R q n).1 →ₐ[R] AddMonoidAlgebra R (ZMod n) :=
  OqSL.lift q n _ ⟨fun i j => if i = j then .single 1 1 else 0,
    isQMatrix_diagonal q _ fun _ _ => rfl,
    (qdet_diagonal q _).trans <| by
      rw [List.ofFn_const, List.prod_replicate, AddMonoidAlgebra.single_pow, one_pow, nsmul_one,
        ZMod.natCast_self]
      rfl⟩

end Published3

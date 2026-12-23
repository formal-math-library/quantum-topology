import Canon.Published.QuantumGroup.DefiningRelations
import Canon.Lemmas.QuantumGroup.Presentation

/-!
# The universal property of a quantum group

The quantum group `U_q(𝔤)` is presented by generators `E i`, `F i`, `K μ` and the Drinfeld–Jimbo
relations. Elements `e i`, `f i`, `t μ` of an algebra which satisfy the same relations are
therefore the images of the generators under exactly one algebra homomorphism.

## Main definitions

* `Published.QuantumGroup.homEquiv`: homomorphisms from `U_q(𝔤)` to an algebra correspond to
  the families of its elements which satisfy the relations.
-/

namespace Published.QuantumGroup

open _root_.QuantumGroup

variable {k : Type*} [Field k] {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  {B : Type*} [Ring B] [Algebra k B]

/-- The universal property of the quantum group `U_q(𝔤)`: an algebra homomorphism from `U_q(𝔤)`
to a `k`-algebra `B` is the same as elements `e i`, `f i` and `t μ` of `B` which satisfy the
defining relations. The elements are the images of the generators `E i`, `F i` and `K μ`.

See more: khovanov-lauda-iii p.7
See more: egno-tensor-categories p.120 -/
noncomputable def homEquiv (q : kˣ) (R : LatticeDatum C Λ) : (Uq k q R →ₐ[k] B) ≃
    {x : (I → B) × (I → B) × (Λ → B) // SatisfiesRelations q R x.1 x.2.1 x.2.2} where
  toFun φ := ⟨(fun i => φ (Uq.E k q R i), fun i => φ (Uq.F k q R i), fun μ => φ (Uq.K k q R μ)),
    { torus_zero := by simp
      torus_add := fun μ ν => by simp [← map_mul, Uq.K_mul_K]
      torus_mul_e := fun μ i => by simp [← map_mul, ← map_smul, Uq.K_mul_E]
      torus_mul_f := fun μ i => by simp [← map_mul, ← map_smul, Uq.K_mul_F]
      commutator := fun i => by simp only [← map_mul, ← map_sub, ← map_smul, Uq.E_mul_F_sub]
      commute := fun i j h => by simp only [← map_mul, Uq.E_mul_F_comm h]
      serre_e := fun i j h => by simp only [← map_qSerre, Uq.qSerre_E h, map_zero]
      serre_f := fun i j h => by simp only [← map_qSerre, Uq.qSerre_F h, map_zero] }⟩
  invFun x := Uq.lift x.1.1 x.1.2.1 x.1.2.2 x.2.torus_zero x.2.torus_add x.2.torus_mul_e
    x.2.torus_mul_f x.2.commutator x.2.commute x.2.serre_e x.2.serre_f
  left_inv φ := Uq.hom_ext (by simp) (by simp) (by simp)
  right_inv x := by ext <;> simp

end Published.QuantumGroup

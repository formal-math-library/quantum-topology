/-
The universal property of the algebra presented by the quantum Serre relations.
-/
import Canon.Export.QuantumGroup.SerreHalf
import Canon.Lemmas.QuantumGroup.Presentation

/-!
# The universal property of the negative half

An algebra map out of the algebra presented by the quantum Serre relations is the same thing as a
family of elements that satisfies these relations.

## Main definition

* `Published3.SerreHalf.lift`: the bijection between the two.
-/

noncomputable section

namespace Published3.SerreHalf

open QuantumGroup

variable {I : Type*} (C : CartanDatum I) {B : Type*} [Ring B] [Algebra (RatFunc ℚ) B]

/-- The universal property of the negative half of the quantum group of a Cartan datum `C`: a
family `g` of elements of a `ℚ(q)`-algebra `B`, one for each index, that satisfies the quantum
Serre relations `∑_l (-1)^l [1 - a i j choose l]_(q_i) g_i^(1 - a i j - l) g_j g_i^l = 0` for
`i ≠ j`, with `q_i = q ^ d i`, is sent to the algebra map from the negative half to `B` with
`θ_i ↦ g i`.  This is a bijection onto all algebra maps to `B`; its inverse sends an algebra map to
the images of the `θ_i`.

See more: khovanov-lauda-iii p.7 -/
def lift :
    {g : I → B // ∀ i j, i ≠ j →
      qSerre (RatFunc ℚ) (genericParameter ℚ ^ C.d i) (C.serreExp i j) (g i) (g j) = 0} ≃
      (Export.SerreHalf C →ₐ[RatFunc ℚ] B) where
  toFun g := RingQuot.liftAlgHom (RatFunc ℚ)
    ⟨FreeAlgebra.lift (RatFunc ℚ) g.1, fun x y ⟨i, j, hij, hx, hy⟩ => by
      rw [hx, hy, map_qSerre, map_zero, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      exact g.2 i j hij⟩
  invFun f := ⟨fun i => f (Export.SerreHalf.theta C i), fun i j hij => by
    rw [← map_qSerre]
    exact (congrArg f (Uq.qSerre_serreGen hij)).trans (map_zero f)⟩
  left_inv g := Subtype.ext <| funext fun i =>
    (RingQuot.liftAlgHom_mkAlgHom_apply (RatFunc ℚ) _ _ _).trans (FreeAlgebra.lift_ι_apply g.1 i)
  right_inv f := RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <| funext fun i =>
    (RingQuot.liftAlgHom_mkAlgHom_apply (RatFunc ℚ) _ _ _).trans (FreeAlgebra.lift_ι_apply _ i)

end Published3.SerreHalf

end

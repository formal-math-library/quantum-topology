import Canon.AlgebraicGeometry.RanSpace.FactorizationAlgebra
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RepresentationTheory.Coinduced

open CategoryTheory MonoidalCategory Polynomial

namespace RT.Witnesses.AlgebraicGeometry.RanSpace.FactorizationAlgebra

/-- The factorization envelope `Fact(O(𝔸¹))` of the constant family `ℚ[t]` over the `ℚ`-points of
the line: `A_S = ⨂_{x ∈ S} ℚ[t]`, `A_∅ = ℚ`. -/
noncomputable def polynomialEnvelope : AlgebraicGeometry.CommFactorizationAlgebra ℚ ℚ :=
  AlgebraicGeometry.factorizationEnvelopeObj fun _ => CommAlgCat.of ℚ ℚ[X]

/-- The regular representation `R_H`, `H = S₃`, as an `(H × H)`-equivariant commutative
factorization algebra over the `ℚ`-points of the line: `A_S = ⨂_{x ∈ S} O(S₃)`. -/
noncomputable def regularS3 :
    AlgebraicGeometry.EquivariantCommFactorizationAlgebra ℚ
      (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) ℚ :=
  Representation.regularFactorizationAlgebra ℚ (Equiv.Perm (Fin 3)) ℚ

/-- Restriction along a monoid map `f : H →* G` is strictly monoidal `Rep k G ⥤ Rep k H`
(the underlying tensor products and unit are unchanged). -/
@[instance_reducible]
noncomputable def resMonoidal {G H : Type} [Monoid G] [Monoid H] (f : H →* G) :
    (Rep.resFunctor (k := ℚ) f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := by
        intros; ext x
        induction x using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul a b => rfl
      μIso_hom_natural_right := by
        intros; ext x
        induction x using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul a b => rfl
      associativity := by
        intros; ext x
        induction x using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul a c =>
          induction a using TensorProduct.induction_on with
          | zero => simp only [map_zero, TensorProduct.zero_tmul]
          | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
          | tmul a b => rfl
      left_unitality := by
        intros; ext x
        induction x using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul a b => rfl
      right_unitality := by
        intros; ext x
        induction x using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul a b => rfl }

/-- Insertion `V ↦ V ⊠ k` of `Rep(G)` into `Rep(G × G)` (restriction along the first
projection), strictly monoidal, left adjoint to coinduction along the first projection. -/
noncomputable def toRanProd (G : Type) [Group G] :
    Rep.ToRan ℚ G (Rep.{0} ℚ (G × G)) (Rep.coindFunctor ℚ (MonoidHom.fst G G)) :=
  letI := resMonoidal (MonoidHom.fst G G)
  { functor := Rep.resFunctor (MonoidHom.fst G G)
    adj := Rep.resCoindAdjunction ℚ (MonoidHom.fst G G) }

/-- The monoidal insertion `Rep(S₃) ⥤ Rep(S₃ × S₃)`, `V ↦ V ⊠ ℚ`, left adjoint to taking
invariants of the second copy (coinduction along the first projection). -/
noncomputable def toRanS3 :
    Rep.ToRan ℚ (Equiv.Perm (Fin 3)) (Rep.{0} ℚ (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)))
      (Rep.coindFunctor ℚ (MonoidHom.fst _ _)) :=
  toRanProd (Equiv.Perm (Fin 3))

end RT.Witnesses.AlgebraicGeometry.RanSpace.FactorizationAlgebra

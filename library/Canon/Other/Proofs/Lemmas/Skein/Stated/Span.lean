import Canon.Other.Proofs.Skein.Stated.Algebra

/-!
# Stated tangles span the stated skein algebra of Bonahon and Wong

The classes of stated tangles span, so linear maps on the algebra are determined by their values
on them.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F} {R : Type*} [CommRing R]

namespace BWStatedSkein

/-- Linear maps out of the stated skein algebra that agree on all stated tangles are equal. -/
theorem linearMap_ext {A : Rˣ} {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : BWStatedSkein o A →ₗ[R] M} (h : ∀ α, f (mk o A α) = g (mk o A α)) : f = g := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (MulOpposite.unop x)
  obtain rfl : x = MulOpposite.op (Ideal.Quotient.mk _ y) := (congrArg MulOpposite.op hy).symm
  clear hy
  induction y using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero]
    exact (map_zero f).trans (map_zero g).symm
  | add a b ha hb =>
    rw [map_add, MulOpposite.op_add]
    exact (map_add f _ _).trans ((congrArg₂ (· + ·) ha hb).trans (map_add g _ _).symm)
  | single γ r =>
    induction γ using Quotient.inductionOn with
    | h γ =>
      have e : MulOpposite.op (Ideal.Quotient.mk (relatorIdeal (isStackClosed_kauffmanRelators o A))
          (MonoidAlgebra.single (TangleClass.mk γ) r)) = r • mk o A γ := by
        rw [show MonoidAlgebra.single (TangleClass.mk γ) r = r • freeClass R γ by simp [freeClass]]
        rfl
      exact (congrArg f e).trans ((map_smul f r _).trans
        ((congrArg (r • ·) (h γ)).trans ((map_smul g r _).symm.trans (congrArg g e).symm)))

/-- Algebra maps out of the stated skein algebra that agree on all stated tangles are equal. -/
theorem algHom_ext {A : Rˣ} {B : Type*} [Semiring B] [Algebra R B]
    {f g : BWStatedSkein o A →ₐ[R] B} (h : ∀ α, f (mk o A α) = g (mk o A α)) : f = g :=
  AlgHom.toLinearMap_injective (linearMap_ext h)

end BWStatedSkein

end Canon.Skein

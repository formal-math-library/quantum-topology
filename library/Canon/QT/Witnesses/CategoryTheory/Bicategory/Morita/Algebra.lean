import Canon.CategoryTheory.Bicategory.Morita.Algebra
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Init

open CategoryTheory

namespace QT.Witnesses.CategoryTheory.Bicategory.Morita.Algebra

/-- The matrix algebra `M₂(ℚ)`. -/
abbrev Mat2 : Type := Matrix (Fin 2) (Fin 2) ℚ

/-- `M₂(ℚ)` acts on column vectors `ℚ²` by matrix-vector multiplication. -/
instance mat2Module : Module Mat2 (Fin 2 → ℚ) where
  smul a v := a.mulVec v
  one_smul v := Matrix.one_mulVec v
  mul_smul a b v := (Matrix.mulVec_mulVec v a b).symm
  smul_zero a := Matrix.mulVec_zero a
  smul_add a v w := Matrix.mulVec_add a v w
  add_smul a b v := Matrix.add_mulVec a b v
  zero_smul v := Matrix.zero_mulVec v

instance : IsScalarTower ℚ Mat2 (Fin 2 → ℚ) :=
  ⟨fun r a v => Matrix.smul_mulVec r a v⟩

instance : IsScalarTower ℚ ℚᵐᵒᵖ (Fin 2 → ℚ) :=
  ⟨fun r b v => by
    ext i
    show v i * (r * b.unop) = r * (v i * b.unop)
    ring⟩

instance : SMulCommClass Mat2 ℚᵐᵒᵖ (Fin 2 → ℚ) :=
  ⟨fun a b v => by
    show a.mulVec (fun i => v i * b.unop) = fun i => a.mulVec v i * b.unop
    ext i; simp [Matrix.mulVec, dotProduct]; ring⟩

/-- The Morita bimodule `ℚ² : M₂(ℚ) ⇸ ℚ` (column vectors, `M₂(ℚ)` acting on the left by
matrix multiplication and `ℚ` on the right by scalars) as a `ℚ`-linear profunctor between the
one-object linear categories of `M₂(ℚ)` and `ℚ`; it realises the Morita equivalence
`M₂(ℚ) ≃ ℚ` in `Bimod_ℚ` (Bartlett–Douglas–Schommer-Pries–Vicary, Definition 2.8, §A.2). -/
def moritaBimodule : LinearProfunctor ℚ (SingleObj Mat2) (SingleObj ℚ) :=
  LinearProfunctor.ofBimodule ℚ Mat2 ℚ (Fin 2 → ℚ)

/-- The identity bimodule of the one-object linear category of `M₂(ℚ)`: the Hom-functor
`(⋆, ⋆) ↦ M₂(ℚ)` (Bartlett–Douglas–Schommer-Pries–Vicary, Definition 2.8). -/
def identityBimodule : LinearProfunctor ℚ (SingleObj Mat2) (SingleObj Mat2) :=
  LinearProfunctor.id ℚ (SingleObj Mat2)

/-- The Morita bimodule's value at the single object is `ℚ²`. -/
theorem moritaBimodule_obj :
    ((moritaBimodule.functor.obj (Opposite.op (SingleObj.star ℚ))).obj (SingleObj.star Mat2))
      = ModuleCat.of ℚ (Fin 2 → ℚ) := rfl

end QT.Witnesses.CategoryTheory.Bicategory.Morita.Algebra

import Canon.AlgebraicGeometry.IndScheme.LoopSpace
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Matrix.Mul

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Algebra.TensorProduct LaurentPolynomial
open scoped TensorProduct

namespace RT.Witnesses.AlgebraicGeometry.IndScheme.LoopSpace

section Scaling

/-- The coaction `ℚ[X] → ℚ[X] ⊗ ℚ[T, T⁻¹]`, `X ↦ X ⊗ T`, dual to `A¹ × G_m → A¹`,
`(x, t) ↦ xt`. -/
def scalingCoact : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ ⊗[ℚ] ℚ[T;T⁻¹] :=
  Polynomial.aeval (Polynomial.X ⊗ₜ T 1)

/-- The scaling action of the multiplicative group `G_m = Spec ℚ[T, T⁻¹]` on the affine line
`A¹ = Spec ℚ[X]`, `x·t = xt`: the coaction `X ↦ X ⊗ T`. -/
def scalingAction : RightCoaction ℚ ℚ[T;T⁻¹] (Polynomial ℚ) where
  coact := scalingCoact
  coassoc := by
    apply Polynomial.algHom_ext
    simp [scalingCoact, Bialgebra.comulAlgHom_apply, comul_T]
  counit := by
    apply Polynomial.algHom_ext
    simp [scalingCoact, Bialgebra.counitAlgHom_apply, counit_T]

end Scaling

section FreeModules

/-- The finite free modules `R^n` over a commutative ring `R`, with `R`-matrices as maps: the
objects are the ranks `n`, and a map `R^n → R^m` is an `m × n` matrix. -/
structure FreeMod (R : CommRingCat.{0}) : Type where
  /-- The rank `n` of `R^n`. -/
  rank : ℕ

instance (R : CommRingCat.{0}) : Category.{0} (FreeMod R) where
  Hom M N := Matrix (Fin N.rank) (Fin M.rank) R
  id M := (1 : Matrix (Fin M.rank) (Fin M.rank) R)
  comp {M N P} f g :=
    (show Matrix (Fin P.rank) (Fin N.rank) R from g) *
      (show Matrix (Fin N.rank) (Fin M.rank) R from f)
  id_comp f := Matrix.mul_one f
  comp_id f := Matrix.one_mul f
  assoc f g h := (Matrix.mul_assoc h g f).symm

/-- Extension of scalars `R' ⊗_R -` along `φ : R → R'` on finite free modules: `R^n ↦ R'^n`,
a matrix is mapped entrywise. -/
def FreeMod.pullback {R R' : CommRingCat.{0}} (φ : R ⟶ R') : FreeMod R ⥤ FreeMod R' where
  obj M := ⟨M.rank⟩
  map {M N} f := (f : Matrix (Fin N.rank) (Fin M.rank) R).map φ.hom
  map_id _ := Matrix.map_one _ (map_zero φ.hom) (map_one φ.hom)
  map_comp {M N P} f g :=
    Matrix.map_mul (L := show Matrix (Fin P.rank) (Fin N.rank) R from g)
      (M := show Matrix (Fin N.rank) (Fin M.rank) R from f)

/-- Finite free modules with extension of scalars, as a strict functor `CommRingCat ⥤ Cat`. -/
def freeModFunctor : CommRingCat.{0} ⥤ Cat.{0, 0} where
  obj R := Cat.of (FreeMod R)
  map φ := (FreeMod.pullback φ).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The fibred category of finite free `O`-modules over affine schemes,
`S ↦ {Γ(S, O)^n}`, with strict pullback. -/
def freeModules : AffineScheme.{0}ᵒᵖ ⥤ Cat.{0, 0} :=
  AffineScheme.Γ ⋙ freeModFunctor

/-- The affine line `A¹_ℤ` as a prestack: `S ↦ Γ(S, O)`. -/
def affineLine : AffineScheme.{0}ᵒᵖ ⥤ Type :=
  AffineScheme.Γ ⋙ forget CommRingCat

/-- The rank-one free module `Γ(S, O)^1 = O_S`, as an object of `freeModules` at `S`. -/
def unitFreeModule (S : AffineScheme.{0}) : freeModules.obj (op S) :=
  (⟨1⟩ : FreeMod (AffineScheme.Γ.obj (op S)))

/-- Pullback of the rank-one free module is the rank-one free module: `f^* O_S = O_{S'}`. -/
theorem pullback_unitFreeModule {S S' : AffineScheme.{0}} (f : S' ⟶ S) :
    (freeModules.map f.op).toFunctor.obj (unitFreeModule S) = unitFreeModule S' :=
  rfl

/-- The structure sheaf `O` of the affine line `A¹_ℤ`, as an `O^p`-module for finite free
modules: `M_y = Γ(S, O)^1` at every `y ∈ A¹(S)`, with the identity transition maps. -/
def structureSheafAffineLine : PModule freeModules affineLine where
  obj S _ := unitFreeModule S
  iso f _ := eqToIso (pullback_unitFreeModule f)
  cocycle _ _ _ := by
    simp only [eqToIso.hom, eqToHom_map, eqToHom_trans]

end FreeModules

end RT.Witnesses.AlgebraicGeometry.IndScheme.LoopSpace

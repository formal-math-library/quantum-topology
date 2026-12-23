import Canon.AlgebraicGeometry.Stack.BunG
import Canon.AlgebraicGeometry.Stack.BunG.Sanity
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj

namespace RT.Witnesses
namespace AlgebraicGeometry.Stack.BunG

section RightMul

variable {D : Type*} [Category D] [CartesianMonoidalCategory D]
variable {H B : D} [GrpObj H]

attribute [local instance]
  BunGSanity.trivialModObj

/-- Right translation of `H × B` by a section `sec : B → H`, which sends `(h, b)` to
`(h sec(b), b)`. -/
def rightMul (sec : B ⟶ H) : H ⊗ B ⟶ H ⊗ B :=
  lift (fst H B * (snd H B ≫ sec)) (snd H B)

@[reassoc (attr := simp)]
lemma rightMul_snd (sec : B ⟶ H) : rightMul sec ≫ snd H B = snd H B := by
  rw [rightMul, lift_snd]

@[reassoc (attr := simp)]
lemma rightMul_fst (sec : B ⟶ H) :
    rightMul sec ≫ fst H B = fst H B * (snd H B ≫ sec) := by
  rw [rightMul, lift_fst]

lemma rightMul_comp_inv (sec : B ⟶ H) : rightMul sec ≫ rightMul sec⁻¹ = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp [rightMul, MonObj.comp_mul, GrpObj.comp_inv, mul_assoc]
  · simp

instance isIso_rightMul (sec : B ⟶ H) : IsIso (rightMul sec) :=
  ⟨rightMul sec⁻¹, rightMul_comp_inv sec, by
    simpa only [inv_inv] using rightMul_comp_inv sec⁻¹⟩

/-- Right translations commute with the left action of `H`. -/
lemma smul_rightMul (sec : B ⟶ H) :
    ModObj.smul (M := H) (X := H ⊗ B) ≫ rightMul sec =
      (H ◁ rightMul sec) ≫ ModObj.smul (M := H) (X := H ⊗ B) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    simp [BunGSanity.trivial_smul, rightMul, MonObj.mul_eq_mul, MonObj.comp_mul, mul_assoc]

instance (sec : B ⟶ H) : IsModHom H (rightMul sec) := ⟨smul_rightMul sec⟩

end RightMul

section Gm

/-- The field `ℚ`, bundled as a commutative ring; the base scheme is its spectrum. -/
abbrev ringQ : CommRingCat.{0} :=
  .of ℚ

/-- The ring `ℚ[x]` of functions on the affine line. -/
abbrev ringA1 : CommRingCat.{0} :=
  .of (Polynomial ℚ)

/-- The curve `𝔸¹_ℚ`, given by its structure morphism to `Spec ℚ`. -/
abbrev affineLine :
    Spec ringA1 ⟶ Spec ringQ :=
  Spec.map <| CommRingCat.ofHom <|
    algebraMap ℚ (Polynomial ℚ)

/-- The ring `ℚ[t, t⁻¹]` of functions on `𝔾_m`, which is a Hopf algebra. -/
abbrev ringGm : CommRingCat.{0} :=
  .of (LaurentPolynomial ℚ)

/-- `𝔾_m` over the rational numbers, as an object over `Spec ℚ`. -/
abbrev gmQ : Over (Spec ringQ) :=
  (Spec ringGm).asOver (Spec ringQ)

instance : GrpObj (Over.mk gmQ.hom) :=
  inferInstanceAs (GrpObj gmQ)

instance : Flat gmQ.hom := by
  have onRings : (algebraMap ℚ (LaurentPolynomial ℚ)).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  have onSpec : Flat
      (Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (LaurentPolynomial ℚ)) := by
    rw [Flat.SpecMap_iff]; exact onRings
  exact onSpec

instance :
    LocallyOfFinitePresentation gmQ.hom := by
  have onRings : (algebraMap ℚ (LaurentPolynomial ℚ)).FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr <|
      Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have onSpec : LocallyOfFinitePresentation
      (Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (LaurentPolynomial ℚ)) := by
    rw [LocallyOfFinitePresentation.SpecMap_iff]; exact onRings
  exact onSpec

/-- The group `𝔾_m` over the affine line, obtained by pulling back from `Spec ℚ`. -/
abbrev gmA1 : Over (Spec ringA1) :=
  Over.mk (pullback.snd gmQ.hom affineLine)

instance : GrpObj gmA1 :=
  Over.grpObjMkPullbackSnd

instance : Flat gmA1.hom := by
  dsimp
  infer_instance

instance : LocallyOfFinitePresentation gmA1.hom := by
  dsimp
  infer_instance

/-- The test scheme `T`, here the base `Spec ℚ` itself. -/
abbrev baseT : Over (Spec ringQ) :=
  Over.mk (𝟙 (Spec ringQ))

/-- The curve over the test scheme, `X ×_S T`; it is a copy of `𝔸¹_ℚ`. -/
abbrev curveT : Over (Spec ringA1) :=
  (Over.pullback affineLine).obj baseT

/-- The trivial `𝔾_m`-torsor `𝔾_m × 𝔸¹ → 𝔸¹` on the affine line over `ℚ`, with `𝔾_m` acting on
the first factor by left multiplication. It is the frame torsor of the line bundle `O_{𝔸¹}`, an
example of the torsors that `Bun_G` classifies (BZSV §10.1.5).
Catalogue: rt-def-moduli-stack-g-bundles-4. -/
def trivialGmTorsor :
    Scheme.Torsor gmA1 curveT :=
  BunGSanity.trivialTorsor gmA1 curveT

/-- The trivial `𝔾_m`-bundle as a point of `Bun_{𝔾_m}` over `T = Spec ℚ`, where the curve is
`X = 𝔸¹_ℚ` and the base is `S = Spec ℚ`. A point is a pair `(T, P)` in which `P` is a torsor on
`X ×_S T` (BZSV §10.1.5).
Catalogue: rt-def-moduli-stack-g-bundles-4. -/
def trivialGmBun : Bun affineLine gmA1 :=
  ⟨baseT, trivialGmTorsor⟩

/-- The rational point `2` of `𝔾_m`, as the map `ℚ[t, t⁻¹] → ℚ` that sends `t` to `2`. -/
def evalTwo : ringGm ⟶ ringQ :=
  CommRingCat.ofHom <|
    LaurentPolynomial.eval₂ (RingHom.id ℚ) (Units.mk0 2 two_ne_zero)

/-- The constant point `2` of `𝔾_m × 𝔸¹ → 𝔸¹`, with values in any `V` over `𝔸¹`. -/
def constTwo (V : Over (Spec ringA1)) :
    V ⟶ gmA1 :=
  Over.homMk
    (pullback.lift (V.hom ≫ affineLine ≫ Spec.map evalTwo) V.hom (by
      -- Following the point `2` by the structure morphism of `𝔾_m` gives the identity.
      have retract : Spec.map evalTwo ≫ gmQ.hom = 𝟙 _ := by
        change Spec.map evalTwo ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℚ _)) = _
        rw [← Spec.map_comp]
        rw [← Spec.map_id]
        congr 1
        ext r
        exact congrFun (congrArg DFunLike.coe (RingHom.ext_rat _ (RingHom.id ℚ))) r
      have overLine : (affineLine ≫ Spec.map evalTwo) ≫ gmQ.hom = affineLine :=
        (Category.assoc _ _ _).trans
          ((congrArg (affineLine ≫ ·) retract).trans (Category.comp_id _))
      exact (Category.assoc _ _ _).trans (congrArg (V.hom ≫ ·) overLine)))
    (pullback.lift_snd _ _ _)

attribute [local instance]
  BunGSanity.trivialModObj in
/-- A non-identity morphism of `Bun_{𝔾_m}` over `𝟙 T`: on the trivial `𝔾_m`-bundle over `𝔸¹_ℚ` it
is the automorphism `(g, x) ↦ (2g, x)`. This is right translation by the constant section
`2 ∈ 𝔾_m(ℚ)`, so it is equivariant and invertible, which makes its square over the identity
cartesian.
Catalogue: rt-def-moduli-stack-g-bundles-4. -/
def mulTwoBun :
    Bun.Hom trivialGmBun trivialGmBun where
  base := 𝟙 _
  tot := rightMul (constTwo curveT)
  isModHom :=
    inferInstanceAs (IsModHom gmA1 (rightMul (constTwo curveT)))
  isPullback := by
    rw [CategoryTheory.Functor.map_id]
    have invertible : @IsIso _ _ trivialGmBun.torsor.tot trivialGmBun.torsor.tot
        (rightMul (constTwo curveT)) := isIso_rightMul (constTwo curveT)
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    simp [trivialGmBun, trivialGmTorsor, BunGSanity.trivialTorsor]

end Gm

end AlgebraicGeometry.Stack.BunG
end RT.Witnesses


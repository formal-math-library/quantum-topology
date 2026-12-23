import Canon.RepresentationTheory.GeometricLanglands.Oper.NilpUniversal
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open CategoryTheory Limits MonoidalCategory
open Opposite AlgebraicGeometry

namespace
  RT.Witnesses.RepresentationTheory.GeometricLanglands.Oper.NilpUniversal

section Trivial

open scoped MonObj
open CartesianMonoidalCategory

variable {D : Type*} [Category D] [CartesianMonoidalCategory D]
variable (H B : D) [GrpObj H]

/-- `H` acts on `H ⊗ B` by left multiplication in the first coordinate, the second
coordinate being fixed. -/
abbrev leftModObj : ModObj H (H ⊗ B) where
  smul := (α_ H H B).inv ≫ μ ▷ B
  one_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.mul_eq_mul, MonObj.comp_mul, MonObj.one_eq_one, MonObj.comp_one,
        leftUnitor_hom]
  mul_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.mul_eq_mul, MonObj.comp_mul, mul_assoc]

attribute [local instance]
  leftModObj

/-- The left multiplication action, written out. -/
lemma left_smul :
    ModObj.smul (M := H) (X := H ⊗ B) = (α_ H H B).inv ≫ μ ▷ B :=
  rfl

/-- The second coordinate is invariant under the action of `H`. -/
lemma left_smul_snd :
    ModObj.smul (M := H) (X := H ⊗ B) ≫ snd H B = snd H (H ⊗ B) ≫ snd H B := by
  simp [left_smul]

/-- The shear map `(g, h, y) ↦ ((g h, y), (h, y))` is invertible, with inverse
`((a, y), (b, y)) ↦ (a b⁻¹, b, y)`; thus `H ⊗ B` is a pseudo-torsor over `B`. -/
lemma isIso_left_shear [HasPullbacks D] :
    IsIso (pullback.lift (ModObj.smul (M := H) (X := H ⊗ B)) (snd H (H ⊗ B))
      (left_smul_snd H B)) := by
  refine ⟨lift
    ((pullback.fst (snd H B) (snd H B) ≫ fst H B) *
      (pullback.snd (snd H B) (snd H B) ≫ fst H B)⁻¹)
    (pullback.snd _ _), ?leftInv, ?rightInv⟩
  case rightInv =>
    apply pullback.hom_ext
    · simp only [Category.id_comp, Category.assoc, pullback.lift_fst]
      apply CartesianMonoidalCategory.hom_ext
      · simp [MonObj.comp_mul, MonObj.mul_eq_mul, left_smul]
      · simp [pullback.condition, left_smul]
    · simp only [Category.id_comp, Category.assoc, lift_snd, pullback.lift_snd]
  case leftInv =>
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.id_comp, Category.assoc, lift_fst, GrpObj.comp_inv,
        MonObj.comp_mul, pullback.lift_snd_assoc, pullback.lift_fst_assoc]
      simp [MonObj.comp_mul, MonObj.mul_eq_mul, left_smul]
    · simp only [Category.id_comp, Category.assoc, pullback.lift_snd, lift_snd]

variable {S : Scheme.{0}} (𝒜 V : Over S) [GrpObj 𝒜]

/-- The unit of `𝒜` gives a section of `𝒜 ×_S V → V`, so this projection is
surjective. -/
lemma surjective_snd : Surjective (snd 𝒜 V).left := by
  rw [Over.snd_left]
  let e : V.left ⟶ pullback 𝒜.hom V.hom :=
    pullback.lift (V.hom ≫ (η[𝒜]).left) (𝟙 V.left) (by simp)
  have he : e ≫ pullback.snd 𝒜.hom V.hom = 𝟙 V.left := pullback.lift_snd _ _ _
  have hcomp : Surjective (e ≫ pullback.snd 𝒜.hom V.hom) := by rw [he]; infer_instance
  exact Surjective.of_comp e (pullback.snd 𝒜.hom V.hom)

/-- The trivial `𝒜`-torsor `𝒜 ×_S V` over `V`, where `𝒜` is a group scheme that is flat
and locally of finite presentation. -/
def trivialTorsor [Flat 𝒜.hom] [LocallyOfFinitePresentation 𝒜.hom] :
    Scheme.Torsor 𝒜 V where
  tot := 𝒜 ⊗ V
  proj := snd 𝒜 V
  smul_proj := left_smul_snd 𝒜 V
  isIso_act := isIso_left_shear 𝒜 V
  flat := by rw [Over.snd_left]; infer_instance
  surjective := surjective_snd 𝒜 V
  locallyOfFinitePresentation := by rw [Over.snd_left]; infer_instance

end Trivial

/-- `ℚ` as a commutative ring object. -/
abbrev ringQ : CommRingCat.{0} :=
  .of ℚ

/-- `ℚ[x]`, the ring of functions on the affine line. -/
abbrev ringA1 : CommRingCat.{0} :=
  .of (Polynomial ℚ)

/-- The affine line `𝔸¹_ℚ` with its map to `Spec ℚ`. -/
abbrev affineLine :
    Spec ringA1 ⟶ Spec ringQ :=
  Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (Polynomial ℚ)

/-- The ring `ℚ[t, t⁻¹]` of functions on `𝔾_m`. -/
abbrev ringGm : CommRingCat.{0} :=
  .of (LaurentPolynomial ℚ)

/-- `𝔾_m` over `Spec ℚ`. -/
abbrev gmQ : Over (Spec ringQ) :=
  (Spec ringGm).asOver (Spec ringQ)

instance : GrpObj (Over.mk gmQ.hom) :=
  inferInstanceAs (GrpObj gmQ)

instance : Flat gmQ.hom := by
  change Flat (Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (LaurentPolynomial ℚ))
  rw [Flat.SpecMap_iff]
  exact RingHom.flat_algebraMap_iff.mpr (by infer_instance)

instance : LocallyOfFinitePresentation gmQ.hom :=
  have hL : Algebra.FinitePresentation ℚ (LaurentPolynomial ℚ) :=
    Algebra.FinitePresentation.of_finiteType.mp (by infer_instance)
  by
    change LocallyOfFinitePresentation
      (Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (LaurentPolynomial ℚ))
    rw [LocallyOfFinitePresentation.SpecMap_iff]; exact RingHom.finitePresentation_algebraMap.mpr hL

/-- The constant group scheme `𝔾_m` over `𝔸¹`, obtained by base change. -/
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

/-- The test scheme `T`, equal to the base `Spec ℚ`. -/
abbrev baseT : Over (Spec ringQ) :=
  Over.mk (𝟙 (Spec ringQ))

/-- `X ×_S T` over `X`; here it is another copy of `𝔸¹_ℚ`. -/
abbrev curveT : Over (Spec ringA1) :=
  (Over.pullback affineLine).obj baseT

/-- The pullback to `X ×_S T` of the coordinate `x` of `𝔸¹_ℚ`. -/
def coord : Γ(curveT.left, ⊤) :=
  (pullback.snd baseT.hom affineLine).appTop
    ((Scheme.ΓSpecIso ringA1).inv Polynomial.X)

/-- The open `U = 𝔸¹_ℚ − {0}` of `X ×_S T`, on which `x` is invertible. -/
abbrev punctured : curveT.left.Opens :=
  curveT.left.basicOpen coord

/-- The generic point of `𝔸¹_ℚ`, that is, the zero ideal of `ℚ[x]`. -/
def genericA1 : Spec ringA1 :=
  (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Polynomial ℚ))

instance : IsIso baseT.hom :=
  inferInstanceAs (IsIso (𝟙 (Spec ringQ)))

/-- The point of `X ×_S T` corresponding to the generic point of `𝔸¹_ℚ`. -/
def genericPt : curveT.left :=
  inv (pullback.snd baseT.hom affineLine) genericA1

/-- The generic point lies in `U`, since `x` is nonzero there. -/
lemma genericPt_mem :
    genericPt ∈ punctured := by
  let q := pullback.snd baseT.hom affineLine
  have hq : q genericPt = genericA1 := by
    rw [genericPt, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    rfl
  rw [punctured, coord]
  rw [← Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine]
  change q genericPt ∈ PrimeSpectrum.basicOpen Polynomial.X
  rw [hq]
  exact fun hX ↦ Polynomial.X_ne_zero hX

/-- `U` as a scheme over `X`. -/
abbrev puncturedOver : Over (Spec ringA1) :=
  Over.mk (punctured.ι ≫ curveT.hom)

/-- The inclusion `U ⊆ X ×_S T`, as a morphism over `X`. -/
abbrev puncturedIncl : puncturedOver ⟶ curveT :=
  Over.homMk punctured.ι

/-- The trivial `𝔾_m`-torsor on the whole of `X ×_S T`. -/
abbrev trivialGm : Scheme.Torsor gmA1 curveT :=
  trivialTorsor gmA1 curveT

/-- The trivial `𝔾_m`-torsor on `U`. -/
abbrev trivialGmU : Scheme.Torsor gmA1 puncturedOver :=
  trivialTorsor gmA1 puncturedOver

attribute [local instance]
  leftModObj in
/-- The inclusion `𝔾_m × U → 𝔾_m × 𝔸¹` is equivariant for left multiplication by
`𝔾_m`. -/
lemma smul_whisker :
    ModObj.smul (M := gmA1) (X := gmA1 ⊗ puncturedOver) ≫
        (gmA1 ◁ puncturedIncl) =
      (𝟙 gmA1 ⊗ₘ (gmA1 ◁ puncturedIncl)) ≫
        ModObj.smul (M := gmA1) (X := gmA1 ⊗ curveT) := by
  rw [id_tensorHom, left_smul, left_smul]
  rw [Category.assoc, ← whisker_exchange, associator_inv_naturality_right_assoc]

/-- Model (non-degenerate). Let `G = B = T = 𝔾_m`, since the Borel of `GL_1` is the whole group,
over the curve `X = 𝔸¹_ℚ → Spec ℚ`, with test scheme `T = Spec ℚ`. In the generic Borel reduction
`(P_G, U, α)`, the bundle `P_G` is the trivial `𝔾_m`-torsor on `𝔸¹_ℚ`, the open is
`U = 𝔸¹_ℚ − {0}`, which contains the generic point, and `α` is the inclusion
`𝔾_m × U ⊆ 𝔾_m × 𝔸¹`. The torsors `P_{B,U}` and `P_{T,U}` are both trivial on `U`, and the map
`P_{B,U} → P_{T,U}` is the identity. -/
def gmGenericReduction :
    GenericBorelReduction affineLine (𝟙 gmA1) (𝟙 gmA1) where
  base := baseT
  bundle := trivialGm
  U := punctured
  meets_fibres := fun _ =>
    ⟨genericPt, genericPt_mem, Subsingleton.elim (α := PrimeSpectrum ℚ) _ _⟩
  borel := trivialGmU
  toBundle := gmA1 ◁ puncturedIncl
  toBundle_proj := by
    change (gmA1 ◁ puncturedIncl) ≫ CartesianMonoidalCategory.snd gmA1 curveT =
      CartesianMonoidalCategory.snd gmA1 puncturedOver ≫ puncturedIncl
    simp
  smul_toBundle := smul_whisker
  torus := trivialGmU
  toTorus := 𝟙 _
  toTorus_proj := Category.id_comp _
  smul_toTorus := by simp

end
  RT.Witnesses.RepresentationTheory.GeometricLanglands.Oper.NilpUniversal

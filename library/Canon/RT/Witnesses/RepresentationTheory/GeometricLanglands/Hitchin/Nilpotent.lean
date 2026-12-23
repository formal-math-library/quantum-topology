import Canon.RepresentationTheory.GeometricLanglands.Hitchin.Nilpotent
import Canon.RepresentationTheory.GeometricLanglands.Hitchin.Nilpotent.Sanity

noncomputable section

open CategoryTheory Limits
open MonoidalCategory AlgebraicGeometry

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Hitchin.Nilpotent

/-- Auxiliary: the field `ℚ`, viewed in the category of commutative rings. -/
abbrev ringQ : CommRingCat.{0} := .of ℚ

/-- Auxiliary: the polynomial ring `ℚ[x]`, i.e. the functions on the affine line. -/
abbrev ringA1 : CommRingCat.{0} := .of (Polynomial ℚ)

/-- Auxiliary: the structure morphism `𝔸¹_ℚ → Spec ℚ`, which serves as our curve. -/
abbrev affineLine :
    Spec ringA1 ⟶ Spec ringQ :=
  Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (Polynomial ℚ)

section Trivial

open scoped MonObj
open CartesianMonoidalCategory

variable {E : Type*} [Category E] [CartesianMonoidalCategory E]
variable (H V : E) [GrpObj H]

/-- Auxiliary: the action of `H` on `H ⊗ V` which multiplies the `H`-coordinate on the left. -/
abbrev leftModObj :
    ModObj H (H ⊗ V) where
  smul := (α_ H H V).inv ≫ μ ▷ V
  one_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [leftUnitor_hom, MonObj.one_eq_one, MonObj.comp_one, MonObj.mul_eq_mul,
        MonObj.comp_mul]
  mul_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [mul_assoc, MonObj.mul_eq_mul, MonObj.comp_mul]

attribute [local instance]
  leftModObj

/-- Auxiliary: the defining formula of the left multiplication action. -/
lemma left_smul :
    ModObj.smul (M := H) (X := H ⊗ V) =
      (α_ H H V).inv ≫ μ ▷ V :=
  rfl

/-- Auxiliary: left multiplication does not change the `V`-coordinate. -/
lemma left_smul_snd :
    ModObj.smul (M := H) (X := H ⊗ V) ≫ snd H V =
      snd H (H ⊗ V) ≫ snd H V := by
  have act := left_smul H V
  simp [act]

/-- Auxiliary: invertibility of the shear map `(g, h, y) ↦ ((g h, y), (h, y))`. The inverse
recovers `g` as the quotient of the two `H`-coordinates. -/
lemma isIso_left_shear
    [HasPullbacks E] :
    IsIso (pullback.lift
      (ModObj.smul (M := H) (X := H ⊗ V)) (snd H (H ⊗ V)) (left_smul_snd H V)) := by
  refine ⟨lift
    ((pullback.fst (snd H V) (snd H V) ≫ fst H V) *
      (pullback.snd (snd H V) (snd H V) ≫ fst H V)⁻¹)
    (pullback.snd _ _), ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext; swap
    · simp only [Category.assoc, lift_snd, pullback.lift_snd, Category.id_comp]
    · simp only [Category.assoc, lift_fst, MonObj.comp_mul, GrpObj.comp_inv,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp]
      simp [MonObj.comp_mul, MonObj.mul_eq_mul, left_smul]
  · apply pullback.hom_ext; swap
    · simp only [Category.assoc, pullback.lift_snd, lift_snd, Category.id_comp]
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext; swap
      · simp [pullback.condition, left_smul]
      · simp [MonObj.comp_mul, MonObj.mul_eq_mul, left_smul]

variable {B : Scheme.{0}} (𝒦 T : Over B)
variable [GrpObj 𝒦]

/-- Auxiliary: the projection `𝒦 ×_B T → T` is surjective, being split by the unit of `𝒦`. -/
lemma surjective_snd :
    Surjective (snd 𝒦 T).left := by
  rw [Over.snd_left]
  obtain ⟨σ, hσ⟩ : ∃ σ : T.left ⟶ pullback 𝒦.hom T.hom,
      σ ≫ pullback.snd 𝒦.hom T.hom = 𝟙 T.left :=
    ⟨pullback.lift (T.hom ≫ (η[𝒦]).left) (𝟙 T.left) (by simp), pullback.lift_snd _ _ _⟩
  have onto : Surjective (σ ≫ pullback.snd 𝒦.hom T.hom) := by
    rw [hσ]
    infer_instance
  exact Surjective.of_comp σ _

/-- Auxiliary: when `𝒦` is flat and locally of finite presentation, `𝒦 ×_B T → T` is a
`𝒦`-torsor, the trivial one. -/
def trivialTorsor
    [Flat 𝒦.hom] [LocallyOfFinitePresentation 𝒦.hom] :
    Scheme.Torsor 𝒦 T where
  tot := 𝒦 ⊗ T
  proj := snd 𝒦 T
  smul_proj := left_smul_snd 𝒦 T
  isIso_act := isIso_left_shear 𝒦 T
  flat := by
    rw [Over.snd_left]
    infer_instance
  surjective := surjective_snd 𝒦 T
  locallyOfFinitePresentation := by
    rw [Over.snd_left]
    infer_instance

/-- Auxiliary: `𝒦` acting trivially on `𝒴`, by `(g, v) ↦ v`; for a torus this is the adjoint
action. -/
abbrev trivialModObj (𝒴 : Over B) :
    ModObj 𝒦 𝒴 where
  smul := snd 𝒦 𝒴
  one_smul := by
    simp [leftUnitor_hom]
  mul_smul := by simp

end Trivial

/-- Auxiliary: the Laurent polynomials `ℚ[t, t⁻¹]`, the Hopf algebra of functions on `𝔾_m`. -/
abbrev ringGm : CommRingCat.{0} := .of (LaurentPolynomial ℚ)

/-- Auxiliary: the multiplicative group `𝔾_m` as a scheme over `Spec ℚ`. -/
abbrev gmQ : Over (Spec ringQ) :=
  (Spec ringGm).asOver (Spec ringQ)

instance : GrpObj (Over.mk gmQ.hom) :=
  inferInstanceAs (GrpObj gmQ)

instance : Flat gmQ.hom := by
  have flatMap : Flat (Spec.map (CommRingCat.ofHom (algebraMap ℚ (LaurentPolynomial ℚ)))) := by
    rw [Flat.SpecMap_iff]
    refine RingHom.flat_algebraMap_iff.mpr ?_
    infer_instance
  exact flatMap

instance :
    LocallyOfFinitePresentation gmQ.hom := by
  have finPres : LocallyOfFinitePresentation
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ (LaurentPolynomial ℚ)))) := by
    rw [LocallyOfFinitePresentation.SpecMap_iff]; refine RingHom.finitePresentation_algebraMap.2 ?_
    exact Algebra.FinitePresentation.of_finiteType.1 inferInstance
  exact finPres

attribute [local instance]
  Over.grpObjMkPullbackSnd

/-- Auxiliary: the base change `𝔾_m × 𝔸¹ → 𝔸¹`, a constant group scheme on the curve. -/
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

/-- Auxiliary: evaluation `ℚ[x] → ℚ` at `x = 0`, i.e. the origin of `𝔸¹(ℚ)`. -/
def evalZero : ringA1 ⟶ ringQ :=
  CommRingCat.ofHom (Polynomial.evalRingHom 0)

/-- Auxiliary: the origin `Spec ℚ → 𝔸¹_ℚ` splits the structure morphism `𝔸¹_ℚ → Spec ℚ`. -/
lemma evalZero_affineLine :
    Spec.map evalZero ≫ affineLine = 𝟙 _ := by
  have retr : CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)) ≫ evalZero = 𝟙 ringQ := by
    ext r
    exact congrFun (congrArg DFunLike.coe (RingHom.ext_rat _ (RingHom.id ℚ))) r
  change Spec.map evalZero ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ))) = _
  rw [← Spec.map_comp, retr, Spec.map_id]

/-- Auxiliary: the Lie algebra `𝔤 = Lie 𝔾_m = 𝔸¹` spread out over `X = 𝔸¹_ℚ`, that is, the
trivial line bundle `𝔸¹ × X → X`. -/
abbrev lieA1 : Over (Spec ringA1) :=
  Over.mk (pullback.snd affineLine affineLine)

/-- Auxiliary: the section `X → 𝔸¹ × X` of `𝔤` which is identically `0`. -/
def zeroSec :
    𝟙_ (Over (Spec ringA1)) ⟶ lieA1 :=
  Over.homMk
    (pullback.lift (affineLine ≫ Spec.map evalZero) (𝟙 _)
      (by
        rw [Category.assoc, evalZero_affineLine,
          Category.comp_id, Category.id_comp]))
    (pullback.lift_snd _ _ _)

/-- The torus `𝔾_m` over `X = 𝔸¹_ℚ` as a nilpotent-cone datum. Here `𝔤 = Lie 𝔾_m = 𝔸¹`, and
commutativity of `𝔾_m` makes the adjoint action trivial. Hence every element of `ℚ[𝔤]` is an
invariant polynomial, and the nilpotent cone they cut out is the zero section
`𝒩 = {0} ↪ 𝔤`, which contains `0`. -/
def gmConeDatum :
    Bun.NilpotentConeDatum gmA1 where
  lie := lieA1
  modObj := trivialModObj gmA1 lieA1
  cone := 𝟙_ _
  incl := zeroSec
  mono_incl := ⟨fun p q _ ↦ CartesianMonoidalCategory.toUnit_unique p q⟩
  zero := 𝟙 _
  smul_zero :=
    CartesianMonoidalCategory.lift_snd _ _

/-- Auxiliary: `Spec ℚ` itself, used as the test scheme `T`. -/
abbrev baseT : Over (Spec ringQ) :=
  Over.mk (𝟙 (Spec ringQ))

/-- Auxiliary: the base-changed curve `X ×_S T`, which is again `𝔸¹_ℚ`. -/
abbrev curveT : Over (Spec ringA1) :=
  (Over.pullback affineLine).obj baseT

/-- Auxiliary: the `T`-point of `Bun_{𝔾_m}` given by the trivial bundle `𝔾_m × 𝔸¹` on
`X ×_S T`. -/
def gmTrivialBun : Bun affineLine gmA1 :=
  ⟨baseT, trivialTorsor gmA1 curveT⟩

/-- A `Spec ℚ`-point of `Nilp(𝔾_m)` for the curve `X = 𝔸¹_ℚ`, whose `ω_X` is trivial. It
consists of the trivial bundle `F = 𝔾_m × 𝔸¹` and the Higgs field `η = 0 ∈ H⁰(X, 𝔤_F)`; a torus
has no other nilpotent Higgs field. -/
def gmNilpotentHiggs :
    Bun.NilpotentHiggs affineLine gmConeDatum :=
  Bun.NilpotentHiggs.zero
    gmConeDatum gmTrivialBun

/-- The Lie datum for `𝔾_m` regarded as a parabolic in itself: `P = G = 𝔾_m`, the Levi quotient
is `L = 𝔾_m` with `π = 𝟙`, and `𝔭 = 𝔤 = 𝔩 = 𝔸¹`. Both the inclusion `𝔭 ↪ 𝔤` and the
differential `dπ : 𝔭 → 𝔩` are identities. -/
def gmParabolicLieDatum : Bun.ParabolicLieDatum
    gmConeDatum gmConeDatum (𝟙 gmA1) (𝟙 gmA1) where
  lie := lieA1
  modObj := trivialModObj gmA1 lieA1
  toG := 𝟙 _
  mono_toG := ⟨fun p q hpq ↦
    (Category.comp_id p).symm.trans (hpq.trans (Category.comp_id q))⟩
  smul_toG := by
    let := trivialModObj gmA1 lieA1
    change
      ModObj.smul (M := gmA1) (X := lieA1) ≫ 𝟙 lieA1 =
        (𝟙 gmA1 ⊗ₘ 𝟙 lieA1) ≫
          ModObj.smul (M := gmA1) (X := lieA1)
    rw [id_tensorHom_id, Category.id_comp, Category.comp_id]
  toL := 𝟙 _
  smul_toL := by
    let := trivialModObj gmA1 lieA1
    change
      ModObj.smul (M := gmA1) (X := lieA1) ≫ 𝟙 lieA1 =
        (𝟙 gmA1 ⊗ₘ 𝟙 lieA1) ≫
          ModObj.smul (M := gmA1) (X := lieA1)
    rw [id_tensorHom_id, Category.id_comp, Category.comp_id]
  zero := zeroSec
  zero_toG :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  zero_toL :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  ofL := 𝟙 _
  ofL_toL := Category.comp_id _

section Transport

open CartesianMonoidalCategory
open Functor.LaxMonoidal
open scoped Obj

variable {P Q : Type*} [Category P] [Category Q]
variable [CartesianMonoidalCategory P] [CartesianMonoidalCategory Q]
variable (Φ : P ⥤ Q) [Φ.Monoidal] (N U : P) [MonObj N] [ModObj N U]

/-- Auxiliary: if `N` acts on `U` and `Φ` is monoidal, then `Φ N` acts on `Φ U`. -/
abbrev mapModObj :
    ModObj (Φ.obj N) (Φ.obj U) where
  smul :=
    μ Φ N U ≫ Φ.map (ModObj.smul (M := N) (X := U))
  one_smul := by
    have unit_act : (MonObj.one (X := N) ▷ U ≫ ModObj.smul (M := N) (X := U)) =
        (λ_ U).hom := ModObj.one_smul (M := N) U
    change (_ ≫ _) ▷ Φ.obj U ≫ _ = (λ_ (Φ.obj U)).hom
    rw [comp_whiskerRight, Category.assoc,
      μ_natural_left_assoc, ← Φ.map_comp, unit_act, left_unitality]
  mul_smul := by
    have assoc_act : (MonObj.mul (X := N) ▷ U ≫ ModObj.smul (M := N) (X := U)) =
        (α_ N N U).hom ≫
          N ◁ ModObj.smul (M := N) (X := U) ≫ ModObj.smul (M := N) (X := U) :=
      ModObj.mul_smul (M := N) U
    change (_ ≫ _) ▷ Φ.obj U ≫ _ =
      (α_ (Φ.obj N) (Φ.obj N) (Φ.obj U)).hom ≫ Φ.obj N ◁ _ ≫ _
    rw [comp_whiskerRight, Category.assoc,
      μ_natural_left_assoc, ← Φ.map_comp, assoc_act, Φ.map_comp, Φ.map_comp,
      associativity_assoc, MonoidalCategory.whiskerLeft_comp]
    simp only [μ_natural_right_assoc, Category.assoc]

end Transport

open HopfAlgebra TensorProduct

section Bor
variable (k : Type) [CommRing k]

/-- The determinant `a d`, as an element of `k[a, b, d]`. -/
def dB : MvPolynomial (Fin 3) k :=
  MvPolynomial.X 0 * MvPolynomial.X 2

/-- Functions on the Borel subgroup `B = {(a, b; 0, d)} ⊆ GL₂` of upper triangular matrices:
the ring `k[B] = k[a, b, d, (a d)⁻¹]`. -/
def Bor :=
  Localization.Away (dB k)

instance : CommRing (Bor k) :=
  inferInstanceAs (CommRing (Localization.Away (dB k)))

instance : Algebra
    (MvPolynomial (Fin 3) k) (Bor k) := inferInstanceAs (Algebra _ (Localization.Away (dB k)))

instance :
    IsLocalization.Away (dB k) (Bor k) :=
  inferInstanceAs (IsLocalization.Away (dB k)
    (Localization.Away (dB k)))

instance : Algebra k (Bor k) :=
  ((algebraMap (MvPolynomial (Fin 3) k) (Bor k)).comp
    (algebraMap k _)).toAlgebra

instance : IsScalarTower k
    (MvPolynomial (Fin 3) k) (Bor k) :=
  .of_algebraMap_eq fun _ ↦ rfl

variable {k}

/-- The matrix coordinates on `B`: `a`, `b`, `d` for `j = 0, 1, 2` respectively. -/
def y (j : Fin 3) : Bor k :=
  algebraMap (MvPolynomial (Fin 3) k) (Bor k) (MvPolynomial.X j)

/-- The inverse determinant `(a d)⁻¹`. -/
def uinv : Bor k :=
  IsLocalization.Away.invSelf (dB k)

lemma ad_mul_uinv :
    y 0 * y 2 * (uinv : Bor k) = 1 := by
  have det : (y 0 * y 2 : Bor k) = algebraMap (MvPolynomial (Fin 3) k) (Bor k) (dB k) := by
    simp [dB, y]
  rw [det]
  exact IsLocalization.Away.mul_invSelf (dB k)

lemma bor_ext {R : Type*} [CommRing R] [Algebra k R]
    {p q : Bor k →ₐ[k] R} (agree : ∀ j, p (y j) = q (y j)) :
    p = q := by
  have onPoly : p.comp (IsScalarTower.toAlgHom k _ (Bor k)) =
      q.comp (IsScalarTower.toAlgHom k _ (Bor k)) :=
    MvPolynomial.algHom_ext agree
  refine AlgHom.coe_ringHom_injective
    (IsLocalization.ringHom_ext (Submonoid.powers (dB k)) ?_)
  exact congrArg AlgHom.toRingHom onPoly

/-- The homomorphism `k[B] → R` of `k`-algebras with `(a, b, d) ↦ w`; it exists as soon as
`w 0 * w 2` is invertible. -/
def liftBor {R : Type*} [CommRing R] [Algebra k R]
    (w : Fin 3 → R) (hw : IsUnit (w 0 * w 2)) : Bor k →ₐ[k] R :=
  IsLocalization.Away.liftAlgHom (dB k)
    (f := MvPolynomial.aeval w)
    (by simpa only [MvPolynomial.aeval_X, map_mul, dB] using hw)

@[simp]
lemma liftBor_y {R : Type*} [CommRing R] [Algebra k R]
    (w : Fin 3 → R) (hw : IsUnit (w 0 * w 2)) (j : Fin 3) :
    liftBor w hw (y j : Bor k) = w j := by
  simp [y, liftBor]

lemma isUnit_y0_y2 :
    IsUnit (y 0 * y 2 : Bor k) :=
  IsUnit.of_mul_eq_one uinv ad_mul_uinv

/-- Matrix multiplication on functions: `a ↦ a ⊗ a`, `b ↦ a ⊗ b + b ⊗ d`, `d ↦ d ⊗ d`. -/
def comulBor :
    Bor k →ₐ[k] Bor k ⊗[k] Bor k :=
  liftBor
    ![y 0 ⊗ₜ y 0, y 0 ⊗ₜ y 1 + y 1 ⊗ₜ y 2, y 2 ⊗ₜ y 2]
    (by
      simp only [Algebra.TensorProduct.tmul_mul_tmul, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      refine IsUnit.of_mul_eq_one (uinv ⊗ₜ uinv) ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul, ad_mul_uinv, Algebra.TensorProduct.one_def])

/-- Evaluation at the identity matrix: `a` and `d` go to `1`, and `b` goes to `0`. -/
def counitBor : Bor k →ₐ[k] k :=
  liftBor ![1, 0, 1] (by simp)

lemma comulBor_y (j : Fin 3) :
    comulBor (y j : Bor k) =
      ![y 0 ⊗ₜ y 0, y 0 ⊗ₜ y 1 + y 1 ⊗ₜ y 2, y 2 ⊗ₜ y 2] j :=
  liftBor_y _ _ _

lemma counitBor_y (j : Fin 3) :
    counitBor (y j : Bor k) = ![1, 0, 1] j :=
  liftBor_y _ _ _

instance : Bialgebra k (Bor k) :=
  Bialgebra.ofAlgHom comulBor counitBor
    (bor_ext fun i => by
      fin_cases i <;> simp [comulBor_y, tmul_add, add_tmul, add_assoc])
    (bor_ext fun i => by
      fin_cases i <;> simp [comulBor_y, counitBor_y])
    (bor_ext fun i => by
      fin_cases i <;> simp [comulBor_y, counitBor_y])

lemma comul_y (j : Fin 3) :
    Bialgebra.comulAlgHom k (Bor k) (y j) =
      ![y 0 ⊗ₜ y 0, y 0 ⊗ₜ y 1 + y 1 ⊗ₜ y 2, y 2 ⊗ₜ y 2] j :=
  comulBor_y j

@[simp]
lemma coalg_comul_y (j : Fin 3) :
    Coalgebra.comul (R := k) (y j : Bor k) =
      ![y 0 ⊗ₜ y 0, y 0 ⊗ₜ y 1 + y 1 ⊗ₜ y 2, y 2 ⊗ₜ y 2] j :=
  comulBor_y j

@[simp]
lemma coalg_counit_y (j : Fin 3) :
    Coalgebra.counit (R := k) (y j : Bor k) = ![1, 0, 1] j :=
  counitBor_y j

lemma counit_y (j : Fin 3) :
    Bialgebra.counitAlgHom k (Bor k) (y j) = ![1, 0, 1] j :=
  counitBor_y j

/-- Matrix inversion on functions: `a ↦ a⁻¹`, `b ↦ -b (a d)⁻¹`, `d ↦ d⁻¹`. -/
def antipodeBor :
    Bor k →ₐ[k] Bor k :=
  liftBor ![y 2 * uinv, -y 1 * uinv, y 0 * uinv] (by
    refine IsUnit.of_mul_eq_one (y 0 * y 2) ?_
    simp only [Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (y 0 * y 2 * uinv + 1) * ad_mul_uinv (k := k))

lemma antipodeBor_y (j : Fin 3) :
    antipodeBor (y j : Bor k) =
      ![y 2 * uinv, -y 1 * uinv, y 0 * uinv] j :=
  liftBor_y _ _ _

instance :
    HopfAlgebra k (Bor k) :=
  HopfAlgebra.ofAlgHom antipodeBor
    (bor_ext fun i => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, comul_y, counit_y]
      fin_cases i <;> simp [antipodeBor] <;>
        first
          | ring1
          | linear_combination ad_mul_uinv (k := k))
    (bor_ext fun i => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, comul_y, counit_y]
      fin_cases i <;> simp [antipodeBor] <;>
        first
          | ring1
          | linear_combination ad_mul_uinv (k := k))

lemma comul_uinv :
    Bialgebra.comulAlgHom k (Bor k) uinv =
      uinv ⊗ₜ uinv := by
  -- an inverse of `Δ(a d) = (a ⊗ a) (d ⊗ d)` is unique, and both sides are one
  have tensorInv :
      (y 0 ⊗ₜ[k] y 0) * (y 2 ⊗ₜ y 2) * (uinv ⊗ₜ uinv) = (1 : Bor k ⊗[k] Bor k) := by
    rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, ad_mul_uinv]
  have comulInv := congrArg (Bialgebra.comulAlgHom k (Bor k)) (ad_mul_uinv (k := k))
  simp only [comul_y, map_mul, map_one, Matrix.cons_val_two, Matrix.cons_val_zero,
    Matrix.head_cons, Matrix.tail_cons] at comulInv
  linear_combination (uinv ⊗ₜ[k] uinv) * comulInv -
    Bialgebra.comulAlgHom k (Bor k) uinv * tensorInv

lemma counit_uinv :
    Bialgebra.counitAlgHom k (Bor k) uinv = 1 := by
  have image := congrArg (Bialgebra.counitAlgHom k (Bor k)) (ad_mul_uinv (k := k))
  simpa [counit_y] using image

@[simp]
lemma coalg_comul_uinv :
    Coalgebra.comul (R := k) (uinv : Bor k) =
      uinv ⊗ₜ uinv :=
  comul_uinv

@[simp]
lemma coalg_counit_uinv :
    Coalgebra.counit (R := k) (uinv : Bor k) = 1 :=
  counit_uinv

end Bor

section Adjoint

open MvPolynomial Opposite

/-- Auxiliary: the ring `ℚ[s, t, u]` of functions on the Lie algebra `𝔟`, whose elements are the
matrices `(s, t; 0, u)`. -/
abbrev LieB :=
  MvPolynomial (Fin 3) ℚ

/-- Auxiliary: the adjoint action on functions. For `g = (a, b; 0, d)` the action takes
`(s, t; 0, u)` to `(s, (a t + b (u - s)) d⁻¹; 0, u)`. -/
def adCoact :
    LieB →ₐ[ℚ] Bor ℚ ⊗[ℚ] LieB :=
  aeval
    ![1 ⊗ₜ X 0,
      (y 0 * y 0 * uinv) ⊗ₜ X 1 +
        (y 1 * y 0 * uinv) ⊗ₜ (X 2 - X 0),
      1 ⊗ₜ X 2]

/-- Auxiliary: the Borel `B` in the opposite of the category of `ℚ`-algebras. -/
abbrev oB :
    (CommAlgCat.{0} ℚ)ᵒᵖ :=
  op (CommAlgCat.of ℚ (Bor ℚ))

/-- Auxiliary: the Lie algebra `𝔟` in the opposite of the category of `ℚ`-algebras. -/
abbrev oLie :
    (CommAlgCat.{0} ℚ)ᵒᵖ :=
  op (CommAlgCat.of ℚ LieB)

/-- Auxiliary: the map `p ↦ (p ⊗ 1) ⊗ 1` into the first factor. -/
abbrev E1 :
    Bor ℚ →ₐ[ℚ] (Bor ℚ ⊗[ℚ] Bor ℚ) ⊗[ℚ] LieB :=
  Algebra.TensorProduct.includeLeft.comp
    Algebra.TensorProduct.includeLeft

/-- Auxiliary: the map `q ↦ (1 ⊗ q) ⊗ 1` into the second factor. -/
abbrev E2 :
    Bor ℚ →ₐ[ℚ] (Bor ℚ ⊗[ℚ] Bor ℚ) ⊗[ℚ] LieB :=
  Algebra.TensorProduct.includeLeft.comp
    Algebra.TensorProduct.includeRight

/-- Auxiliary: the map `f ↦ (1 ⊗ 1) ⊗ f` into the third factor. -/
abbrev E3 :
    LieB →ₐ[ℚ] (Bor ℚ ⊗[ℚ] Bor ℚ) ⊗[ℚ] LieB :=
  Algebra.TensorProduct.includeRight

lemma tmul3 (p q : Bor ℚ) (f : LieB) :
    (p ⊗ₜ[ℚ] q) ⊗ₜ[ℚ] f =
      E1 p * E2 q * E3 f := by
  simp

/-- Auxiliary: the adjoint action makes `𝔟` a module object over `B`. -/
instance adModObj :
    ModObj oB oLie where
  smul :=
    (CommAlgCat.ofHom adCoact).op
  one_smul := by
    refine Quiver.Hom.unop_inj (CommAlgCat.hom_ext ?_)
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [adCoact] <;> rfl
  mul_smul := by
    have det₂ := congrArg E2 (ad_mul_uinv (k := ℚ))
    simp only [map_mul, map_one] at det₂
    refine Quiver.Hom.unop_inj (CommAlgCat.hom_ext ?_)
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;>
      simp [adCoact, tmul_add, tmul_sub, add_tmul,
        add_mul, Algebra.TensorProduct.one_def, Algebra.TensorProduct.tmul_mul_tmul]
    -- `simp` settles `s` and `u`; the coordinate `t` needs the determinant
    simp only [map_one, map_mul, tmul3]
    linear_combination E1 (y 1) * E1 (y 0) * E1 uinv * (E3 (X 2) - E3 (X 0)) * det₂

/-- Auxiliary: on functions, the action of `B` on `𝔟` is `adCoact`. -/
lemma adModObj_smul :
    ModObj.smul (M := oB) (X := oLie) =
      (CommAlgCat.ofHom adCoact).op :=
  rfl

end Adjoint

section Transport

open CartesianMonoidalCategory
open Functor.LaxMonoidal
open scoped Obj

variable {P Q : Type*} [Category P] [Category Q]
variable [CartesianMonoidalCategory P] [CartesianMonoidalCategory Q]
variable (Φ : P ⥤ Q) [Φ.Monoidal] {N U : P} [MonObj N] [ModObj N U]

lemma map_const {Z : P} (u : 𝟙_ P ⟶ U) :
    toUnit (Φ.obj Z) ≫ ε Φ ≫ Φ.map u =
      Φ.map (toUnit Z ≫ u) := by
  rw [Φ.map_comp, Functor.Monoidal.toUnit_ε_assoc]

lemma map_lift_const {Z : P} (m : Z ⟶ N) (u : 𝟙_ P ⟶ U) :
    letI := mapModObj Φ N U
    lift (Φ.map m) (toUnit (Φ.obj Z) ≫ ε Φ ≫ Φ.map u) ≫
        ModObj.smul (M := Φ.obj N) =
      Φ.map (lift m (toUnit Z ≫ u) ≫
        ModObj.smul (M := N) (X := U)) := by
  rw [map_const]
  change CartesianMonoidalCategory.lift _ _ ≫
    μ Φ N U ≫ Φ.map _ = _
  rw [Functor.Monoidal.lift_μ_assoc, ← Φ.map_comp]

end Transport

section Schemes

open MvPolynomial Opposite
open CartesianMonoidalCategory
open Functor.LaxMonoidal
open scoped Obj

/-- Auxiliary: the ring `ℚ[τ, τ⁻¹]` of functions on `𝔾_m`, as a localization of `ℚ[τ]`. -/
def GmR :=
  Localization.Away (Polynomial.X : Polynomial ℚ)

instance : CommRing GmR :=
  inferInstanceAs (CommRing
    (Localization.Away (Polynomial.X : Polynomial ℚ)))

instance :
    Algebra (Polynomial ℚ) GmR :=
  inferInstanceAs (Algebra _
    (Localization.Away (Polynomial.X : Polynomial ℚ)))

instance :
    IsLocalization.Away (Polynomial.X : Polynomial ℚ) GmR :=
  inferInstanceAs (IsLocalization.Away _
    (Localization.Away (Polynomial.X : Polynomial ℚ)))

instance : Algebra ℚ GmR :=
  ((algebraMap (Polynomial ℚ) GmR).comp
    (algebraMap ℚ _)).toAlgebra

instance :
    IsScalarTower ℚ (Polynomial ℚ) GmR :=
  .of_algebraMap_eq fun _ ↦ rfl

/-- Auxiliary: the coordinate function `τ` of `𝔾_m`, a unit. -/
def tau : GmR :=
  algebraMap (Polynomial ℚ) GmR Polynomial.X

lemma isUnit_tau :
    IsUnit tau :=
  IsLocalization.Away.algebraMap_isUnit _

lemma gm_ext {R : Type*} [CommRing R] [Algebra ℚ R]
    {p q : GmR →ₐ[ℚ] R} (agree : p tau = q tau) :
    p = q := by
  have onPoly : p.comp (IsScalarTower.toAlgHom ℚ _ GmR) =
      q.comp (IsScalarTower.toAlgHom ℚ _ GmR) :=
    Polynomial.algHom_ext agree
  have onRing := congrArg AlgHom.toRingHom onPoly
  exact AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext
    (Submonoid.powers (Polynomial.X : Polynomial ℚ)) onRing)

/-- Auxiliary: the homomorphism `ℚ[τ, τ⁻¹] → R` of `ℚ`-algebras with `τ ↦ r`, for a unit `r`. -/
def liftGm {R : Type*} [CommRing R] [Algebra ℚ R]
    (r : R) (hr : IsUnit r) : GmR →ₐ[ℚ] R :=
  IsLocalization.Away.liftAlgHom
    (Polynomial.X : Polynomial ℚ)
    (f := Polynomial.aeval r)
    (by simpa using hr)

@[simp]
lemma liftGm_tau {R : Type*} [CommRing R] [Algebra ℚ R]
    (r : R) (hr : IsUnit r) :
    liftGm r hr tau = r := by
  simp [tau, liftGm]

@[simp]
lemma liftGm_X {R : Type*} [CommRing R] [Algebra ℚ R]
    (r : R) (hr : IsUnit r) :
    liftGm r hr
        (algebraMap (Polynomial ℚ) GmR Polynomial.X) = r :=
  liftGm_tau r hr

/-- Auxiliary: the inclusion `𝔫 = {(0, t; 0, 0)} ↪ 𝔟` on functions: `t ↦ τ`, while `s` and `u`
vanish. -/
def coneAlg :
    LieB →ₐ[ℚ] Polynomial ℚ :=
  aeval ![0, Polynomial.X, 0]

/-- Auxiliary: `a/d` is a unit of `ℚ[B]`, with inverse `d/a`. -/
lemma isUnit_ratio :
    IsUnit (y 0 * y 0 * uinv : Bor ℚ) := by
  refine IsUnit.of_mul_eq_one (y 2 * y 2 * uinv) ?_
  linear_combination (1 + y 0 * y 2 * uinv) * ad_mul_uinv (k := ℚ)

/-- Auxiliary: the orbit map on functions, with `τ ↦ a/d`. -/
def orbitAlg :
    GmR →ₐ[ℚ] Bor ℚ :=
  liftGm (y 0 * y 0 * uinv) isUnit_ratio

/-- Auxiliary: the section `τ ↦ (τ, 0; 0, 1)` of the orbit map, on functions. -/
def orbitSec :
    Bor ℚ →ₐ[ℚ] GmR :=
  liftBor ![tau, 0, 1]
    (by simpa using isUnit_tau)

lemma orbitSec_comp :
    orbitSec.comp orbitAlg =
      AlgHom.id ℚ GmR := by
  have det := congrArg orbitSec (ad_mul_uinv (k := ℚ))
  simp only [map_mul, map_one, orbitSec, liftBor_y] at det
  refine gm_ext ?_
  simp only [AlgHom.comp_apply, AlgHom.id_apply, orbitAlg, liftGm_tau,
    map_mul, orbitSec, liftBor_y]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at det ⊢
  linear_combination tau * det

/-- Auxiliary: `Spec`, as a functor to `ℚ`-schemes from the opposite of `ℚ`-algebras. -/
abbrev F :
    (CommAlgCat.{0} ℚ)ᵒᵖ ⥤ Over (Spec ringQ) :=
  algSpec ringQ

instance :
    F.Braided :=
  braidedAlgSpec (R := ringQ)

instance :
    F.PreservesMonomorphisms := by
  have limits : PreservesLimitsOfSize.{0, 0} F :=
    preservesLimitsOfSize_algSpec
  exact preservesMonomorphisms_of_preservesLimitsOfShape _

/-- Auxiliary: the nilradical `𝔫 ≅ 𝔸¹` in the opposite of the category of `ℚ`-algebras. -/
abbrev oCone :
    (CommAlgCat.{0} ℚ)ᵒᵖ :=
  op (CommAlgCat.of ℚ (Polynomial ℚ))

/-- Auxiliary: the orbit `𝔾_m` in the opposite of the category of `ℚ`-algebras. -/
abbrev oOrb :
    (CommAlgCat.{0} ℚ)ᵒᵖ :=
  op (CommAlgCat.of ℚ GmR)

instance :
    Epi (CommAlgCat.ofHom coneAlg) :=
  ⟨fun f g hfg => CommAlgCat.hom_ext (Polynomial.algHom_ext (by
    simpa [coneAlg] using congrArg (fun r => r.hom (X 1)) hfg))⟩

instance :
    Epi (CommAlgCat.ofHom
      (IsScalarTower.toAlgHom ℚ (Polynomial ℚ) GmR)) :=
  ⟨fun f g hfg => CommAlgCat.hom_ext (gm_ext (by
    simpa [tau] using congrArg (fun r => r.hom Polynomial.X) hfg))⟩

/-- Auxiliary: the morphism `𝔫 ↪ 𝔟` of `(CommAlgCat ℚ)ᵒᵖ`. -/
abbrev iCone :
    oCone ⟶ oLie :=
  (CommAlgCat.ofHom coneAlg).op

/-- Auxiliary: the point `0` of `𝔫`. -/
abbrev zCone : 𝟙_ _ ⟶ oCone :=
  (CommAlgCat.ofHom (Polynomial.aeval (0 : ℚ)) :
    CommAlgCat.of ℚ (Polynomial ℚ) ⟶ 𝟙_ _).op

/-- Auxiliary: the open immersion `𝔾_m ↪ 𝔫`, given by `τ ↦ τ`. -/
abbrev iOrb :
    oOrb ⟶ oCone :=
  (CommAlgCat.ofHom
    (IsScalarTower.toAlgHom ℚ (Polynomial ℚ) GmR)).op

/-- Auxiliary: the point `τ = 1` of `𝔾_m`, which stands for the matrix `E₁₂`. -/
abbrev rOrb : 𝟙_ _ ⟶ oOrb :=
  (CommAlgCat.ofHom (liftGm (1 : ℚ) isUnit_one) :
    CommAlgCat.of ℚ GmR ⟶ 𝟙_ _).op

/-- Auxiliary: the orbit map `B → 𝔾_m`, `(a, b; 0, d) ↦ a/d`. -/
abbrev oMap :
    oB ⟶ oOrb :=
  (CommAlgCat.ofHom orbitAlg).op

/-- Auxiliary: `B` as a group scheme over `ℚ`. -/
instance borGrp :
    GrpObj (F.obj oB) :=
  Functor.grpObjObj

/-- The Borel `B ⊂ GL₂` of upper triangular matrices over `ℚ` as a nilpotent-cone datum. Its Lie
algebra is `𝔤 = 𝔟 = {(s, t; 0, u)}`, and `g = (a, b; 0, d)` acts by
`Ad_g (s, t; 0, u) = (s, (a t + b (u - s)) d⁻¹; 0, u)`. The invariant polynomials are generated
by `s` and `u`, so the nilpotent cone they cut out is `𝒩 = 𝔫 = {(0, t; 0, 0)} ≅ 𝔸¹`, which
contains `0`. -/
def borConeDatum :
    Bun.NilpotentConeDatum (F.obj oB) where
  lie := F.obj oLie
  modObj := mapModObj F oB oLie
  cone := F.obj oCone
  incl := F.map iCone
  mono_incl := F.map_mono _
  zero := ε F ≫ F.map zCone
  smul_zero := by
    rw [← F.map_id, Category.assoc,
      ← F.map_comp, map_lift_const, map_const]
    congr 1
    refine Quiver.Hom.unop_inj (CommAlgCat.hom_ext ?_)
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [adModObj_smul, adCoact, coneAlg]

/-- The regular nilpotent orbit for the Borel `B ⊂ GL₂` of upper triangular matrices over `ℚ`.
It is `C = B · E₁₂ = {(0, t; 0, 0) : t ≠ 0} ≅ 𝔾_m` inside the nilpotent cone `𝒩 = 𝔫`, with
representative `A = E₁₂`, the point `t = 1`. Since `Ad_g E₁₂ = (a/d) E₁₂`, the orbit map is
`(a, b; 0, d) ↦ a/d`, and the section `t ↦ (t, 0; 0, 1)` shows that it is onto `C`. -/
def borOrbit :
    Bun.NilpotentOrbit borConeDatum where
  orbit := F.obj oOrb
  incl := F.map iOrb
  mono_incl := F.map_mono _
  rep := ε F ≫ F.map rOrb
  orbitMap := F.map oMap
  orbitMap_incl := by
    dsimp only [borConeDatum]
    rw [← F.map_id, Category.assoc,
      ← F.map_comp, ← F.map_comp, ← F.map_comp]
    let := mapModObj F oB oLie
    change F.map (oMap ≫ iOrb ≫ iCone) =
      CartesianMonoidalCategory.lift (F.map (𝟙 oB))
          (toUnit (F.obj oB) ≫ ε F ≫
            F.map (rOrb ≫ iOrb ≫ iCone)) ≫
        ModObj.smul (M := F.obj oB)
          (X := F.obj oLie)
    rw [map_lift_const]
    congr 1
    refine Quiver.Hom.unop_inj (CommAlgCat.hom_ext ?_)
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [adModObj_smul, adCoact, coneAlg, orbitAlg]
  surjective_orbitMap := by
    change Surjective
      (Spec.map (CommRingCat.ofHom orbitAlg.toRingHom))
    have retract : Spec.map (CommRingCat.ofHom orbitSec.toRingHom) ≫ Spec.map
        (CommRingCat.ofHom orbitAlg.toRingHom) = 𝟙 _ := by
      rw [← Spec.map_id, ← Spec.map_comp]
      congr 1
      ext r
      exact DFunLike.congr_fun orbitSec_comp r
    have onto : Surjective (Spec.map (CommRingCat.ofHom orbitSec.toRingHom) ≫ Spec.map
        (CommRingCat.ofHom orbitAlg.toRingHom)) := by
      rw [retract]
      infer_instance
    exact Surjective.of_comp
      (Spec.map (CommRingCat.ofHom orbitSec.toRingHom)) _

end Schemes

section Stabilizer

open CartesianMonoidalCategory
open scoped MonObj

variable {E : Type*} [Category E]
variable [CartesianMonoidalCategory E] [HasEqualizers E]
variable (H Y : E) [GrpObj H] [ModObj H Y] (pt : 𝟙_ E ⟶ Y)

/-- Auxiliary: the stabilizer in `H` of a point `pt` of `Y`: the locus where `h ↦ h · pt` agrees
with the constant map `h ↦ pt`. -/
abbrev stab : E :=
  equalizer
    (lift (𝟙 H) (toUnit H ≫ pt) ≫
      ModObj.smul (M := H) (X := Y))
    (toUnit H ≫ pt)

omit [HasEqualizers E] in
variable {H Y pt} in
lemma act_comp {Z : E} (h : Z ⟶ H) :
    h ≫ (lift (𝟙 H) (toUnit H ≫ pt) ≫
        ModObj.smul (M := H) (X := Y)) =
      h • (toUnit Z ≫ pt) := by
  rw [comp_lift_assoc, Category.comp_id, comp_toUnit_assoc, Hom.smul_def]

/-- Auxiliary: the presheaf of groups which sends `Z` to the stabilizer of `pt` in `H(Z)`. -/
def stabFunctor :
    Eᵒᵖ ⥤ GrpCat where
  obj Z := GrpCat.of
    (MulAction.stabilizer (Z.unop ⟶ H) (toUnit Z.unop ≫ pt))
  map {Z Z'} s := GrpCat.ofHom
    { toFun h := ⟨s.unop ≫ h.1, by
        have fixed : h.1 • (toUnit Z.unop ≫ pt) = toUnit Z.unop ≫ pt := h.2
        rw [MulAction.mem_stabilizer_iff, ← comp_toUnit s.unop,
          Category.assoc, ← ModObj.comp_smul, fixed]⟩
      map_one' :=
        Subtype.ext (MonObj.comp_one _)
      map_mul' h h' := Subtype.ext (MonObj.comp_mul _ _ _) }
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun h => Subtype.ext (Category.id_comp h.1))
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun h => Subtype.ext (Category.assoc _ _ h.1))

/-- Auxiliary: the equalizer `stab` represents the presheaf of stabilizers. -/
def stabRepr :
    (stabFunctor H Y pt ⋙ forget _).RepresentableBy
      (stab H Y pt) where
  homEquiv {Z} :=
    { toFun r := ⟨r ≫ equalizer.ι _ _, by
        change (r ≫ equalizer.ι _ _) • (toUnit Z ≫ pt) = toUnit Z ≫ pt
        rw [← act_comp, Category.assoc r, equalizer.condition]
        simp only [comp_toUnit_assoc]⟩
      invFun h := equalizer.lift h.1 (by
        rw [act_comp, comp_toUnit_assoc]
        exact h.2)
      left_inv r := equalizer.hom_ext (equalizer.lift_ι _ _)
      right_inv h := Subtype.ext (equalizer.lift_ι _ _) }
  homEquiv_comp r s := Subtype.ext (Category.assoc _ _ _)

/-- Auxiliary: the group structure on `stab`, carried over from the presheaf of stabilizers. -/
abbrev stabGrp :
    GrpObj (stab H Y pt) :=
  GrpObj.ofRepresentableBy _ _ (stabRepr H Y pt)

/-- Auxiliary: the inclusion of the stabilizer in `H` is a homomorphism of group objects. -/
lemma stab_isMonHom :
    letI := stabGrp H Y pt
    IsMonHom (equalizer.ι
      (lift (𝟙 H) (toUnit H ≫ pt) ≫
        ModObj.smul (M := H) (X := Y))
      (toUnit H ≫ pt)) := by
  let := stabGrp H Y pt
  refine ⟨?_, ?_⟩
  · have one_val := congrArg Subtype.val
      (((stabRepr H Y pt).homEquiv
        (X := 𝟙_ E)).apply_symm_apply 1)
    refine one_val.trans ?_
    change (1 : 𝟙_ E ⟶ H) = _
    rw [Hom.one_def, toUnit_unique (toUnit (𝟙_ E)) (𝟙 (𝟙_ E)),
      Category.id_comp]
  · have mul_val := congrArg Subtype.val
      (((stabRepr H Y pt).homEquiv
        (X := stab H Y pt ⊗ stab H Y pt)).apply_symm_apply
          ((stabRepr H Y pt).homEquiv (fst _ _) *
            (stabRepr H Y pt).homEquiv (snd _ _)))
    refine mul_val.trans ?_
    change CartesianMonoidalCategory.lift
        (fst _ _ ≫ equalizer.ι _ _) (snd _ _ ≫ equalizer.ι _ _) ≫ _ = _
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    all_goals simp

end Stabilizer

/-- The centralizer `Z(E₁₂) = {(a, b; 0, a)}` of `A = E₁₂` in the Borel `B ⊂ GL₂` of upper
triangular matrices over `ℚ`. We take the stabilizer of `E₁₂` under the adjoint action, which is
the equalizer of `g ↦ Ad_g E₁₂` with the constant map `g ↦ E₁₂`; hence a `W`-point `g` of `B`
belongs to it if and only if `Ad_g E₁₂ = E₁₂`. -/
def borCentralizer :
    borOrbit.Centralizer where
  grp := stab (F.obj oB) borConeDatum.lie
    (borOrbit.rep ≫ borOrbit.incl ≫ borConeDatum.incl)
  grpObj := stabGrp _ _ _
  incl := equalizer.ι _ _
  isMonHom := stab_isMonHom _ _ _
  mono_incl := inferInstance
  mem_iff g := by
    refine ⟨?_, fun fixed => ?_⟩
    · rintro ⟨r, rfl⟩
      rw [← Hom.smul_def, ← act_comp,
        Category.assoc r, equalizer.condition]
      simp only
        [CartesianMonoidalCategory.comp_toUnit_assoc]
    · refine ⟨equalizer.lift g ?_,
        equalizer.lift_ι _ _⟩
      rw [act_comp,
        CartesianMonoidalCategory.comp_toUnit_assoc,
        Hom.smul_def]
      exact fixed

section Torus

open MvPolynomial

/-- Auxiliary: the polynomial `a d` in `ℚ[a, d]`, which is the determinant. -/
def dT :
    MvPolynomial (Fin 2) ℚ :=
  X 0 * X 1

/-- Auxiliary: the functions `ℚ[T] = ℚ[a, d, (a d)⁻¹]` on the diagonal torus
`T = {(a, 0; 0, d)} ⊂ GL₂`. -/
def Tor :=
  Localization.Away dT

instance :
    CommRing Tor :=
  inferInstanceAs
    (CommRing (Localization.Away dT))

instance :
    Algebra (MvPolynomial (Fin 2) ℚ) Tor :=
  inferInstanceAs
    (Algebra _ (Localization.Away dT))

instance :
    IsLocalization.Away dT Tor :=
  inferInstanceAs
    (IsLocalization.Away dT (Localization.Away dT))

instance :
    Algebra ℚ Tor :=
  ((algebraMap (MvPolynomial (Fin 2) ℚ) Tor).comp
    (algebraMap ℚ _)).toAlgebra

instance :
    IsScalarTower ℚ (MvPolynomial (Fin 2) ℚ) Tor :=
  .of_algebraMap_eq (fun _ => rfl)

/-- Auxiliary: the coordinate functions of `T`, with `z 0 = a` and `z 1 = d`. -/
def z (j : Fin 2) :
    Tor :=
  algebraMap (MvPolynomial (Fin 2) ℚ) Tor (X j)

/-- Auxiliary: the element `(a d)⁻¹` of `ℚ[T]`. -/
def winv :
    Tor :=
  IsLocalization.Away.invSelf dT

lemma ad_mul_winv :
    z 0 * z 1 * winv = 1 := by
  have det : z 0 * z 1 =
      algebraMap (MvPolynomial (Fin 2) ℚ) Tor dT := by
    simp [dT, z]
  rw [det]
  exact IsLocalization.Away.mul_invSelf dT

lemma tor_ext {R : Type*} [CommRing R] [Algebra ℚ R]
    {p q : Tor →ₐ[ℚ] R}
    (agree : ∀ j, p (z j) = q (z j)) :
    p = q := by
  have polys : p.comp (IsScalarTower.toAlgHom ℚ _ Tor) =
      q.comp (IsScalarTower.toAlgHom ℚ _ Tor) :=
    MvPolynomial.algHom_ext agree
  refine AlgHom.coe_ringHom_injective
    (IsLocalization.ringHom_ext (Submonoid.powers dT) ?_)
  exact congrArg AlgHom.toRingHom polys

/-- Auxiliary: the homomorphism `ℚ[T] → R` of `ℚ`-algebras with `(a, d) ↦ w`, for a pair `w`
whose product `w 0 * w 1` is a unit. -/
def liftTor {R : Type*} [CommRing R] [Algebra ℚ R]
    (w : Fin 2 → R) (hw : IsUnit (w 0 * w 1)) :
    Tor →ₐ[ℚ] R :=
  IsLocalization.Away.liftAlgHom dT
    (f := aeval w)
    (by simpa only [dT, map_mul, aeval_X] using hw)

@[simp]
lemma liftTor_z {R : Type*} [CommRing R] [Algebra ℚ R]
    (w : Fin 2 → R) (hw : IsUnit (w 0 * w 1)) (j : Fin 2) :
    liftTor w hw (z j) = w j := by
  simp [z, liftTor]

/-- Auxiliary: the comultiplication `a ↦ a ⊗ a`, `d ↦ d ⊗ d` of `ℚ[T]`. -/
def comulTor :
    Tor →ₐ[ℚ] Tor ⊗[ℚ] Tor :=
  liftTor
    ![z 0 ⊗ₜ z 0, z 1 ⊗ₜ z 1]
    (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Algebra.TensorProduct.tmul_mul_tmul]
      refine IsUnit.of_mul_eq_one (winv ⊗ₜ winv) ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul,
        ad_mul_winv, Algebra.TensorProduct.one_def])

/-- Auxiliary: the counit `a, d ↦ 1` of `ℚ[T]`, i.e. the value at the identity matrix. -/
def counitTor :
    Tor →ₐ[ℚ] ℚ :=
  liftTor ![1, 1] (by simp)

lemma comulTor_z (j : Fin 2) :
    comulTor (z j) =
      ![z 0 ⊗ₜ z 0, z 1 ⊗ₜ z 1] j :=
  liftTor_z _ _ j

lemma counitTor_z (j : Fin 2) :
    counitTor (z j) = ![1, 1] j :=
  liftTor_z _ _ j

instance :
    Bialgebra ℚ Tor :=
  Bialgebra.ofAlgHom
    comulTor counitTor
    (tor_ext fun i => by
      fin_cases i <;> simp [comulTor_z])
    (tor_ext fun i => by
      fin_cases i <;> simp [counitTor_z, comulTor_z])
    (tor_ext fun i => by
      fin_cases i <;> simp [counitTor_z, comulTor_z])

lemma comul_z (j : Fin 2) :
    Bialgebra.comulAlgHom ℚ Tor (z j) =
      ![z 0 ⊗ₜ z 0, z 1 ⊗ₜ z 1] j :=
  comulTor_z j

lemma counit_z (j : Fin 2) :
    Bialgebra.counitAlgHom ℚ Tor (z j) =
      ![1, 1] j :=
  counitTor_z j

/-- Auxiliary: the antipode `a ↦ a⁻¹`, `d ↦ d⁻¹` of `ℚ[T]`. -/
def antipodeTor :
    Tor →ₐ[ℚ] Tor :=
  liftTor
    ![z 1 * winv, z 0 * winv]
    (by
      refine IsUnit.of_mul_eq_one (z 0 * z 1) ?_
      simp only [Matrix.cons_val_one,
        Matrix.cons_val_zero]
      linear_combination (1 + z 0 * z 1 * winv) * ad_mul_winv)

instance :
    HopfAlgebra ℚ Tor :=
  HopfAlgebra.ofAlgHom
    antipodeTor
    (tor_ext fun i => by
      rw [AlgHom.comp_apply, comul_z,
        AlgHom.comp_apply, counit_z]
      fin_cases i <;> simp [antipodeTor] <;>
        first
          | ring1
          | linear_combination ad_mul_winv)
    (tor_ext fun i => by
      rw [AlgHom.comp_apply, comul_z,
        AlgHom.comp_apply, counit_z]
      fin_cases i <;> simp [antipodeTor] <;>
        first
          | ring1
          | linear_combination ad_mul_winv)

/-- Auxiliary: the Levi quotient `B ↠ T`, `(a, b; 0, d) ↦ (a, 0; 0, d)`, on functions. -/
def leviAlg :
    Tor →ₐ[ℚ] Bor ℚ :=
  liftTor ![y 0, y 2]
    (by simpa using isUnit_y0_y2 (k := ℚ))

/-- Auxiliary: `leviAlg` as a homomorphism of bialgebras, being compatible with the counits and
the comultiplications. -/
def leviBialg :
    Tor →ₐc[ℚ] Bor ℚ :=
  BialgHom.ofAlgHom
    leviAlg
    (tor_ext fun i => by
      rw [AlgHom.comp_apply, counit_z]
      fin_cases i <;> simp [leviAlg])
    (tor_ext fun i => by
      rw [AlgHom.comp_apply,
        AlgHom.comp_apply, comul_z]
      fin_cases i <;> simp [leviAlg])

/-- Auxiliary: the functions `ℚ[s, u]` on the Lie algebra `𝔱 = {(s, 0; 0, u)}`. -/
abbrev LieT :=
  MvPolynomial (Fin 2) ℚ

/-- Auxiliary: the projection `dπ : 𝔟 ↠ 𝔱`, `(s, t; 0, u) ↦ (s, 0; 0, u)`, on functions. -/
def leviLieAlg :
    LieT →ₐ[ℚ] LieB :=
  aeval ![X 0, X 2]

/-- Auxiliary: the Levi section on functions, dual to the inclusion `𝔱 ↪ 𝔟` of the diagonal
matrices. -/
def leviSecAlg :
    LieB →ₐ[ℚ] LieT :=
  aeval ![X 0, 0, X 1]

lemma leviSecAlg_comp :
    leviSecAlg.comp leviLieAlg =
      AlgHom.id ℚ LieT := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [leviLieAlg, leviSecAlg]

end Torus

section TorusSchemes

open MvPolynomial Opposite
open CartesianMonoidalCategory Functor.LaxMonoidal
open scoped Obj

/-- Auxiliary: the torus `T` in the opposite of the category of `ℚ`-algebras. -/
abbrev oT :
    (CommAlgCat.{0} ℚ)ᵒᵖ :=
  op (CommAlgCat.of ℚ Tor)

/-- Auxiliary: the Lie algebra `𝔱` in the opposite of the category of `ℚ`-algebras. -/
abbrev oLieT :
    (CommAlgCat.{0} ℚ)ᵒᵖ :=
  op (CommAlgCat.of ℚ LieT)

/-- Auxiliary: `T` as a group scheme over `ℚ`. -/
instance torGrp :
    GrpObj (F.obj oT) :=
  Functor.grpObjObj

/-- Auxiliary: the Levi quotient `B ↠ T` as a morphism of `(CommAlgCat ℚ)ᵒᵖ`. -/
abbrev oLevi :
    oB ⟶ oT :=
  (CommAlgCat.ofHom
    leviBialg.toAlgHom).op

/-- Auxiliary: the projection `dπ : 𝔟 ↠ 𝔱` as a morphism of `(CommAlgCat ℚ)ᵒᵖ`. -/
abbrev dLevi :
    oLie ⟶ oLieT :=
  (CommAlgCat.ofHom
    leviLieAlg).op

/-- Auxiliary: the point `0` of `𝔟`. -/
abbrev zLie :
    𝟙_ _ ⟶ oLie :=
  (CommAlgCat.ofHom
    (aeval (0 : Fin 3 → ℚ)) :
      CommAlgCat.of ℚ LieB ⟶ 𝟙_ _).op

/-- Auxiliary: the point `0` of `𝔱`. -/
abbrev zLieT :
    𝟙_ _ ⟶ oLieT :=
  (CommAlgCat.ofHom
    (aeval (0 : Fin 2 → ℚ)) :
      CommAlgCat.of ℚ LieT ⟶ 𝟙_ _).op

/-- The Levi quotient `π : B ↠ T` is a homomorphism of group schemes. -/
instance levi_isMonHom :
    IsMonHom (F.map oLevi) :=
  inferInstance

/-- The torus `T ⊂ GL₂` of diagonal matrices over `ℚ` as a nilpotent-cone datum. Its Lie algebra
is `𝔱 = {(s, 0; 0, u)} ≅ 𝔸²`, on which the commutative group `T` acts trivially. All of `ℚ[𝔱]` is
thus invariant, and the invariant polynomials cut out only the origin: `𝒩 = {0} ↪ 𝔱`. -/
def torConeDatum :
    Bun.NilpotentConeDatum (F.obj oT) where
  lie := F.obj oLieT
  modObj := trivialModObj
    (F.obj oT) (F.obj oLieT)
  cone := 𝟙_ _
  incl := ε F ≫ F.map zLieT
  mono_incl := ⟨fun r s _ => toUnit_unique r s⟩
  zero := 𝟙 _
  smul_zero := lift_snd _ _

/-- The Lie datum of the Borel `B = {(a, b; 0, d)}` as a parabolic subgroup of itself, with
`iP = 𝟙` and Levi quotient `π : B ↠ T = B/U`, `(a, b; 0, d) ↦ (a, 0; 0, d)`. Here `𝔭 = 𝔟` maps
identically to `𝔟`, while `dπ : 𝔟 ↠ 𝔱` is `(s, t; 0, u) ↦ (s, 0; 0, u)`. Since `Ad_g` for `g` in
`B` preserves the diagonal entries `s` and `u`, the map `dπ` is equivariant along `π`. -/
def borParabolicLieDatum :
    Bun.ParabolicLieDatum
      borConeDatum torConeDatum
      (𝟙 (F.obj oB)) (F.map oLevi) where
  lie := F.obj oLie
  modObj := mapModObj F oB oLie
  toG := 𝟙 _
  mono_toG := ⟨fun r s hrs =>
    (Category.comp_id r).symm.trans
      (hrs.trans (Category.comp_id s))⟩
  smul_toG := by
    let := mapModObj F oB oLie
    change ModObj.smul (M := F.obj oB)
          (X := F.obj oLie) ≫ 𝟙 (F.obj oLie) =
        (𝟙 (F.obj oB) ⊗ₘ 𝟙 (F.obj oLie)) ≫
          ModObj.smul (M := F.obj oB)
            (X := F.obj oLie)
    rw [id_tensorHom_id,
      Category.comp_id, Category.id_comp]
  toL := F.map dLevi
  smul_toL := by
    change (μ F oB oLie ≫
          F.map (ModObj.smul (M := oB) (X := oLie))) ≫
        F.map dLevi =
      (F.map oLevi ⊗ₘ F.map dLevi) ≫
        snd (F.obj oT) (F.obj oLieT)
    rw [tensorHom_snd,
      ← Functor.Monoidal.μ_snd F oB oLie,
      Category.assoc, Category.assoc,
      ← F.map_comp, ← F.map_comp]
    congr 2
    refine Quiver.Hom.unop_inj (CommAlgCat.hom_ext ?_)
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [adModObj_smul, adCoact, leviLieAlg]
  zero := ε F ≫ F.map zLie
  zero_toG := by
    change (ε F ≫ F.map zLie) ≫ 𝟙 _ =
      (ε F ≫ F.map zCone) ≫ F.map iCone
    rw [Category.comp_id,
      Category.assoc, ← F.map_comp]
    congr 2
    refine Quiver.Hom.unop_inj (CommAlgCat.hom_ext ?_)
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [coneAlg]
  zero_toL := by
    change (ε F ≫ F.map zLie) ≫ F.map dLevi =
      𝟙 _ ≫ ε F ≫ F.map zLieT
    rw [Category.id_comp,
      Category.assoc, ← F.map_comp]
    congr 2
    refine Quiver.Hom.unop_inj (CommAlgCat.hom_ext ?_)
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [leviLieAlg]
  ofL := F.map
    (CommAlgCat.ofHom leviSecAlg).op
  ofL_toL := by
    change F.map (CommAlgCat.ofHom leviSecAlg).op ≫
      F.map dLevi = 𝟙 (F.obj oLieT)
    rw [← F.map_comp, ← F.map_id]
    congr 1
    refine Quiver.Hom.unop_inj (CommAlgCat.hom_ext ?_)
    exact leviSecAlg_comp

end TorusSchemes

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Hitchin.Nilpotent

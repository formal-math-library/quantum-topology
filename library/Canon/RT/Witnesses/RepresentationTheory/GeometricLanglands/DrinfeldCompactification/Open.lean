import Canon.RepresentationTheory.GeometricLanglands.DrinfeldCompactification.Open
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import Mathlib.RingTheory.FinitePresentation

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.DrinfeldCompactification.Open

section General

variable {𝒞 : Type*} [Category 𝒞] [CartesianMonoidalCategory 𝒞]

/-- `H` acts on the product `H ⊗ T` by left multiplication on the first coordinate; the
second coordinate is fixed. -/
abbrev trivialModObj (H T : 𝒞) [GrpObj H] :
    ModObj H (H ⊗ T) where
  smul := (α_ H H T).inv ≫ μ ▷ T
  one_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [leftUnitor_hom, MonObj.one_eq_one, MonObj.mul_eq_mul, MonObj.comp_one,
        MonObj.comp_mul]
  mul_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [mul_assoc, MonObj.comp_mul, MonObj.mul_eq_mul]

/-- Along a monoid map `ψ : N → H`, the object `N` acts on `H` by the rule
`n · h = h ψ(n)⁻¹`. -/
abbrev rightInvModObj {N H : 𝒞} [GrpObj N] [GrpObj H]
    (ψ : N ⟶ H) [IsMonHom ψ] : ModObj N H where
  smul := snd N H * (fst N H ≫ ψ)⁻¹
  one_smul := by
    simp [GrpObj.comp_inv, leftUnitor_hom, MonObj.one_eq_one, MonObj.one_comp,
      MonObj.comp_one, MonObj.comp_mul]
  mul_smul := by
    simp [GrpObj.comp_inv, MonObj.mul_eq_mul, mul_assoc, MonObj.mul_comp,
      MonObj.comp_mul]

attribute [local instance] trivialModObj

variable (H T : 𝒞) [GrpObj H]

lemma trivial_smul :
    ModObj.smul (M := H) (X := H ⊗ T) = (α_ H H T).inv ≫ μ ▷ T :=
  rfl

lemma trivial_smul_snd :
    ModObj.smul (M := H) (X := H ⊗ T) ≫ snd H T =
      snd H (H ⊗ T) ≫ snd H T := by
  rw [trivial_smul H T]
  simp

/-- The torsor condition for `H ⊗ T` over `T`: the map `(g, h, t) ↦ ((g h, t), (h, t))`
has an inverse. -/
lemma isIso_trivial_shear [HasPullbacks 𝒞] :
    IsIso (pullback.lift
      (ModObj.smul (M := H) (X := H ⊗ T)) (snd H (H ⊗ T)) (trivial_smul_snd H T)) := by
  -- a pair `((a, t), (b, t))` comes from `(a b⁻¹, b, t)`
  refine ⟨lift
    ((pullback.fst (snd H T) (snd H T) ≫ fst H T) *
      (pullback.snd (snd H T) (snd H T) ≫ fst H T)⁻¹)
    (pullback.snd _ _), ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext <;>
      simp only [MonObj.comp_mul, GrpObj.comp_inv, Category.assoc, Category.id_comp, lift_fst,
        lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.lift_snd]
    simp [MonObj.comp_mul, MonObj.mul_eq_mul, trivial_smul]
  · apply pullback.hom_ext <;>
      simp only [Category.id_comp, Category.assoc, lift_snd, pullback.lift_fst,
        pullback.lift_snd]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [pullback.condition, trivial_smul, MonObj.comp_mul, MonObj.mul_eq_mul]

variable {H T}

/-- For `k : A → B` the induced map `H ⊗ A → H ⊗ B` is `H`-equivariant. -/
lemma isModHom_whiskerLeft {A B : 𝒞} (k : A ⟶ B) :
    IsModHom H (H ◁ k) :=
  ⟨by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.comp_mul, MonObj.mul_eq_mul, trivial_smul]⟩

omit [GrpObj H] in
/-- Pulling `H ⊗ B → B` back along `k : A → B` gives `H ⊗ A`. -/
lemma isPullback_whiskerLeft {A B : 𝒞} (k : A ⟶ B) :
    IsPullback (H ◁ k) (snd H A) (snd H B) k where
  w := by simp
  isLimit' := by
    refine ⟨PullbackCone.IsLimit.mk _ (fun s ↦ lift (s.fst ≫ fst H B) s.snd)
      (fun s ↦ ?_) (fun s ↦ ?_) (fun s l hl₁ hl₂ ↦ ?_)⟩
    · apply CartesianMonoidalCategory.hom_ext <;>
        first
        | (simp; done)
        | simpa using s.condition.symm
    · simp
    · apply CartesianMonoidalCategory.hom_ext <;>
        first
        | (simp [← hl₁]; done)
        | simpa using hl₂

section Scale

variable {K V : 𝒞} [GrpObj K]

/-- The endomorphism `(k, v) ↦ (k a(v), v)` of `K ⊗ V` attached to a map `a : V → K`. -/
def scale (a : V ⟶ K) : K ⊗ V ⟶ K ⊗ V :=
  lift (fst K V * (snd K V ≫ a)) (snd K V)

@[reassoc (attr := simp)]
lemma scale_fst (a : V ⟶ K) :
    scale a ≫ fst K V = fst K V * (snd K V ≫ a) := by
  rw [scale, lift_fst]

@[reassoc (attr := simp)]
lemma scale_snd (a : V ⟶ K) :
    scale a ≫ snd K V = snd K V := by
  rw [scale, lift_snd]

lemma scale_comp_scale (a b : V ⟶ K) :
    scale a ≫ scale b = scale (a * b) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [mul_assoc, MonObj.comp_mul]

lemma scale_one :
    scale (1 : V ⟶ K) = 𝟙 (K ⊗ V) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [MonObj.comp_one]

instance (a : V ⟶ K) : IsIso (scale a) :=
  ⟨scale a⁻¹,
    by rw [scale_comp_scale, mul_inv_cancel, scale_one],
    by rw [scale_comp_scale, inv_mul_cancel, scale_one]⟩

lemma whiskerLeft_scale {U : 𝒞} (j : U ⟶ V) (a : V ⟶ K) :
    scale (j ≫ a) ≫ K ◁ j = K ◁ j ≫ scale a := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [MonObj.comp_mul]

/-- The left action of `K` commutes with `scale a`, which is a right multiplication. -/
lemma isModHom_scale (a : V ⟶ K) :
    IsModHom K (scale a) :=
  ⟨by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [mul_assoc, MonObj.comp_mul, MonObj.mul_eq_mul, trivial_smul]⟩

/-- If `r : V → V` is the identity, then `scale a` lies over `r` in a cartesian square. -/
lemma isPullback_scale (a : V ⟶ K) (r : V ⟶ V) (hr : r = 𝟙 V) :
    IsPullback (scale a) (snd K V) (snd K V) r := by
  subst hr
  refine IsPullback.of_horiz_isIso ?_
  exact ⟨by simp⟩

end Scale

end General

section Torsor

variable {S : Scheme.{u}} (𝒦 B : Over S) [GrpObj 𝒦]

lemma surjective_snd :
    Surjective (snd 𝒦 B).left := by
  rw [Over.snd_left]
  -- the projection is split by the unit of `𝒦`
  let e : B.left ⟶ pullback 𝒦.hom B.hom :=
    pullback.lift
      (B.hom ≫ (η[𝒦]).left) (𝟙 B.left) (by simp)
  have he : Surjective (e ≫ pullback.snd 𝒦.hom B.hom) := by
    rw [pullback.lift_snd]
    infer_instance
  exact Surjective.of_comp e _

/-- The product `𝒦 ×_S B` as a `𝒦`-torsor on `B`, when `𝒦` is flat and locally of finite
presentation over `S`. -/
abbrev trivialTorsor
    [Flat 𝒦.hom] [LocallyOfFinitePresentation 𝒦.hom] :
    Scheme.Torsor 𝒦 B :=
  letI := trivialModObj 𝒦 B
  { tot := 𝒦 ⊗ B
    proj := snd 𝒦 B
    smul_proj := trivial_smul_snd 𝒦 B
    isIso_act := isIso_trivial_shear 𝒦 B
    flat := by
      rw [Over.snd_left]
      infer_instance
    surjective := surjective_snd 𝒦 B
    locallyOfFinitePresentation := by
      rw [Over.snd_left]
      infer_instance }

end Torsor

section Reduction

variable {S : Scheme.{u}} (𝒦 𝒯 : Over S) [GrpObj 𝒦] [GrpObj 𝒯]
  [Flat 𝒦.hom] [LocallyOfFinitePresentation 𝒦.hom]
  [Flat 𝒯.hom] [LocallyOfFinitePresentation 𝒯.hom]
  (ψ : 𝒯 ⟶ 𝒦) [IsMonHom ψ]

/-- The map `σ((g, v), (m, v)) = g ψ(m)⁻¹` from the fibre product over `V` of the trivial
`𝒦`-torsor and the trivial `𝒯`-torsor to `𝒦`. -/
def torusSec (V : Over S) :
    pullback (trivialTorsor 𝒦 V).proj
      (trivialTorsor 𝒯 V).proj ⟶ 𝒦 :=
  (pullback.fst (trivialTorsor 𝒦 V).proj
      (trivialTorsor 𝒯 V).proj ≫ fst 𝒦 V) *
    (pullback.snd (trivialTorsor 𝒦 V).proj
      (trivialTorsor 𝒯 V).proj ≫ fst 𝒯 V ≫ ψ)⁻¹

attribute [local instance]
  ModObj.regular in
/-- The trivial torsors `𝒦 × V` and `𝒯 × V` with the map `(g, m) ↦ g ψ(m)⁻¹` form a
generalized reduction on `V`. This is the case `P = G`, `U = 1`, where `𝒴 = G = Y` and `M` acts on
`G` by `m · y = y ψ(m)⁻¹`. -/
def torusReduction [ModObj 𝒯 𝒦]
    (hact : ModObj.smul (M := 𝒯) (X := 𝒦) = snd 𝒯 𝒦 * (fst 𝒯 𝒦 ≫ ψ)⁻¹)
    (V : Over S) {R : Scheme.{u}} (p : V.left ⟶ R) :
    GeneralizedReduction 𝒦 𝒯 𝒦 (𝟙 𝒦) V p where
  bunG := trivialTorsor 𝒦 V
  bunM := trivialTorsor 𝒯 V
  sec := torusSec 𝒦 𝒯 ψ V
  smul_sec_G := by
    simp only [torusSec, Scheme.Torsor.smulPullback, ModObj.smul_eq_mul, MonObj.mul_eq_mul,
      MonObj.comp_mul, GrpObj.comp_inv, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    simp [mul_assoc, trivial_smul, GrpObj.comp_inv, MonObj.mul_eq_mul, MonObj.comp_mul]
  smul_sec_M := by
    simp only [hact, torusSec, Scheme.Torsor.smulPullback, Category.assoc, MonObj.comp_mul,
      GrpObj.comp_inv, pullback.lift_fst_assoc, pullback.lift_snd_assoc,
      pullbackSymmetry_hom_comp_fst_assoc,
      pullbackSymmetry_hom_comp_snd_assoc]
    simp [mul_assoc, trivial_smul, GrpObj.comp_inv, MonObj.mul_eq_mul,
      MonObj.comp_mul, MonObj.mul_comp]
  generic s := by
    convert dense_univ
    refine Set.eq_univ_of_forall fun q ↦ ?_
    exact ⟨_, rfl⟩

/-- Translating the `𝒦`-torsor on the right by `ψ ∘ a` and the `𝒯`-torsor by `a` leaves
the map `σ = g ψ(m)⁻¹` as it is. -/
lemma map_scale_torusSec {V : Over S} (a : V ⟶ 𝒯) (r : V ⟶ V) (w₁ w₂) :
    pullback.map
        (trivialTorsor 𝒦 V).proj (trivialTorsor 𝒯 V).proj
        (trivialTorsor 𝒦 V).proj (trivialTorsor 𝒯 V).proj
        (scale (a ≫ ψ)) (scale a) r w₁ w₂ ≫ torusSec 𝒦 𝒯 ψ V =
      torusSec 𝒦 𝒯 ψ V := by
  -- on the fibre product the two maps to `V` coincide, hence the factors `ψ(a(v))` cancel
  have hV := pullback.condition
    (f := (trivialTorsor 𝒦 V).proj) (g := (trivialTorsor 𝒯 V).proj)
  simp only [trivialTorsor] at hV
  simp only [torusSec, pullback.map, MonObj.comp_mul, GrpObj.comp_inv,
    pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.assoc,
    scale_fst_assoc, MonObj.mul_comp]
  erw [scale_fst]
  simp only [MonObj.comp_mul]
  rw [← Category.assoc (pullback.fst _ _) (snd 𝒦 V), hV, Category.assoc, mul_inv_rev]
  group

/-- The trivial `𝒦`-torsor of `V` has a reduction to `𝒯` along `ψ` over any open `U ↪ V`,
given by the trivial `𝒯`-torsor on `U` and the map `ψ × j : 𝒯 × U → 𝒦 × V`. -/
def trivialReductionOn {V U : Over S} (j : U ⟶ V) [IsOpenImmersion j.left] :
    Bun.ReductionOn ψ (trivialTorsor 𝒦 V) where
  dom := U
  incl := j
  isOpenImmersion := inferInstance
  torsor := trivialTorsor 𝒯 U
  map := ψ ⊗ₘ j
  map_proj := by simp
  smul_map := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [trivial_smul, MonObj.comp_mul, MonObj.mul_comp, MonObj.mul_eq_mul]

end Reduction

section Gm

/-- The rational numbers as a ring; the base scheme is its spectrum. -/
abbrev ringQ : CommRingCat.{0} :=
  CommRingCat.of ℚ

/-- The ring `ℚ[x]` of functions on the affine line. -/
abbrev ringA1 : CommRingCat.{0} :=
  CommRingCat.of (Polynomial ℚ)

/-- The curve `X = 𝔸¹_ℚ` over `S = Spec ℚ`. -/
abbrev affineLine :
    Spec ringA1 ⟶ Spec ringQ :=
  Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (Polynomial ℚ)

/-- The Hopf algebra `ℚ[t, t⁻¹]` of functions on `𝔾_m`. -/
abbrev ringGm : CommRingCat.{0} :=
  CommRingCat.of (LaurentPolynomial ℚ)

/-- `𝔾_m` over `Spec ℚ`. -/
abbrev gmQ : Over (Spec ringQ) :=
  (Spec ringGm).asOver (Spec ringQ)

instance : GrpObj (Over.mk gmQ.hom) :=
  inferInstanceAs (GrpObj gmQ)

instance : IsCommMonObj (Over.mk gmQ.hom) :=
  inferInstanceAs (IsCommMonObj gmQ)

instance : Flat gmQ.hom := by
  change Flat
    (Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (LaurentPolynomial ℚ))
  rw [Flat.SpecMap_iff]
  refine RingHom.flat_algebraMap_iff.mpr ?_
  infer_instance

instance :
    LocallyOfFinitePresentation gmQ.hom := by
  change LocallyOfFinitePresentation
    (Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (LaurentPolynomial ℚ))
  rw [LocallyOfFinitePresentation.SpecMap_iff]; refine RingHom.finitePresentation_algebraMap.mpr ?_
  exact Algebra.FinitePresentation.of_finiteType.mp inferInstance

/-- `G = 𝔾_m × 𝔸¹`, the group `𝔾_m` base changed to the affine line. -/
abbrev gmA1 : Over (Spec ringA1) :=
  Over.mk (pullback.snd gmQ.hom affineLine)

instance : GrpObj gmA1 :=
  Over.grpObjMkPullbackSnd

instance : IsCommMonObj gmA1 :=
  Over.isCommMonObj_mk_pullbackSnd

instance : Flat gmA1.hom := by
  dsimp
  infer_instance

instance : LocallyOfFinitePresentation gmA1.hom := by
  dsimp
  infer_instance

/-- The Levi quotient `M = T` for `P = B = G = T`, which is `𝔾_m × 𝔸¹` once more. The
separate name keeps its action on `𝒴 = G` apart from the action of `G`. -/
def gmM : Over (Spec ringA1) :=
  gmA1

instance : GrpObj gmM :=
  inferInstanceAs (GrpObj gmA1)

instance : IsCommMonObj gmM :=
  inferInstanceAs (IsCommMonObj gmA1)

instance : Flat gmM.hom :=
  inferInstanceAs (Flat gmA1.hom)

instance :
    LocallyOfFinitePresentation gmM.hom :=
  inferInstanceAs
    (LocallyOfFinitePresentation gmA1.hom)

/-- `M = T ↪ P = G`, in this case the identity of `𝔾_m`. -/
def levi : gmM ⟶ gmA1 :=
  𝟙 gmA1

instance : IsMonHom levi :=
  inferInstanceAs (IsMonHom (𝟙 gmA1))

/-- `G` acts on `𝒴 = G` by left multiplication. -/
instance : ModObj gmA1 gmA1 :=
  ModObj.regular gmA1

/-- `M` acts on `𝒴 = G` by `m · y = y m⁻¹`. -/
instance : ModObj gmM gmA1 :=
  rightInvModObj levi

/-- The test scheme `T`, here `Spec ℚ`. -/
abbrev baseT : Over (Spec ringQ) :=
  Over.mk (𝟙 (Spec ringQ))

/-- `X_T = X ×_S T`, which is another copy of `𝔸¹_ℚ`. -/
abbrev curveT : Over (Spec ringA1) :=
  (Over.pullback affineLine).obj baseT

/-- Evaluation of polynomials at `x = 0`. -/
def evalZero : ringA1 ⟶ ringQ :=
  CommRingCat.ofHom (Polynomial.evalRingHom 0)

/-- The `T`-point `x = 0` of `X = 𝔸¹_ℚ`. -/
def pointZero :
    baseT ⟶ Over.mk affineLine :=
  Over.homMk (Spec.map evalZero) (by
    change Spec.map evalZero ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℚ _)) = 𝟙 _
    rw [← Spec.map_id, ← Spec.map_comp]
    congr 1
    ext q
    exact congrFun (congrArg DFunLike.coe (RingHom.ext_rat _ (RingHom.id ℚ))) q)

/-- Evaluation of Laurent polynomials at `t = 2`. -/
def evalTwo : ringGm ⟶ ringQ :=
  CommRingCat.ofHom
    (LaurentPolynomial.eval₂ (RingHom.id ℚ)
      (Units.mk0 2 two_ne_zero))

/-- The rational point `2` of `𝔾_m`. -/
def pointTwo : Spec ringQ ⟶ gmQ.left :=
  Spec.map evalTwo

lemma pointTwo_hom :
    pointTwo ≫ gmQ.hom = 𝟙 _ := by
  change Spec.map evalTwo ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℚ _)) = 𝟙 _
  rw [← Spec.map_id, ← Spec.map_comp]
  congr 1
  ext q
  exact congrFun (congrArg DFunLike.coe (RingHom.ext_rat _ (RingHom.id ℚ))) q

/-- The constant section `2 ∈ 𝔾_m(ℚ)` of `M = 𝔾_m × 𝔸¹ → 𝔸¹` over `X_T = 𝔸¹_ℚ`. -/
def constTwo : curveT ⟶ gmM :=
  Over.homMk
    (pullback.lift (curveT.hom ≫ affineLine ≫ pointTwo) curveT.hom (by
      rw [Category.assoc, Category.assoc,
        pointTwo_hom, Category.comp_id]))
    (pullback.lift_snd _ _ _)

instance :
    IsClosedImmersion (graphPoint affineLine pointZero) := by
  -- followed by the first projection, the graph becomes the identity
  have hid :
      IsClosedImmersion (graphPoint affineLine pointZero ≫
        pullback.fst baseT.hom affineLine) := by
    rw [graphPoint, pullback.lift_fst]
    infer_instance
  exact IsClosedImmersion.of_comp _ (pullback.fst baseT.hom affineLine)

/-- The complement `W = X_T ∖ Γ_0` of the graph of `0`, that is `𝔸¹ ∖ {0}`, as an open. -/
def polarOpen : curveT.left.Opens where
  carrier := (Set.range (graphPoint affineLine pointZero))ᶜ
  is_open' := isOpen_compl_iff.mpr
    (graphPoint affineLine pointZero).isClosedEmbedding.isClosed_range

/-- The open `W`, regarded as an `X`-scheme. -/
abbrev polarDom :
    Over (Spec ringA1) :=
  Over.mk <| polarOpen.ι ≫ curveT.hom

/-- The inclusion of `W` in `X_T`, as a map over `X`. -/
def polarIncl :
    polarDom ⟶ curveT :=
  Over.homMk polarOpen.ι

instance :
    IsOpenImmersion polarIncl.left :=
  inferInstanceAs
    (IsOpenImmersion polarOpen.ι)

end Gm

section Representable

open Opposite MvPolynomial

/-- A scheme has at most one map to `Spec ℚ`. -/
lemma toSpecQ_ext {Z : Scheme.{0}} (p q : Z ⟶ Spec ringQ) : p = q := by
  refine ext_to_Spec ?_
  exact CommRingCat.hom_ext (RingHom.ext_rat _ _)

/-- The adjunction between `Spec` and `Γ`: giving `Z → Spec A` is giving `A → Γ(Z)`. -/
def specHomEquiv (W : Scheme.{0}) (B : CommRingCat.{0}) :
    (W ⟶ Spec B) ≃ (B ⟶ Γ(W, ⊤)) where
  toFun p := (Scheme.ΓSpecIso B).inv ≫ p.appTop
  invFun α := W.toSpecΓ ≫ Spec.map α
  left_inv p := by
    simp only [Spec.map_comp, Category.comp_id, toSpecΓ_SpecMap_ΓSpecIso_inv,
      ← Scheme.toSpecΓ_naturality_assoc]
  right_inv α := by
    simp [Scheme.ΓSpecIso_naturality, Scheme.Hom.comp_appTop]

lemma specHomEquiv_comp {W W' : Scheme.{0}} {B : CommRingCat.{0}}
    (k : W' ⟶ W) (p : W ⟶ Spec B) :
    specHomEquiv W' B (k ≫ p) =
      specHomEquiv W B p ≫ k.appTop := by
  simp [Scheme.Hom.comp_appTop, specHomEquiv]

/-- The base change to `X = 𝔸¹_ℚ` of the spectrum of a `ℚ`-algebra `A`. -/
abbrev bc (B : Type) [CommRing B] [Algebra ℚ B] :
    Over (Spec ringA1) :=
  Over.mk <| pullback.snd
    (Spec.map <| CommRingCat.ofHom <| algebraMap ℚ B) affineLine

/-- An `X`-map `T → bc A` amounts to a ring map `A → Γ(T)`. -/
def bcHomEquiv (B : Type) [CommRing B] [Algebra ℚ B]
    (Y : Over (Spec ringA1)) :
    (Y ⟶ bc B) ≃
      (CommRingCat.of B ⟶ Γ(Y.left, ⊤)) where
  toFun p := specHomEquiv _ _ (p.left ≫ pullback.fst _ _)
  invFun α := Over.homMk (pullback.lift ((specHomEquiv _ _).symm α) Y.hom (toSpecQ_ext _ _))
    (pullback.lift_snd _ _ _)
  left_inv p := by
    ext1
    apply pullback.hom_ext
    · erw [pullback.lift_fst]
      exact (specHomEquiv _ _).symm_apply_apply _
    · erw [pullback.lift_snd]
      exact (Over.w p).symm
  right_inv α := by
    change specHomEquiv _ _ (pullback.lift _ _ _ ≫ pullback.fst _ _) = α
    erw [pullback.lift_fst]
    exact (specHomEquiv _ _).apply_symm_apply α

lemma bcHomEquiv_comp (B : Type) [CommRing B] [Algebra ℚ B]
    {Y Y' : Over (Spec ringA1)} (k : Y' ⟶ Y) (p : Y ⟶ bc B) :
    bcHomEquiv B Y' (k ≫ p) =
      bcHomEquiv B Y p ≫ k.left.appTop := by
  simp [specHomEquiv_comp, bcHomEquiv]

/-- The structure map `ℚ → Γ(T)` of an `X`-scheme `T`, where `X = 𝔸¹_ℚ`. -/
def qStr (Y : Over (Spec ringA1)) :
    ℚ →+* Γ(Y.left, ⊤) :=
  ((Scheme.ΓSpecIso ringQ).inv ≫
    (Y.hom ≫ affineLine).appTop).hom

/-- The functor sending an `X`-scheme `T` to its ring of global functions `Γ(T)`. -/
abbrev gammaF :
    (Over (Spec ringA1))ᵒᵖ ⥤ CommRingCat.{0} :=
  (Over.forget _).op ⋙ Scheme.Γ

instance (B : Type) [CommRing B] [Algebra ℚ B] [Module.Flat ℚ B] :
    Flat (Spec.map <| CommRingCat.ofHom <| algebraMap ℚ B) := by
  rw [Flat.SpecMap_iff]
  refine RingHom.flat_algebraMap_iff.mpr ?_
  infer_instance

instance (B : Type) [CommRing B] [Algebra ℚ B] [Algebra.FinitePresentation ℚ B] :
    LocallyOfFinitePresentation
      (Spec.map <| CommRingCat.ofHom <| algebraMap ℚ B) := by
  rw [LocallyOfFinitePresentation.SpecMap_iff]; refine RingHom.finitePresentation_algebraMap.mpr ?_
  infer_instance

instance (B : Type) [CommRing B] [Algebra ℚ B]
    [Module.Flat ℚ B] :
    Flat (bc B).hom := by
  dsimp
  infer_instance

instance (B : Type) [CommRing B] [Algebra ℚ B]
    [Algebra.FinitePresentation ℚ B] :
    LocallyOfFinitePresentation (bc B).hom := by
  dsimp
  infer_instance

/-- The equation `det - 1` of `SL_2`, a polynomial in the matrix entries `x_ij`. -/
def detPoly :
    MvPolynomial (Fin 2 × Fin 2) ℚ :=
  X (0, 0) * X (1, 1) -
    X (0, 1) * X (1, 0) - 1

/-- Functions on `SL_2`, namely `ℚ[x_ij]/(det - 1)`. -/
abbrev ringSL : Type :=
  MvPolynomial (Fin 2 × Fin 2) ℚ ⧸
    Ideal.span {detPoly}

instance :
    Algebra.FinitePresentation ℚ ringSL := by
  refine Algebra.FinitePresentation.of_finiteType.mp ?_
  infer_instance

/-- A ring map `ℚ[x_ij]/(det - 1) → R` is the same as a matrix in `SL_2(R)`. -/
def slPts {B : CommRingCat.{0}} (str : ℚ →+* B) :
    (CommRingCat.of ringSL ⟶ B) ≃
      Matrix.SpecialLinearGroup (Fin 2) B where
  toFun α := ⟨Matrix.of fun r c ↦ α.hom (Ideal.Quotient.mk _ (X (r, c))), by
    have hmem : (X (0, 0) * X (1, 1) - X (0, 1) * X (1, 0) - 1 :
        MvPolynomial (Fin 2 × Fin 2) ℚ) ∈ Ideal.span {detPoly} :=
      Ideal.subset_span (Set.mem_singleton _)
    have hdet : α.hom (Ideal.Quotient.mk (Ideal.span {detPoly})
        (X (0, 0) * X (1, 1) -
          X (0, 1) * X (1, 0) - 1)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    simp only [map_sub, map_mul, map_one] at hdet
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply]
    linear_combination hdet⟩
  invFun N := CommRingCat.ofHom (Ideal.Quotient.lift _
    (MvPolynomial.eval₂Hom str fun rc ↦ (N : Matrix (Fin 2) (Fin 2) B) rc.1 rc.2) (by
      intro p hp
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hp
      have hN := N.2
      rw [Matrix.det_fin_two] at hN
      rw [map_mul]
      convert mul_zero _
      simp only [detPoly, map_sub, map_mul, map_one, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X]
      linear_combination hN))
  left_inv α := by
    ext1
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext'
    · exact RingHom.ext_rat _ _
    · intro rc
      simp
  right_inv N := by
    ext r c
    simp

lemma slPts_comp {B C : CommRingCat.{0}}
    (str : ℚ →+* B) (str' : ℚ →+* C)
    (α : CommRingCat.of ringSL ⟶ B) (k : B ⟶ C) :
    slPts str' (α ≫ k) =
      Matrix.SpecialLinearGroup.map k.hom (slPts str α) := by
  ext r c
  rfl

/-- The group-valued functor `SL_2` on commutative rings. -/
def slFunctor :
    CommRingCat.{0} ⥤ GrpCat.{0} where
  obj A := GrpCat.of (Matrix.SpecialLinearGroup (Fin 2) A)
  map α := GrpCat.ofHom (Matrix.SpecialLinearGroup.map α.hom)
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

/-- The constant group scheme `SL_2` on `X = 𝔸¹_ℚ`. -/
abbrev slX :
    Over (Spec ringA1) :=
  bc ringSL

/-- The functor `T ↦ SL_2(Γ(T))` is represented by `SL_2` over `X`. -/
def slRep :
    ((gammaF ⋙ slFunctor) ⋙ forget GrpCat).RepresentableBy slX where
  homEquiv {Y} :=
    (bcHomEquiv ringSL Y).trans (slPts (qStr Y))
  homEquiv_comp p q := by
    simp only [slPts_comp _ (qStr _), bcHomEquiv_comp]
    rfl

instance : GrpObj slX :=
  GrpObj.ofRepresentableBy slX _ slRep

/-- The equation `ts - 1` in `ℚ[t, s]`, making `t` invertible with inverse `s`. -/
def unitPoly :
    MvPolynomial (Fin 2) ℚ :=
  X 0 * X 1 - 1

/-- Functions on `𝔾_m`, presented as `ℚ[t, s]/(ts - 1)`. -/
abbrev ringU : Type :=
  MvPolynomial (Fin 2) ℚ ⧸
    Ideal.span {unitPoly}

instance :
    Algebra.FinitePresentation ℚ ringU := by
  refine Algebra.FinitePresentation.of_finiteType.mp ?_
  infer_instance

/-- A ring map `ℚ[t, s]/(ts - 1) → R` is the same as a unit of `R`, the image of `t`. -/
def unitPts {B : CommRingCat.{0}} (str : ℚ →+* B) :
    (CommRingCat.of ringU ⟶ B) ≃ Bˣ where
  toFun α :=
    have hrel : α.hom (Ideal.Quotient.mk (Ideal.span {unitPoly}) (X 0 * X 1 - 1)) = 0 := by
      have hmem : (X 0 * X 1 - 1 : MvPolynomial (Fin 2) ℚ) ∈ Ideal.span {unitPoly} :=
        Ideal.subset_span (Set.mem_singleton _)
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    have hinv : α.hom (Ideal.Quotient.mk _ (X 0)) * α.hom (Ideal.Quotient.mk _ (X 1)) = 1 := by
      simp only [map_sub, map_mul, map_one] at hrel
      linear_combination hrel
    ⟨_, _, hinv, by rw [mul_comm, hinv]⟩
  invFun w := CommRingCat.ofHom (Ideal.Quotient.lift _
    (MvPolynomial.eval₂Hom str ![(w : B), (w⁻¹ : Bˣ)]) (by
      intro p hp
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hp
      simp [unitPoly]))
  left_inv α := by
    ext1
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext'
    · exact RingHom.ext_rat _ _
    · intro k
      fin_cases k <;> simp
  right_inv w := by
    ext
    simp

lemma unitPts_comp {B C : CommRingCat.{0}}
    (str : ℚ →+* B) (str' : ℚ →+* C)
    (α : CommRingCat.of ringU ⟶ B) (k : B ⟶ C) :
    unitPts str' (α ≫ k) =
      Units.map k.hom.toMonoidHom (unitPts str α) := by
  ext
  rfl

/-- The functor of units on commutative rings, valued in commutative groups. -/
def unitsFunctor :
    CommRingCat.{0} ⥤ CommGrpCat.{0} where
  obj A := CommGrpCat.of Aˣ
  map α := CommGrpCat.ofHom (Units.map α.hom.toMonoidHom)
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

/-- The constant group scheme `𝔾_m` on `X = 𝔸¹_ℚ`. -/
abbrev gmX :
    Over (Spec ringA1) :=
  bc ringU

/-- The functor `T ↦ Γ(T)ˣ` is represented by `𝔾_m` over `X`. -/
def gmRep :
    ((gammaF ⋙ unitsFunctor) ⋙ forget CommGrpCat).RepresentableBy gmX where
  homEquiv {Y} :=
    (bcHomEquiv ringU Y).trans (unitPts (qStr Y))
  homEquiv_comp p q := by
    simp only [unitPts_comp _ (qStr _), bcHomEquiv_comp]
    rfl

instance : CommGrpObj gmX :=
  CommGrpObj.ofRepresentableBy gmX _ gmRep

/-- A ring map `ℚ[u, v] → R` is the same as a pair of elements of `R`. -/
def vecPts {B : CommRingCat.{0}} (str : ℚ →+* B) :
    (CommRingCat.of (MvPolynomial (Fin 2) ℚ) ⟶ B) ≃
      (Fin 2 → B) where
  toFun α k := α.hom (X k)
  invFun w := CommRingCat.ofHom (MvPolynomial.eval₂Hom str w)
  left_inv α := by
    ext1
    apply MvPolynomial.ringHom_ext'
    · exact RingHom.ext_rat _ _
    · intro k
      simp
  right_inv w := by
    ext k
    simp

/-- The constant affine plane `𝔸²` on `X = 𝔸¹_ℚ`. -/
abbrev planeX :
    Over (Spec ringA1) :=
  bc (MvPolynomial (Fin 2) ℚ)

/-- The functor sending an `X`-scheme `T` to the set of vectors `Γ(T)²`. -/
def vecFunctor :
    (Over (Spec ringA1))ᵒᵖ ⥤ Type where
  obj S := Fin 2 → Γ(S.unop.left, ⊤)
  map p := TypeCat.ofHom fun w ↦ p.unop.left.appTop.hom ∘ w

/-- The functor `T ↦ Γ(T)²` is represented by `𝔸²` over `X`. -/
def planeRep :
    vecFunctor.RepresentableBy planeX where
  homEquiv {Y} :=
    (bcHomEquiv _ Y).trans (vecPts (qStr Y))
  homEquiv_comp p q := by
    funext k
    simp [vecPts, vecFunctor, bcHomEquiv_comp]
    rfl

end Representable

section PointCalculus

open Opposite
open scoped Matrix

variable {T : Over (Spec ringA1)}
variable {T' : Over (Spec ringA1)}

/-- The matrix in `SL_2(Γ(T))` attached to a `T`-point of `SL_2`. -/
def gPt :
    (T ⟶ slX) ≃ Matrix.SpecialLinearGroup (Fin 2) Γ(T.left, ⊤) :=
  slRep.homEquiv

/-- The unit of `Γ(T)` attached to a `T`-point of `𝔾_m`. -/
def mPt :
    (T ⟶ gmX) ≃ Γ(T.left, ⊤)ˣ :=
  gmRep.homEquiv

/-- The vector in `Γ(T)²` attached to a `T`-point of `𝔸²`. -/
def yPt :
    (T ⟶ planeX) ≃ (Fin 2 → Γ(T.left, ⊤)) :=
  planeRep.homEquiv

lemma gPt_comp (k : T' ⟶ T) (x : T ⟶ slX) :
    gPt (k ≫ x) =
      Matrix.SpecialLinearGroup.map k.left.appTop.hom (gPt x) :=
  slRep.homEquiv_comp k x

lemma mPt_comp (k : T' ⟶ T) (t : T ⟶ gmX) :
    mPt (k ≫ t) =
      Units.map k.left.appTop.hom.toMonoidHom (mPt t) :=
  gmRep.homEquiv_comp k t

lemma yPt_comp (k : T' ⟶ T) (v : T ⟶ planeX) :
    yPt (k ≫ v) =
      k.left.appTop.hom ∘ yPt v :=
  planeRep.homEquiv_comp k v

lemma gPt_mul (z : T ⟶ slX ⊗ slX) :
    gPt (z ≫ μ) =
      gPt (z ≫ fst _ _) * gPt (z ≫ snd _ _) := by
  rw [gPt_comp z μ, gPt_comp z, gPt_comp z, ← map_mul]
  congr 1
  refine slRep.homEquiv.apply_symm_apply _

lemma gPt_one (u : T ⟶ 𝟙_ _) :
    gPt (u ≫ η[slX]) = 1 := by
  rw [gPt_comp]
  convert map_one (Matrix.SpecialLinearGroup.map u.left.appTop.hom)
  refine slRep.homEquiv.apply_symm_apply _

lemma mPt_mul (z : T ⟶ gmX ⊗ gmX) :
    mPt (z ≫ μ) =
      mPt (z ≫ fst _ _) * mPt (z ≫ snd _ _) := by
  rw [mPt_comp z μ, mPt_comp z, mPt_comp z, ← map_mul]
  congr 1
  refine gmRep.homEquiv.apply_symm_apply _

lemma mPt_one (u : T ⟶ 𝟙_ _) :
    mPt (u ≫ η[gmX]) = 1 := by
  rw [mPt_comp]
  convert map_one (Units.map u.left.appTop.hom.toMonoidHom)
  refine gmRep.homEquiv.apply_symm_apply _

/-- The standard action of `SL_2` on the plane, a matrix `g` taking `v` to `g v`. -/
def smulG :
    slX ⊗ planeX ⟶ planeX :=
  yPt.symm <|
    (gPt (fst slX planeX) : Matrix (Fin 2) (Fin 2) _) *ᵥ yPt (snd slX planeX)

lemma yPt_smulG (x : T ⟶ slX) (v : T ⟶ planeX) :
    yPt (lift x v ≫ smulG) =
      (gPt x : Matrix (Fin 2) (Fin 2) _) *ᵥ yPt v := by
  have hmat : (gPt x : Matrix (Fin 2) (Fin 2) _) =
      (gPt (fst slX planeX) : Matrix _ _ _).map
        (lift x v).left.appTop.hom := by
    conv_lhs =>
      rw [← lift_fst x v, gPt_comp]
    rfl
  have hvec : yPt v = (lift x v).left.appTop.hom ∘ yPt (snd slX planeX) :=
    calc yPt v = yPt (lift x v ≫ snd slX planeX) := by rw [lift_snd]
      _ = _ := yPt_comp _ _
  rw [smulG, yPt_comp, Equiv.apply_symm_apply, hmat, hvec]
  funext k
  exact RingHom.map_mulVec _ _ _ _

/-- The inverse scaling action of `𝔾_m` on the plane, `t` taking `v` to `t⁻¹ v`. -/
def smulM :
    gmX ⊗ planeX ⟶ planeX :=
  yPt.symm <|
    (mPt (fst gmX planeX))⁻¹ • yPt (snd gmX planeX)

lemma yPt_smulM (t : T ⟶ gmX) (v : T ⟶ planeX) :
    yPt (lift t v ≫ smulM) =
      (mPt t)⁻¹ • yPt v := by
  have hunit : mPt t =
      Units.map (lift t v).left.appTop.hom.toMonoidHom (mPt (fst gmX planeX)) :=
    calc mPt t = mPt (lift t v ≫ fst gmX planeX) := by rw [lift_fst]
      _ = _ := mPt_comp _ _
  have hvec : yPt v = (lift t v).left.appTop.hom ∘ yPt (snd gmX planeX) :=
    calc yPt v = yPt (lift t v ≫ snd gmX planeX) := by rw [lift_snd]
      _ = _ := yPt_comp _ _
  rw [smulM, yPt_comp, Equiv.apply_symm_apply, hunit, hvec]
  funext k
  simp only [Function.comp_apply, Pi.smul_apply, Units.smul_def,
    smul_eq_mul, map_mul, Units.coe_map_inv]
  rfl

lemma eq_lift_fst_snd {P Q R : Over (Spec ringA1)}
    (k : P ⊗ Q ⟶ R) :
    k = lift (fst P Q) (snd P Q) ≫ k := by
  simp only [lift_fst_snd, Category.id_comp]

lemma associator_hom_eq (P Q R : Over (Spec ringA1)) :
    (α_ P Q R).hom =
      lift (fst _ _ ≫ fst _ _)
        (lift (fst _ _ ≫ snd _ _) (snd _ _)) := by
  apply CartesianMonoidalCategory.hom_ext; · simp
  apply CartesianMonoidalCategory.hom_ext <;> simp

instance : ModObj slX planeX where
  smul := smulG
  one_smul := by
    change η[slX] ▷ planeX ≫ smulG =
      (λ_ planeX).hom
    apply yPt.injective
    rw [eq_lift_fst_snd (η[slX] ▷ planeX ≫ smulG),
      ← Category.assoc, lift_whiskerRight, yPt_smulG, gPt_one,
      leftUnitor_hom, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_mulVec]
  mul_smul := by
    change μ ▷ planeX ≫ smulG =
      (α_ slX slX planeX).hom ≫ slX ◁ smulG ≫ smulG
    apply yPt.injective
    rw [eq_lift_fst_snd (μ ▷ planeX ≫ smulG),
      ← Category.assoc, lift_whiskerRight, yPt_smulG, gPt_mul,
      associator_hom_eq, ← Category.assoc, lift_whiskerLeft, yPt_smulG, yPt_smulG,
      Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]

instance : ModObj gmX planeX where
  smul := smulM
  one_smul := by
    change η[gmX] ▷ planeX ≫ smulM =
      (λ_ planeX).hom
    apply yPt.injective
    rw [eq_lift_fst_snd (η[gmX] ▷ planeX ≫ smulM),
      ← Category.assoc, lift_whiskerRight, yPt_smulM, mPt_one,
      leftUnitor_hom, inv_one, one_smul]
  mul_smul := by
    change μ[gmX] ▷ planeX ≫ smulM =
      (α_ gmX gmX planeX).hom ≫ gmX ◁ smulM ≫ smulM
    apply yPt.injective
    rw [eq_lift_fst_snd (μ[gmX] ▷ planeX ≫ smulM),
      ← Category.assoc, lift_whiskerRight, yPt_smulM, mPt_mul,
      associator_hom_eq, ← Category.assoc, lift_whiskerLeft, yPt_smulM, yPt_smulM,
      mul_inv, ← smul_smul]

lemma smulG_eq :
    ModObj.smul (M := slX) (X := planeX) = smulG :=
  rfl

lemma smulM_eq :
    ModObj.smul (M := gmX) (X := planeX) = smulM :=
  rfl

/-- The two coordinate functions `u` and `v` on `𝔸²`, as global sections. -/
abbrev coordY (k : Fin 2) :
    Γ(planeX.left, ⊤) :=
  yPt (𝟙 planeX) k

/-- The punctured plane `Y = 𝔸² ∖ 0`, as the union `D(u) ∪ D(v)` inside `𝔸²`. -/
def puncOpen :
    planeX.left.Opens :=
  planeX.left.basicOpen (coordY 0) ⊔
    planeX.left.basicOpen (coordY 1)

/-- The punctured plane `Y = 𝔸² ∖ 0` as an `X`-scheme. -/
abbrev puncX :
    Over (Spec ringA1) :=
  Over.mk (puncOpen.ι ≫ planeX.hom)

/-- The inclusion of `Y` in `𝒴`. -/
def punc :
    puncX ⟶ planeX :=
  Over.homMk puncOpen.ι

instance :
    IsOpenImmersion punc.left := by
  change IsOpenImmersion puncOpen.ι
  infer_instance

/-- If the coordinates of a `T`-point of `𝔸²` generate the unit ideal, then the point
factors set-theoretically through `Y`. -/
lemma mem_punc_of_span
    (v : T ⟶ planeX) (hv : Ideal.span (Set.range (yPt v)) = ⊤)
    (x : T.left) :
    v.left x ∈ Set.range punc.left := by
  have hx : x ∈ (⨆ r ∈ Set.range (yPt v), T.left.basicOpen r) := by
    rw [iSup_basicOpen_of_span_eq_top _ _ hv]
    trivial
  obtain ⟨r, hr⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  obtain ⟨⟨k, rfl⟩, hxk⟩ := TopologicalSpace.Opens.mem_iSup.mp hr
  have hpull : yPt v k = v.left.appTop.hom (coordY k) := by
    have hcomp := congrFun (yPt_comp v (𝟙 planeX)) k
    rw [Category.comp_id] at hcomp
    exact hcomp
  rw [hpull] at hxk
  have hmem : v.left x ∈ planeX.left.basicOpen (coordY k) :=
    (Scheme.preimage_basicOpen v.left (coordY k)).ge hxk
  suffices hU : v.left x ∈ Set.range puncOpen.ι from hU
  rw [Scheme.Opens.range_ι]
  simp only [SetLike.mem_coe, Set.mem_union, TopologicalSpace.Opens.coe_sup, puncOpen]
  fin_cases k
  · exact Or.inl hmem
  · exact Or.inr hmem

end PointCalculus

section SLModel

open scoped Matrix

variable {T : Over (Spec ringA1)} {S : Type} [CommRing S]

/-- The first column of `g`, scaled by the unit `t`. -/
abbrev col0 (t : Sˣ)
    (g : Matrix.SpecialLinearGroup (Fin 2) S) :
    Fin 2 → S :=
  t • fun i ↦ (g : Matrix (Fin 2) (Fin 2) S) i 0

lemma col0_mul (t : Sˣ)
    (g h : Matrix.SpecialLinearGroup (Fin 2) S) :
    col0 t (g * h) =
      (g : Matrix (Fin 2) (Fin 2) S) *ᵥ col0 t h := by
  funext i
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Matrix.mulVec, col0,
    Fin.sum_univ_two, dotProduct, Units.smul_def, Pi.smul_apply, smul_eq_mul]
  ring

lemma col0_span (t : Sˣ)
    (g : Matrix.SpecialLinearGroup (Fin 2) S) :
    Ideal.span (Set.range (col0 t g)) =
      ⊤ := by
  have hg := g.2
  rw [Matrix.det_fin_two] at hg
  have ht : ((t⁻¹ : Sˣ) : S) * t = 1 := t.inv_mul
  have hone : (((t⁻¹ : Sˣ) : S) * (g : Matrix (Fin 2) (Fin 2) S) 1 1) * col0 t g 0 +
      (-(((t⁻¹ : Sˣ) : S) * (g : Matrix (Fin 2) (Fin 2) S) 0 1)) * col0 t g 1 = 1 := by
    simp only [Units.smul_def, smul_eq_mul, Pi.smul_apply, col0]
    linear_combination (((t⁻¹ : Sˣ) : S) * t) * hg + ht
  rw [Ideal.eq_top_iff_one, ← hone]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_left _ _ ?_)
  · exact Ideal.subset_span ⟨0, rfl⟩
  · exact Ideal.subset_span ⟨1, rfl⟩

lemma yPt_whiskerLeft_smulG {P : Over (Spec ringA1)}
    (q : P ⟶ planeX) :
    yPt (slX ◁ q ≫ ModObj.smul (M := slX) (X := planeX)) =
      (gPt (fst slX P) : Matrix (Fin 2) (Fin 2) _) *ᵥ
        yPt (snd slX P ≫ q) := by
  have hq : slX ◁ q = lift (fst _ _) (snd _ _ ≫ q) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hq]
  exact yPt_smulG _ _

lemma yPt_whiskerLeft_smulM {P : Over (Spec ringA1)}
    (q : P ⟶ planeX) :
    yPt (gmX ◁ q ≫ ModObj.smul (M := gmX) (X := planeX)) =
      (mPt (fst gmX P))⁻¹ •
        yPt (snd gmX P ≫ q) := by
  have hq : gmX ◁ q = lift (fst _ _) (snd _ _ ≫ q) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hq]
  exact yPt_smulM _ _

/-- The fibre product `F_G ×_U F_M` when both torsors are trivial. -/
abbrev slP (U : Over (Spec ringA1)) :
    Over (Spec ringA1) :=
  pullback
    (trivialTorsor slX U).proj
    (trivialTorsor gmX U).proj

def slSec (U : Over (Spec ringA1)) :
    slP U ⟶ planeX :=
  yPt.symm (col0
    (mPt (pullback.snd _ _ ≫ fst gmX U))⁻¹
    (gPt (pullback.fst _ _ ≫ fst slX U)))

lemma yPt_slSec {U : Over (Spec ringA1)}
    (p : T ⟶ slP U) :
    yPt (p ≫ slSec U) =
      col0 (mPt (p ≫ pullback.snd _ _ ≫ fst gmX U))⁻¹
        (gPt (p ≫ pullback.fst _ _ ≫ fst slX U)) := by
  rw [slSec, yPt_comp, Equiv.apply_symm_apply, mPt_comp p, gPt_comp p]
  funext i
  simp only [Function.comp_apply, col0, Units.smul_def, Pi.smul_apply,
    smul_eq_mul, Units.coe_map_inv, map_mul]
  rfl

lemma yPt_slSec' {U V : Over (Spec ringA1)}
    (q : T ⟶ V) (p : V ⟶ slP U) :
    yPt (q ≫ p ≫ slSec U) =
      col0 (mPt (q ≫ p ≫ pullback.snd _ _ ≫ fst gmX U))⁻¹
        (gPt (q ≫ p ≫ pullback.fst _ _ ≫ fst slX U)) := by
  simpa only [Category.assoc] using yPt_slSec (q ≫ p)

set_option maxHeartbeats 1000000 in lemma gPt_smulPullback_fst
    {U V : Over (Spec ringA1)} (q : V ⟶ U) :
    gPt ((trivialTorsor slX U).smulPullback q ≫
        pullback.fst _ _ ≫ fst slX U) =
      gPt (fst _ _) *
        gPt (snd _ _ ≫ pullback.fst _ _ ≫ fst slX U) := by
  change gPt (pullback.lift
    ((slX ◁ pullback.fst _ q) ≫ (α_ slX slX U).inv ≫ μ ▷ U) _ _ ≫
      pullback.fst _ _ ≫ fst slX U) = _
  rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, whiskerRight_fst,
    ← Category.assoc, ← Category.assoc, gPt_mul]
  simp only [Category.assoc, associator_inv_fst_fst, associator_inv_fst_snd,
    whiskerLeft_fst, whiskerLeft_snd_assoc]

set_option maxHeartbeats 1000000 in lemma mPt_smulPullback_fst
    {U V : Over (Spec ringA1)} (q : V ⟶ U) :
    mPt ((trivialTorsor gmX U).smulPullback q ≫
        pullback.fst _ _ ≫ fst gmX U) =
      mPt (fst _ _) *
        mPt (snd _ _ ≫ pullback.fst _ _ ≫ fst gmX U) := by
  change mPt (pullback.lift
    ((gmX ◁ pullback.fst _ q) ≫ (α_ gmX gmX U).inv ≫ μ ▷ U) _ _ ≫
      pullback.fst _ _ ≫ fst gmX U) = _
  rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, whiskerRight_fst,
    ← Category.assoc, ← Category.assoc, mPt_mul]
  simp only [Category.assoc, associator_inv_fst_fst, associator_inv_fst_snd,
    whiskerLeft_fst, whiskerLeft_snd_assoc]

lemma slSec_mem (U : Over (Spec ringA1))
    (x : (slP U).left) :
    (slSec U).left x ∈ Set.range punc.left := by
  refine mem_punc_of_span _ ?_ x
  rw [← Category.id_comp (slSec U), yPt_slSec]
  exact col0_span _ _

set_option maxHeartbeats 1000000 in lemma slSec_smul_G
    (U : Over (Spec ringA1)) :
    (trivialTorsor slX U).smulPullback
        (trivialTorsor gmX U).proj ≫ slSec U =
      slX ◁ slSec U ≫
        ModObj.smul (M := slX) (X := planeX) := by
  apply yPt.injective
  simp only [yPt_slSec, yPt_whiskerLeft_smulG]
  rw [gPt_smulPullback_fst]
  simp only [Scheme.Torsor.smulPullback, Category.assoc, pullback.lift_snd_assoc]
  exact col0_mul _ _ _

set_option maxHeartbeats 1000000 in lemma slSec_smul_M
    (U : Over (Spec ringA1)) :
    (trivialTorsor gmX U).smulPullback
        (trivialTorsor slX U).proj ≫
        (pullbackSymmetry _ _).hom ≫ slSec U =
      gmX ◁ ((pullbackSymmetry _ _).hom ≫ slSec U) ≫
        ModObj.smul (M := gmX) (X := planeX) := by
  apply yPt.injective
  simp only [yPt_slSec', yPt_whiskerLeft_smulM]
  simp only [pullbackSymmetry_hom_comp_snd_assoc,
    pullbackSymmetry_hom_comp_fst_assoc]
  rw [mPt_smulPullback_fst]
  simp only [Scheme.Torsor.smulPullback, Category.assoc, pullback.lift_snd_assoc]
  funext i
  simp only [mul_inv, Units.val_mul, Units.smul_def, Pi.smul_apply, smul_eq_mul, col0]
  ring

/-- For `G = SL_2`, `M = T = 𝔾_m`, `Y = G/N = 𝔸² ∖ 0` and `𝒴 = \overline{G/N} = 𝔸²`,
the generalized `B`-reduction on `U` given by the trivial torsors `SL_2 × U` and `𝔾_m × U`
together with the section `σ = m⁻¹ g e₁`. -/
def slReduction (U : Over (Spec ringA1))
    {Z : Scheme.{0}} (p : U.left ⟶ Z) :
    GeneralizedReduction slX gmX planeX punc U p where
  bunG := trivialTorsor slX U
  bunM := trivialTorsor gmX U
  sec := slSec U
  smul_sec_G := slSec_smul_G U
  smul_sec_M := slSec_smul_M U
  generic _ := dense_univ.mono fun x _ ↦ slSec_mem U x.1

/-- The diagonal matrix with entries `t, t⁻¹`, as an element of `SL_2(S)`. -/
def diagSL (t : Sˣ) :
    Matrix.SpecialLinearGroup (Fin 2) S :=
  ⟨!![(t : S), 0; 0, ((t⁻¹ : Sˣ) : S)], by
    simp [Matrix.det_fin_two]⟩

lemma diagSL_coe (t : Sˣ) :
    (diagSL t : Matrix (Fin 2) (Fin 2) S) =
      !![(t : S), 0; 0, ((t⁻¹ : Sˣ) : S)] :=
  rfl

lemma diagSL_one :
    diagSL (1 : Sˣ) = 1 := by
  ext i j
  rw [diagSL_coe]
  fin_cases i <;> fin_cases j <;> simp

lemma diagSL_mul (s t : Sˣ) :
    diagSL (s * t) = diagSL s * diagSL t := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul,
    diagSL_coe, diagSL_coe, diagSL_coe, Matrix.mul_fin_two]
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- `t ↦ diag(t, t⁻¹)`, embedding `T = 𝔾_m` in `SL_2` as the maximal torus. -/
def torusIncl :
    gmX ⟶ slX :=
  gPt.symm (diagSL (mPt (𝟙 gmX)))

lemma gPt_torusIncl (t : T ⟶ gmX) :
    gPt (t ≫ torusIncl) =
      diagSL (mPt t) := by
  have ht := mPt_comp t (𝟙 gmX)
  rw [Category.comp_id] at ht
  rw [torusIncl, gPt_comp, Equiv.apply_symm_apply, ht]
  ext i j
  rw [Matrix.SpecialLinearGroup.map_apply_coe,
    RingHom.mapMatrix_apply, diagSL_coe, diagSL_coe]
  fin_cases i <;> fin_cases j <;> simp

instance :
    IsMonHom torusIncl where
  one_hom := by
    apply gPt.injective
    rw [← Category.id_comp (η[gmX] ≫ _), ← Category.assoc, gPt_torusIncl, mPt_one, diagSL_one,
      ← Category.id_comp η[slX], gPt_one]
  mul_hom := by
    apply gPt.injective
    rw [← Category.id_comp (μ[gmX] ≫ _), ← Category.assoc, gPt_torusIncl, mPt_mul, diagSL_mul,
      ← Category.id_comp ((torusIncl ⊗ₘ torusIncl) ≫ _), ← Category.assoc, gPt_mul]
    simp only [tensorHom_fst, tensorHom_snd, Category.id_comp, gPt_torusIncl]

end SLModel

section Witnesses

instance :
    IsOpenImmersion (Over.Hom.left (𝟙 curveT)) := by
  change IsOpenImmersion (𝟙 curveT.left)
  infer_instance

def gmGenRed :
    GeneralizedReduction gmA1 gmM gmA1 (𝟙 gmA1) curveT
      (pullback.fst baseT.hom affineLine) :=
  torusReduction gmA1 gmM levi rfl
    curveT _

/-- Take `G = P = T = 𝔾_m` and the curve `X = 𝔸¹_ℚ → Spec ℚ`. The trivial `T`-bundle, with its
tautological reduction, is a `ℚ`-point of Drinfeld's compactification `Bun~_{P^-}`
(glc-iii §9.1.1; the compactification is just `Bun_G` when `P = G`). -/
def gmCompact :
    DrinfeldCompactification affineLine
      gmA1 gmM gmA1 (𝟙 gmA1) :=
  ⟨baseT, gmGenRed⟩

/-- For `G = P = T = 𝔾_m` and `X = 𝔸¹_ℚ`, a `ℚ`-point of the version with poles
`Bun~_{P^-,Ran}`. Its point of `Ran(ℚ)` is `x = {0}`, its two torsors on `X_T` are the trivial
`𝔾_m`-torsors, and their restrictions to `W = 𝔸¹ ∖ {0}` carry the generalized reduction
`σ = g m⁻¹` (glc-iii §9.1.2, eq. (9.1)). -/
def gmPolar :
    DrinfeldCompactification.Polar affineLine
      gmA1 gmM gmA1 (𝟙 gmA1) where
  base := baseT
  pts := {pointZero}
  pts_nonempty := Finset.singleton_nonempty pointZero
  bunG := trivialTorsor gmA1 curveT
  bunM := trivialTorsor gmM curveT
  dom := polarDom
  incl := polarIncl
  isOpenImmersion := inferInstance
  range_incl := by
    simp only [Set.iUnion_iUnion_eq_left, Finset.mem_singleton]
    exact polarOpen.range_ι
  red :=
    torusReduction gmA1 gmM levi rfl polarDom _
  resG := gmA1 ◁ polarIncl
  isModHom_resG :=
    isModHom_whiskerLeft polarIncl
  isPullback_resG :=
    isPullback_whiskerLeft polarIncl
  resM := gmM ◁ polarIncl
  isModHom_resM :=
    isModHom_whiskerLeft polarIncl
  isPullback_resM :=
    isPullback_whiskerLeft polarIncl

/-- With `Z = X → Ran` the map `x ↦ {x}`, the polar point `gmPolar` lies over `0 ∈ X(ℚ)` and so
defines a point of `Bun~_{P^-,Z} = Bun~_{P^-,Ran} ×_Ran X` (glc-iii §9.1.2, eq. (9.1)). -/
def gmPolarZ :
    DrinfeldCompactification.PolarOver affineLine
      gmA1 gmM gmA1 (𝟙 gmA1)
      (fun Q ↦ Q ⟶ Over.mk affineLine) (fun _ x ↦ {x}) where
  point := gmPolar
  z := pointZero
  pts_eq := rfl

/-- For `G = T = 𝔾_m`, so that `N = 1` and `𝒴 = G/N = G`, a `ℚ`-point of
`Bun_{N,ρ(ω_X),Ran}` on `X = 𝔸¹_ℚ`. Since `ω_{𝔸¹}` is trivial, `ρ(ω_X)` is taken to be the
trivial `T`-torsor. The underlying polar point is `gmPolar`, the identification
`F_T ≅ ρ(ω_X)|_{X_T}` is base change, and `σ` is a genuine `N`-reduction on `W`
(glc-iii §10.2.1). -/
def gmBunNTw :
    BunNTwistedPolar affineLine gmA1 gmA1
      (𝟙 gmA1) gmM
      (trivialTorsor gmM
        (Over.mk (𝟙 (Spec ringA1)))) where
  toPolar := gmPolar
  toRho :=
    gmM ◁ Over.homMk curveT.hom
  isModHom_toRho :=
    isModHom_whiskerLeft _
  isPullback_toRho :=
    isPullback_whiskerLeft _
  nondegenerate _ := ⟨_, rfl⟩

/-- On the open `U = 𝔸¹ ∖ {0}` of `X_T = 𝔸¹_ℚ`, a reduction of the trivial `𝔾_m`-bundle to
`B = T = 𝔾_m`, consisting of the trivial `B`-torsor over `U` and its map to `F_G`
(gaitsgory-outline §5.4.1). -/
def gmRedOn :
    Bun.ReductionOn levi
      (trivialTorsor gmA1 curveT) :=
  trivialReductionOn gmA1 gmM
    levi polarIncl

/-- For `G = B = 𝔾_m` and `X = 𝔸¹_ℚ`, a `ℚ`-point of `Bun_G^{B-gen}`: the trivial bundle,
reduced to `B` over all of `U = X_T`. This `U` certainly meets the only fibre of `X_T → T`
(gaitsgory-outline §5.4.1). -/
def gmBGen :
    Bun.GenericReduction affineLine levi where
  base := baseT
  bundle :=
    trivialTorsor gmA1 curveT
  red :=
    trivialReductionOn gmA1 gmM levi (𝟙 curveT)
  dense s := by
    convert dense_univ
    exact Set.eq_univ_of_forall fun y ↦ ⟨y.1, rfl⟩

/-- Multiplication by `2 ∈ Z(G)(ℚ)` as an automorphism of `gmCompact`, a `ℚ`-point of `Bun~_{P^-}`
with `G = P = T = 𝔾_m` and `X = 𝔸¹_ℚ`. It lies over `𝟙_T`; on `F_G` and `F_M` it is right
translation by `2`, which is equivariant and cartesian and preserves `σ = g m⁻¹`. This reflects that
`Bun~_{P^-}` is fibred in groupoids whose automorphism groups contain `Z(G)` (glc-iii §9.1.1). -/
def gmCompactHom :
    DrinfeldCompactification.Hom
      gmCompact gmCompact where
  base := 𝟙 _
  bunG := scale (constTwo ≫ levi)
  isModHom_bunG := isModHom_scale _
  isPullback_bunG :=
    isPullback_scale _ _
      (CategoryTheory.Functor.map_id _ _)
  bunM := scale constTwo
  isModHom_bunM := isModHom_scale _
  isPullback_bunM :=
    isPullback_scale _ _
      (CategoryTheory.Functor.map_id _ _)
  sec_comm :=
    map_scale_torusSec gmA1 gmM levi
      constTwo _ _ _

/-- Multiplication by `2 ∈ Z(G)(ℚ)` as an automorphism of `gmPolar`, a `ℚ`-point of
`Bun~_{P^-,Ran}` with `x = {0}` and `W = 𝔸¹ ∖ {0}`. The maps on `T` and on `W` are identities, so
`x = 𝟙^*x`; the bundles `F_G`, `F_M` and their restrictions to `W` are translated on the right by
`2`. These translations commute with `F|_W → F` and fix `σ` (glc-iii §9.1.2, eq. (9.1)). -/
def gmPolarHom :
    DrinfeldCompactification.Polar.Hom
      gmPolar gmPolar where
  base := 𝟙 _
  mem_pts p := by
    refine ⟨fun hp ↦ ⟨p, hp, Category.id_comp p⟩, ?_⟩
    rintro ⟨q, hq, hqp⟩
    rw [Category.id_comp] at hqp
    exact hqp ▸ hq
  bunG := scale (constTwo ≫ levi)
  isModHom_bunG := isModHom_scale _
  isPullback_bunG :=
    isPullback_scale _ _
      (CategoryTheory.Functor.map_id _ _)
  bunM := scale constTwo
  isModHom_bunM := isModHom_scale _
  isPullback_bunM :=
    isPullback_scale _ _
      (CategoryTheory.Functor.map_id _ _)
  dom := 𝟙 _
  dom_incl := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  redG :=
    scale ((polarIncl ≫ constTwo) ≫ levi)
  redG_proj := by simp [torusReduction, gmPolar]
  resG_comm := by
    rw [Category.assoc]
    exact whiskerLeft_scale polarIncl (constTwo ≫ levi)
  redM :=
    scale (polarIncl ≫ constTwo)
  redM_proj := by simp [torusReduction, gmPolar]
  resM_comm :=
    whiskerLeft_scale polarIncl constTwo
  sec_comm :=
    map_scale_torusSec gmA1 gmM levi
      (polarIncl ≫ constTwo) _ _ _

/-- The twisted polar point `gmBunNTw`, placed over `0 ∈ X(ℚ)`, as a point of
`Bun_{N,ρ(ω_X),Z} = Bun_{N,ρ(ω_X),Ran} ×_Ran X`, where `Z = X` maps to `Ran` by `x ↦ {x}`
(glc-iii §10.2.1). -/
def gmBunNTwZ :
    BunNTwistedPolar.PolarOver affineLine
      gmA1 gmA1 (𝟙 gmA1) gmM
      (trivialTorsor gmM
        (Over.mk (𝟙 (Spec ringA1))))
      (fun Q ↦ Q ⟶ Over.mk affineLine) (fun _ x ↦ {x}) where
  point := gmBunNTw
  z := pointZero
  pts_eq := rfl

end Witnesses

section SLWitnesses

def slGenRed :
    GeneralizedReduction slX gmX planeX punc
      curveT
      (pullback.fst baseT.hom affineLine) :=
  slReduction curveT _

/-- Drinfeld's compactification `Bun~_B` for the Borel `B` of `G = SL_2`, on the curve
`X = 𝔸¹_ℚ → Spec ℚ`, has this `ℚ`-point: both the `G`-bundle and the `T`-bundle are trivial and
`σ = m⁻¹ g e₁`. It belongs to the non-degenerate locus `Bun_B ⊂ Bun~_B` (glc-iii §9.1.1). -/
def slCompact :
    DrinfeldCompactification affineLine
      slX gmX planeX punc :=
  ⟨baseT, slGenRed⟩

/-- The identity of `slCompact`, viewed as a morphism of `Bun~_B` (`G = SL_2`) lying over `𝟙_T`
(glc-iii §9.1.1). -/
def slCompactHom :
    DrinfeldCompactification.Hom
      slCompact slCompact :=
  𝟙 slCompact

/-- For `G = SL_2` and `X = 𝔸¹_ℚ`, a `ℚ`-point of the polar version `Bun~_{B,Ran}` with `x = {0}`.
The `SL_2`- and `𝔾_m`-torsors on `X_T` are trivial, and over `W = 𝔸¹ ∖ {0}` their restrictions carry
the generalized reduction `σ = m⁻¹ g e₁` (glc-iii §9.1.2, eq. (9.1)). -/
def slPolar :
    DrinfeldCompactification.Polar affineLine
      slX gmX planeX punc where
  base := baseT
  pts := {pointZero}
  pts_nonempty := Finset.singleton_nonempty pointZero
  bunG := trivialTorsor slX curveT
  bunM := trivialTorsor gmX curveT
  dom := polarDom
  incl := polarIncl
  isOpenImmersion := inferInstance
  range_incl := by
    simp only [Set.iUnion_iUnion_eq_left, Finset.mem_singleton]
    exact polarOpen.range_ι
  red := slReduction polarDom _
  resG := slX ◁ polarIncl
  isModHom_resG :=
    isModHom_whiskerLeft polarIncl
  isPullback_resG :=
    isPullback_whiskerLeft polarIncl
  resM := gmX ◁ polarIncl
  isModHom_resM :=
    isModHom_whiskerLeft polarIncl
  isPullback_resM :=
    isPullback_whiskerLeft polarIncl

/-- The identity of `slPolar`, viewed as a morphism of `Bun~_{B,Ran}` for `G = SL_2`
(glc-iii §9.1.2, eq. (9.1)). -/
def slPolarHom :
    DrinfeldCompactification.Polar.Hom
      slPolar slPolar :=
  𝟙 slPolar

/-- The `SL_2` polar point `slPolar`, placed over `0 ∈ X(ℚ)`, as a point of
`Bun~_{B,Z} = Bun~_{B,Ran} ×_Ran X`, where `Z = X` maps to `Ran` by `x ↦ {x}`
(glc-iii §9.1.2, eq. (9.1)). -/
def slPolarZ :
    DrinfeldCompactification.PolarOver affineLine
      slX gmX planeX punc
      (fun Q ↦ Q ⟶ Over.mk affineLine) (fun _ x ↦ {x}) where
  point := slPolar
  z := pointZero
  pts_eq := rfl

def slBunNTw :
    BunNTwistedPolar affineLine
      slX planeX punc gmX
      (trivialTorsor gmX
        (Over.mk (𝟙 (Spec ringA1)))) where
  toPolar := slPolar
  toRho :=
    gmX ◁ Over.homMk curveT.hom
  isModHom_toRho :=
    isModHom_whiskerLeft _
  isPullback_toRho :=
    isPullback_whiskerLeft _
  nondegenerate w := slSec_mem polarDom w

/-- The point `slBunNTw` (`G = SL_2`), placed over `0 ∈ X(ℚ)`, as a point of `Bun_{N,ρ(ω_X),Z}`,
where `Z = X` maps to `Ran` by `x ↦ {x}` (glc-iii §10.2.1). -/
def slBunNTwZ :
    BunNTwistedPolar.PolarOver affineLine
      slX planeX punc gmX
      (trivialTorsor gmX
        (Over.mk (𝟙 (Spec ringA1))))
      (fun Q ↦ Q ⟶ Over.mk affineLine) (fun _ x ↦ {x}) where
  point := slBunNTw
  z := pointZero
  pts_eq := rfl

/-- Over the open `U = 𝔸¹ ∖ {0}` of `X_T = 𝔸¹_ℚ`, the trivial `SL_2`-bundle reduces to the maximal
torus `T = 𝔾_m`, embedded in `SL_2` by `t ↦ diag(t, t⁻¹)` (gaitsgory-outline §5.4.1). -/
def slRedOn :
    Bun.ReductionOn torusIncl
      (trivialTorsor slX curveT) :=
  trivialReductionOn slX gmX
    torusIncl polarIncl

/-- For `G = SL_2`, `T = 𝔾_m ↪ SL_2` and `X = 𝔸¹_ℚ`, a `ℚ`-point of `Bun_G^{T-gen}`: the trivial
bundle, reduced to the torus on all of `U = X_T` (gaitsgory-outline §5.4.1). -/
def slBGen :
    Bun.GenericReduction affineLine
      torusIncl where
  base := baseT
  bundle := trivialTorsor slX curveT
  red :=
    trivialReductionOn slX gmX
      torusIncl (𝟙 curveT)
  dense _ := by
    convert dense_univ
    refine Set.eq_univ_of_forall ?_
    intro v
    exact ⟨v.1, rfl⟩

end SLWitnesses

end RT.Witnesses.RepresentationTheory.GeometricLanglands.DrinfeldCompactification.Open

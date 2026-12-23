import Canon.AlgebraicGeometry.Stack.BunG.Higgs.Cameral

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory
open Opposite AlgebraicGeometry

namespace RT.Witnesses.AlgebraicGeometry.Stack.BunG.Higgs.Cameral

/-- `ℚ` as a commutative ring. -/
abbrev ringQ : CommRingCat.{0} := .of ℚ

/-- The coordinate ring `ℚ[x]` of the affine line. -/
abbrev ringA1 : CommRingCat.{0} := .of (Polynomial ℚ)

/-- The curve `𝔸¹_ℚ → Spec ℚ`. -/
abbrev affineLine :
    Spec ringA1 ⟶ Spec ringQ :=
  Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (Polynomial ℚ)

section Trivial

open scoped MonObj
open CartesianMonoidalCategory

variable {D : Type*} [Category D] [CartesianMonoidalCategory D] (H T : D) [GrpObj H]

/-- `G` acts on `G ⊗ Y` by left multiplication on the first factor. -/
abbrev leftModObj : ModObj H (H ⊗ T) where
  smul := (α_ H H T).inv ≫ μ ▷ T
  one_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [leftUnitor_hom, MonObj.one_eq_one, MonObj.comp_one, MonObj.mul_eq_mul,
        MonObj.comp_mul]
  mul_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [mul_assoc, MonObj.mul_eq_mul, MonObj.comp_mul]

attribute [local instance]
  leftModObj

/-- The left action, unfolded. -/
lemma left_smul :
    ModObj.smul (M := H) (X := H ⊗ T) = (α_ H H T).inv ≫ μ ▷ T :=
  rfl

/-- The left action preserves the projection to `Y`. -/
lemma left_smul_snd :
    ModObj.smul (M := H) (X := H ⊗ T) ≫ snd H T = snd H (H ⊗ T) ≫ snd H T := by
  simp [left_smul]

/-- The shear map `(g, h, y) ↦ ((g h, y), (h, y))` is an isomorphism. -/
lemma isIso_left_shear [HasPullbacks D] : IsIso
    (pullback.lift (ModObj.smul (M := H) (X := H ⊗ T)) (snd H (H ⊗ T))
      (left_smul_snd H T)) := by
  refine ⟨lift
    ((pullback.fst (snd H T) (snd H T) ≫ fst H T) *
      (pullback.snd (snd H T) (snd H T) ≫ fst H T)⁻¹)
    (pullback.snd _ _), ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, MonObj.comp_mul, GrpObj.comp_inv,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp]
      simp [MonObj.comp_mul, MonObj.mul_eq_mul, left_smul]
    · simp only [Category.assoc, lift_snd, pullback.lift_snd, Category.id_comp]
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [pullback.condition, MonObj.comp_mul, MonObj.mul_eq_mul, left_smul]
    · simp only [Category.assoc, pullback.lift_snd, lift_snd, Category.id_comp]

variable {H T}

/-- Right multiplication `(g, y) ↦ (g c(y), y)` by a section `c : Y → G`. -/
def rightMul (a : T ⟶ H) : H ⊗ T ⟶ H ⊗ T :=
  lift (fst H T * (snd H T ≫ a)) (snd H T)

@[reassoc (attr := simp)]
lemma rightMul_snd (a : T ⟶ H) : rightMul a ≫ snd H T = snd H T := by
  simp only [rightMul, lift_snd]

@[reassoc (attr := simp)]
lemma rightMul_fst (a : T ⟶ H) : rightMul a ≫ fst H T = fst H T * (snd H T ≫ a) := by
  simp only [rightMul, lift_fst]

lemma rightMul_comp_inv (a : T ⟶ H) : rightMul a ≫ rightMul a⁻¹ = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [rightMul, mul_assoc, MonObj.comp_mul, GrpObj.comp_inv]

instance (a : T ⟶ H) : IsIso (rightMul a) :=
  ⟨rightMul a⁻¹, rightMul_comp_inv a, by simpa using rightMul_comp_inv a⁻¹⟩

/-- Right multiplication commutes with the left action. -/
lemma smul_rightMul (a : T ⟶ H) :
    ModObj.smul (M := H) (X := H ⊗ T) ≫ rightMul a =
      (H ◁ rightMul a) ≫ ModObj.smul (M := H) (X := H ⊗ T) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [left_smul, rightMul, mul_assoc, MonObj.mul_eq_mul, MonObj.comp_mul]

instance (a : T ⟶ H) : IsModHom H (rightMul a) := ⟨smul_rightMul a⟩

variable {B : Scheme.{u}} (K V : Over B) [GrpObj K]

/-- `𝒢 ×_Z W → W` is surjective (it has the unit section). -/
lemma surjective_snd : Surjective (snd K V).left := by
  rw [Over.snd_left]
  let s : V.left ⟶ pullback K.hom V.hom :=
    pullback.lift (V.hom ≫ (η[K]).left) (𝟙 V.left) (by simp)
  have hs : s ≫ pullback.snd K.hom V.hom = 𝟙 V.left := pullback.lift_snd _ _ _
  have : Surjective (s ≫ pullback.snd K.hom V.hom) := by
    rw [hs]
    infer_instance
  exact Surjective.of_comp s _

/-- The trivial `𝒢`-torsor `𝒢 ×_Z W → W`, for `𝒢` flat and locally of finite
presentation. -/
def trivialTorsor [Flat K.hom] [LocallyOfFinitePresentation K.hom] :
    Scheme.Torsor K V where
  tot := K ⊗ V
  proj := snd K V
  smul_proj := left_smul_snd K V
  isIso_act := isIso_left_shear K V
  flat := by
    rw [Over.snd_left]
    infer_instance
  surjective := surjective_snd K V
  locallyOfFinitePresentation := by
    rw [Over.snd_left]
    infer_instance

end Trivial

/-- The Hopf algebra `ℚ[t, t⁻¹]` of `𝔾_m`. -/
abbrev ringGm : CommRingCat.{0} := .of (LaurentPolynomial ℚ)

/-- `𝔾_m` over `Spec ℚ`. -/
abbrev gmQ : Over (Spec ringQ) :=
  (Spec ringGm).asOver (Spec ringQ)

instance : GrpObj (Over.mk gmQ.hom) :=
  inferInstanceAs (GrpObj gmQ)

instance : Flat gmQ.hom := by
  change Flat (Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (LaurentPolynomial ℚ))
  rw [Flat.SpecMap_iff]
  refine RingHom.flat_algebraMap_iff.mpr ?_
  infer_instance

instance :
    LocallyOfFinitePresentation gmQ.hom := by
  have fp : (algebraMap ℚ (LaurentPolynomial ℚ)).FinitePresentation := by
    refine RingHom.finitePresentation_algebraMap.mpr ?_
    exact Algebra.FinitePresentation.of_finiteType.mp inferInstance
  change LocallyOfFinitePresentation
    (Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (LaurentPolynomial ℚ))
  rwa [LocallyOfFinitePresentation.SpecMap_iff]

/-- The constant group scheme `𝔾_m × 𝔸¹ → 𝔸¹`. -/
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

/-- The point `t = 2` of `𝔾_m(ℚ)`, `ℚ[t, t⁻¹] → ℚ`. -/
def evalTwo : ringGm ⟶ ringQ :=
  CommRingCat.ofHom <|
    LaurentPolynomial.eval₂ (RingHom.id ℚ) (Units.mk0 2 two_ne_zero)

/-- The constant section `2` of `𝔾_m × 𝔸¹ → 𝔸¹` over an `𝔸¹`-scheme `W`. -/
def constTwo (U : Over (Spec ringA1)) : U ⟶ gmA1 :=
  Over.homMk
    (pullback.lift (U.hom ≫ affineLine ≫ Spec.map evalTwo) U.hom (by
      have hev : Spec.map evalTwo ≫ gmQ.hom = 𝟙 _ := by
        change Spec.map evalTwo ≫ Spec.map (CommRingCat.ofHom <| algebraMap ℚ _) = _
        rw [← Spec.map_id, ← Spec.map_comp]
        congr 1
        ext r
        exact congrFun (congrArg DFunLike.coe (RingHom.ext_rat _ (RingHom.id ℚ))) r
      refine (Category.assoc _ _ _).trans (congrArg (U.hom ≫ ·) ?_)
      exact (Category.assoc _ _ _).trans
        ((congrArg (affineLine ≫ ·) hev).trans (Category.comp_id _))))
    (pullback.lift_snd _ _ _)

/-- The test scheme `T = Spec ℚ`. -/
abbrev baseT : Over (Spec ringQ) :=
  Over.mk (𝟙 (Spec ringQ))

/-- `X ×_S T = 𝔸¹_ℚ`. -/
abbrev curveT : Over (Spec ringA1) :=
  (Over.pullback affineLine).obj baseT

/-- The trivial `𝔾_m`-torsor on `X ×_S T`. -/
abbrev trivialGm : Scheme.Torsor gmA1 curveT :=
  trivialTorsor gmA1 curveT

attribute [local instance]
  leftModObj

/-- Multiplication by `2` on the trivial `𝔾_m`-torsor. -/
abbrev mulTwo : trivialGm.tot ⟶ trivialGm.tot :=
  rightMul (constTwo curveT)

/-- A point of the stack of pairs `(F, η)` (`M_C` before the loci `D₁`, `D₂` are imposed) on
the curve `X = 𝔸¹_ℚ` over `S = T = Spec ℚ`, for `L = 𝔾_m` and `V` the weight-one character:
`F` the trivial `𝔾_m`-torsor `𝔾_m × 𝔸¹` and `η(g, x) = 2g`, a nowhere-vanishing equivariant
section with values in `𝔾_m × 𝔸¹ ⊆ tot(V ⊗ ω_{𝔸¹})`. -/
def gmSectionA1 :
    Bun.WithEquivariantSection affineLine gmA1 (gmA1 ⊗ curveT) where
  toBun := ⟨baseT, trivialGm⟩
  sec := mulTwo
  isModHom :=
    inferInstanceAs (IsModHom gmA1 (rightMul (constTwo curveT)))

/-- A constant presheaf of abelian groups on `Sch/ℚ`, a sheaf for the trivial
topology. -/
def constSheaf (M : AddCommGrpCat.{0}) :
    Sheaf (⊥ : GrothendieckTopology (Over (Spec ringQ))) AddCommGrpCat.{0} :=
  ⟨(Functor.const _).obj M, Presheaf.isSheaf_bot _⟩

/-- `μ₂ = Z(SL₂)`, the constant group `ℤ/2` over `ℚ`. -/
abbrev muTwo :
    Sheaf (⊥ : GrothendieckTopology (Over (Spec ringQ))) AddCommGrpCat.{0} :=
  constSheaf (.of (ZMod 2))

/-- The constant sheaf `ℤ`. -/
abbrev intSheaf :
    Sheaf (⊥ : GrothendieckTopology (Over (Spec ringQ))) AddCommGrpCat.{0} :=
  constSheaf (.of ℤ)

/-- The split extension `0 → Bμ₂ → Bμ₂ × ℤ → ℤ → 0` of commutative group stacks on `Sch/ℚ`
(trivial topology): Deligne's complex `[μ₂ →0 ℤ]`, band `μ₂ = Z(SL₂)` the kernel of `d = 0`,
coarse space `ℤ` its cokernel. -/
def splitGerbeMuTwo :
    GroupStackExtension (⊥ : GrothendieckTopology (Over (Spec ringQ))) muTwo intSheaf where
  obj₁ := muTwo
  obj₀ := intSheaf
  d := 0
  band := 𝟙 _
  pr := 𝟙 _
  band_d := Category.id_comp _
  d_pr := Category.comp_id _
  isKernel :=
    KernelFork.IsLimit.ofId _ rfl
  isCokernel :=
    CokernelCofork.IsColimit.ofId _ rfl

/-- The identification `Higgs_{0,C̃} ≌ {(L, i, b)}` over `Sch/ℚ` for the torus `G = 𝔾_m` on the
curve `C = 𝔸¹_ℚ`: the Weyl group is trivial, so `C̃ = C`, `Higgs_{0,C̃} = Bun_{𝔾_m}` and a
spectral datum is its `𝔾_m`-bundle `L` (`i`, `b` trivial); the identification is the identity
of `Bun_{𝔾_m}` over `Sch/ℚ`. -/
def torusSpectralIdentification :
    (e : Bun affineLine gmA1 ≌ Bun affineLine gmA1) ×
      (e.functor ⋙ Bun.toBase (p := affineLine) (𝒢 := gmA1) ≅
        Bun.toBase (p := affineLine) (𝒢 := gmA1)) :=
  ⟨CategoryTheory.Equivalence.refl, Functor.leftUnitor _⟩

section TorusHiggs

open CartesianMonoidalCategory

variable {C B : Scheme.{u}} {p : C ⟶ B} {𝒢 : Over C} [GrpObj 𝒢] {V : Over C}

/-- The trivial action `(g, v) ↦ v` of `𝒢` on `𝒱` (the adjoint action of a torus). -/
abbrev trivialModObj (A E : Over C) [GrpObj A] : ModObj A E where
  smul := snd A E
  one_smul := by
    simp [leftUnitor_hom]
  mul_smul := by simp

variable [ModObj 𝒢 V]

/-- The constant section `W → X → 𝒱` given by a section `φ₀` of `𝒱 → X`. -/
def constSec (φ : 𝟙_ (Over C) ⟶ V) (U : Over C) : U ⟶ V :=
  toUnit U ≫ φ

@[reassoc (attr := simp)]
lemma comp_constSec (φ : 𝟙_ (Over C) ⟶ V) {U U' : Over C} (k : U ⟶ U') :
    k ≫ constSec φ U' = constSec φ U := by
  simp [constSec]

/-- For the trivial action, a constant section is equivariant. -/
lemma isModHom_constSec
    (hact : ModObj.smul (M := 𝒢) (X := V) = snd 𝒢 V) (φ : 𝟙_ (Over C) ⟶ V)
    (U : Over C) [ModObj 𝒢 U] : IsModHom 𝒢 (constSec φ U) := by
  refine ⟨?_⟩
  rw [hact, comp_constSec]
  exact ((whiskerLeft_snd 𝒢 (constSec φ U)).trans (comp_constSec φ _)).symm

variable (p 𝒢 V)

/-- `Higgs_{0,C̃}` for a torus and the cameral cover of `φ₀`: the pairs `(F, η)` of the
stack of pairs whose Higgs field `η` is `φ₀`. -/
abbrev TorusHiggs (φ : 𝟙_ (Over C) ⟶ V) :=
  ObjectProperty.FullSubcategory fun P : Bun.WithEquivariantSection p 𝒢 V =>
    P.sec = constSec φ P.toBun.torsor.tot

variable {p 𝒢 V}

/-- The structure functor `Higgs_{0,C̃} → Sch/S`. -/
abbrev torusHiggsToBase (φ : 𝟙_ (Over C) ⟶ V) :
    TorusHiggs p 𝒢 V φ ⥤ Over B :=
  ObjectProperty.ι _ ⋙
    Bun.WithEquivariantSection.forget ⋙ Bun.toBase

/-- A bundle `L` with the Higgs field `φ₀` (the inverse of the identification). -/
def torusHiggsOfBun
    (hact : ModObj.smul (M := 𝒢) (X := V) = snd 𝒢 V) (φ : 𝟙_ (Over C) ⟶ V) :
    Bun p 𝒢 ⥤ TorusHiggs p 𝒢 V φ where
  obj F :=
    ⟨{ toBun := F
       sec := constSec φ F.torsor.tot
       isModHom := isModHom_constSec hact φ _ }, rfl⟩
  map k := ObjectProperty.homMk ⟨k, comp_constSec φ _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The identification `Higgs_{0,C̃} ≌ Bun_T` of a torus, forgetting `η = φ₀`. -/
def torusHiggsEquiv
    (hact : ModObj.smul (M := 𝒢) (X := V) = snd 𝒢 V) (φ : 𝟙_ (Over C) ⟶ V) :
    TorusHiggs p 𝒢 V φ ≌ Bun p 𝒢 :=
  CategoryTheory.Equivalence.mk
    (ObjectProperty.ι _ ⋙ Bun.WithEquivariantSection.forget)
    (torusHiggsOfBun hact φ)
    (NatIso.ofComponents
      (fun P => ObjectProperty.isoMk _
        { hom := ⟨𝟙 P.obj.toBun, (Category.id_comp _).trans P.property.symm⟩
          inv := ⟨𝟙 P.obj.toBun, (Category.id_comp _).trans P.property⟩
          hom_inv_id := Subtype.ext <| Category.id_comp _
          inv_hom_id := Subtype.ext <| Category.id_comp _ })
      (fun _ => ObjectProperty.hom_ext _ <|
        Subtype.ext <| (Category.comp_id _).trans (Category.id_comp _).symm))
    (NatIso.ofComponents (fun F => Iso.refl F)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))

end TorusHiggs

/-- The line bundle `𝔤 ⊗ ω = 𝔸¹ × 𝔸¹ → 𝔸¹` of `G = 𝔾_m` on `C = 𝔸¹_ℚ` (both trivial). -/
abbrev lineA1 : Over (Spec ringA1) :=
  Over.mk (pullback.snd affineLine affineLine)

/-- `𝔾_m` acts on `𝔤 ⊗ ω` by the (trivial) adjoint action. -/
instance : ModObj gmA1 lineA1 :=
  trivialModObj gmA1 lineA1

/-- The Higgs field `φ₀ = x dx` on `𝔸¹_ℚ`, the diagonal section of `𝔸¹ × 𝔸¹ → 𝔸¹`. -/
def higgsX :
    𝟙_ (Over (Spec ringA1)) ⟶ lineA1 :=
  Over.homMk
    (pullback.lift (𝟙 _) (𝟙 _) rfl)
    (pullback.lift_snd _ _ _)

/-- The identification `Higgs_{0,C̃} ≌ {(L, i, b)}` over `Sch/ℚ` for the torus `G = 𝔾_m` on the
curve `C = 𝔸¹_ℚ` and the Higgs field `φ₀ = x dx` (cameral cover `C̃ = C`, Weyl group trivial):
`Higgs_{0,C̃}` is the category of pairs `(F, η)`, `F` a `𝔾_m`-bundle on `𝔸¹ ×_ℚ T` and `η = φ₀`
its Higgs field (the adjoint action is trivial); a spectral datum is a `𝔾_m`-bundle `L` on `C̃`
(`i`, `b` trivial); the identification forgets `η`, its inverse puts `η = φ₀` on `L`. -/
def torusHiggsSpectralIdentification :
    (e : TorusHiggs affineLine gmA1 lineA1 higgsX ≌ Bun affineLine gmA1) ×
      (e.functor ⋙ Bun.toBase (p := affineLine) (𝒢 := gmA1) ≅
        torusHiggsToBase (p := affineLine) (𝒢 := gmA1) higgsX) :=
  ⟨torusHiggsEquiv rfl higgsX, Functor.associator _ _ _⟩

end RT.Witnesses.AlgebraicGeometry.Stack.BunG.Higgs.Cameral

import Canon.AlgebraicGeometry.Stack.BunG.HeckeStack
import Canon.AlgebraicGeometry.Stack.BunG.HeckeStack.Sanity

noncomputable section

universe u

open CategoryTheory Limits
open MonoidalCategory AlgebraicGeometry

namespace RT.Witnesses.AlgebraicGeometry.Stack.BunG.HeckeStack

section Trivial

open scoped MonObj
open CartesianMonoidalCategory

variable {D : Type*} [Category D] [CartesianMonoidalCategory D]
variable (K B : D) [GrpObj K]

/-- The action `k · (h, b) = (k h, b)` of `K` on the product `K ⊗ B`. -/
abbrev leftModObj :
    ModObj K (K ⊗ B) where
  smul := (α_ K K B).inv ≫ μ ▷ B
  one_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.one_eq_one, MonObj.comp_one, MonObj.mul_eq_mul, MonObj.comp_mul,
        leftUnitor_hom]
  mul_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.mul_eq_mul, MonObj.comp_mul, mul_assoc]

attribute [local instance]
  leftModObj

/-- The defining formula of the action of `K` on `K ⊗ B`. -/
lemma left_smul :
    ModObj.smul (M := K) (X := K ⊗ B) = (α_ K K B).inv ≫ μ ▷ B :=
  rfl

/-- Acting by `K` does not change the `B`-coordinate. -/
lemma left_smul_snd : ModObj.smul (M := K) (X := K ⊗ B) ≫ snd K B =
    snd K (K ⊗ B) ≫ snd K B := by
  simp [left_smul]

/-- `K ⊗ B` is a pseudo-torsor over `B`, that is, `(k, h, b) ↦ ((k h, b), (h, b))` is
invertible; the inverse sends `((x, b), (y, b))` to `(x y⁻¹, y, b)`. -/
lemma isIso_left_shear [HasPullbacks D] : IsIso
    (pullback.lift (ModObj.smul (M := K) (X := K ⊗ B))
      (snd K (K ⊗ B)) (left_smul_snd K B)) := by
  refine ⟨lift
    ((pullback.fst (snd K B) (snd K B) ≫ fst K B) *
      (pullback.snd (snd K B) (snd K B) ≫ fst K B)⁻¹)
    (pullback.snd _ _), ?_, ?_⟩
  · apply @CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, Category.id_comp, lift_fst, lift_snd, MonObj.comp_mul,
        GrpObj.comp_inv, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.lift_snd]
      simp [MonObj.comp_mul, MonObj.mul_eq_mul, left_smul]
    · simp only [Category.assoc, lift_snd, pullback.lift_snd, Category.id_comp]
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply @CartesianMonoidalCategory.hom_ext
      · simp [MonObj.comp_mul, MonObj.mul_eq_mul, left_smul]
      · simp [pullback.condition, left_smul]
    · simp only [Category.assoc, pullback.lift_snd, lift_snd, Category.id_comp]

variable {K B}

/-- For `c : B → K`, the endomorphism `(k, b) ↦ (k c(b), b)` of `K ⊗ B`. -/
def rightMul (c : B ⟶ K) : K ⊗ B ⟶ K ⊗ B := lift (fst K B * (snd K B ≫ c)) (snd K B)

@[reassoc (attr := simp)]
lemma rightMul_snd (c : B ⟶ K) : rightMul c ≫ snd K B = snd K B := by
  rw [rightMul, lift_snd]

/-- `rightMul c` is equivariant for the action of `K` on the left. -/
lemma smul_rightMul (c : B ⟶ K) :
    ModObj.smul (M := K) (X := K ⊗ B) ≫ rightMul c =
      (K ◁ rightMul c) ≫ ModObj.smul (M := K) (X := K ⊗ B) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [left_smul, rightMul, MonObj.mul_eq_mul, MonObj.comp_mul, mul_assoc]

instance (c : B ⟶ K) : IsModHom K (rightMul c) := ⟨smul_rightMul c⟩

/-- The unit section gives the identity of `K ⊗ B`. -/
lemma rightMul_one :
    rightMul (1 : B ⟶ K) = 𝟙 (K ⊗ B) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [rightMul, MonObj.comp_one]

/-- Composing the maps attached to `c` and then `d` gives the one attached to `c d`. -/
lemma rightMul_comp (c d : B ⟶ K) : rightMul c ≫ rightMul d = rightMul (c * d) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [rightMul, MonObj.comp_mul, mul_assoc]

/-- `rightMul c` followed by `rightMul c⁻¹` is the identity. -/
lemma rightMul_mul_inv (c : B ⟶ K) : rightMul c ≫ rightMul c⁻¹ = 𝟙 (K ⊗ B) :=
  calc
    rightMul c ≫ rightMul c⁻¹ = rightMul (c * c⁻¹) := rightMul_comp c c⁻¹
    _ = 𝟙 (K ⊗ B) := by rw [mul_inv_cancel, rightMul_one]

/-- `rightMul c⁻¹` followed by `rightMul c` is the identity. -/
lemma rightMul_inv_mul (c : B ⟶ K) : rightMul c⁻¹ ≫ rightMul c = 𝟙 (K ⊗ B) :=
  calc
    rightMul c⁻¹ ≫ rightMul c = rightMul (c⁻¹ * c) := rightMul_comp c⁻¹ c
    _ = 𝟙 (K ⊗ B) := by rw [inv_mul_cancel, rightMul_one]

variable {S : Scheme.{u}} (A V : Over S) [GrpObj A]

/-- The projection `A ×_S V → V` is surjective, since the unit of `A` splits it. -/
lemma surjective_snd :
    Surjective (snd A V).left := by
  rw [Over.snd_left]
  obtain ⟨σ, hσ⟩ : ∃ σ : V.left ⟶ pullback A.hom V.hom,
      σ ≫ pullback.snd A.hom V.hom = 𝟙 V.left :=
    ⟨pullback.lift (V.hom ≫ (η[A]).left) (𝟙 V.left) (by simp), pullback.lift_snd _ _ _⟩
  have : Surjective (σ ≫ pullback.snd A.hom V.hom) := by
    rw [hσ]
    infer_instance
  exact Surjective.of_comp σ _

/-- If `A` is flat and locally of finite presentation, then `A ×_S V → V` with left
multiplication is an `A`-torsor, the trivial one. -/
abbrev trivialTorsor [Flat A.hom] [LocallyOfFinitePresentation A.hom] :
    Scheme.Torsor A V where
  tot := A ⊗ V
  proj := snd A V
  smul_proj := left_smul_snd A V
  isIso_act := isIso_left_shear A V
  flat := by
    rw [Over.snd_left]
    infer_instance
  surjective := surjective_snd A V
  locallyOfFinitePresentation := by
    rw [Over.snd_left]
    infer_instance

end Trivial

/-- The field `ℚ`, viewed in the category of commutative rings. -/
abbrev ringQ : CommRingCat.{0} :=
  CommRingCat.of ℚ

/-- The polynomial ring `ℚ[x]`, whose spectrum is `𝔸¹_ℚ`. -/
abbrev ringA1 : CommRingCat.{0} :=
  CommRingCat.of (Polynomial ℚ)

/-- The structure morphism of the affine line over `ℚ`. -/
abbrev affineLine :
    Spec ringA1 ⟶ Spec ringQ :=
  Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (Polynomial ℚ)

/-- The Laurent polynomials `ℚ[t, t⁻¹]`, the coordinate ring of `𝔾_m`. -/
abbrev ringGm : CommRingCat.{0} :=
  CommRingCat.of (LaurentPolynomial ℚ)

/-- The multiplicative group as a scheme over `Spec ℚ`. -/
abbrev gmQ : Over (Spec ringQ) :=
  (Spec ringGm).asOver (Spec ringQ)

instance : GrpObj (Over.mk gmQ.hom) :=
  inferInstanceAs (GrpObj gmQ)

instance : Flat gmQ.hom := by
  have hflat : Flat (Spec.map (CommRingCat.ofHom (algebraMap ℚ (LaurentPolynomial ℚ)))) := by
    rw [Flat.SpecMap_iff]
    refine RingHom.flat_algebraMap_iff.mpr ?_
    infer_instance
  exact hflat

instance :
    LocallyOfFinitePresentation gmQ.hom := by
  have hfp : LocallyOfFinitePresentation
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ (LaurentPolynomial ℚ)))) := by
    simp only [LocallyOfFinitePresentation.SpecMap_iff]
    refine RingHom.finitePresentation_algebraMap.mpr ?_
    exact Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact hfp

/-- The base change of `𝔾_m` to the affine line, a constant group scheme over `𝔸¹`. -/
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

/-- The ring map `ℚ[t, t⁻¹] → ℚ` with `t ↦ 2`, i.e. the rational point `2` of `𝔾_m`. -/
def evalTwo : ringGm ⟶ ringQ :=
  CommRingCat.ofHom <|
    LaurentPolynomial.eval₂ (RingHom.id ℚ) (Units.mk0 2 two_ne_zero)

/-- For `V` over `𝔸¹`, the `V`-point of `𝔾_m × 𝔸¹` whose `𝔾_m`-coordinate is
constantly `2`. -/
def constTwo (V : Over (Spec ringA1)) : V ⟶ gmA1 :=
  Over.homMk
    (pullback.lift (V.hom ≫ affineLine ≫ Spec.map evalTwo) V.hom (by
      have htwo : Spec.map evalTwo ≫ gmQ.hom = 𝟙 _ := by
        change Spec.map evalTwo ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℚ _)) = _
        rw [← Spec.map_comp]
        rw [← Spec.map_id]
        congr 1
        ext r
        exact congrFun (congrArg DFunLike.coe (RingHom.ext_rat _ (RingHom.id ℚ))) r
      exact (Category.assoc _ _ _).trans
        (congrArg (V.hom ≫ ·) ((Category.assoc _ _ _).trans
          ((congrArg (affineLine ≫ ·) htwo).trans (Category.comp_id _))))))
    (pullback.lift_snd _ _ _)

/-- `Spec ℚ` over itself, used as the test scheme `T`. -/
abbrev baseT : Over (Spec ringQ) :=
  Over.mk (𝟙 (Spec ringQ))

/-- The base-changed curve `X_T = X ×_S T`, here again the affine line over `ℚ`. -/
abbrev curveT : Over (Spec ringA1) :=
  (Over.pullback affineLine).obj baseT

/-- The trivial torsor under `𝔾_m` on the curve `X_T`. -/
abbrev trivialGm : Scheme.Torsor gmA1 curveT :=
  trivialTorsor gmA1 curveT

/-- The ring map `ℚ[x] → ℚ` with `x ↦ 0`. -/
def evalZero : ringA1 ⟶ ringQ :=
  CommRingCat.ofHom (Polynomial.evalRingHom 0)

/-- The origin of the affine line, as a `T`-point of `X`. -/
def origin :
    baseT ⟶ Over.mk affineLine :=
  Over.homMk (Spec.map evalZero) (by
    change Spec.map evalZero ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp]
    rw [← Spec.map_id]
    congr 1
    ext r
    exact congrFun (congrArg DFunLike.coe (RingHom.ext_rat _ (RingHom.id ℚ))) r)

attribute [local instance]
  leftModObj in
/-- Scaling by `2` on the trivial `𝔾_m`-torsor over the curve `X = 𝔸¹_ℚ`, where
`S = T = Spec ℚ`: the map `(g, x) ↦ (2g, x)` of `𝔾_m × 𝔸¹`. It lies over `X_T` and is
`𝔾_m`-equivariant, being right multiplication by the constant section `2`. -/
def trivialGmMulTwo :
    Scheme.Torsor.Hom trivialGm trivialGm where
  hom := rightMul (constTwo curveT)
  isModHom :=
    inferInstanceAs (IsModHom gmA1 (rightMul (constTwo curveT)))
  hom_proj := rightMul_snd _

/-- The restriction `P|_U = P ×_{X_T} U` of the trivial `𝔾_m`-torsor `P` on `X_T = 𝔸¹_ℚ` to the
open set `U = 𝔸¹ ∖ {0}` left after removing the graph of `x = 0`. It is a `𝔾_m`-space over `U`,
with action `g·(e, u) = (g e, u)`. -/
def trivialGmAwayOrigin : Scheme.EquivariantOver gmA1
    (Over.mk ((Bun.graphComplement origin).ι ≫ curveT.hom)) :=
  Scheme.Torsor.restrict (Bun.awayGraph origin) |>.obj trivialGm

/-- Scaling by `2` over the punctured line `U = 𝔸¹ ∖ {0}`: the restriction of `(g, x) ↦ (2g, x)`
to `P|_U`. This equivariant automorphism over `U` serves as the gluing datum `α` of a point
`(P, P, α)` in the fibre of the Hecke stack at `x = 0`. -/
def trivialGmAwayOriginMulTwo : Scheme.EquivariantOver.Hom
    trivialGmAwayOrigin trivialGmAwayOrigin :=
  Scheme.Torsor.restrict (Bun.awayGraph origin) |>.map trivialGmMulTwo

section HeckePoint

open scoped MonObj

/-- The inverse of the constant section `2` over `X_T`, that is, the constant section
`1/2`. -/
def constHalf : curveT ⟶ gmA1 :=
  (constTwo curveT)⁻¹

attribute [local instance]
  leftModObj in
/-- Scaling by `1/2` on the trivial torsor, which undoes `trivialGmMulTwo`. -/
def trivialGmMulHalf :
    Scheme.Torsor.Hom trivialGm trivialGm where
  hom := rightMul constHalf
  isModHom :=
    inferInstanceAs (IsModHom gmA1 (rightMul constHalf))
  hom_proj := rightMul_snd _

/-- Scaling by `2`, packaged with its inverse as an automorphism of the trivial torsor in
the groupoid `Bun_{𝔾_m}(T)`. -/
def trivialGmMulTwoIso :
    trivialGm ≅ trivialGm where
  hom := trivialGmMulTwo
  inv := trivialGmMulHalf
  hom_inv_id :=
    Scheme.Torsor.Hom.ext <| rightMul_mul_inv (constTwo curveT)
  inv_hom_id :=
    Scheme.Torsor.Hom.ext <| rightMul_inv_mul (constTwo curveT)

/-- A point `(T, x, P₁, P₂, α)` of the Hecke stack `H_{𝔾_m}` for the curve `X = 𝔸¹_ℚ`, with
`S = T = Spec ℚ` and `𝒢 = 𝔾_m × 𝔸¹`. The point of the curve is `x = 0`, both `P₁` and `P₂` are the
trivial `𝔾_m`-torsor on `X_T = 𝔸¹`, and the modification `α : P₁|_U ≅ P₂|_U` over
`U = 𝔸¹ ∖ {0}` is the equivariant isomorphism `(g, x) ↦ (2g, x)`. -/
def heckePointMulTwo :
    Bun.Hecke affineLine gmA1 where
  base := baseT
  x := origin
  pt :=
    { left := ⟨trivialGm⟩
      right := ⟨trivialGm⟩
      hom := ⟨Scheme.Torsor.restrict (Bun.awayGraph origin) |>.mapIso trivialGmMulTwoIso⟩ }

/-- Scaling by `2` on the trivial torsor forms a cartesian square over the map of curves
induced by `𝟙_T`, because both horizontal maps are isomorphisms. -/
lemma isPullback_mulTwo : IsPullback
    (rightMul (constTwo curveT)) trivialGm.proj
    trivialGm.proj ((Over.pullback affineLine).map (𝟙 baseT)) := by
  have hiso : IsIso (rightMul (constTwo curveT)) := ⟨rightMul constHalf,
    rightMul_mul_inv (constTwo curveT), rightMul_inv_mul (constTwo curveT)⟩
  rw [CategoryTheory.Functor.map_id]
  refine IsPullback.of_horiz_isIso ⟨?_⟩
  exact (rightMul_snd _).trans (Category.comp_id _).symm

attribute [local instance]
  leftModObj in
/-- An automorphism of `heckePointMulTwo` lying over `𝟙_T`: it scales both torsors `P₁` and `P₂`
by `2`, via `(g, x) ↦ (2g, x)`, and is compatible with `α` away from `x = 0`. -/
def heckePointMulTwoAut :
    Bun.Hecke.Hom heckePointMulTwo heckePointMulTwo where
  base := 𝟙 _
  x_comp := Category.id_comp _
  left :=
    rightMul (constTwo curveT)
  isModHom_left :=
    inferInstanceAs (IsModHom gmA1 (rightMul (constTwo curveT)))
  isPullback_left :=
    isPullback_mulTwo
  right :=
    rightMul (constTwo curveT)
  isModHom_right :=
    inferInstanceAs (IsModHom gmA1 (rightMul (constTwo curveT)))
  isPullback_right :=
    isPullback_mulTwo
  restricts :=
    ⟨𝟙 _, by rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp], rfl⟩

end HeckePoint

section Elementary

open scoped MonObj
open CartesianMonoidalCategory

variable {Z : Scheme.{u}} {𝒢 W U : Over Z}
variable [GrpObj 𝒢] [Flat 𝒢.hom] [LocallyOfFinitePresentation 𝒢.hom]
variable (j : U ⟶ W)

attribute [local instance]
  leftModObj

/-- The `𝒢`-action that `Scheme.Torsor.restrictModObj` puts on the restriction `P|_U` of
the trivial torsor `P`. -/
abbrev restrictTrivialModObj :
    ModObj 𝒢 (pullback (trivialTorsor 𝒢 W).proj j) :=
  Scheme.Torsor.restrictModObj j <| trivialTorsor 𝒢 W

attribute [local instance]
  restrictTrivialModObj

@[reassoc (attr := simp)]
lemma restrictTrivial_smul_fst :
    ModObj.smul (M := 𝒢)
        (X := pullback (trivialTorsor 𝒢 W).proj j) ≫ pullback.fst _ _ =
      (𝒢 ◁ pullback.fst _ _) ≫
        ModObj.smul (M := 𝒢) (X := 𝒢 ⊗ W) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma restrictTrivial_smul_snd :
    ModObj.smul (M := 𝒢)
        (X := pullback (trivialTorsor 𝒢 W).proj j) ≫ pullback.snd _ _ =
      snd _ _ ≫ pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- On the total space of the trivial torsor, `𝒢` acts by multiplying the first factor
from the left. -/
lemma trivialTorsor_smul :
    ModObj.smul (M := 𝒢) (X := (trivialTorsor 𝒢 W).tot) =
      (α_ 𝒢 𝒢 W).inv ≫ μ ▷ W :=
  rfl

/-- A section `t : U → 𝒢` acts on the restricted trivial torsor
`P|_U = (𝒢 ×_Z W) ×_W U` by right multiplication, `(g, w, u) ↦ (g t(u), w, u)`. -/
def twist (t : U ⟶ 𝒢) : pullback (trivialTorsor 𝒢 W).proj j ⟶
    pullback (trivialTorsor 𝒢 W).proj j :=
  pullback.lift
    (lift ((pullback.fst _ _ ≫ fst 𝒢 W) * (pullback.snd _ _ ≫ t))
      (pullback.fst _ _ ≫ snd 𝒢 W))
    (pullback.snd _ _)
    (lift_snd _ _ |>.trans pullback.condition)

@[reassoc (attr := simp)]
lemma twist_fst (t : U ⟶ 𝒢) :
    twist j t ≫ pullback.fst _ _ =
      lift ((pullback.fst _ _ ≫ fst 𝒢 W) * (pullback.snd _ _ ≫ t))
        (pullback.fst _ _ ≫ snd 𝒢 W) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma twist_snd (t : U ⟶ 𝒢) :
    twist j t ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- The unit section twists trivially. -/
lemma twist_one :
    twist j (1 : U ⟶ 𝒢) = 𝟙 _ := by
  apply pullback.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_one]
  · simp only [Category.id_comp, twist, pullback.lift_snd]

/-- The twists by `s` and by `t` compose, in this order, to the twist by `s t`. -/
lemma twist_comp (s t : U ⟶ 𝒢) :
    twist j s ≫ twist j t = twist j (s * t) := by
  refine pullback.hom_ext ?onTorsor ?onBase
  case onBase =>
    simp only [twist, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
  case onTorsor =>
    apply CartesianMonoidalCategory.hom_ext <;> simp [mul_assoc, MonObj.comp_mul]

/-- Twisting on the right commutes with the action `g·(e, u) = (g e, u)` of `𝒢` on
`P|_U`. -/
lemma smul_twist (s : U ⟶ 𝒢) :
    ModObj.smul (M := 𝒢)
        (X := pullback (trivialTorsor 𝒢 W).proj j) ≫ twist j s =
      (𝒢 ◁ twist j s) ≫
        ModObj.smul (M := 𝒢)
          (X := pullback (trivialTorsor 𝒢 W).proj j) := by
  refine pullback.hom_ext ?onTorsor ?onBase
  -- the component in `U` is untouched by both maps
  case onBase =>
    iterate 2 rw [Category.assoc]
    erw [twist_snd, restrictTrivial_smul_snd]
    erw [whiskerLeft_snd_assoc, twist_snd]
  -- the component in `𝒢 ×_Z W` is associativity of the multiplication
  case onTorsor =>
    apply CartesianMonoidalCategory.hom_ext
    all_goals
      simp [mul_assoc, left_smul, MonObj.comp_mul, MonObj.mul_eq_mul]

/-- The morphism of `𝒢`-spaces over `U` whose underlying map is the twist by `s`. -/
def twistHom (s : U ⟶ 𝒢) : (Scheme.Torsor.restrict j).obj (trivialTorsor 𝒢 W) ⟶
    (Scheme.Torsor.restrict j).obj
      (trivialTorsor 𝒢 W) where
  hom := twist j s
  isModHom := ⟨smul_twist j s⟩
  hom_proj := twist_snd j s

/-- For `P` the trivial torsor, the automorphism of `P|_U` given by the twist by `s`; its
inverse is the twist by `s⁻¹`. -/
def twistIso (s : U ⟶ 𝒢) : (Scheme.Torsor.restrict j).obj (trivialTorsor 𝒢 W) ≅
    (Scheme.Torsor.restrict j).obj
      (trivialTorsor 𝒢 W) where
  hom := twistHom j s
  inv := twistHom j s⁻¹
  hom_inv_id := by
    refine Scheme.EquivariantOver.Hom.ext ((twist_comp j _ _).trans ?_)
    rw [mul_inv_cancel, twist_one]
    rfl
  inv_hom_id := by
    refine Scheme.EquivariantOver.Hom.ext ((twist_comp j _ _).trans ?_)
    rw [inv_mul_cancel, twist_one]
    rfl

end Elementary

section Coordinate

/-- The open curve `U = 𝔸¹ ∖ {0}`, obtained from `X_T = 𝔸¹_ℚ` by removing the graph of the
point `x = 0`. -/
abbrev awayOrigin :
    Over (Spec ringA1) :=
  Over.mk <|
    (Bun.graphComplement origin).ι ≫ curveT.hom

/-- A scheme has at most one morphism to `Spec ℚ`. -/
lemma to_specQ_ext {Z : Scheme.{0}} (p q : Z ⟶ Spec ringQ) :
    p = q := by
  apply ext_of_isAffine
  refine (cancel_epi (Scheme.ΓSpecIso ringQ).inv).1 ?_
  exact CommRingCat.hom_ext (RingHom.ext_rat _ _)

/-- `x` generates a maximal ideal of `ℚ[x]`. -/
lemma isMaximal_span_X : (Ideal.span {(Polynomial.X : Polynomial ℚ)}).IsMaximal := by
  apply PrincipalIdealRing.isMaximal_of_irreducible
  exact Polynomial.irreducible_X

/-- The coordinate `x` lies in none of the primes `𝔭` under points of `U`, that is, `U`
misses the origin. -/
lemma X_not_mem (u : awayOrigin.left) :
    (Polynomial.X : Polynomial ℚ) ∉
      (awayOrigin.hom u).asIdeal := by
  intro hu
  -- only one point of the affine line has `x` in its prime, as `(x)` is maximal
  have hpt : ∀ v w : Spec ringA1, (Polynomial.X : Polynomial ℚ) ∈ v.asIdeal →
      (Polynomial.X : Polynomial ℚ) ∈ w.asIdeal → v = w := by
    intro v w hv hw
    have hv' := isMaximal_span_X.eq_of_le v.2.ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 hv)
    have hw' := isMaximal_span_X.eq_of_le w.2.ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 hw)
    exact PrimeSpectrum.ext (hv'.symm.trans hw')
  -- the point `p` of the graph is such a point
  obtain ⟨o⟩ := (inferInstance : Nonempty (Spec ringQ))
  set p := pullbackGraph origin o
  have hp : (Polynomial.X : Polynomial ℚ) ∈
      (curveT.hom p).asIdeal := by
    have hpo : curveT.hom p = origin.left o := by
      rw [← Scheme.Hom.comp_apply]
      exact congrArg (fun φ ↦ φ o) (pullbackGraph_snd origin)
    rw [hpo]
    change Polynomial.X ∈ Ideal.comap (Polynomial.evalRingHom (0 : ℚ)) o.asIdeal
    simp
  -- `X_T → 𝔸¹` is an isomorphism, so `u` lies on the graph
  have hiso : IsIso curveT.hom :=
    inferInstanceAs
      (IsIso (pullback.snd (𝟙 (Spec ringQ)) affineLine))
  have inj : Function.Injective curveT.hom :=
    curveT.hom.isOpenEmbedding.injective
  have hup : (Bun.graphComplement origin).ι u = p :=
    inj (hpt _ _ hu hp)
  have hout : (Bun.graphComplement origin).ι u ∉ closure (Set.range (pullbackGraph origin)) :=
    u.2
  exact hout (hup ▸ subset_closure ⟨o, rfl⟩)

/-- The function `x` restricted to `U`. -/
def coordU :
    Γ(awayOrigin.left, ⊤) :=
  awayOrigin.hom.appTop <|
    (Scheme.ΓSpecIso ringA1).inv Polynomial.X

/-- The function `x` is invertible on `U = 𝔸¹ ∖ {0}`. -/
lemma isUnit_coordU :
    IsUnit coordU := by
  -- `x` vanishes nowhere on `U`
  have hmem : ∀ u : awayOrigin.left, u ∈ awayOrigin.left.basicOpen coordU := by
    intro u
    rw [coordU]
    rw [← Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine]
    exact X_not_mem u
  exact RingedSpace.isUnit_of_isUnit_germ
    awayOrigin.left.toLocallyRingedSpace.toRingedSpace ⊤ coordU
    fun u _ ↦ (awayOrigin.left.mem_basicOpen_top coordU u).1 (hmem u)

/-- The ring map `ℚ[t, t⁻¹] → Γ(U)` sending `t` to the unit `x`. -/
def coordRingHom :
    ringGm ⟶ Γ(awayOrigin.left, ⊤) :=
  CommRingCat.ofHom <|
    LaurentPolynomial.eval₂
      ((Scheme.ΓSpecIso ringQ).inv ≫
        (awayOrigin.hom ≫ affineLine).appTop).hom
      isUnit_coordU.unit

/-- The coordinate `x`, seen as a section `U → 𝔾_m × 𝔸¹` over `𝔸¹`. -/
def coordSection :
    awayOrigin ⟶ gmA1 :=
  Over.homMk
    (pullback.lift (awayOrigin.left.toSpecΓ ≫ Spec.map coordRingHom) awayOrigin.hom
      (to_specQ_ext _ _))
    (pullback.lift_snd _ _ _)

end Coordinate

/-- The elementary modification at `x = 0`, as a point `(T, x, P₁, P₂, α)` of the Hecke stack
`H_{𝔾_m}` of the curve `X = 𝔸¹_ℚ` (`S = T = Spec ℚ`, `𝒢 = 𝔾_m × 𝔸¹`). Both `P₁` and `P₂` are the
trivial `𝔾_m`-torsor on `X_T = 𝔸¹`, and `α : P₁|_U ≅ P₂|_U` is the equivariant isomorphism
`(g, u) ↦ (g·x(u), u)` over `U = 𝔸¹ ∖ {0}`: multiplication by the coordinate, which is a unit only
on `U` (on line bundles, `O ↝ O(0)`). -/
def heckePointElementary :
    Bun.Hecke affineLine gmA1 where
  base := baseT
  x := origin
  pt :=
    { left := ⟨trivialGm⟩
      right := ⟨trivialGm⟩
      hom :=
        ⟨twistIso (Bun.awayGraph origin) coordSection⟩ }

/-- The gluing datum of the elementary modification at `x = 0`: the map of `𝔾_m`-spaces
`(g, u) ↦ (g·x(u), u)` from `P|_U` to itself over `U = 𝔸¹ ∖ {0}`. -/
def trivialGmAwayOriginMulCoord : Scheme.EquivariantOver.Hom
    trivialGmAwayOrigin trivialGmAwayOrigin :=
  twistHom
    (Bun.awayGraph origin) coordSection

end RT.Witnesses.AlgebraicGeometry.Stack.BunG.HeckeStack

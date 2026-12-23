import Canon.AlgebraicGeometry.Stack.BunG.VectorBundle
import Canon.AlgebraicGeometry.Stack.BunG.VectorBundle.Sanity

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory
open Opposite AlgebraicGeometry Pseudofunctor VectorBundleSanity

attribute [-instance]
  CoGrothendieck.categoryStruct

namespace RT.Witnesses.AlgebraicGeometry.Stack
namespace BunG.VectorBundle

section Split

variable {Y : Scheme.{u}}

/-- The structure sheaf `O_B`, regarded as a module over itself. -/
abbrev unitMod (B : Scheme.{u}) : B.Modules :=
  SheafOfModules.unit B.ringCatSheaf

/-- The inclusion `O → O^n` of the `k`-th summand. -/
abbrev basisVec {n : ℕ} (k : Fin n) : unitMod Y ⟶ freeMod Y n :=
  SheafOfModules.ιFree (ULift.up k)

/-- The morphism `O^n → F` sending the `k`-th basis vector to `v k`. -/
def freeDesc {n : ℕ} {F : Y.Modules} (v : Fin n → (unitMod Y ⟶ F)) :
    freeMod Y n ⟶ F :=
  Cofan.IsColimit.desc
    (SheafOfModules.isColimitFreeCofan (R := Y.ringCatSheaf) (ULift.{u} (Fin n)))
    fun k => v k.down

@[reassoc (attr := simp)]
lemma basisVec_freeDesc {n : ℕ} {F : Y.Modules}
    (v : Fin n → (unitMod Y ⟶ F)) (k : Fin n) :
    basisVec k ≫ freeDesc v = v k :=
  Cofan.IsColimit.fac
    (SheafOfModules.isColimitFreeCofan (R := Y.ringCatSheaf) (ULift.{u} (Fin n)))
    (fun j : ULift.{u} (Fin n) => v j.down) (ULift.up k)

lemma hom_ext_free {n : ℕ} {F : Y.Modules} {a b : freeMod Y n ⟶ F}
    (hab : ∀ k : Fin n, basisVec k ≫ a = basisVec k ≫ b) : a = b := by
  refine Cofan.IsColimit.hom_ext
    (SheafOfModules.isColimitFreeCofan (R := Y.ringCatSheaf) (ULift.{u} (Fin n))) _ _ ?_
  rintro ⟨k⟩
  exact hab k

/-- The inclusion `O → O²` of the first summand. -/
def splitι :
    freeMod Y 1 ⟶ freeMod Y 2 :=
  freeDesc ![basisVec 0]

/-- The projection `O² → O` onto the second summand. -/
def splitπ :
    freeMod Y 2 ⟶ freeMod Y 1 :=
  freeDesc ![0, basisVec 0]

/-- The projection `O² → O` onto the first summand; it retracts `splitι`. -/
def splitr :
    freeMod Y 2 ⟶ freeMod Y 1 :=
  freeDesc ![basisVec 0, 0]

/-- The inclusion `O → O²` of the second summand; it is a section of `splitπ`. -/
def splits :
    freeMod Y 1 ⟶ freeMod Y 2 :=
  freeDesc ![basisVec 1]

lemma hom_ext_one {F : Y.Modules} {a b : freeMod Y 1 ⟶ F}
    (hab : basisVec 0 ≫ a = basisVec 0 ≫ b) :
    a = b :=
  hom_ext_free (Fin.forall_fin_one.mpr hab)

lemma hom_ext_two {F : Y.Modules} {a b : freeMod Y 2 ⟶ F}
    (hfst : basisVec 0 ≫ a = basisVec 0 ≫ b)
    (hsnd : basisVec 1 ≫ a = basisVec 1 ≫ b) :
    a = b :=
  hom_ext_free (Fin.forall_fin_two.mpr ⟨hfst, hsnd⟩)

lemma splitι_splitπ : splitι (Y := Y) ≫ splitπ = 0 := by
  apply hom_ext_one
  simp [splitι, splitπ]

/-- The sequence `0 → O → O² → O → 0` splits, by the decomposition `O² = O ⊕ O`. -/
def splitting :
    (ShortComplex.mk (splitι (Y := Y)) splitπ
      splitι_splitπ).Splitting where
  r := splitr
  s := splits
  f_r := hom_ext_one <| by
    simp [splitι, splitr]
  s_g := hom_ext_one <| by
    simp [splits, splitπ]
  id := by
    refine hom_ext_two ?_ ?_ <;>
      simp [Preadditive.comp_add, splitι, splitπ, splitr, splits]

end Split

section Family

variable {X B : Scheme.{u}}
  (q : X ⟶ B)

/-- The point of `Fl^2_{1,1}` over `U` given by the split extension
`0 → O → O² → O → 0` on `X ×_B U`. -/
def splitExtension (U : Over B) :
    VectExtension q 1 1 where
  base := U
  sub := freeMod (Over.pullback q |>.obj U).left 1
  mid := freeMod (Over.pullback q |>.obj U).left 2
  quot := freeMod (Over.pullback q |>.obj U).left 1
  ι := splitι
  π := splitπ
  zero := splitι_splitπ
  shortExact := splitting.shortExact
  sub_rank :=
    isLocallyFreeOfRank_free _ 1
  mid_rank :=
    isLocallyFreeOfRank_free _ 2
  quot_rank :=
    isLocallyFreeOfRank_free _ 1

/-- In a preadditive category `-1` is invertible, being its own inverse. -/
lemma isIso_neg_id {A : Type*} [Category A] [Preadditive A] (M : A) : IsIso (-𝟙 M) := by
  refine ⟨-𝟙 M, ?_, ?_⟩ <;> simp

lemma neg_id_comm {A : Type*} [Category A] [Preadditive A]
    {M N : A} (a : M ⟶ N) :
    (-𝟙 M) ≫ a = a ≫ (-𝟙 N) := by
  simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, Category.comp_id]

/-- `-1` in a fibre becomes a cartesian morphism of the CoGrothendieck construction. -/
lemma cartesian_neg {U : Over B}
    (M : (relativeModules q).obj ⟨op U⟩) :
    relativeModules.cartesian q
      ((CoGrothendieck.ι (relativeModules q) U).map (-𝟙 M)) := by
  change IsIso ((-𝟙 M) ≫ ((relativeModules q).mapId ⟨op U⟩).inv.toNatTrans.app M)
  have : IsIso (-𝟙 M) := by
    refine ⟨-𝟙 M, ?_, ?_⟩ <;> simp
  infer_instance

/-- Every point of `Fl^n_{n₁,n₂}` has the automorphism `-1`, lying over the identity
of its base. -/
def negHom {n₁ n₂ : ℕ} (E : VectExtension q n₁ n₂) : VectExtension.Hom q E E where
  sub := (CoGrothendieck.ι (relativeModules q) E.base).map (-𝟙 E.sub)
  mid := (CoGrothendieck.ι (relativeModules q) E.base).map (-𝟙 E.mid)
  quot := (CoGrothendieck.ι (relativeModules q) E.base).map (-𝟙 E.quot)
  sub_base := rfl
  quot_base := rfl
  comm_ι := (CommSq.mk (neg_id_comm E.ι)).map (CoGrothendieck.ι (relativeModules q) E.base)
  comm_π := (CommSq.mk (neg_id_comm E.π)).map (CoGrothendieck.ι (relativeModules q) E.base)
  cartesian :=
    ⟨cartesian_neg q _, cartesian_neg q _,
      cartesian_neg q _⟩

end Family

/-- The field `ℚ`, as an object of `CommRingCat`. -/
abbrev ringQ : CommRingCat.{0} :=
  .of ℚ

/-- The polynomial ring `ℚ[x]`, whose spectrum is `𝔸¹_ℚ`. -/
abbrev ringA1 : CommRingCat.{0} :=
  .of (Polynomial ℚ)

/-- The structure morphism `𝔸¹_ℚ → Spec ℚ` of the affine line. -/
abbrev affineLine :
    Spec ringA1 ⟶ Spec ringQ :=
  Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (Polynomial ℚ)

/-- A point of `Fl^2_{1,1}` for the curve `X = 𝔸¹_ℚ` with `S = T = Spec ℚ`: the split extension
`0 → O → O² → O → 0`, whose sub and quotient are the line bundle `O` and whose middle term is
`O² = O ⊕ O`. -/
def splitExtensionA1 :
    VectExtension affineLine 1 1 :=
  splitExtension affineLine <| Over.mk <| 𝟙 (Spec ringQ)

/-- Multiplication by `-1` on all three bundles of the split extension `0 → O → O² → O → 0` on
`𝔸¹_ℚ`: an automorphism in `Fl^2_{1,1}` lying over `𝟙 T`. -/
def splitExtensionA1Neg :
    VectExtension.Hom affineLine
      splitExtensionA1 splitExtensionA1 :=
  negHom affineLine splitExtensionA1

section Trivial

open scoped MonObj
open CartesianMonoidalCategory

variable {D : Type*} [Category D]
  [CartesianMonoidalCategory D]
  (G V : D) [GrpObj G]

/-- The action of `G` on `G ⊗ V` which multiplies the `G`-coordinate from the left. -/
abbrev leftModObj :
    ModObj G (G ⊗ V) where
  smul := (α_ G G V).inv ≫ μ ▷ V
  one_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.one_eq_one, MonObj.comp_one, MonObj.mul_eq_mul, MonObj.comp_mul,
        leftUnitor_hom]
  mul_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.mul_eq_mul, MonObj.comp_mul, mul_assoc]

attribute [local instance]
  leftModObj

/-- The defining formula of the left action. -/
lemma left_smul :
    ModObj.smul (M := G) (X := G ⊗ V) =
      (α_ G G V).inv ≫ μ ▷ V :=
  rfl

/-- Acting from the left does not change the `V`-coordinate. -/
lemma left_smul_snd :
    ModObj.smul (M := G) (X := G ⊗ V) ≫ snd G V =
      snd G (G ⊗ V) ≫ snd G V := by
  simp [left_smul]

/-- Invertibility of the shear map `(g, h, v) ↦ ((g h, v), (h, v))`; the inverse recovers
`g` as the quotient of the two `G`-coordinates. -/
lemma isIso_left_shear
    [HasPullbacks D] :
    IsIso (pullback.lift
      (ModObj.smul (M := G) (X := G ⊗ V))
      (snd G (G ⊗ V)) (left_smul_snd G V)) := by
  refine ⟨lift
      ((pullback.fst (snd G V) (snd G V) ≫ fst G V)
        * (pullback.snd (snd G V) (snd G V) ≫ fst G V)⁻¹)
      (pullback.snd _ _), ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext <;>
      simp only [lift_fst, lift_snd, Category.assoc, Category.id_comp,
        MonObj.comp_mul, GrpObj.comp_inv, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    simp [MonObj.comp_mul, MonObj.mul_eq_mul, left_smul]
  · apply pullback.hom_ext <;>
      simp only [lift_snd, pullback.lift_fst, pullback.lift_snd, Category.assoc,
        Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext <;> first
      | (simp [left_smul, pullback.condition]; done)
      | simp [MonObj.comp_mul, MonObj.mul_eq_mul, left_smul]

variable {G V}

/-- A map `a : V → G` gives the endomorphism `(g, v) ↦ (g a(v), v)` of `G ⊗ V`. -/
def rightMul (a : V ⟶ G) :
    G ⊗ V ⟶ G ⊗ V :=
  lift (fst G V * (snd G V ≫ a)) (snd G V)

@[reassoc (attr := simp)]
lemma rightMul_snd (a : V ⟶ G) : rightMul a ≫ snd G V = snd G V := by
  rw [rightMul, lift_snd]

@[reassoc (attr := simp)]
lemma rightMul_fst (a : V ⟶ G) : rightMul a ≫ fst G V = fst G V * (snd G V ≫ a) := by
  rw [rightMul, lift_fst]

lemma rightMul_comp_inv (a : V ⟶ G) :
    rightMul a ≫ rightMul a⁻¹ = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [rightMul, MonObj.comp_mul, GrpObj.comp_inv, mul_assoc]

instance (a : V ⟶ G) : IsIso (rightMul a) := by
  refine ⟨rightMul a⁻¹, rightMul_comp_inv a, ?_⟩
  simpa using rightMul_comp_inv a⁻¹

/-- Left and right multiplication commute, so `rightMul a` is equivariant. -/
lemma smul_rightMul (a : V ⟶ G) :
    ModObj.smul (M := G) (X := G ⊗ V) ≫ rightMul a =
      (G ◁ rightMul a) ≫ ModObj.smul (M := G) (X := G ⊗ V) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [left_smul, rightMul, MonObj.mul_eq_mul, MonObj.comp_mul, mul_assoc]

instance (a : V ⟶ G) :
    IsModHom G (rightMul a) :=
  ⟨smul_rightMul a⟩

variable {B : Scheme.{u}}
  (H P : Over B) [GrpObj H]

/-- The projection `H ×_B P → P` is surjective, since the unit of `H` splits it. -/
lemma surjective_snd :
    Surjective (snd H P).left := by
  rw [Over.snd_left]
  let unitSec : P.left ⟶ pullback H.hom P.hom :=
    pullback.lift
      (P.hom ≫ (η[H]).left) (𝟙 P.left) (by simp)
  have hunit : unitSec ≫ pullback.snd H.hom P.hom = 𝟙 P.left := pullback.lift_snd _ _ _
  have : Surjective (unitSec ≫ pullback.snd H.hom P.hom) := by
    rw [hunit]
    infer_instance
  exact Surjective.of_comp unitSec _

/-- For `H` flat and locally of finite presentation, the projection `H ×_B P → P` is an
`H`-torsor, the trivial one. -/
def trivialTorsor
    [Flat H.hom] [LocallyOfFinitePresentation H.hom] :
    Scheme.Torsor H P where
  tot := H ⊗ P
  proj := snd H P
  smul_proj := left_smul_snd H P
  isIso_act := isIso_left_shear H P
  flat := by
    rw [Over.snd_left]
    infer_instance
  surjective := surjective_snd H P
  locallyOfFinitePresentation := by
    rw [Over.snd_left]
    infer_instance

end Trivial

/-- The Laurent polynomial ring `ℚ[t, t⁻¹]`, the coordinate ring of `𝔾_m`. -/
abbrev ringGm : CommRingCat.{0} :=
  .of (LaurentPolynomial ℚ)

/-- The multiplicative group `𝔾_m` as a scheme over `Spec ℚ`. -/
abbrev gmQ :
    Over (Spec ringQ) :=
  (Spec ringGm).asOver (Spec ringQ)

instance :
    GrpObj (Over.mk gmQ.hom) :=
  inferInstanceAs (GrpObj gmQ)

instance : Flat gmQ.hom := by
  change Flat <| Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (LaurentPolynomial ℚ)
  rw [Flat.SpecMap_iff]
  exact RingHom.flat_algebraMap_iff.2 inferInstance

instance :
    LocallyOfFinitePresentation gmQ.hom := by
  change LocallyOfFinitePresentation <|
    Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (LaurentPolynomial ℚ)
  rewrite [LocallyOfFinitePresentation.SpecMap_iff]
  exact RingHom.finitePresentation_algebraMap.2 <|
    Algebra.FinitePresentation.of_finiteType.1 inferInstance

/-- `𝔾_m` pulled back to the affine line, i.e. the constant group `𝔾_m × 𝔸¹ → 𝔸¹`. -/
abbrev gmA1 :
    Over (Spec ringA1) :=
  Over.mk (pullback.snd gmQ.hom affineLine)

instance : GrpObj gmA1 :=
  Over.grpObjMkPullbackSnd

instance : Flat gmA1.hom := by
  dsimp
  infer_instance

instance : LocallyOfFinitePresentation gmA1.hom := by
  dsimp
  infer_instance

/-- Evaluation `ℚ[t, t⁻¹] → ℚ` at `t = 2`, a rational point of `𝔾_m`. -/
def evalTwo : ringGm ⟶ ringQ :=
  CommRingCat.ofHom <|
    LaurentPolynomial.eval₂ (RingHom.id ℚ) (Units.mk0 2 two_ne_zero)

/-- For `P` over `𝔸¹`, the `P`-point of `𝔾_m × 𝔸¹` with constant value `2`. -/
def constTwo (P : Over (Spec ringA1)) :
    P ⟶ gmA1 :=
  Over.homMk
    (pullback.lift (P.hom ≫ affineLine ≫ Spec.map evalTwo) P.hom <| by
      have hpt : Spec.map evalTwo ≫ gmQ.hom = 𝟙 _ := by
        change Spec.map evalTwo ≫
          Spec.map (CommRingCat.ofHom <| algebraMap ℚ _) = _
        rewrite [← Spec.map_comp, ← Spec.map_id]
        congr 1
        ext r
        exact congrFun (congrArg DFunLike.coe (RingHom.ext_rat _ (RingHom.id ℚ))) r
      exact (Category.assoc _ _ _).trans <|
        congrArg (P.hom ≫ ·) <| (Category.assoc _ _ _).trans <|
          (congrArg (affineLine ≫ ·) hpt).trans (Category.comp_id _))
    (pullback.lift_snd _ _ _)

/-- `Spec ℚ` over itself, used as the test scheme `T`. -/
abbrev baseT :
    Over (Spec ringQ) :=
  Over.mk (𝟙 (Spec ringQ))

/-- The base change `X ×_S T` of the curve, which is again `𝔸¹_ℚ`. -/
abbrev curveT :
    Over (Spec ringA1) :=
  (Over.pullback affineLine).obj baseT

/-- The trivial torsor under `𝔾_m` over `X ×_S T`. -/
abbrev trivialGm :
    Scheme.Torsor gmA1 curveT :=
  trivialTorsor gmA1 curveT

attribute [local instance]
  leftModObj in
/-- The self-map of the trivial `𝔾_m`-torsor which multiplies by `2`. -/
abbrev mulTwo :
    trivialGm.tot ⟶ trivialGm.tot :=
  rightMul (constTwo curveT)

/-- A point of the change-of-group stack for `B = 𝔾_m ↪ G = 𝔾_m` (a torus is its own Borel), on
the curve `X = 𝔸¹_ℚ` with `T = Spec ℚ`. Both `E` and `F` are the trivial `𝔾_m`-torsor, and the
equivariant map `φ : E → F` is `(g, x) ↦ (2g, x)`. -/
def gmInductionA1 :
    Bun.Induction affineLine (𝟙 gmA1) where
  base := baseT
  torsor := trivialGm
  induced := trivialGm
  map := mulTwo
  map_proj := rightMul_snd _
  smul_map := by
    rw [id_tensorHom]
    exact smul_rightMul (G := gmA1) <| constTwo curveT

attribute [local instance]
  leftModObj in
/-- `(g, x) ↦ (2g, x)` as an automorphism, over `𝟙 T`, of the trivial `𝔾_m`-bundle. -/
def mulTwoBun :
    (⟨baseT, trivialGm⟩ : Bun affineLine gmA1) ⟶
      ⟨baseT, trivialGm⟩ where
  base := 𝟙 _
  tot := mulTwo
  isModHom :=
    inferInstanceAs (IsModHom gmA1 (rightMul (constTwo curveT)))
  isPullback := by
    rw [CategoryTheory.Functor.map_id]
    have : IsIso mulTwo :=
      inferInstanceAs (IsIso (rightMul (constTwo curveT)))
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    simp [trivialGm, trivialTorsor]

/-- An automorphism of `gmInductionA1` over `𝟙 T`: it is `(g, x) ↦ (2g, x)` on the source torsor
and on the target torsor, and is compatible with `φ`. -/
def gmInductionA1MulTwo :
    Bun.Induction.Hom affineLine
      gmInductionA1 gmInductionA1 where
  src := mulTwoBun
  tgt := mulTwoBun
  base_eq := rfl
  map_comm := rfl

end BunG.VectorBundle
end RT.Witnesses.AlgebraicGeometry.Stack

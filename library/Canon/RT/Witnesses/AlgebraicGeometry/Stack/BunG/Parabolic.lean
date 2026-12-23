import Canon.AlgebraicGeometry.Stack.BunG.Parabolic
import Mathlib.AlgebraicGeometry.Modules.Tilde

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory
open AlgebraicGeometry

namespace RT.Witnesses.AlgebraicGeometry.Stack.BunG.Parabolic

section Trivial

open scoped MonObj
open CartesianMonoidalCategory

variable {D : Type*} [Category D]
  [CartesianMonoidalCategory D]
variable (G V : D) [GrpObj G]

/-- The action of `G` on the product `G ⊗ V` that multiplies the `G`-coordinate from
the left and leaves `V` alone. -/
abbrev leftModObj :
    ModObj G (G ⊗ V) where
  smul := (α_ G G V).inv ≫ μ ▷ V
  one_smul := by
    apply CategoryTheory.CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.one_eq_one, MonObj.comp_one, MonObj.mul_eq_mul,
        MonObj.comp_mul, leftUnitor_hom]
  mul_smul := by
    apply CategoryTheory.CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.comp_mul, MonObj.mul_eq_mul, mul_assoc]

attribute [local instance]
  leftModObj

/-- The defining formula of the left action on `G ⊗ V`. -/
lemma left_smul :
    ModObj.smul (M := G) (X := G ⊗ V) = (α_ G G V).inv ≫ μ ▷ V := by
  rfl

/-- Acting by `G` does not change the `V`-coordinate. -/
lemma left_smul_snd :
    ModObj.smul (M := G) (X := G ⊗ V) ≫ snd G V =
      snd G (G ⊗ V) ≫ snd G V := by
  simp [left_smul G V]

/-- The map `(g, h, v) ↦ ((g h, v), (h, v))` into the fibre square of `G ⊗ V → V` is
invertible; the inverse recovers `g` as the quotient of the two `G`-coordinates. -/
lemma isIso_left_shear [HasPullbacks D] :
    IsIso (pullback.lift
      (ModObj.smul (M := G) (X := G ⊗ V))
      (snd G (G ⊗ V)) (left_smul_snd G V)) := by
  refine ⟨⟨lift
    ((pullback.fst (snd G V) (snd G V) ≫ fst G V) *
      (pullback.snd (snd G V) (snd G V) ≫ fst G V)⁻¹)
    (pullback.snd (snd G V) (snd G V)), ?_, ?_⟩⟩
  · apply CategoryTheory.CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, Category.id_comp, lift_fst, lift_snd,
        MonObj.comp_mul, GrpObj.comp_inv, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc]
      simp [MonObj.comp_mul, MonObj.mul_eq_mul, left_smul]
    · simp only [Category.assoc, lift_snd, pullback.lift_snd, Category.id_comp]
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, lift_snd,
        Category.id_comp]
      apply CategoryTheory.CartesianMonoidalCategory.hom_ext
      · simp [MonObj.comp_mul, MonObj.mul_eq_mul, left_smul]
      · simp [pullback.condition, left_smul]
    · simp only [Category.assoc, pullback.lift_snd, lift_snd, Category.id_comp]

variable {G V}

/-- For `k : V → V'`, the map `G ◁ k : G ⊗ V → G ⊗ V'` respects the left actions. -/
lemma smul_whiskerLeft {V' : D} (k : V ⟶ V') :
    ModObj.smul (M := G) (X := G ⊗ V) ≫ (G ◁ k) = (𝟙 G ⊗ₘ (G ◁ k)) ≫
      ModObj.smul (M := G) (X := G ⊗ V') := by
  apply CategoryTheory.CartesianMonoidalCategory.hom_ext <;>
    simp [MonObj.comp_mul, MonObj.mul_eq_mul, left_smul]

/-- A morphism `s : V → G` gives the endomorphism `(g, v) ↦ (g s(v), v)` of `G ⊗ V`. -/
def rightMul (s : V ⟶ G) :
    G ⊗ V ⟶ G ⊗ V :=
  lift (fst G V * (snd G V ≫ s)) (snd G V)

@[reassoc (attr := simp)]
lemma rightMul_snd (s : V ⟶ G) : rightMul s ≫ snd G V = snd G V := by
  simp only [rightMul, lift_snd]

@[reassoc (attr := simp)]
lemma rightMul_fst (s : V ⟶ G) : rightMul s ≫ fst G V = fst G V * (snd G V ≫ s) := by
  simp only [rightMul, lift_fst]

lemma rightMul_comp_inv (s : V ⟶ G) :
    rightMul s ≫ rightMul s⁻¹ = 𝟙 (G ⊗ V) := by
  apply CategoryTheory.CartesianMonoidalCategory.hom_ext <;>
    simp [rightMul, MonObj.comp_mul, GrpObj.comp_inv, mul_assoc]

instance (s : V ⟶ G) : IsIso (rightMul s) := by
  have back : rightMul s⁻¹ ≫ rightMul s = 𝟙 _ := by
    simpa using rightMul_comp_inv s⁻¹
  exact ⟨rightMul s⁻¹, rightMul_comp_inv s, back⟩

/-- Left and right multiplications on `G ⊗ V` commute. -/
lemma smul_rightMul (s : V ⟶ G) :
    ModObj.smul (M := G) (X := G ⊗ V) ≫ rightMul s =
      (G ◁ rightMul s) ≫ ModObj.smul (M := G) (X := G ⊗ V) := by
  apply CategoryTheory.CartesianMonoidalCategory.hom_ext <;>
    simp [left_smul, rightMul, MonObj.mul_eq_mul, MonObj.comp_mul, mul_assoc]

instance (s : V ⟶ G) : IsModHom G (rightMul s) :=
  ⟨smul_rightMul s⟩

/-- `G ◁ k` intertwines right multiplication by the restricted section `k ≫ s` with
right multiplication by `s`. -/
lemma whiskerLeft_rightMul {V' : D} (k : V ⟶ V') (s : V' ⟶ G) :
    (G ◁ k) ≫ rightMul s =
      rightMul (k ≫ s) ≫ (G ◁ k) := by
  apply CategoryTheory.CartesianMonoidalCategory.hom_ext <;>
    simp [rightMul, MonObj.comp_mul]

variable {S : Scheme.{u}}
  (H U : Over S) [GrpObj H]

/-- The projection `H ×_S U → U` is surjective, being split by the unit of `H`. -/
lemma surjective_snd :
    Surjective (snd H U).left := by
  rw [Over.snd_left]
  obtain ⟨s, hs⟩ : ∃ s : U.left ⟶ pullback H.hom U.hom,
      s ≫ pullback.snd H.hom U.hom = 𝟙 U.left :=
    ⟨pullback.lift (U.hom ≫ (η[H]).left) (𝟙 U.left) (by simp), pullback.lift_snd _ _ _⟩
  have split_surj :
      Surjective (s ≫ pullback.snd H.hom U.hom) := by
    rw [hs]
    infer_instance
  exact Surjective.of_comp s _

/-- When `H` is flat and locally of finite presentation over `S`, the projection
`H ×_S U → U` is an `H`-torsor, the trivial one. -/
def trivialTorsor [Flat H.hom]
    [LocallyOfFinitePresentation H.hom] :
    Scheme.Torsor H U where
  tot := H ⊗ U
  proj := snd H U
  smul_proj := left_smul_snd H U
  isIso_act := isIso_left_shear H U
  flat := by
    rw [Over.snd_left]
    infer_instance
  surjective := surjective_snd H U
  locallyOfFinitePresentation := by
    rw [Over.snd_left]
    infer_instance

end Trivial

/-- The field `ℚ`, seen in the category of commutative rings. -/
abbrev ringQ : CommRingCat.{0} := .of ℚ

/-- The polynomial ring `ℚ[x]`, whose spectrum is the affine line. -/
abbrev ringA1 : CommRingCat.{0} := .of (Polynomial ℚ)

/-- The structure morphism `𝔸¹_ℚ → Spec ℚ` of the affine line. -/
abbrev affineLine :
    Spec ringA1 ⟶ Spec ringQ :=
  Spec.map
    (CommRingCat.ofHom <| algebraMap ℚ (Polynomial ℚ))

/-- The Laurent polynomials `ℚ[t, t⁻¹]`, the coordinate ring of `𝔾_m`. -/
abbrev ringGm : CommRingCat.{0} := .of (LaurentPolynomial ℚ)

/-- The multiplicative group `𝔾_m` as a scheme over `Spec ℚ`. -/
abbrev gmQ : Over (Spec ringQ) :=
  (Spec ringGm).asOver (Spec ringQ)

instance : GrpObj (Over.mk gmQ.hom) :=
  inferInstanceAs (GrpObj gmQ)

instance : Flat gmQ.hom := by
  change Flat (Spec.map
    (CommRingCat.ofHom <| algebraMap ℚ (LaurentPolynomial ℚ)))
  rw [Flat.SpecMap_iff]
  refine RingHom.flat_algebraMap_iff.mpr ?_
  infer_instance

instance :
    LocallyOfFinitePresentation gmQ.hom := by
  change LocallyOfFinitePresentation (Spec.map
    (CommRingCat.ofHom <| algebraMap ℚ (LaurentPolynomial ℚ)))
  rewrite [LocallyOfFinitePresentation.SpecMap_iff]
  refine RingHom.finitePresentation_algebraMap.mpr ?_
  exact Algebra.FinitePresentation.of_finiteType.mp inferInstance

/-- `𝔾_m` pulled back to the affine line, as a group scheme over `𝔸¹`. -/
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

/-- The ring map `ℚ[t, t⁻¹] → ℚ` sending `t` to `2`, a rational point of `𝔾_m`. -/
def evalTwo : ringGm ⟶ ringQ :=
  CommRingCat.ofHom <|
    LaurentPolynomial.eval₂ (RingHom.id ℚ) (Units.mk0 2 two_ne_zero)

/-- For `U` over `𝔸¹`, the `U`-valued point of `𝔾_m × 𝔸¹` whose `𝔾_m`-coordinate is
constantly `2`. -/
def constTwo (U : Over (Spec ringA1)) :
    U ⟶ gmA1 :=
  Over.homMk
    (pullback.lift (U.hom ≫ affineLine ≫ Spec.map evalTwo) U.hom (by
      have two_section : Spec.map evalTwo ≫ gmQ.hom = 𝟙 _ := by
        change Spec.map evalTwo ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℚ _)) = _
        rewrite [← Spec.map_comp, ← Spec.map_id]
        congr 1
        ext q
        exact congrFun (congrArg DFunLike.coe (RingHom.ext_rat _ (RingHom.id ℚ))) q
      exact (Category.assoc _ _ _).trans
        (congrArg (U.hom ≫ ·)
          ((Category.assoc _ _ _).trans
            ((congrArg (affineLine ≫ ·) two_section).trans
              (Category.comp_id _))))))
    (pullback.lift_snd _ _ _)

/-- Pulling the constant point `2` back along `k : U → U'` gives the constant point `2`
again. -/
lemma comp_constTwo {U U' : Over (Spec ringA1)} (k : U ⟶ U') :
    k ≫ constTwo U' = constTwo U := by
  ext
  simp only [constTwo, Over.comp_left, Over.homMk_left]
  apply pullback.hom_ext
  · rewrite [Category.assoc, pullback.lift_fst, pullback.lift_fst]
    rw [← Category.assoc, Over.w k]
  · rewrite [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    exact Over.w k

/-- The ring map `ℚ[x] → ℚ` sending `x` to `0`. -/
def evalZero : ringA1 ⟶ ringQ :=
  CommRingCat.ofHom (Polynomial.evalRingHom 0)

/-- The origin of the affine line, as a morphism `y : Spec ℚ → 𝔸¹_ℚ`. -/
abbrev origin : Spec ringQ ⟶ Spec ringA1 :=
  Spec.map evalZero

/-- The origin splits the structure morphism `𝔸¹_ℚ → Spec ℚ`. -/
lemma origin_section :
    origin ≫ affineLine = 𝟙 (Spec ringQ) := by
  have h : CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)) ≫ evalZero = 𝟙 ringQ := by
    ext q
    exact congrFun (congrArg DFunLike.coe (RingHom.ext_rat _ (RingHom.id ℚ))) q
  rw [← Spec.map_comp, ← Spec.map_id, h]

/-- `Spec ℚ` over itself, which serves as the test scheme `T`. -/
abbrev baseT : Over (Spec ringQ) :=
  Over.mk (𝟙 (Spec ringQ))

/-- The base change `X ×_S T` of the curve, which is `𝔸¹_ℚ` again. -/
abbrev curveT : Over (Spec ringA1) :=
  (Over.pullback affineLine).obj baseT

/-- `T` viewed over the curve `X` by means of the marked point `y = 0`. -/
abbrev pointT : Over (Spec ringA1) :=
  Over.mk (baseT.hom ≫ origin)

/-- The trivial torsor under `𝔾_m` over the curve `X ×_S T`. -/
abbrev trivialGm : Scheme.Torsor gmA1 curveT :=
  trivialTorsor gmA1 curveT

/-- The trivial torsor under `𝔾_m` over the marked point `0` of `X_T`. -/
abbrev trivialGmAtZero : Scheme.Torsor gmA1 pointT :=
  trivialTorsor gmA1 pointT

/-- The object of `Bun` over `T = Spec ℚ` given by the trivial `𝔾_m`-torsor on
`𝔸¹_ℚ`. -/
abbrev trivialBun : Bun affineLine gmA1 :=
  ⟨baseT, trivialGm⟩

/-- The section `y_T : T → X_T` induced by the marked point `y = 0`. -/
abbrev zeroSection : pointT ⟶ curveT :=
  Bun.fibreSection origin origin_section baseT

attribute [local instance]
  leftModObj in
/-- Take the torus `G = 𝔾_m`, which is its own Borel subgroup, so `B = G` and `i = 𝟙`. The
trivial bundle `P = 𝔾_m × 𝔸¹_ℚ` over `T = Spec ℚ` then has a parabolic structure at `y = 0`: its
fibre `P_0` is reduced to the trivial torsor `E = 𝔾_m × {0}`, and the map `E → P` lying over
`y_T` is the inclusion `(g, 0) ↦ (g, 0)`. -/
def parabolicAtZero :
    Bun.ParabolicStructure (𝟙 gmA1) origin origin_section trivialBun where
  torsor := trivialGmAtZero
  map := gmA1 ◁ zeroSection
  map_proj :=
    CartesianMonoidalCategory.whiskerLeft_snd _ _
  smul_map :=
    smul_whiskerLeft (G := gmA1) zeroSection

/-- The family of marked points with `y = 0` as its only member. -/
abbrev points :
    Unit → (Spec ringQ ⟶ Spec ringA1) :=
  fun _ ↦ origin

/-- Every member of the family `points` is a section of the curve. -/
lemma points_section : ∀ j, points j ≫ affineLine = 𝟙 _ := by
  intro _
  exact origin_section

/-- The trivial `𝔾_m`-bundle on `𝔸¹_ℚ`, together with the structure `parabolicAtZero` at the
only marked point `y = 0`, is a point of `Bun_{G,(y)}` for `G = B = 𝔾_m`. -/
def bunParabolicAtZero :
    BunParabolic (𝟙 gmA1) points points_section where
  bundle := trivialBun
  parabolic _ := parabolicAtZero

attribute [local instance]
  leftModObj in
/-- The trivial `𝔾_m`-torsor over `X_T` scaled by `2`. -/
abbrev mulTwo : trivialGm.tot ⟶ trivialGm.tot :=
  rightMul (constTwo curveT)

attribute [local instance]
  leftModObj in
/-- The trivial `𝔾_m`-torsor over the marked point `0` scaled by `2`. -/
abbrev mulTwoAtZero : trivialGmAtZero.tot ⟶ trivialGmAtZero.tot :=
  rightMul (constTwo pointT)

attribute [local instance]
  leftModObj in
/-- Scaling `(g, x) ↦ (2g, x)` as an automorphism of the trivial `𝔾_m`-bundle that
covers the identity of `T`. -/
def mulTwoBun :
    trivialBun ⟶ trivialBun where
  base := 𝟙 _
  tot := mulTwo
  isModHom :=
    inferInstanceAs (IsModHom gmA1 (rightMul (constTwo curveT)))
  isPullback := by
    have scaling_iso : IsIso mulTwo :=
      inferInstanceAs (IsIso (rightMul (constTwo curveT)))
    rw [CategoryTheory.Functor.map_id]
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    simp [trivialGm, trivialTorsor]

attribute [local instance]
  leftModObj in
/-- Scaling by `2` as an automorphism of the point `bunParabolicAtZero` of `Bun_{G,(y)}`. On the
trivial `𝔾_m`-bundle it is `(g, x) ↦ (2g, x)`, on the reduction at `0` it is `(g, 0) ↦ (2g, 0)`,
and the two are compatible with the inclusion of the reduction. -/
def bunParabolicMulTwo :
    BunParabolic.Hom bunParabolicAtZero bunParabolicAtZero where
  bundle := mulTwoBun
  parabolic _ := mulTwoAtZero
  isModHom _ :=
    inferInstanceAs (IsModHom gmA1 (rightMul (constTwo pointT)))
  map_comm _ := by
    change
      (gmA1 ◁ zeroSection) ≫ rightMul (constTwo curveT) = rightMul (constTwo pointT) ≫
        (gmA1 ◁ zeroSection)
    rewrite [whiskerLeft_rightMul]
    rw [comp_constTwo]

section Laumon

open Laumon ZeroObject

/-- The structure sheaf `O_S`, regarded as a module over itself. -/
abbrev unitM (S : Scheme.{u}) : S.Modules :=
  SheafOfModules.unit S.ringCatSheaf

/-- The structure sheaf is the free module on one generator. -/
def unitIsoFree (S : Scheme.{u}) :
    unitM S ≅ SheafOfModules.free (ULift.{u} (Fin 1)) where
  hom :=
    (coproductUniqueIso fun _ : ULift.{u} (Fin 1) ↦
      SheafOfModules.unit S.ringCatSheaf).inv
  inv :=
    (coproductUniqueIso fun _ : ULift.{u} (Fin 1) ↦
      SheafOfModules.unit S.ringCatSheaf).hom
  hom_inv_id :=
    (coproductUniqueIso _).inv_hom_id
  inv_hom_id :=
    (coproductUniqueIso _).hom_inv_id

/-- The structure sheaf is locally free of constant rank `1`. -/
theorem unitM_rank (S : Scheme.{u}) :
    IsLocallyFreeWithRank (fun _ ↦ 1) (unitM S) :=
  fun p ↦
    ⟨S, 𝟙 S, inferInstance, ⟨p, rfl⟩, ⟨Scheme.Modules.restrictUnitIso _ ≪≫ unitIsoFree _⟩⟩

/-- A module isomorphic to a locally free one of rank `r` is itself locally free of
rank `r`. -/
theorem isLocallyFreeWithRank_of_iso {Y : Scheme.{u}} {r : Y → ℕ}
    {M M' : Y.Modules} (i : M ≅ M')
    (hM : IsLocallyFreeWithRank r M) : IsLocallyFreeWithRank r M' := by
  intro p
  obtain ⟨U, j, hj, hp, ⟨φ⟩⟩ := hM p
  exact ⟨U, j, hj, hp, ⟨(Scheme.Modules.restrictFunctor j).mapIso i.symm ≪≫ φ⟩⟩

/-- Free modules on finitely many generators are of finite presentation, since no
relations are needed. -/
theorem isFinitePresentation_free {Y : Scheme.{u}}
    (J : Type u) [Finite J] :
    SheafOfModules.IsFinitePresentation.{u, u, u}
      (R := Y.ringCatSheaf) (SheafOfModules.free J) := by
  let pres : (SheafOfModules.free (R := Y.ringCatSheaf) J).Presentation :=
    SheafOfModules.presentationOfIsCokernelFree
      (ι := PEmpty) 0 (𝟙 _) (by rw [Category.comp_id])
      (CokernelCofork.IsColimit.ofId _ rfl)
  constructor
  refine ⟨pres.quasicoherentData, ?_⟩
  constructor
  intro _
  constructor
  · constructor
    exact inferInstanceAs (Finite J)
  · constructor
    refine inferInstanceAs (Finite PEmpty)

/-- A free module with no generators vanishes. -/
theorem isZero_free_empty
    {Y : Scheme.{u}} :
    IsZero (SheafOfModules.free
      (R := Y.ringCatSheaf) (ULift.{u} (Fin 0))) := by
  rw [IsZero.iff_id_eq_zero]
  refine Sigma.hom_ext _ _ ?_
  intro k
  exact k.down.elim0

/-- A zero module on `X_T` is a torsion family, of length `0`. -/
theorem isTorsionFamily_of_isZero {Y B : Scheme.{u}} {q : Y ⟶ B}
    {W : Over B} {N : (family q W).Modules} (zero : IsZero N) :
    IsTorsionFamily q W (fun _ ↦ 0) N := by
  refine ⟨?_, ?_, fun x ↦
    ⟨_, 𝟙 _, inferInstance, ⟨x, rfl⟩, ⟨IsZero.iso ?_ isZero_free_empty⟩⟩⟩
  · let e := (isZero_free_empty (Y := family q W)).iso zero
    exact (SheafOfModules.isFinitePresentation.{u, u, u} _).prop_of_iso e
      (isFinitePresentation_free _)
  · exact ⟨∅, Scheme.emptyTo _, 0, inferInstance, inferInstance,
      ⟨(Functor.map_isZero _ (isZero_zero _)).iso zero⟩⟩
  · exact Functor.map_isZero _ (Functor.map_isZero _ zero)

/-- For an open immersion `T → S`, the structure sheaf of `X_T` is `O_X ⊠ O_T`. -/
def constUnitIso {Y B : Scheme.{u}} (q : Y ⟶ B)
    (W : Over B) [IsOpenImmersion W.hom] :
    unitM (family q W) ≅
      family.const q W (unitM Y) :=
  (Scheme.Modules.restrictUnitIso _).symm ≪≫ (Scheme.Modules.restrictFunctorIsoPullback
    (pullback.fst q W.hom)).app _

instance :
    IsOpenImmersion baseT.hom :=
  inferInstanceAs
    (IsOpenImmersion (𝟙 (Spec ringQ)))

/-- The family `X_T`, that is `𝔸¹_ℚ ×_{Spec ℚ} Spec ℚ`. -/
abbrev XT :
    Scheme.{0} :=
  family affineLine baseT

/-- The line bundles `Ω^a` on `𝔸¹_ℚ`, all equal to `O` because `Ω_{𝔸¹} = O dt`. -/
abbrev omegaA1 :
    ℕ → (Spec ringA1).Modules :=
  fun _ ↦ unitM _

/-- The terms of the flag `0 ⊂ O`: `F_0 = 0`, and `F_j = O` once `j ≥ 1`. -/
def lineStep : ℕ → XT.Modules
  | 0 => 0
  | _ + 1 => unitM XT

/-- The transition maps of `0 ⊂ O = O = ⋯`. -/
def lineIncl :
    ∀ k, lineStep k ⟶ lineStep (k + 1)
  | 0 => 0
  | _ + 1 => 𝟙 (unitM XT)

/-- Since `F_0 = 0`, the quotient map `F_1 → F_1/F_0` is invertible. -/
theorem isIso_π_lineIncl : IsIso (cokernel.π (lineIncl 0)) := by
  exact cokernel.π_of_zero rfl

/-- The resulting isomorphism `F_1 ≅ F_1/F_0`. -/
def lineπIso :
    lineStep 1 ≅ cokernel (lineIncl 0) :=
  @asIso _ _ _ _
    (cokernel.π (lineIncl 0))
    isIso_π_lineIncl

/-- `0 ⊂ O` as a full flag of the trivial line bundle on `X_T`. -/
def lineFlag :
    Flag affineLine baseT 1 where
  step := lineStep
  incl := lineIncl
  mono
    | 0 =>
      mono_of_source_iso_zero _ (Iso.refl _)
    | _ + 1 =>
      inferInstanceAs
        (Mono (𝟙 (unitM XT)))
  bot := isZero_zero _
  stable
    | 0, hj => absurd hj (by omega)
    | _ + 1, _ =>
      inferInstanceAs
        (IsIso (𝟙 (unitM XT)))

/-- The identification of `Ω^0 ⊠ O_T = O` with `F_1/F_0 = O / 0`. -/
def lineGr :
    family.const affineLine baseT (unitM _) ≅
      cokernel (lineIncl 0) :=
  (constUnitIso affineLine baseT).symm ≪≫
    lineπIso

/-- `0 ⊂ O` made into an `Ω`-flag by `s_0 : Ω^0 = O ≅ F_1/F_0`. -/
def lineOmegaFlag :
    OmegaFlag affineLine baseT omegaA1 1 where
  toFlag := lineFlag
  gr
    | 0, _ => lineGr
    | _ + 1, hj => absurd hj (by omega)

/-- A rank `n = 1` point of Laumon's `Q̃` on `𝔸¹_ℚ`, with `T = Spec ℚ` and `Ω^a = O`. It is the
trivial line bundle with its full flag: `L = J = J_1 = O`, the embedding `s : J ↪ L` is the
identity, and `s_0` is the isomorphism `Ω^0 = O ≅ J_1`. -/
def lineQ :
    LaumonQ affineLine baseT omegaA1 1 where
  sheaf := unitM XT
  sheaf_fp :=
    (SheafOfModules.isFinitePresentation.{0, 0, 0} _).prop_of_iso (unitIsoFree XT).symm
      (isFinitePresentation_free _)
  flag := lineOmegaFlag
  bundle_rank := unitM_rank XT
  emb := 𝟙 (unitM XT)
  emb_mono := instMonoId (unitM XT)
  quot :=
    ⟨_, isTorsionFamily_of_isZero
      (isZero_cokernel_of_epi (𝟙 (unitM XT)))⟩
  sheaf_rank := unitM_rank XT

/-- The sections of `r(q)`, with `s''_0 = s_0` and `s''_j = 0` for `j ≥ 1`. -/
def lineSec :
    ∀ k, family.const affineLine baseT (unitM _) ⟶
      cokernel (lineIncl k)
  | 0 => lineGr.hom
  | _ + 1 => 0

/-- The point `r(q)` of naive `Q` attached to `q = lineQ`: the flag `0 ⊂ F_1 = O` together
with `s''_0 = s_0`. -/
def lineNaiveQ :
    NaiveQ affineLine baseT omegaA1 1 where
  flag := lineFlag
  top_rank := unitM_rank XT
  gr_rank
    | 0, _ =>
      isLocallyFreeWithRank_of_iso lineπIso
        (unitM_rank XT)
    | _ + 1, hj => absurd hj (by omega)
  sec := lineSec
  sec_mono
    | 0, _ =>
      inferInstanceAs
        (Mono lineGr.hom)
    | _ + 1, hj => absurd hj (by omega)
  sec_quot
    | 0, _ =>
      ⟨_, isTorsionFamily_of_isZero
        (isZero_cokernel_of_epi lineGr.hom)⟩
    | _ + 1, hj => absurd hj (by omega)

/-- Laumon's `r : Q̃ → Q`, as a graph, at the rank-one point `lineQ` (where `L = J = O` and
`s = id`). The image `r(q)` is the saturated flag `0 ⊂ F_1 = L`; the isomorphism `F_1 ≅ L` and all
the maps `J_j → F_j` are identities, and `s''_0 = s_0`. -/
def lineSaturation :
    LaumonQ.Saturation lineQ where
  target := lineNaiveQ
  top := Iso.refl (unitM XT)
  map j := 𝟙 (lineStep j)
  map_comm k := by
    have slide : lineIncl k ≫ 𝟙 (lineStep (k + 1)) = 𝟙 (lineStep k) ≫ lineIncl k :=
      (Category.comp_id _).trans (Category.id_comp _).symm
    exact slide
  map_top := Category.comp_id _
  sec_eq
    | 0, _ => by
      have fixed : lineGr.hom =
          lineGr.hom ≫ cokernel.map (lineIncl 0) (lineIncl 0) (𝟙 _) (𝟙 _)
            ((Category.comp_id _).trans (Category.id_comp _).symm) := by
        rewrite [cokernel.map_id]
        exact (Category.comp_id _).symm
      exact fixed
    | _ + 1, hj => absurd hj (by omega)

end Laumon

section LaumonTorsion

open Laumon

/-- The skyscraper sheaf `ℚ` at the origin of `𝔸¹`, defined as `0_* O_{Spec ℚ}`. -/
abbrev originSheaf :
    (Spec ringA1).Modules :=
  (Scheme.Modules.pushforward
    (Spec.map evalZero)).obj
      (unitM (Spec ringQ))

/-- The `ℚ[x]`-module of global sections of `0_* O_{Spec ℚ}`. -/
def originSections :
    ModuleCat ringA1 :=
  (moduleSpecΓFunctor (R := ringA1)).obj
    originSheaf

/-- The unit section `1` of `0_* O_{Spec ℚ}`. -/
def originOne : originSections :=
  show Γ(Spec ringQ, ⊤) from
    (Scheme.ΓSpecIso ringQ).inv 1

/-- On global sections, `0^♯` sends a polynomial to its value at `0`. -/
lemma appTop_evalZero (f : Polynomial ℚ) :
    (Spec.map evalZero).appTop
        ((Scheme.ΓSpecIso ringA1).inv f) =
      (Scheme.ΓSpecIso ringQ).inv
        (Polynomial.eval 0 f) := by
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

/-- A polynomial `r` acts on the section `1` of `0_* O` as the scalar `r(0)`. -/
lemma smul_originOne (f : Polynomial ℚ) :
    f • originOne =
      show originSections from
        (Scheme.ΓSpecIso ringQ).inv (Polynomial.eval 0 f) := by
  change
    (Spec.map evalZero).appTop
        ((Scheme.ΓSpecIso ringA1).inv f) *
      (Scheme.ΓSpecIso ringQ).inv 1 = _
  rw [appTop_evalZero f, ← map_mul, mul_one]

/-- The regular module `ℚ[x]`. -/
abbrev polyModule :
    ModuleCat ringA1 :=
  ModuleCat.of ringA1 (Polynomial ℚ)

/-- The endomorphism `r ↦ x r` of `ℚ[x]`. -/
def xMul :
    polyModule ⟶ polyModule :=
  ModuleCat.ofHom
    (LinearMap.mulLeft ringA1
      (Polynomial.X : Polynomial ℚ))

/-- The map `ℚ[x] → Γ(0_* O)` determined by `1 ↦ 1`, so `r ↦ r • 1 = r(0)`. -/
def evalπ :
    polyModule ⟶ originSections :=
  (ModuleCat.ofHom (Y := originSections) (LinearMap.toSpanSingleton ringA1
    originSections originOne) :)

/-- The value of `evalπ` at `r` is `r(0)`. -/
lemma evalπ_apply (f : Polynomial ℚ) :
    evalπ.hom f =
      show originSections from
        (Scheme.ΓSpecIso ringQ).inv (Polynomial.eval 0 f) := by
  exact smul_originOne f

/-- Exactness of `ℚ[x] --x--> ℚ[x] --ev₀--> ℚ` in the middle. -/
lemma exact_xMul :
    Function.Exact xMul.hom evalπ.hom := by
  have inj : Function.Injective (Scheme.ΓSpecIso ringQ).inv :=
    fun a b hab ↦ by simpa using congrArg (Scheme.ΓSpecIso ringQ).hom hab
  intro f
  rw [evalπ_apply]
  change (Scheme.ΓSpecIso ringQ).inv (Polynomial.eval 0 f) = 0 ↔ _
  rw [map_eq_zero_iff _ inj, ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.X_dvd_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, hg.symm⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, hg.symm⟩

/-- Every section of `0_* O` is the value at `0` of some polynomial. -/
lemma surjective_evalπ :
    Function.Surjective evalπ.hom := by
  intro s
  use Polynomial.C ((Scheme.ΓSpecIso ringQ).hom s)
  rewrite [evalπ_apply]
  rewrite [Polynomial.eval_C]
  exact (Scheme.ΓSpecIso ringQ).hom_inv_id_apply s

/-- Multiples of `x` vanish at `0`. -/
lemma xMul_evalπ :
    xMul ≫ evalπ = 0 := by
  apply ModuleCat.hom_ext
  exact LinearMap.ext exact_xMul.apply_apply_eq_zero

/-- `Γ(0_* O)` is the cokernel `ℚ[x]/x` of multiplication by `x` on `ℚ[x]`. -/
def xCofork :
    IsColimit
      (CokernelCofork.ofπ evalπ xMul_evalπ) :=
  ModuleCat.isColimitCokernelCofork _ _
    exact_xMul
    surjective_evalπ

/-- The endomorphism `x` of `O_{𝔸¹} = ℚ[x]~`. -/
abbrev xTilde :
    unitM (Spec ringA1) ⟶
      unitM (Spec ringA1) :=
  tilde.map xMul

/-- Over any ring, the cokernel of `M~ → N~` is the sheaf of the cokernel of `M → N`. -/
def cokernelTildeIso {A : CommRingCat.{0}}
    {K L Q : ModuleCat A} {a : K ⟶ L} {b : L ⟶ Q} {ab : a ≫ b = 0}
    (hlim : IsColimit (CokernelCofork.ofπ b ab)) :
    cokernel (tilde.map a) ≅ tilde Q :=
  IsColimit.coconePointUniqueUpToIso
    (colimit.isColimit _)
    (CokernelCofork.mapIsColimit _
      hlim (tilde.functor A))

/-- For any ring map `φ`, the sheaf `(Spec φ)_* O` comes from its module of sections, so it
is quasi-coherent. -/
lemma isIso_fromTildeΓ_pushforward_unit
    {A B : CommRingCat.{0}} (ψ : A ⟶ B) :
    IsIso
      ((Scheme.Modules.pushforward (Spec.map ψ)).obj
        (SheafOfModules.unit (Spec B).ringCatSheaf)).fromTildeΓ := by
  exact isIso_fromTildeΓ_pushforward ψ _

/-- The quotient `O_{𝔸¹}/x` is the skyscraper `0_* O_{Spec ℚ}`. -/
def cokernelXTildeIso :
    cokernel xTilde ≅ originSheaf :=
  cokernelTildeIso xCofork ≪≫ @asIso _ _ _ _
    (Scheme.Modules.fromTildeΓ (R := ringA1)
      originSheaf)
    (isIso_fromTildeΓ_pushforward_unit
      evalZero)

/-- Injectivity on the sections over each open makes a map of `O`-modules monic. -/
lemma mono_of_app_injective {Z : Scheme.{0}}
    {K L : Z.Modules} (ψ : K ⟶ L)
    (inj : ∀ V, Function.Injective (ψ.app V)) : Mono ψ := by
  refine ⟨fun a b hab ↦ Scheme.Modules.hom_ext _ _ fun V ↦ ?_⟩
  ext s
  apply inj V
  have key := congrArg (fun k ↦ (Scheme.Modules.Hom.app k V) s) hab
  simpa using key

/-- At each prime, the localisation of an injective linear map is again injective. -/
lemma comapFun_injective {A K L : Type} [CommRing A]
    [AddCommGroup K] [Module A K] [AddCommGroup L] [Module A L]
    (g : K →ₗ[A] L) (inj : Function.Injective g)
    (p : PrimeSpectrum.Top A) :
    Function.Injective
      (StructureSheaf.Localizations.comapFun (σ := RingHom.id A) g p) := by
  intro v w hvw
  induction v using LocalizedModule.induction_on with | h m s => ?_
  induction w using LocalizedModule.induction_on with | h n t => ?_
  rewrite [StructureSheaf.Localizations.comapFun_mk,
    StructureSheaf.Localizations.comapFun_mk,
    LocalizedModule.mk_eq] at hvw
  obtain ⟨c, hc⟩ := hvw
  rw [LocalizedModule.mk_eq]
  refine ⟨⟨c.1, c.2⟩, inj ?_⟩
  change g (c.1 • t.1 • m) = g (c.1 • s.1 • n)
  rw [map_smul, map_smul, map_smul, map_smul]
  exact hc

/-- Over each open of `𝔸¹`, multiplication by `x` on `O` is injective. -/
lemma injective_xTilde_app (V) :
    Function.Injective (xTilde.app V) := by
  intro a b hab
  apply Subtype.ext
  funext z
  have hz := congrFun (congrArg Subtype.val hab) z
  change
    StructureSheaf.Localizations.comapFun _ _ _ =
      StructureSheaf.Localizations.comapFun _ _ _ at hz
  exact comapFun_injective _ (fun f g hfg ↦ mul_left_cancel₀ Polynomial.X_ne_zero hfg) _ hz

/-- The projection `X_T = 𝔸¹ ×_ℚ Spec ℚ → 𝔸¹`, which is an isomorphism. -/
abbrev curveIso :
    XT ⟶ Spec ringA1 :=
  pullback.fst affineLine baseT.hom

instance :
    IsIso baseT.hom :=
  inferInstanceAs
    (IsIso (𝟙 (Spec ringQ)))

instance :
    IsIso curveIso := by
  infer_instance

instance :
    IsOpenImmersion curveIso := by
  infer_instance

/-- The endomorphism `s = x` of `O_{X_T}`, given by the coordinate function. -/
def xEmb : unitM XT ⟶ unitM XT :=
  (Scheme.Modules.restrictUnitIso
    curveIso).inv ≫
  (Scheme.Modules.restrictFunctor
    curveIso).map xTilde ≫
  (Scheme.Modules.restrictUnitIso
    curveIso).hom

instance :
    Mono xTilde :=
  mono_of_app_injective _
    injective_xTilde_app

instance :
    Mono
      ((Scheme.Modules.restrictFunctor curveIso).map xTilde) :=
  mono_of_app_injective _ fun W ↦
    injective_xTilde_app (curveIso ''ᵁ W)

instance : Mono xEmb := by
  unfold xEmb
  infer_instance

/-- The origin as a `T`-point `T → X_T`. -/
def originPoint :
    Spec ringQ ⟶ XT :=
  pullback.lift origin (𝟙 _)
    (by simp [origin_section])

/-- Composing the origin `T → X_T` with `X_T → 𝔸¹` gives the marked point `y = 0`. -/
lemma originPoint_curveIso : originPoint ≫ curveIso = origin := by
  exact pullback.lift_fst _ _ _

/-- The origin `T → X_T` splits the projection `X_T → T`. -/
lemma originPoint_snd : originPoint ≫ pullback.snd affineLine baseT.hom = 𝟙 _ := by
  exact pullback.lift_snd _ _ _

/-- On `X_T`, the quotient `L/s(J) = O/x` is the skyscraper `0_* O_T`. -/
def cokernelXEmbIso :
    cokernel xEmb ≅
      (Scheme.Modules.pushforward originPoint).obj
        (unitM (Spec ringQ)) :=
  cokernel.mapIso xEmb
      ((Scheme.Modules.restrictFunctor curveIso).map
        xTilde)
      (Scheme.Modules.restrictUnitIso
        curveIso).symm
      (Scheme.Modules.restrictUnitIso
        curveIso).symm
      (by simp [xEmb]) ≪≫
    (PreservesCokernel.iso
      (Scheme.Modules.restrictFunctor curveIso)
      xTilde).symm ≪≫
    (Scheme.Modules.restrictFunctor
      curveIso).mapIso
        (cokernelXTildeIso ≪≫
          (Scheme.Modules.pushforwardCongr
            originPoint_curveIso.symm).app _ ≪≫
          ((Scheme.Modules.pushforwardComp
            originPoint curveIso).app _).symm) ≪≫
    (Scheme.Modules.restrictFunctorAdjCounitIso
      curveIso).app _

instance :
    IsClosedImmersion originPoint := by
  have closed_origin : IsClosedImmersion origin :=
    IsClosedImmersion.spec_of_surjective _ fun a ↦ ⟨Polynomial.C a, Polynomial.eval_C⟩
  have factor : originPoint = origin ≫ inv curveIso := by
    rw [IsIso.eq_comp_inv]
    exact originPoint_curveIso
  rw [factor]
  infer_instance

instance :
    IsFinite
      (originPoint ≫ pullback.snd affineLine baseT.hom) := by
  rw [originPoint_snd]
  infer_instance

/-- The direct image of `O/x` along `X_T → T` is `O_T`. -/
def pushCokernelXEmb :
    unitM (Spec ringQ) ≅
      (Scheme.Modules.pushforward
        (pullback.snd affineLine baseT.hom)).obj
          (cokernel xEmb) :=
  ((Scheme.Modules.pushforwardId
      _).app _).symm ≪≫
    (Scheme.Modules.pushforwardCongr
      originPoint_snd.symm).app _ ≪≫
    ((Scheme.Modules.pushforwardComp originPoint
      (pullback.snd affineLine baseT.hom)).app
        (unitM (Spec ringQ))).symm ≪≫
    (Scheme.Modules.pushforward
      (pullback.snd affineLine baseT.hom)).mapIso
        cokernelXEmbIso.symm

/-- A conjugate `F⁻¹ g F` followed by `F⁻¹` is `F⁻¹ g`. -/
lemma conj_comp_inv {K : Type*} [Category K]
    {X Y : K} (i : X ≅ Y) (a : X ⟶ X) :
    (i.inv ≫ a ≫ i.hom) ≫ i.inv = i.inv ≫ a := by
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- An isomorphism `π` followed by its inverse drops out of a composite. -/
lemma comp_inv_cancel {K : Type*} [Category K]
    {W X Y Z : K} (a : W ⟶ X) (q : X ⟶ Y)
    (hq : IsIso q) (b : X ⟶ Z) :
    (a ≫ q) ≫ inv q ≫ b = a ≫ b := by
  rw [Category.assoc, IsIso.hom_inv_id_assoc]

/-- A monomorphism stays monic after composing with isomorphisms on both sides. -/
lemma mono_comp_three {K : Type*} [Category K]
    {X Y Z : K} (i : X ⟶ Y) (a : Y ⟶ Y) (q : Y ⟶ Z)
    (hi : IsIso i) (ha : Mono a) (hq : IsIso q) :
    Mono (i ≫ a ≫ q) := by
  have tail : Mono (a ≫ q) := mono_comp _ _
  exact mono_comp _ _

/-- `O/x` is finitely presented: one generator, and the single relation `x`. -/
lemma isFinitePresentation_cokernel_xEmb :
    SheafOfModules.IsFinitePresentation.{0, 0, 0}
      (R := XT.ringCatSheaf) (cokernel xEmb) := by
  let i := unitIsoFree XT
  let a := i.inv ≫ xEmb ≫ i.hom
  let P := SheafOfModules.presentationOfIsCokernelFree a
    (cokernel.π a) (cokernel.condition a) (cokernelIsCokernel a)
  have fp : SheafOfModules.IsFinitePresentation.{0, 0, 0} (cokernel a) := by
    refine ⟨⟨P.quasicoherentData, ?_⟩⟩
    refine ⟨fun _ ↦ ?_⟩
    constructor <;> constructor <;>
      exact inferInstanceAs (Finite (ULift.{0} (Fin 1)))
  refine (SheafOfModules.isFinitePresentation.{0, 0, 0}
    _).prop_of_iso (cokernel.mapIso a xEmb
      i.symm i.symm (conj_comp_inv i xEmb)) fp

/-- The quotient `L/s(J) = O/x` is a torsion family of length one over `T`: its support is the
closed point `0 : T → X_T`, finite over `T`, and `pr_{T*}(O/x) ≅ O_T`. -/
lemma isTorsionFamily_cokernel_xEmb :
    IsTorsionFamily affineLine baseT
      (fun _ ↦ 1) (cokernel xEmb) := by
  refine ⟨isFinitePresentation_cokernel_xEmb, ?supp, ?rank⟩
  case rank =>
    exact isLocallyFreeWithRank_of_iso
      pushCokernelXEmb (unitM_rank _)
  case supp =>
    exact ⟨Spec ringQ, originPoint, unitM _,
      inferInstance, inferInstance, ⟨cokernelXEmbIso.symm⟩⟩

/-- Being a torsion family of a given length is invariant under isomorphism. -/
lemma isTorsionFamily_of_iso' {Y B : Scheme.{0}}
    {f : Y ⟶ B} {U : Over B} {d : U.left → ℕ}
    {K L : (family f U).Modules} (i : K ≅ L)
    (tors : IsTorsionFamily f U d K) :
    IsTorsionFamily f U d L := by
  rcases tors with ⟨fp, ⟨Z, j, N, hj, fin_j, ⟨β⟩⟩, rk⟩
  refine ⟨(SheafOfModules.isFinitePresentation _).prop_of_iso i fp,
    ⟨Z, j, N, hj, fin_j, ⟨β ≪≫ i⟩⟩, ?_⟩
  exact isLocallyFreeWithRank_of_iso
    ((Scheme.Modules.pushforward _).mapIso i) rk

/-- Non-degeneracy: `s = x : J → L` is not an isomorphism, because `L/s(J) = O/x` is nonzero. So
`xLaumonQ` lies outside the locus `Q̃^0` where `r` is the identity. -/
lemma not_isIso_xEmb :
    ¬ IsIso xEmb := by
  intro iso_x
  have quot_zero := isZero_cokernel_of_epi xEmb
  have unit_zero : IsZero (unitM (Spec ringQ)) :=
    (Functor.map_isZero _ quot_zero).of_iso
      pushCokernelXEmb
  have at_one := congrArg
    (fun k : unitM (Spec ringQ) ⟶ unitM (Spec ringQ) ↦
      Scheme.Modules.Hom.app k (⊤ : (Spec ringQ).Opens)
        ((Scheme.ΓSpecIso ringQ).inv 1))
    (unit_zero.eq_of_src (𝟙 _) 0)
  simp only [Scheme.Modules.Hom.id_app,
    Scheme.Modules.Hom.zero_app] at at_one
  have one_zero :
      (Scheme.ΓSpecIso ringQ).inv 1 = 0 := at_one
  simpa using
    congrArg (Scheme.ΓSpecIso ringQ).hom one_zero

/-- A rank `n = 1` point of Laumon's `Q̃` on `𝔸¹_ℚ`, for `T = Spec ℚ` and `Ω^a = O`. Here
`L = J = J_1 = O`, `s_0 : Ω^0 = O ≅ J_1`, and `s = x : J ↪ L` vanishes at `0`, with
`L/s(J) = O/x`. -/
def xLaumonQ :
    LaumonQ affineLine baseT
      omegaA1 1 where
  sheaf := unitM XT
  sheaf_fp :=
    (SheafOfModules.isFinitePresentation.{0, 0, 0}
      _).prop_of_iso
        (unitIsoFree XT).symm
        (isFinitePresentation_free _)
  flag := lineOmegaFlag
  bundle_rank := unitM_rank XT
  emb := xEmb
  emb_mono :=
    inferInstanceAs (Mono xEmb)
  quot := ⟨_,
    isTorsionFamily_cokernel_xEmb⟩
  sheaf_rank := unitM_rank XT

/-- The maps `J_j → F_j` belonging to `r(q)`: zero on `J_0 = 0`, and `s = x` on `J_j = O`
for `j ≥ 1`. -/
def xMap :
    ∀ k, lineStep k ⟶ lineStep k
  | 0 => 𝟙 _
  | _ + 1 => xEmb

/-- The maps `J_j → F_j` commute with the inclusions of the two flags. -/
lemma xMap_comm :
    ∀ k, lineIncl k ≫ xMap (k + 1) =
      xMap k ≫ lineIncl k
  | 0 => by
    change (0 : lineStep 0 ⟶ unitM XT) ≫ xEmb =
      𝟙 _ ≫ 0
    simp
  | _ + 1 => by
    change 𝟙 _ ≫ xEmb =
      xEmb ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]

/-- The sections belonging to `r(q)`: `s''_0 = x ∘ s_0 : Ω^0 → F_1/F_0`, while `s''_j = 0`
when `j ≥ 1`. -/
def xSec :
    ∀ k, family.const affineLine baseT (unitM _) ⟶
      cokernel (lineIncl k)
  | 0 => lineGr.hom ≫
      cokernel.map (lineIncl 0) (lineIncl 0)
        (xMap 0) (xMap 1) (xMap_comm 0)
  | _ + 1 => 0

/-- `s''_0` is the composite of `O ≅ O`, multiplication by `x`, and `F_1 ≅ F_1/F_0`. -/
lemma xSec_zero :
    xSec 0 =
      (constUnitIso affineLine baseT).inv ≫
        xEmb ≫ cokernel.π (lineIncl 0) := by
  have iso_π := isIso_π_lineIncl
  have key : cokernel.map (lineIncl 0) (lineIncl 0)
      (xMap 0) (xMap 1) (xMap_comm 0) =
        inv (cokernel.π (lineIncl 0)) ≫
          xEmb ≫ cokernel.π (lineIncl 0) := by
    rw [IsIso.eq_inv_comp]
    simp only [cokernel.π_desc]
    rfl
  change lineGr.hom ≫
    cokernel.map _ _ _ _ _ = _
  rw [key]
  refine comp_inv_cancel
    (constUnitIso affineLine baseT).inv
    (cokernel.π (lineIncl 0)) isIso_π_lineIncl
    (xEmb ≫ cokernel.π (lineIncl 0))

/-- The point `r(q)` of naive `Q` for `q = xLaumonQ`. The flag is the saturated one,
`0 ⊂ F_1 = L`, and the cokernel of the section `s''_0 = x ∘ s_0` is the torsion family `O/x`. -/
def xNaiveQ :
    NaiveQ affineLine baseT
      omegaA1 1 where
  flag := lineFlag
  top_rank := unitM_rank XT
  gr_rank
    | 0, _ =>
      isLocallyFreeWithRank_of_iso
        lineπIso (unitM_rank XT)
    | _ + 1, hk => absurd hk (by omega)
  sec := xSec
  sec_mono
    | 0, _ => by
      rw [xSec_zero]
      exact mono_comp_three _ xEmb _
        inferInstance inferInstance
        isIso_π_lineIncl
    | _ + 1, hk => absurd hk (by omega)
  sec_quot
    | 0, _ => ⟨_,
        isTorsionFamily_of_iso'
          (cokernel.mapIso xEmb (xSec 0)
            (constUnitIso affineLine baseT)
            lineπIso
            (by simp [xSec_zero, lineπIso]))
          isTorsionFamily_cokernel_xEmb⟩
    | _ + 1, hk => absurd hk (by omega)

/-- The graph of Laumon's `r : Q̃ → Q` at the rank-one point `xLaumonQ`, for which `L = J = O` and
`s = x` is not an isomorphism (`not_isIso_xEmb`). Saturating `s(J_1) = x O ⊊ L` gives all of `L`,
so the flag of `r(q)` is `0 ⊂ F_1 = L`. The identification `F_1 ≅ L` is the identity, the map
`J_1 → F_1` is `s = x`, and `s''_0 = x ∘ s_0`. -/
def xSaturation :
    LaumonQ.Saturation
      xLaumonQ where
  target := xNaiveQ
  top := Iso.refl (unitM XT)
  map := xMap
  map_comm := xMap_comm
  map_top := Category.comp_id _
  sec_eq
    | 0, _ => rfl
    | _ + 1, hk => absurd hk (by omega)

end LaumonTorsion

end RT.Witnesses.AlgebraicGeometry.Stack.BunG.Parabolic

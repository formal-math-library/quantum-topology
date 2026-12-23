import Canon.AlgebraicGeometry.Stack.BunG.UniformizationMap
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open CategoryTheory Limits
open MonoidalCategory Opposite AlgebraicGeometry AlgebraicGeometry.Prestack

namespace RT.Witnesses.AlgebraicGeometry.Stack.BunG.UniformizationMap

section Trivial

open scoped MonObj
open CartesianMonoidalCategory

variable {D : Type*} [Category D] [CartesianMonoidalCategory D]
variable (H V : D) [GrpObj H]

/-- The action of `H` on the product `H ⊗ V` that multiplies the `H`-coordinate on the
left and leaves the `V`-coordinate alone. -/
abbrev leftModObj : ModObj H (H ⊗ V) where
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

/-- The formula defining the action map of `leftModObj`. -/
lemma left_smul :
    ModObj.smul (M := H) (X := H ⊗ V) =
      (α_ H H V).inv ≫ μ ▷ V :=
  rfl

/-- Acting by `H` does not change the `V`-coordinate. -/
lemma left_smul_snd :
    ModObj.smul (M := H) (X := H ⊗ V) ≫ snd H V =
      snd H (H ⊗ V) ≫ snd H V := by
  rw [left_smul, Category.assoc]
  simp

/-- `H ⊗ V` is a pseudo-torsor over `V`, i.e. the map sending `(g, h, v)` to the pair
`((g h, v), (h, v))` is invertible. The inverse recovers `g` as a quotient. -/
lemma isIso_left_shear [HasPullbacks D] : IsIso (pullback.lift
    (ModObj.smul (M := H) (X := H ⊗ V))
    (snd H (H ⊗ V)) (left_smul_snd H V)) := by
  constructor
  refine ⟨lift
    ((pullback.fst (snd H V) (snd H V) ≫ fst H V) *
      (pullback.snd (snd H V) (snd H V) ≫ fst H V)⁻¹)
    (pullback.snd _ _), ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.assoc, Category.id_comp, lift_fst, lift_snd,
        MonObj.comp_mul, GrpObj.comp_inv, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    simp [MonObj.comp_mul, MonObj.mul_eq_mul, left_smul]
  · apply pullback.hom_ext <;>
      simp only [Category.assoc, Category.id_comp, lift_snd,
        pullback.lift_fst, pullback.lift_snd]
    apply CartesianMonoidalCategory.hom_ext; swap
    · simp [pullback.condition, left_smul]
    · simp [MonObj.comp_mul, MonObj.mul_eq_mul, left_smul]

variable {S : Scheme.{0}} (K P : Over S) [GrpObj K]

/-- The projection `K ×_S P → P` is surjective, since the unit of `K` splits it. -/
lemma surjective_snd :
    Surjective (snd K P).left := by
  obtain ⟨s, hs⟩ : ∃ s : P.left ⟶ pullback K.hom P.hom,
      s ≫ pullback.snd K.hom P.hom = 𝟙 P.left :=
    ⟨pullback.lift (P.hom ≫ (η[K]).left) (𝟙 P.left) (by simp), pullback.lift_snd _ _ _⟩
  have : Surjective (s ≫ pullback.snd K.hom P.hom) := by
    rw [hs]; infer_instance
  rw [Over.snd_left]
  exact Surjective.of_comp s _

/-- When `K` is flat and locally of finite presentation, the projection `K ×_S P → P`
with the left action is a `K`-torsor, the trivial one. -/
abbrev trivialTorsor
    [Flat K.hom] [LocallyOfFinitePresentation K.hom] :
    Scheme.Torsor K P where
  tot := K ⊗ P
  proj := snd K P
  smul_proj := left_smul_snd K P
  isIso_act := isIso_left_shear K P
  flat := by rw [Over.snd_left]; infer_instance
  surjective := surjective_snd K P
  locallyOfFinitePresentation := by rw [Over.snd_left]; infer_instance

end Trivial

/-- The base field `ℚ`, bundled in `CommRingCat`. -/
abbrev ringQ :
    CommRingCat.{0} :=
  .of ℚ

/-- The polynomial ring `ℚ[x]`, whose spectrum is `𝔸¹_ℚ`. -/
abbrev ringA1 :
    CommRingCat.{0} :=
  .of (Polynomial ℚ)

/-- The structure map of the affine line over `ℚ`, which plays the role of the curve. -/
abbrev affineLine :
    Spec ringA1 ⟶ Spec ringQ :=
  Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (Polynomial ℚ)

/-- The Laurent polynomials `ℚ[t, t⁻¹]`, the functions on `𝔾_m`. -/
abbrev ringGm :
    CommRingCat.{0} :=
  .of (LaurentPolynomial ℚ)

/-- The multiplicative group `𝔾_m` as a `ℚ`-scheme. -/
abbrev gmQ :
    Over (Spec ringQ) :=
  (Spec ringGm).asOver <| Spec ringQ

instance :
    GrpObj (Over.mk gmQ.hom) :=
  inferInstanceAs (GrpObj gmQ)

instance :
    Flat gmQ.hom := by
  have key : (algebraMap ℚ (LaurentPolynomial ℚ)).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  change Flat (Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (LaurentPolynomial ℚ))
  rw [Flat.SpecMap_iff]
  exact key

instance :
    LocallyOfFinitePresentation gmQ.hom := by
  have fp : Algebra.FinitePresentation ℚ (LaurentPolynomial ℚ) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have key : (algebraMap ℚ (LaurentPolynomial ℚ)).FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr fp
  change LocallyOfFinitePresentation
    (Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (LaurentPolynomial ℚ))
  rw [LocallyOfFinitePresentation.SpecMap_iff]; exact key

/-- `𝔾_m` pulled back to the affine line, a constant group scheme over the curve. -/
abbrev gmA1 :
    Over (Spec ringA1) :=
  Over.mk <| pullback.snd gmQ.hom affineLine

instance :
    GrpObj gmA1 :=
  Over.grpObjMkPullbackSnd

instance :
    Flat gmA1.hom := by
  dsimp
  infer_instance

instance :
    LocallyOfFinitePresentation gmA1.hom := by
  dsimp
  infer_instance

/-- The base `B = Spec ℚ` regarded as an affine scheme `S` over itself. -/
abbrev testS :
    AffineOver (Spec ringQ) :=
  CostructuredArrow.mk
    (Y := AffineScheme.Spec.obj (op ringQ))
    (𝟙 (Spec ringQ))

/-- The same scheme `Spec ℚ`, now called `T` and taken in `Over (Spec ℚ)`, where the
points of `Bun` live. -/
abbrev testT :
    Over (Spec ringQ) :=
  Over.mk testS.hom

/-- The base change `S ×_B X` with its projection to `X`; it is a copy of `𝔸¹_ℚ`. -/
abbrev curveS :
    Over (Spec ringA1) :=
  Over.mk <| pullback.snd testS.hom affineLine

/-- `E⁰`, the trivial torsor under `𝔾_m` over `S ×_B X`. -/
abbrev trivialGm :
    Scheme.Torsor gmA1 curveS :=
  trivialTorsor gmA1 curveS

/-- A scheme has at most one morphism to `Spec ℚ`, because a ring receives at most one
homomorphism from `ℚ`. -/
lemma hom_specQ_ext {X : Scheme.{0}} (a b : X ⟶ Spec ringQ) :
    a = b := by
  refine ext_of_isAffine <| (cancel_epi (Scheme.ΓSpecIso ringQ).inv).mp ?_
  refine CommRingCat.hom_ext ?_
  exact RingHom.ext_rat _ _

/-- The function `x` on `𝔸¹_ℚ`, pulled back to a global function on `S ×_B X`. -/
def coord : Γ(curveS.left, ⊤) :=
  (pullback.snd testS.hom affineLine).appTop
    ((Scheme.ΓSpecIso ringA1).inv Polynomial.X)

/-- The punctured line `𝔸¹_ℚ − {0}` inside `S ×_B X`, cut out as the non-vanishing locus
of the coordinate. -/
abbrev punctured :
    curveS.left.Opens :=
  curveS.left.basicOpen coord

/-- Membership in the punctured line, tested on the prime of `ℚ[x]` below the point: that
prime must not contain `x`. -/
lemma mem_punctured_iff (p : curveS.left) :
    p ∈ punctured ↔
      Polynomial.X ∉ (pullback.snd testS.hom affineLine p).asIdeal := by
  rw [punctured, coord]
  rw [← Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine]
  rfl

/-- Restricted to an open subset of the punctured line, the coordinate is invertible. -/
lemma isUnit_coord (V : curveS.left.Opens) (hV : V ≤ punctured) :
    IsUnit (V.ι.appTop coord) := by
  have everywhere : V.toScheme.basicOpen (V.ι.appTop coord) = ⊤ := by
    rw [← Scheme.preimage_basicOpen_top, eq_top_iff]
    exact le_trans (Scheme.Opens.ι_preimage_self V).symm.le (Scheme.Hom.preimage_mono _ hV)
  refine RingedSpace.isUnit_of_isUnit_germ V.toScheme.toRingedSpace ⊤ _ (fun q _ => ?_)
  have hq : q ∈ V.toScheme.basicOpen (V.ι.appTop coord) := by
    rw [everywhere]; trivial
  exact (Scheme.mem_basicOpen_top V.toScheme _ q).mp hq

/-- Over an open `V` of the punctured line the coordinate is a unit, so it defines a map
`V → 𝔾_m` and with it a section `t` of the trivial torsor `E⁰`. -/
def coordSection (V : curveS.left.Opens) (hV : V ≤ punctured) :
    V.toScheme ⟶ trivialGm.tot.left :=
  let consts : ℚ →+* Γ(V.toScheme, ⊤) :=
    ((Scheme.ΓSpecIso ringQ).inv ≫
      (V.ι ≫ curveS.hom ≫ affineLine).appTop).hom
  let subst : ringGm ⟶ Γ(V.toScheme, ⊤) :=
    CommRingCat.ofHom (LaurentPolynomial.eval₂ consts (isUnit_coord V hV).unit)
  let unitMap : V.toScheme ⟶ Spec ringGm := V.toScheme.toSpecΓ ≫ Spec.map subst
  let groupMap : V.toScheme ⟶ gmA1.left :=
    pullback.lift unitMap (V.ι ≫ curveS.hom) (hom_specQ_ext _ _)
  pullback.lift groupMap V.ι (pullback.lift_snd _ _ _)

/-- Composing `t` with the projection of `E⁰` gives the inclusion of `V`. -/
lemma coordSection_proj (V : curveS.left.Opens) (hV : V ≤ punctured) :
    coordSection V hV ≫ trivialGm.proj.left = V.ι := by
  change _ ≫ (CartesianMonoidalCategory.snd gmA1 curveS).left = _
  rw [Over.snd_left]
  rw [coordSection, pullback.lift_snd]

/-- `x` generates a maximal ideal of `ℚ[x]`, being irreducible in a PID. -/
lemma isMaximal_span_X :
    (Ideal.span {Polynomial.X} : Ideal (Polynomial ℚ)).IsMaximal := by
  refine PrincipalIdealRing.isMaximal_of_irreducible ?_
  exact Polynomial.irreducible_X

/-- The point `0` of the affine line, given by the prime ideal `(x)`. -/
def origin : Spec ringA1 :=
  (⟨Ideal.span {Polynomial.X},
    isMaximal_span_X.isPrime⟩ : PrimeSpectrum (Polynomial ℚ))

/-- `{0}` is closed in `𝔸¹_ℚ`, as `(x)` is maximal. -/
lemma isClosed_origin :
    IsClosed ({origin} : Set (Spec ringA1)) := by
  have hmax := isMaximal_span_X
  refine (PrimeSpectrum.isClosed_singleton_iff_isMaximal
    (⟨_, hmax.isPrime⟩ : PrimeSpectrum (Polynomial ℚ))).2 ?_
  exact hmax

/-- The origin is the only point of `𝔸¹_ℚ` at which `x` vanishes. -/
lemma eq_origin_of_X_mem (s : Spec ringA1)
    (hs : Polynomial.X ∈ s.asIdeal) : s = origin := by
  let P : PrimeSpectrum (Polynomial ℚ) := s
  have below : (Ideal.span {Polynomial.X} : Ideal (Polynomial ℚ)) ≤ P.asIdeal :=
    (Ideal.span_singleton_le_iff_mem _).2 hs
  have hP : P.asIdeal = Ideal.span {Polynomial.X} :=
    (isMaximal_span_X.eq_of_le P.isPrime.ne_top below).symm
  exact PrimeSpectrum.ext hP

/-- A point of `X_T` not lying over `0` belongs to the punctured line, so `t` is defined
there. -/
lemma away_le_punctured :
    (pullback.snd testT.hom affineLine ⁻¹ᵁ
      ⟨{origin}ᶜ, isClosed_origin.isOpen_compl⟩) ≤ punctured := fun z hz => by
  refine (mem_punctured_iff z).mpr fun hX => ?_
  exact hz (eq_origin_of_X_mem _ hX)

/-- The trivial torsor `E⁰` over `X_T`, with `T = Spec ℚ` and `X = 𝔸¹_ℚ`, seen as an
object of `Bun_{𝔾_m}`. -/
abbrev bunGm :
    Bun affineLine gmA1 :=
  { base := testT, torsor := trivialGm }

/-- A `T`-point of Zhu's `Gr_{𝔾_m, 0}`, where `T = Spec ℚ`, the curve is
`X = 𝔸¹_ℚ → Spec ℚ` and the closed point is `0`. It is the pair `(E⁰, t)` of the trivial
`𝔾_m`-torsor on `X_T = 𝔸¹_ℚ` and the trivialisation `β = t` over `X_T ∖ 0_T` given by the
coordinate, which is a unit there. -/
def grGmAtZero :
    Bun.TrivializationAway affineLine gmA1 origin isClosed_origin :=
  { toBun := bunGm, triv := coordSection _ away_le_punctured,
    triv_proj := by exact coordSection_proj _ away_le_punctured }

section RightMul

open scoped MonObj
open CartesianMonoidalCategory

variable {D : Type*} [Category D] [CartesianMonoidalCategory D]
variable {H V : D} [GrpObj H]

attribute [local instance]
  leftModObj

/-- A map `a : V → H` gives the endomorphism `(h, v) ↦ (h · a(v), v)` of `H ⊗ V`. -/
def rightMul (a : V ⟶ H) :
    H ⊗ V ⟶ H ⊗ V :=
  lift (fst H V * (snd H V ≫ a)) (snd H V)

/-- `rightMul a` is a map over `V`. -/
lemma rightMul_snd (a : V ⟶ H) :
    rightMul a ≫ snd H V = snd H V := by
  simp only [rightMul, lift_snd]

/-- Multiplying on the right by `a`, then by `a⁻¹`, does nothing. -/
lemma rightMul_inv (a : V ⟶ H) :
    rightMul a ≫ rightMul a⁻¹ = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [mul_assoc, rightMul, MonObj.comp_mul, GrpObj.comp_inv]

/-- Multiplying on the right by `a⁻¹`, then by `a`, does nothing. -/
lemma inv_rightMul (a : V ⟶ H) :
    rightMul a⁻¹ ≫ rightMul a = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [mul_assoc, rightMul, MonObj.comp_mul, GrpObj.comp_inv]

instance isIso_rightMul (a : V ⟶ H) :
    IsIso (rightMul a) :=
  ⟨⟨rightMul a⁻¹, rightMul_inv a, inv_rightMul a⟩⟩

/-- `rightMul a` is `H`-equivariant, as left and right multiplications commute. -/
instance isModHom_rightMul (a : V ⟶ H) :
    IsModHom H (rightMul a) where
  smul_hom := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [mul_assoc, rightMul, left_smul, MonObj.mul_eq_mul, MonObj.comp_mul]

end RightMul

/-- The number `2` as an invertible rational. -/
abbrev two :
    ℚˣ :=
  .mk0 2 two_ne_zero

/-- The rational point of `𝔾_m` at which `t` takes the value `2`. -/
def pointTwo :
    Spec ringQ ⟶ Spec ringGm :=
  Spec.map <| CommRingCat.ofHom <|
    LaurentPolynomial.eval₂ (RingHom.id ℚ) two

/-- The map `X_T → 𝒢 = 𝔾_m × 𝔸¹` over `𝔸¹` whose `𝔾_m`-component is constantly `2`. -/
def constTwo : curveS ⟶ gmA1 :=
  Over.homMk
    (pullback.lift
      (curveS.hom ≫ affineLine ≫ pointTwo)
      curveS.hom (hom_specQ_ext _ _))
    (pullback.lift_snd _ _ _)

/-- On underlying schemes, right multiplication by `2` is a map over `X_T`. -/
lemma rightMulTwo_proj :
    (rightMul constTwo).left ≫ trivialGm.proj.left =
      trivialGm.proj.left := by
  have hproj := rightMul_snd constTwo
  exact congrArg Over.Hom.left hproj

/-- A second point `(E⁰, 2t)` of `Gr_{𝔾_m, 0}`, with the same torsor and with the section
`t` multiplied on the right by `2`. -/
def grGmAtZeroTwo :
    Bun.TrivializationAway affineLine gmA1 origin isClosed_origin where
  toBun := bunGm
  triv :=
    coordSection _ away_le_punctured ≫
      (rightMul constTwo).left
  triv_proj := by
    have step := congrArg (fun m => coordSection _ away_le_punctured ≫ m) rightMulTwo_proj
    exact (Category.assoc _ _ _).trans
      (step.trans (coordSection_proj _ away_le_punctured))

/-- Right multiplication by `2` on `E⁰ = 𝔾_m × X_T`, as an endomorphism of `(T, E⁰)` in
`Bun_{𝔾_m}` lying over the identity of `T`; it is invertible. -/
def bunRightMulTwo :
    bunGm ⟶ bunGm where
  base := 𝟙 _
  tot := rightMul constTwo
  isModHom := by exact isModHom_rightMul constTwo
  isPullback := by
    have := isIso_rightMul constTwo
    rw [CategoryTheory.Functor.map_id]
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    exact (rightMul_snd constTwo).trans (Category.comp_id _).symm

/-- Since `bunRightMulTwo` lies over `𝟙_T`, the map it induces on `X_T ∖ 0_T` is the
identity. -/
lemma awayMap_bunRightMulTwo :
    Bun.awayMap bunRightMulTwo origin isClosed_origin =
      𝟙 _ := by
  have overId : Bun.Hom.base bunRightMulTwo = 𝟙 _ := rfl
  rw [← cancel_mono (Scheme.Opens.ι _)]
  rw [Bun.awayMap, Scheme.Hom.resLE_comp_ι]
  rw [Category.id_comp, overId, CategoryTheory.Functor.map_id, Over.id_left,
    Category.comp_id]

/-- MODEL (non-degenerate). An isomorphism `(E⁰, t) → (E⁰, 2t)` in Zhu's `Gr_{𝔾_m, 0}`, where the
curve is `X = 𝔸¹_ℚ → Spec ℚ`, the closed point is `0` and `T = Spec ℚ`. On the trivial
`𝔾_m`-torsor `E⁰` it is right multiplication by the constant unit `2`: this is equivariant, lies
over `𝟙_T` in a cartesian square, and takes the trivialisation `t` of `E⁰` away from `0` to `2t`.
Its image under the uniformization map is the automorphism `·2` of `(T, E⁰)` in `Bun_{𝔾_m}`.
See more: zhu-intro-affine-grassmannians, (4.1.2). -/
def grGmRightMulTwo :
    Bun.TrivializationAway.Hom
      grGmAtZero grGmAtZeroTwo where
  toHom := bunRightMulTwo
  triv_comp := by
    -- Off the origin the base map is the identity, so only `2t = 2t` is left.
    refine Eq.symm ?_
    change Bun.awayMap bunRightMulTwo origin isClosed_origin ≫ _ = _
    rw [awayMap_bunRightMulTwo]
    exact Category.id_comp grGmAtZeroTwo.triv

end
  RT.Witnesses.AlgebraicGeometry.Stack.BunG.UniformizationMap

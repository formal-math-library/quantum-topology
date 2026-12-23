import Canon.AlgebraicGeometry.Stack.BunG.LevelStructure
import Canon.AlgebraicGeometry.Stack.BunG.LevelStructure.Sanity
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Polynomial.Content

noncomputable section

universe u

open CategoryTheory Limits
open MonoidalCategory AlgebraicGeometry

namespace
  RT.Witnesses.AlgebraicGeometry.Stack.BunG.LevelStructure

open scoped MonObj

section Trivial

open scoped MonObj
open CartesianMonoidalCategory

variable {D : Type*} [Category D] [CartesianMonoidalCategory D]
variable (H T : D) [GrpObj H]

/-- The group `H` acts on the product `H ⊗ T` by left multiplication on the first
coordinate. -/
abbrev leftModObj : ModObj H (H ⊗ T) where
  smul := (α_ H H T).inv ≫ μ ▷ T
  one_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.mul_eq_mul, MonObj.comp_mul, MonObj.one_eq_one,
        MonObj.comp_one, leftUnitor_hom]
  mul_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.mul_eq_mul, MonObj.comp_mul, mul_assoc]

attribute [local instance]
  leftModObj

/-- The formula defining the left action. -/
lemma left_smul :
    ModObj.smul (M := H) (X := H ⊗ T) =
      (α_ H H T).inv ≫ μ ▷ T :=
  rfl

/-- Acting on the left does not change the `T`-coordinate. -/
lemma left_smul_snd :
    ModObj.smul (M := H) (X := H ⊗ T) ≫ snd H T =
      snd H (H ⊗ T) ≫ snd H T := by
  rw [left_smul]; simp

/-- Invertibility of the shear map `(g, h, y) ↦ ((g h, y), (h, y))`; its inverse recovers
`g` as the quotient of the two group coordinates. -/
lemma isIso_left_shear [HasPullbacks D] : IsIso
    (pullback.lift (ModObj.smul (M := H) (X := H ⊗ T))
      (snd H (H ⊗ T)) (left_smul_snd H T)) := by
  refine ⟨⟨lift
    ((pullback.fst (snd H T) (snd H T) ≫ fst H T) *
      (pullback.snd (snd H T) (snd H T) ≫ fst H T)⁻¹)
    (pullback.snd _ _), ?_, ?_⟩⟩
  · apply CategoryTheory.CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, MonObj.comp_mul, GrpObj.comp_inv,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp]
      simp [left_smul, MonObj.comp_mul, MonObj.mul_eq_mul]
    · simp only [Category.assoc, lift_snd, pullback.lift_snd, Category.id_comp]
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply CategoryTheory.CartesianMonoidalCategory.hom_ext
      · simp [left_smul, MonObj.comp_mul, MonObj.mul_eq_mul]
      · simp [pullback.condition, left_smul]
    · simp only [Category.assoc, pullback.lift_snd, lift_snd, Category.id_comp]

variable {B : Scheme.{u}} (J V : Over B) [GrpObj J]

/-- The projection `J ×_B V → V` is surjective, being split by the unit of `J`. -/
lemma surjective_snd :
    Surjective (snd J V).left := by
  rw [Over.snd_left]
  obtain ⟨t, ht⟩ : ∃ t : V.left ⟶ pullback J.hom V.hom,
      t ≫ pullback.snd J.hom V.hom = 𝟙 V.left :=
    ⟨pullback.lift (V.hom ≫ (η[J]).left) (𝟙 V.left) (by simp), pullback.lift_snd _ _ _⟩
  have onto : Surjective (t ≫ pullback.snd J.hom V.hom) := by
    rw [ht]; infer_instance
  exact Surjective.of_comp t _

/-- When `J` is flat and locally of finite presentation, `J ×_B V → V` is a
`J`-torsor, the trivial one. -/
def trivialTorsor [Flat J.hom] [LocallyOfFinitePresentation J.hom] :
    Scheme.Torsor J V where
  tot := J ⊗ V
  proj := snd J V
  smul_proj := left_smul_snd J V
  isIso_act := isIso_left_shear J V
  flat := by
    rw [Over.snd_left]; infer_instance
  surjective := surjective_snd J V
  locallyOfFinitePresentation := by
    rw [Over.snd_left]; infer_instance

end Trivial

/-- The field `ℚ`, seen in the category of commutative rings. -/
abbrev ringQ : CommRingCat.{0} :=
  .of ℚ

/-- The polynomial ring `ℚ[x]`, functions on the affine line. -/
abbrev ringA1 : CommRingCat.{0} :=
  .of (Polynomial ℚ)

/-- The structure morphism `𝔸¹_ℚ → Spec ℚ` of our curve. -/
abbrev affineLine :
    Spec ringA1 ⟶ Spec ringQ :=
  Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (Polynomial ℚ)

/-- The Laurent polynomials `ℚ[t, t⁻¹]`, the Hopf algebra of functions on `𝔾_m`. -/
abbrev ringGm : CommRingCat.{0} :=
  .of (LaurentPolynomial ℚ)

/-- The multiplicative group `𝔾_m` as a `ℚ`-scheme. -/
abbrev gmQ : Over (Spec ringQ) :=
  (Spec ringGm).asOver (Spec ringQ)

instance : GrpObj (Over.mk gmQ.hom) :=
  inferInstanceAs (GrpObj gmQ)

instance : IsCommMonObj (Over.mk gmQ.hom) :=
  inferInstanceAs (IsCommMonObj gmQ)

instance : Flat gmQ.hom := by
  change Flat (Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (LaurentPolynomial ℚ))
  rw [Flat.SpecMap_iff]
  refine RingHom.flat_algebraMap_iff.mpr ?_
  infer_instance

instance :
    LocallyOfFinitePresentation gmQ.hom := by
  change LocallyOfFinitePresentation
    (Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (LaurentPolynomial ℚ))
  rw [LocallyOfFinitePresentation.SpecMap_iff]; refine RingHom.finitePresentation_algebraMap.mpr ?_
  exact Algebra.FinitePresentation.of_finiteType.mp inferInstance

/-- `𝔾_m` pulled back to the affine line, i.e. the constant group `𝔾_m × 𝔸¹ → 𝔸¹`. -/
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

/-- The ring map `ℚ[x] → ℚ` sending `x` to `0`. -/
def evalZero : ringA1 ⟶ ringQ :=
  CommRingCat.ofHom (Polynomial.evalRingHom 0)

/-- The origin of `𝔸¹_ℚ`, as a section `Spec ℚ → 𝔸¹_ℚ`. -/
abbrev origin : Spec ringQ ⟶ Spec ringA1 :=
  Spec.map evalZero

/-- `Spec ℚ` over itself, used as the test scheme `T`. -/
abbrev baseT : Over (Spec ringQ) :=
  Over.mk (𝟙 (Spec ringQ))

/-- The base change `X ×_S T`, which is again `𝔸¹_ℚ`. -/
abbrev curveT : Over (Spec ringA1) :=
  (Over.pullback affineLine).obj baseT

/-- The trivial torsor under `𝔾_m` over `X ×_S T`. -/
abbrev trivialGm : Scheme.Torsor gmA1 curveT :=
  trivialTorsor gmA1 curveT

/-- The `T`-point of `Bun` (with `T = Spec ℚ`) given by the trivial `𝔾_m`-bundle on
`𝔸¹_ℚ`. -/
abbrev trivialBun : Bun affineLine gmA1 :=
  ⟨baseT, trivialGm⟩

open CartesianMonoidalCategory in
/-- An object of `Bun_{𝒢,x}`, where the curve is `𝔸¹_ℚ → Spec ℚ`, the group is `𝒢 = 𝔾_m × 𝔸¹` and
`x` is the origin. The bundle is the trivial one, `P = 𝔾_m × 𝔸¹` over `T = Spec ℚ`; on each
infinitesimal neighbourhood `x^{(n)} = Spec ℚ[x]/(x^{n+1})` it is trivialised by the unit section
`1`, and these trivialisations agree as `n` varies. -/
def levelStructureAtZero :
    Bun.LevelStructure affineLine gmA1 origin where
  toBun := trivialBun
  triv _ := lift (toUnit _ ≫ η[gmA1]) (snd _ _)
  triv_proj _ := lift_snd _ _
  triv_compat {m n} hmn := by
    change (Scheme.Hom.infinitesimalNbhdMap origin hmn ▷ curveT) ≫
        (lift (toUnit _ ≫ η[gmA1])
          (snd _ curveT) : _ ⟶ gmA1 ⊗ curveT)
      = lift (toUnit _ ≫ η[gmA1]) (snd _ curveT)
    apply CategoryTheory.CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst,
        ← Category.assoc, comp_toUnit]
    · rw [Category.assoc, lift_snd, lift_snd,
        whiskerRight_snd]

open CartesianMonoidalCategory

/-- The endomorphism `χ` of `𝔾_m` with `χ(g) = g²`; its kernel is `μ₂`. -/
def sq : gmA1 ⟶ gmA1 :=
  lift (𝟙 gmA1) (𝟙 gmA1) ≫ μ[gmA1]

/-- Since `𝔾_m` is commutative, squaring respects the group law. -/
instance : IsMonHom sq := by
  unfold sq
  infer_instance

/-- The trivial `𝔾_m`-torsor over `X = 𝔸¹_ℚ`, which serves as the target `Q`. -/
abbrev trivialQ :
    Scheme.Torsor gmA1 (Over.mk (𝟙 (Spec ringA1))) :=
  trivialTorsor gmA1 <| Over.mk <| 𝟙 (Spec ringA1)

/-- The projection from `X ×_S T` to `X`, as a morphism over `X`. -/
abbrev curveToX :
    curveT ⟶ Over.mk (𝟙 (Spec ringA1)) :=
  Over.homMk curveT.hom

attribute [local instance]
  leftModObj in
/-- A twisted bundle attached to the central extension `μ₂ → 𝔾_m → 𝔾_m` with quotient map
`χ = (·)²`, and to the trivial `𝔾_m`-torsor `Q` on `𝔸¹_ℚ`. Its underlying bundle `P` is the trivial
`𝔾_m`-bundle over `T = Spec ℚ`, and the `χ`-equivariant map `P → Q` is `(g, y) ↦ (g², y)`, which
gives the identification `χ_* P ≅ Q`. -/
def twistedSquare :
    Bun.Twisted affineLine sq trivialQ where
  toBun := trivialBun
  twist := sq ⊗ₘ curveToX
  twist_smul := by
    change
      ((α_ gmA1 gmA1 curveT).inv ≫ μ ▷ curveT) ≫ (sq ⊗ₘ curveToX) = (sq ⊗ₘ (sq ⊗ₘ curveToX)) ≫
        (α_ gmA1 gmA1 (Over.mk (𝟙 (Spec ringA1)))).inv ≫
          μ ▷ Over.mk (𝟙 (Spec ringA1))
    apply CategoryTheory.CartesianMonoidalCategory.hom_ext
    · simp only [whiskerRight_fst, whiskerRight_fst_assoc, tensorHom_fst, Category.assoc]
      rw [IsMonHom.mul_hom (f := sq),
        associator_inv_naturality_assoc, tensorHom_fst_assoc]
    · simp

/-- Existence of the direct sum `Ω ⊕ 𝒪` of modules on `𝔸¹_ℚ`. -/
instance :
    HasBinaryBiproduct (C := (Spec ringA1).Modules)
      (Scheme.canonicalPower affineLine (0 + 1))
      (SheafOfModules.unit (Spec ringA1).ringCatSheaf) :=
  HasBinaryBiproducts.has_binary_biproduct ..

/-- The case `j = 0` on `𝔸¹_ℚ → Spec ℚ`: the point of `E_1^∨` lying over `M_1 = 𝒪` that is given by
the split sequence `0 → Ω → Ω ⊕ 𝒪 → 𝒪 → 0`. Because `𝔸¹` is affine,
`Ext¹(𝒪, Ω) = H¹(𝔸¹, Ω) = 0`, so all extensions of `𝒪` by `Ω` are split and the fibre has no other
point up to isomorphism. -/
def splitExtensionAffineLine : Scheme.CanonicalExtension affineLine 0
    (SheafOfModules.unit (Spec ringA1).ringCatSheaf) where
  mid :=
    Scheme.canonicalPower affineLine (0 + 1) ⊞
      SheafOfModules.unit (Spec ringA1).ringCatSheaf
  i := biprod.inl
  π := biprod.snd
  w := biprod.inl_snd
  shortExact :=
    (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact

/-- The endomorphism of `ℚ[t]²` with diagonal matrix `diag(1, t)`. -/
def diagOneT :
    (Fin 2 → Polynomial ℚ) →ₗ[Polynomial ℚ] (Fin 2 → Polynomial ℚ) :=
  Matrix.toLin' !![1, 0;
    0, Polynomial.X]

/-- The determinant of `diag(1, t)` is `t`. -/
lemma det_diagOneT :
    LinearMap.det diagOneT = Polynomial.X := by
  rw [diagOneT, LinearMap.det_toLin', Matrix.det_fin_two_of]
  simp

/-- An object of `Mod_{2,++}` over the chart `Spec ℚ[t]` of `𝔸¹_ℚ`, with `x = V(t)`: the elementary
modification `M₀ ⊂ M(x)` of rank two for which `t · β = diag(1, t)`. The required divisibility holds
since `det(t β) = t` is a multiple of `t^{2-1}`. -/
def boundedDetDiagOneT :
    BoundedDetEmbedding (Polynomial ℚ) 2 where
  t := Polynomial.X
  t_mem :=
    mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero
  emb := diagOneT
  det_mem := by
    rw [det_diagOneT]
    exact mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero
  det_dvd := by
    rw [det_diagOneT]
    exact Dvd.intro 1 (by ring)

/-- As `t²` does not divide `t`, the modification `diag(1, t)` lies outside the closed substack
`Mod_{2,+-}`. -/
theorem not_isSharp_boundedDetDiagOneT :
    ¬ boundedDetDiagOneT.IsSharp := by
  intro sharp
  have div : (Polynomial.X : Polynomial ℚ) ^ 2 ∣ LinearMap.det diagOneT := sharp
  rw [det_diagOneT] at div
  have deg := Polynomial.natDegree_le_of_dvd div Polynomial.X_ne_zero
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at deg
  exact absurd deg (by decide)

section Spin

open Polynomial

variable {k : Type*} {K : Type*}
variable [Field k] [Field K] [Algebra k K]

/-- For a valuation ring `V` of `K` containing `k` and an element `a` of `V`, the
substitution homomorphism `k[X] → V`, `p ↦ p(a)`. -/
def evalO (V : ValuationSubring K) (hV : ∀ c : k, algebraMap k K c ∈ V)
    (a : K) (ha : a ∈ V) : k[X] →+* V :=
  eval₂RingHom ((algebraMap k K).codRestrict V hV) ⟨a, ha⟩

/-- Viewed in `K`, the value of `evalO` at `q` is `aeval a q`. -/
lemma evalO_coe (V : ValuationSubring K) (hV : ∀ c : k, algebraMap k K c ∈ V)
    (a : K) (ha : a ∈ V) (q : k[X]) :
    (evalO V hV a ha q : K) = aeval a q := by
  have push := hom_eval₂ q ((algebraMap k K).codRestrict V hV) V.subtype ⟨a, ha⟩
  rw [aeval_def]
  exact push

/-- Let `R ⊃ k` be a place with `R ≠ K`, and suppose that `a ∈ R` generates `K`, i.e. every
`y` has the form `p(a)/q(a)`. Then `R` is discrete, some irreducible `r ∈ k[X]` gives a uniformiser
`r(a)`, and `r'(a)` is a unit of `R` because `r` is separable (`k` being perfect). -/
theorem exists_uniformizer_of_gen
    [PerfectField k] (R : ValuationSubring K)
    (consts : ∀ z : k, algebraMap k K z ∈ R) (proper : R ≠ ⊤)
    {a : K} (ha : a ∈ R)
    (frac : ∀ y : K, ∃ p q : k[X],
      aeval a q ≠ 0 ∧ y * aeval a q = aeval a p) :
    ∃ r : k[X],
      Irreducible (evalO R consts a ha r) ∧
        IsUnit (evalO R consts a ha (derivative r)) := by
  set φ := evalO R consts a ha
  have val (p : k[X]) : (φ p : K) = aeval a p := evalO_coe R consts a ha p
  have unit_of (p : k[X]) (hp : φ p ∉ IsLocalRing.maximalIdeal R) : IsUnit (φ p) := by
    by_contra bad
    exact hp ((IsLocalRing.mem_maximalIdeal _).mpr bad)
  -- a denominator vanishing at the place exists, as otherwise `R` would be all of `K`
  obtain ⟨d, dm, d0⟩ : ∃ d : k[X],
      φ d ∈ IsLocalRing.maximalIdeal R ∧ aeval a d ≠ 0 := by
    by_contra absent
    apply proper
    refine eq_top_iff.mpr ?_
    intro y _
    obtain ⟨p, q, q0, e⟩ := frac y
    obtain ⟨w, hw⟩ := unit_of q fun m => absent ⟨q, m, q0⟩
    have hy : y = ((φ p * ((w⁻¹ : Rˣ) : R) : R) : K) := by
      refine mul_right_cancel₀ q0 ?_
      rw [e, ← val q, ← MulMemClass.coe_mul, ← hw, Units.inv_mul_cancel_right, val p]
    rw [hy]; exact SetLike.coe_mem _
  -- the polynomials vanishing at the place are the multiples of a prime `r`
  obtain ⟨r, rp, mem⟩ : ∃ r : k[X], Prime r ∧
      ∀ p, φ p ∈ IsLocalRing.maximalIdeal R ↔ r ∣ p := by
    have ne : (IsLocalRing.maximalIdeal R).comap φ ≠ ⊥ := by
      intro bot
      have dz : d ∈ (IsLocalRing.maximalIdeal R).comap φ := Ideal.mem_comap.mpr dm
      rw [bot, Ideal.mem_bot] at dz
      exact d0 (by rw [dz, map_zero])
    refine ⟨Submodule.IsPrincipal.generator ((IsLocalRing.maximalIdeal R).comap φ),
      Submodule.IsPrincipal.prime_generator_of_isPrime _ ne, fun p => ?_⟩
    change p ∈ (IsLocalRing.maximalIdeal R).comap φ ↔ _
    rw [← Ideal.mem_span_singleton, Ideal.span_singleton_generator]
  have rm : φ r ∈ IsLocalRing.maximalIdeal R := (mem r).mpr dvd_rfl
  have r0 : φ r ≠ 0 := by
    intro z
    obtain ⟨c, rfl⟩ := (mem d).mp dm
    refine d0 ?_
    rw [← val (r * c), map_mul, z, zero_mul, ZeroMemClass.coe_zero]
  -- powers of `r(a)` in a denominator can be cancelled one at a time
  have descent : ∀ (n : ℕ) (z : R) (c : k[X]), z ∈ IsLocalRing.maximalIdeal R →
      z * φ r ^ n = φ c → φ r ∣ z := by
    intro n
    induction n with
    | zero =>
      intro z c hz e
      rw [pow_zero, mul_one] at e
      rw [e] at hz ⊢
      exact map_dvd φ ((mem c).mp hz)
    | succ n ih =>
      intro z c hz e
      have hc : φ c ∈ IsLocalRing.maximalIdeal R := by
        rw [← e]
        exact Ideal.mul_mem_right _ _ hz
      obtain ⟨b, rfl⟩ := (mem c).mp hc
      rw [map_mul] at e
      exact ih z b hz (mul_left_cancel₀ r0 (by linear_combination e))
  have divides : ∀ z : R, z ∈ IsLocalRing.maximalIdeal R → φ r ∣ z := by
    intro z hz
    obtain ⟨p, q, q0, e⟩ := frac z
    have qne : q ≠ 0 := by
      rintro rfl
      exact q0 (map_zero _)
    obtain ⟨n, t, ht, rfl⟩ := WfDvdMonoid.max_power_factor qne rp.irreducible
    have ut : IsUnit (φ t) := unit_of t fun m => ht ((mem t).mp m)
    have cleared : z * φ (r ^ n * t) = φ p := by
      refine Subtype.ext ?_
      rw [MulMemClass.coe_mul, val (r ^ n * t), val p]
      exact e
    rw [map_mul, map_pow] at cleared
    refine ut.dvd_mul_right.mp
      (descent n (z * φ t) p (Ideal.mul_mem_right _ _ hz) ?_)
    linear_combination cleared
  have principal :
      IsLocalRing.maximalIdeal R = Ideal.span {φ r} :=
    le_antisymm
      (fun z hz => Ideal.mem_span_singleton.mpr (divides z hz))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr rm))
  refine ⟨r, IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal (φ r) r0 principal,
    unit_of _ fun m => ?_⟩
  have sep : IsCoprime r (derivative r) :=
    PerfectField.separable_of_irreducible rp.irreducible
  exact rp.not_isUnit (sep.isUnit_of_dvd' dvd_rfl ((mem _).mp m))

variable (k)

/-- The differential `dt ∈ Ω[k(t)⁄k]` is nonzero. Indeed `k(t)` is étale over `k[t]`, whence
`Ω[k(t)⁄k] = k(t) ⊗ Ω[k[t]⁄k]`, and `Ω[k[t]⁄k]` is free with basis `dt`. -/
lemma D_X_ne_zero :
    KaehlerDifferential.D k (RatFunc k) RatFunc.X ≠ 0 := by
  intro vanish
  have etale : Algebra.FormallyEtale (Polynomial k) (RatFunc k) :=
    Algebra.FormallyEtale.of_isLocalization <|
      nonZeroDivisors (Polynomial k)
  -- read off the coefficient of `dt`
  have coeff : (1 : RatFunc k) = TensorProduct.rid k[X] (RatFunc k)
      (LinearMap.lTensor (RatFunc k)
        (KaehlerDifferential.polynomialEquiv k).toLinearMap
        ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale
          k k[X] (RatFunc k)).symm
            (KaehlerDifferential.D k (RatFunc k) RatFunc.X))) := by
    rw [← RatFunc.algebraMap_X]
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
      LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
      KaehlerDifferential.polynomialEquiv_D, derivative_X,
      TensorProduct.rid_tmul, one_smul]
  rw [vanish] at coeff
  simp only [map_zero] at coeff
  exact one_ne_zero coeff

/-- `t` generates `k(t)`: each element is a quotient `p(t)/q(t)`. -/
lemma gen_X (y : RatFunc k) :
    ∃ p q : k[X], aeval (RatFunc.X : RatFunc k) q ≠ 0 ∧
      y * aeval RatFunc.X q = aeval RatFunc.X p := by
  have nz := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero y)
  refine ⟨y.num, y.denom, ?_⟩
  rw [RatFunc.aeval_X_left_eq_algebraMap, RatFunc.aeval_X_left_eq_algebraMap]
  exact ⟨nz, ((div_eq_iff nz).mp (RatFunc.num_div_denom y)).symm⟩

/-- The reversed polynomial satisfies `rev(q)(t⁻¹) · t^{deg q} = q(t)`. -/
lemma aeval_reverse (q : k[X]) :
    aeval (RatFunc.X : RatFunc k)⁻¹ q.reverse *
        RatFunc.X ^ q.natDegree = aeval (RatFunc.X : RatFunc k) q := by
  have invX : Invertible (RatFunc.X : RatFunc k) :=
    invertibleOfNonzero RatFunc.X_ne_zero
  have rev := eval₂_reverse_mul_pow
    (algebraMap k (RatFunc k)) (RatFunc.X : RatFunc k) q
  simpa only [aeval_def, invOf_eq_inv] using rev

/-- `t⁻¹` generates `k(t)` too: each element is a quotient `p(t⁻¹)/q(t⁻¹)`. -/
lemma gen_X_inv (y : RatFunc k) :
    ∃ p q : k[X], aeval (RatFunc.X : RatFunc k)⁻¹ q ≠ 0 ∧
      y * aeval (RatFunc.X : RatFunc k)⁻¹ q =
        aeval (RatFunc.X : RatFunc k)⁻¹ p := by
  have si : (RatFunc.X : RatFunc k)⁻¹ ≠ 0 := inv_ne_zero RatFunc.X_ne_zero
  have back : ∀ f : k[X], aeval (RatFunc.X : RatFunc k)⁻¹ f.reverse =
      aeval (RatFunc.X : RatFunc k) f * (RatFunc.X : RatFunc k)⁻¹ ^ f.natDegree := by
    intro f
    rw [← aeval_reverse k f, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ RatFunc.X_ne_zero, one_pow, mul_one]
  obtain ⟨p, q, q0, e⟩ := gen_X k y
  refine ⟨X ^ q.natDegree * p.reverse, X ^ p.natDegree * q.reverse, ?_, ?_⟩ <;>
    simp only [map_mul, map_pow, aeval_X, back]
  · exact mul_ne_zero (pow_ne_zero _ si) (mul_ne_zero q0 (pow_ne_zero _ si))
  · linear_combination ((RatFunc.X : RatFunc k)⁻¹ ^ p.natDegree *
      (RatFunc.X : RatFunc k)⁻¹ ^ q.natDegree) * e

/-- At any single place `R ⊃ k` of `k(t)`, the differential `dt` has even order. -/
theorem even_order_D_X [PerfectField k] (R : ValuationSubring (RatFunc k))
    (consts : ∀ z : k, algebraMap k (RatFunc k) z ∈ R) (proper : R ≠ ⊤) :
    ∃ ϖ : R, Irreducible ϖ ∧
      ∃ (w : Rˣ) (h : RatFunc k),
        h ≠ 0 ∧ KaehlerDifferential.D k (RatFunc k) RatFunc.X =
          (((w : R) : RatFunc k) * h ^ 2) •
            KaehlerDifferential.D k (RatFunc k) (ϖ : RatFunc k) := by
  have recip : ∀ (a : RatFunc k) (ha : a ∈ R) (g : k[X]),
      IsUnit (evalO R consts a ha (derivative g)) →
        ∃ w : Rˣ, ((w : R) : RatFunc k) * aeval a (derivative g) = 1 := by
    intro a ha g hu
    obtain ⟨w, hw⟩ := hu
    refine ⟨w⁻¹, ?_⟩
    rw [← evalO_coe R consts a ha, ← hw, ← MulMemClass.coe_mul,
      Units.inv_mul, OneMemClass.coe_one]
  obtain int | int := R.mem_or_inv_mem RatFunc.X
  · -- the place is finite: `t` itself lies in `R`
    obtain ⟨g, irr, hu⟩ := exists_uniformizer_of_gen R consts proper int (gen_X k)
    obtain ⟨w, hw⟩ := recip _ int g hu
    refine ⟨_, irr, w, 1, one_ne_zero, ?_⟩
    rw [evalO_coe, Derivation.map_aeval, one_pow, mul_one, smul_smul, hw, one_smul]
  · -- the place at infinity: use `t⁻¹`, where `d(t⁻¹) = -t⁻² dt`
    obtain ⟨g, irr, hu⟩ := exists_uniformizer_of_gen R consts proper int (gen_X_inv k)
    obtain ⟨w, hw⟩ := recip _ int g hu
    have cancel : (RatFunc.X * RatFunc.X⁻¹ : RatFunc k) ^ 2 = 1 := by
      rw [mul_inv_cancel₀ RatFunc.X_ne_zero, one_pow]
    refine ⟨_, irr, -w, RatFunc.X, RatFunc.X_ne_zero, ?_⟩
    rw [evalO_coe, Derivation.map_aeval, Derivation.leibniz_inv,
      smul_smul, smul_smul, Units.val_neg, NegMemClass.coe_neg]
    refine Eq.trans (one_smul (RatFunc k)
      (KaehlerDifferential.D k (RatFunc k) RatFunc.X)).symm ?_
    congr 1
    linear_combination -hw - (((w : R) : RatFunc k) *
      aeval (RatFunc.X : RatFunc k)⁻¹ (derivative g)) * cancel

/-- Over an arbitrary perfect field `k`, the form `ω = dt` is a spin structure on `k(t)`. -/
def spinStructureDX [PerfectField k] :
    FunctionField.SpinStructure k (RatFunc k) where
  form :=
    KaehlerDifferential.D k (RatFunc k) RatFunc.X
  form_ne_zero := D_X_ne_zero k
  even_order V consts proper :=
    even_order_D_X k V consts proper

end Spin

/-- The function field `ℂ(t)` of `ℙ¹_ℂ` with the spin structure `ω = dt`. Here `div(dt) = −2∞`, which
gives `K^{1/2} = 𝒪(−∞)`, the theta characteristic of `ℙ¹`. -/
def spinStructureRatFuncComplex :
    FunctionField.SpinStructure ℂ (RatFunc ℂ) :=
  spinStructureDX ℂ

end
  RT.Witnesses.AlgebraicGeometry.Stack.BunG.LevelStructure


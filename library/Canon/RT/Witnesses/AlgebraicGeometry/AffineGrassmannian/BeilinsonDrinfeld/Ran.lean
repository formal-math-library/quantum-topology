import Canon.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld.Ran
import Canon.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld.Ran.Sanity
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

noncomputable section

open CategoryTheory Limits
  MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Prestack

namespace RT.Witnesses.AlgebraicGeometry
namespace AffineGrassmannian.BeilinsonDrinfeld.Ran

section Trivial

open scoped MonObj
open CartesianMonoidalCategory

variable {D : Type*} [Category D]
  [CartesianMonoidalCategory D]
  (H V : D) [GrpObj H]

/-- `H` acts on `H ⊗ V` by left multiplication on the first factor; the second factor
is untouched. -/
abbrev leftModObj :
    ModObj H (H ⊗ V) where
  smul := (α_ H H V).inv ≫ μ ▷ V
  one_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.mul_eq_mul, MonObj.comp_mul,
        MonObj.one_eq_one, MonObj.comp_one, leftUnitor_hom]
  mul_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.mul_eq_mul, MonObj.comp_mul, mul_assoc]

attribute [local instance]
  leftModObj

/-- The left action, spelled out. -/
theorem left_smul :
    ModObj.smul (M := H) (X := H ⊗ V) =
      (α_ H H V).inv ≫ μ ▷ V := rfl

/-- The second coordinate is invariant under the left action. -/
theorem left_smul_snd :
    ModObj.smul (M := H) (X := H ⊗ V) ≫ snd H V =
      snd H (H ⊗ V) ≫ snd H V := by
  rw [left_smul]; simp

/-- The shear `(g, h, v) ↦ ((g h, v), (h, v))` is an isomorphism, because `g` is the
quotient of the two group coordinates. -/
theorem isIso_left_shear [HasPullbacks D] :
    IsIso
      (pullback.lift (ModObj.smul (M := H) (X := H ⊗ V))
        (snd H (H ⊗ V)) (left_smul_snd H V)) := by
  refine ⟨⟨lift
    ((pullback.fst (snd H V) (snd H V) ≫ fst H V) *
      (pullback.snd (snd H V) (snd H V) ≫ fst H V)⁻¹)
    (pullback.snd _ _), ?_, ?_⟩⟩
  · apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.assoc, lift_fst, lift_snd, MonObj.comp_mul,
        GrpObj.comp_inv, pullback.lift_fst_assoc, pullback.lift_snd_assoc,
        pullback.lift_snd, Category.id_comp]
    simp [left_smul, MonObj.comp_mul, MonObj.mul_eq_mul]
  · apply pullback.hom_ext <;>
      simp only [Category.assoc, pullback.lift_fst,
        pullback.lift_snd, lift_snd, Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext; on_goal 2 => simp [left_smul, pullback.condition]
    simp [left_smul, MonObj.comp_mul, MonObj.mul_eq_mul]

variable {T : Scheme.{0}} (𝒦 P : Over T) [GrpObj 𝒦]

/-- `𝒦 ×_T P → P` is surjective, since the unit of `𝒦` provides a section. -/
theorem surjective_snd :
    Surjective (snd 𝒦 P).left := by
  rw [Over.snd_left]
  let unitPt :
      P.left ⟶ pullback 𝒦.hom P.hom :=
    pullback.lift (P.hom ≫ (η[𝒦]).left)
      (𝟙 P.left) (by simp)
  have hsplit : unitPt ≫ pullback.snd 𝒦.hom P.hom = 𝟙 P.left :=
    pullback.lift_snd _ _ _
  have hsurj : Surjective (unitPt ≫ pullback.snd 𝒦.hom P.hom) := by
    rw [hsplit]; infer_instance
  exact Surjective.of_comp unitPt _

/-- The trivial `𝒦`-torsor `𝒦 ×_T P → P`, for `𝒦` flat and locally of finite
presentation. -/
def trivialTorsor
    [Flat 𝒦.hom] [LocallyOfFinitePresentation 𝒦.hom] :
    Scheme.Torsor 𝒦 P where
  tot := 𝒦 ⊗ P
  proj := snd 𝒦 P
  smul_proj := left_smul_snd 𝒦 P
  isIso_act := isIso_left_shear 𝒦 P
  flat := by rw [Over.snd_left]; infer_instance
  surjective := surjective_snd 𝒦 P
  locallyOfFinitePresentation := by
    have fpSnd : LocallyOfFinitePresentation (pullback.snd 𝒦.hom P.hom) := inferInstance
    rw [Over.snd_left]
    exact fpSnd

/-- The unit of `𝒦` as a section `P → 𝒦 ×_T P` of the trivial torsor. -/
def unitSection
    [Flat 𝒦.hom] [LocallyOfFinitePresentation 𝒦.hom] :
    P.left ⟶ (trivialTorsor 𝒦 P).tot.left :=
  (lift (toUnit P ≫ η[𝒦]) (𝟙 P)).left

theorem unitSection_proj
    [Flat 𝒦.hom] [LocallyOfFinitePresentation 𝒦.hom] :
    unitSection 𝒦 P ≫ (trivialTorsor 𝒦 P).proj.left = 𝟙 P.left := by
  change (lift (toUnit P ≫ η[𝒦]) (𝟙 P)).left ≫ (snd 𝒦 P).left = 𝟙 P.left
  calc (lift (toUnit P ≫ η[𝒦]) (𝟙 P)).left ≫ (snd 𝒦 P).left
      = (lift (toUnit P ≫ η[𝒦]) (𝟙 P) ≫ snd 𝒦 P).left := by rw [Over.comp_left]
    _ = (𝟙 P : P ⟶ P).left := by rw [lift_snd]
    _ = 𝟙 P.left := by rw [Over.id_left]

end Trivial

/-- The rational numbers as an object of `CommRingCat`. -/
abbrev ringQ :
    CommRingCat.{0} :=
  CommRingCat.of ℚ

/-- The coordinate ring `ℚ[x]` of the affine line. -/
abbrev ringA1 :
    CommRingCat.{0} :=
  CommRingCat.of (Polynomial ℚ)

/-- Our curve, the structure map `𝔸¹_ℚ → Spec ℚ`. -/
abbrev affineLine :
    Spec ringA1 ⟶ Spec ringQ :=
  Spec.map <| CommRingCat.ofHom <|
    algebraMap ℚ (Polynomial ℚ)

/-- The coordinate ring `ℚ[t, t⁻¹]` of `𝔾_m`. -/
abbrev ringGm :
    CommRingCat.{0} :=
  CommRingCat.of (LaurentPolynomial ℚ)

/-- `𝔾_m` over `Spec ℚ`. -/
abbrev gmQ :
    Over (Spec ringQ) :=
  (Spec ringGm).asOver (Spec ringQ)

instance :
    GrpObj (Over.mk gmQ.hom) :=
  inferInstanceAs (GrpObj gmQ)

instance :
    Flat gmQ.hom := by
  have flatMap : (algebraMap ℚ (LaurentPolynomial ℚ)).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  change Flat
    (Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (LaurentPolynomial ℚ))
  rw [Flat.SpecMap_iff]; exact flatMap

instance :
    LocallyOfFinitePresentation gmQ.hom := by
  have ftype : Algebra.FiniteType ℚ (LaurentPolynomial ℚ) := inferInstance
  have fpres : Algebra.FinitePresentation ℚ (LaurentPolynomial ℚ) :=
    Algebra.FinitePresentation.of_finiteType.mp ftype
  have fpMap : (algebraMap ℚ (LaurentPolynomial ℚ)).FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr fpres
  change LocallyOfFinitePresentation
    (Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (LaurentPolynomial ℚ))
  rw [LocallyOfFinitePresentation.SpecMap_iff]; exact fpMap

/-- The group `𝔾_m` pulled back to the affine line, i.e. `𝔾_m × 𝔸¹ → 𝔸¹`. -/
abbrev gmA1 :
    Over (Spec ringA1) :=
  Over.mk (pullback.snd gmQ.hom affineLine)

instance :
    GrpObj gmA1 :=
  Over.grpObjMkPullbackSnd
instance :
    Flat gmA1.hom :=
  inferInstanceAs (Flat (pullback.snd gmQ.hom affineLine))
instance :
    LocallyOfFinitePresentation gmA1.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd gmQ.hom affineLine))

/-- The test scheme `S`, taken to be the base `B = Spec ℚ`. -/
abbrev testS :
    AffineOver (Spec ringQ) :=
  CostructuredArrow.mk
    (Y := AffineScheme.Spec.obj (op ringQ))
    (𝟙 (Spec ringQ))

/-- `S ×_B X` over `X`; it is another copy of `𝔸¹_ℚ`. -/
abbrev curveS :
    Over (Spec ringA1) :=
  Over.mk (pullback.snd testS.hom affineLine)

/-- The trivial `𝔾_m`-torsor `E⁰` on `S ×_B X`. -/
abbrev trivialGm :
    Scheme.Torsor gmA1 curveS :=
  trivialTorsor gmA1 curveS

/-- Evaluation at `0`, as a ring map `ℚ[x] → ℚ`. -/
def evalZero :
    ringA1 ⟶ ringQ :=
  CommRingCat.ofHom (Polynomial.evalRingHom 0)

/-- Any two maps from a scheme to `Spec ℚ` agree, because ring maps out of `ℚ` are
unique. -/
theorem hom_specQ_ext {T : Scheme.{0}}
    (a b : T ⟶ Spec ringQ) : a = b := by
  apply ext_of_isAffine
  apply (cancel_epi (Scheme.ΓSpecIso ringQ).inv).1
  refine CommRingCat.hom_ext ?_
  exact RingHom.ext_rat _ _

/-- The `S`-point of `X` given by the origin. -/
def pointZero :
    (pointsOver affineLine).obj (op testS) :=
  ⟨Spec.map evalZero,
    hom_specQ_ext _ _⟩

/-- The `S`-point `{0}` of `Ran(X)`. -/
def ranZero :
    (ranPoints affineLine).obj (op testS) :=
  ⟨{pointZero},
    Set.finite_singleton _,
    Set.singleton_nonempty _⟩

/-- The coordinate function `x` on `S ×_B X`. -/
def coord :
    Γ(curveS.left, ⊤) :=
  (pullback.snd testS.hom affineLine).appTop
    ((Scheme.ΓSpecIso ringA1).inv Polynomial.X)

/-- Points where the coordinate vanishes belong to the graph of the origin. -/
theorem mem_range_ranGraph {p : curveS.left}
    (hp : p ∉ curveS.left.basicOpen coord) :
    p ∈ Set.range (ranGraph pointZero) := by
  let pr := pullback.snd testS.hom affineLine
  have isoBase : IsIso testS.hom :=
    inferInstanceAs (IsIso (𝟙 (Spec ringQ)))
  -- the projection `pr` is invertible, hence injective on points
  have back : ∀ q, (inv pr) (pr q) = q := by
    intro q
    rw [← Scheme.Hom.comp_apply,
      IsIso.hom_inv_id]
    rfl
  have graphPr : ranGraph pointZero ≫ pr = Spec.map evalZero :=
    pullback.lift_snd _ _ _
  have onGraph : ∀ q, pr (ranGraph pointZero q) = Spec.map evalZero q := by
    intro q
    rw [← Scheme.Hom.comp_apply, graphPr]
    rfl
  rw [coord, ← Scheme.preimage_basicOpen_top,
    basicOpen_eq_of_affine] at hp
  have memX : Polynomial.X ∈ (pr p).asIdeal :=
    Classical.byContradiction fun hne => hp hne
  -- evaluation at `0` identifies `Spec ℚ` with the primes containing `x`
  have inRange : pr p ∈ Set.range (Spec.map evalZero) := by
    change pr p ∈ Set.range (PrimeSpectrum.comap (Polynomial.evalRingHom (0 : ℚ)))
    have onto : Function.Surjective (Polynomial.evalRingHom (0 : ℚ)) :=
      fun r => ⟨Polynomial.C r, by simp⟩
    rw [range_comap_of_surjective _ _ onto, Polynomial.ker_evalRingHom]
    refine (PrimeSpectrum.mem_zeroLocus (pr p) _).2 ?_
    rw [map_zero, sub_zero]
    exact Ideal.span_le.2 (Set.singleton_subset_iff.2 memX)
  obtain ⟨w, hw⟩ := inRange
  have same : pr (ranGraph pointZero w) = pr p := (onGraph w).trans hw
  refine ⟨w, ?_⟩
  calc ranGraph pointZero w
      = (inv pr) (pr (ranGraph pointZero w)) := (back _).symm
    _ = (inv pr) (pr p) := by rw [same]
    _ = p := back p

/-- The coordinate restricts to a unit on every open `V` inside `𝔸¹_ℚ − {0}`. -/
theorem isUnit_coord (V : curveS.left.Opens)
    (hV : V ≤ curveS.left.basicOpen coord) :
    IsUnit (V.ι.appTop coord) := by
  let O := V.toScheme
  have full : O.basicOpen (V.ι.appTop coord) = ⊤ := by
    rw [← Scheme.preimage_basicOpen_top]; refine top_le_iff.1 ?_
    exact (Scheme.Opens.ι_preimage_self V).symm.le.trans (Scheme.Hom.preimage_mono _ hV)
  have everywhere : ∀ q : O, q ∈ O.basicOpen (V.ι.appTop coord) := by
    intro q
    rw [full]; trivial
  exact RingedSpace.isUnit_of_isUnit_germ O.toRingedSpace ⊤ _
    (fun q _ => (Scheme.mem_basicOpen_top O _ q).1 (everywhere q))

/-- Removing `Γ_{0}` from `S ×_B X` leaves an open inside `𝔸¹_ℚ − {0}`. -/
theorem ratDomain_le :
    ratDomain ranZero ≤
      curveS.left.basicOpen coord := by
  intro q hq
  by_contra off
  apply hq
  exact subset_closure
    (Set.mem_biUnion (Set.mem_singleton pointZero) (mem_range_ranGraph off))

/-- Over an open `V ⊆ 𝔸¹_ℚ − {0}` the coordinate is invertible, so it defines a
section `t` of `E⁰`. -/
def coordSection (V : curveS.left.Opens)
    (hV : V ≤ curveS.left.basicOpen coord) :
    V.toScheme ⟶ trivialGm.tot.left :=
  let consts : ℚ →+* Γ(V.toScheme, ⊤) :=
    ((Scheme.ΓSpecIso ringQ).inv ≫
      (V.ι ≫ curveS.hom ≫ affineLine).appTop).hom
  let evT : ringGm ⟶ Γ(V.toScheme, ⊤) :=
    CommRingCat.ofHom (LaurentPolynomial.eval₂ consts (isUnit_coord V hV).unit)
  let intoGm : V.toScheme ⟶ Spec ringGm := V.toScheme.toSpecΓ ≫ Spec.map evT
  let intoGroup : V.toScheme ⟶ gmA1.left :=
    pullback.lift intoGm (V.ι ≫ curveS.hom) (hom_specQ_ext _ _)
  pullback.lift intoGroup V.ι (pullback.lift_snd _ _ _)

theorem coordSection_proj (V : curveS.left.Opens)
    (hV : V ≤ curveS.left.basicOpen coord) :
    coordSection V hV ≫ trivialGm.proj.left = V.ι := by
  change _ ≫ (CartesianMonoidalCategory.snd gmA1 curveS).left = _
  rw [Over.snd_left, coordSection,
    pullback.lift_snd]

/-- The `S`-point `({0}, E⁰, t)` of `Gr_{𝔾_m,Ran}`, where `X = 𝔸¹_ℚ` and
`S = Spec ℚ`. Its configuration is `{0}` and its torsor is the trivial `𝔾_m`-torsor `E⁰`. The
coordinate serves as trivialisation `t`; it is a unit on `𝔸¹_ℚ − {0}` but does not extend
over `0`. -/
def ranGrPointCoord :
    RanGrassmannian affineLine gmA1 testS where
  pts := ranZero
  torsor := trivialGm
  triv :=
    coordSection _ ratDomain_le
  triv_proj :=
    coordSection_proj _ ratDomain_le

/-- The `S`-point `({0}, E⁰, t)` of `Gr(𝔾_m)_X(1)`, where `X = 𝔸¹_ℚ` and
`S = Spec ℚ`: the configuration consists of `0` alone, and `t` trivialises the torsor away from
that point. -/
def confGrPointCoord :
    ConfGrassmannian affineLine gmA1 1 testS where
  toRan := ranGrPointCoord
  ncard_pts := Set.ncard_singleton _
  disjoint _ ha _ hb hab :=
    absurd ((Set.mem_singleton_iff.1 ha).trans
      (Set.mem_singleton_iff.1 hb).symm) hab

/-- Restricting the unit section trivialises `E⁰` over the formal disc `D̂_w`, for any
`w`. -/
def unitFormalTriv
    (w : (ranPoints affineLine).obj (op testS)) :
    RanGrassmannian.FormalTrivialization
      affineLine gmA1 trivialGm w where
  triv n := (ranGraphIdeal affineLine w ^ n).subschemeι ≫ unitSection gmA1 curveS
  triv_proj n := by
    rw [Category.assoc, unitSection_proj]; exact Category.comp_id _
  triv_compat n := by rw [Scheme.IdealSheafData.inclusion_subschemeι_assoc]

/-- The unit section, restricted to the thickenings `V(I_{Γ_0}^n)`,
trivialises the trivial `𝔾_m`-torsor on `𝔸¹_ℚ` over the formal disc `D̂_0` at `x = {0}`. -/
def formalTrivZero :
    RanGrassmannian.FormalTrivialization
      affineLine gmA1 trivialGm ranZero :=
  unitFormalTriv ranZero

/-- MODEL (non-degenerate). The `S`-point `({0}, ({0}, E⁰, t), 1)` of `Gr_{𝔾_m}^{level_Ran}`, where
`X = 𝔸¹_ℚ`, `S = Spec ℚ`, `Z = Ran` and `f = id`. The underlying point of `Gr_{𝔾_m,Ran}` is
`({0}, E⁰, t)`, and the unit supplies the level structure on `D̂_0`. -/
def levelGrPointCoord :
    LevelGrassmannian affineLine gmA1
      (𝟙 (ranPoints affineLine)) testS where
  z := ranZero
  toRan := ranGrPointCoord
  subset := subset_rfl
  level := unitFormalTriv _

section HorizontalStage

universe u

open scoped LaurentSeries
open scoped TensorProduct

namespace LineModel

section Generic

variable {k A : Type u} [CommRing k] [CommRing A]
  [Algebra k A] {c : CurveCoordinate k A}

lemma deriv_one (R : DAlgCat c) :
    R.deriv 1 = 0 := by
  have leib := R.deriv_mul 1 1
  simp only [one_mul] at leib
  linear_combination -leib

/-- If `x y = 1`, then `∇y = −y² ∇x`: the rule for differentiating an inverse. -/
lemma deriv_of_mul_eq_one (R : DAlgCat c) {x y : R.ring}
    (hxy : x * y = 1) :
    R.deriv y = -(y * y * R.deriv x) := by
  have leib := R.deriv_mul x y
  rw [hxy, deriv_one] at leib
  linear_combination -y * leib - R.deriv y * hxy

/-- Bijective morphisms of `D_X`-algebras are isomorphisms. -/
noncomputable def isoOfBijective {P Q : DAlgCat c}
    (g : P ⟶ Q) (hg : Function.Bijective g.toRingHom) :
    P ≅ Q where
  hom := g
  inv :=
    { toRingHom := (RingEquiv.ofBijective g.toRingHom hg).symm.toRingHom
      comp_structureMap := RingHom.ext fun a => by
        apply (RingEquiv.ofBijective g.toRingHom hg).injective
        change g.toRingHom ((RingEquiv.ofBijective g.toRingHom hg).symm _) = _
        rw [← RingEquiv.ofBijective_apply g.toRingHom hg, RingEquiv.apply_symm_apply]
        exact (DFunLike.congr_fun g.comp_structureMap a).symm
      map_deriv := fun q => by
        have hq := (RingEquiv.ofBijective g.toRingHom hg).apply_symm_apply q
        apply (RingEquiv.ofBijective g.toRingHom hg).injective
        change g.toRingHom ((RingEquiv.ofBijective g.toRingHom hg).symm _) =
          g.toRingHom (P.deriv ((RingEquiv.ofBijective g.toRingHom hg).symm q))
        rw [g.map_deriv, ← RingEquiv.ofBijective_apply g.toRingHom hg,
          RingEquiv.apply_symm_apply]
        exact congrArg Q.deriv hq.symm }
  hom_inv_id := DAlgCat.Hom.ext <| RingHom.ext fun p =>
    (RingEquiv.ofBijective g.toRingHom hg).symm_apply_apply p
  inv_hom_id := DAlgCat.Hom.ext <| RingHom.ext fun q =>
    (RingEquiv.ofBijective g.toRingHom hg).apply_symm_apply q

section Completion

variable {B B' : Type u} [CommRing B]
  [CommRing B'] (I : Ideal B) (I' : Ideal B')

/-- A chosen lift to `B` of the component at level `n` of an element of the `I`-adic completion. -/
noncomputable def lft
    (z : AdicCompletion I B) (i : ℕ) : B :=
  (z.val i).out

theorem evalₐ_eq_of_val
    {z : AdicCompletion I B} {n : ℕ} {b : B}
    (hz : z.val n = Submodule.Quotient.mk b) :
    AdicCompletion.evalₐ I n z = Ideal.Quotient.mk (I ^ n) b := by
  refine Eq.trans (AdicCompletion.factor_eval_eq_evalₐ I z (n := n) (by simp)).symm ?_
  change Submodule.factor _ (z.val n) = _
  rw [hz]
  rfl

theorem evalₐ_eq_mk_lft
    (z : AdicCompletion I B) {m n : ℕ} (hmn : m ≤ n) :
    AdicCompletion.evalₐ I m z = Ideal.Quotient.mk (I ^ m) (lft I z n) :=
  evalₐ_eq_of_val I <| by
    have rep : z.val n = Submodule.Quotient.mk (lft I z n) :=
      (Submodule.Quotient.mk_out (z.val n)).symm
    rw [← z.prop hmn, rep]
    rfl

theorem evalₐ_mono
    {z : AdicCompletion I B} {m n : ℕ}
    (hmn : m ≤ n) {b : B}
    (hz : AdicCompletion.evalₐ I n z = Ideal.Quotient.mk (I ^ n) b) :
    AdicCompletion.evalₐ I m z = Ideal.Quotient.mk (I ^ m) b := by
  have high := evalₐ_eq_mk_lft I z (le_refl n)
  rw [hz, Ideal.Quotient.eq] at high
  have low : b - lft I z n ∈ I ^ m := Ideal.pow_le_pow_right hmn high
  calc AdicCompletion.evalₐ I m z
      = Ideal.Quotient.mk (I ^ m) (lft I z n) := evalₐ_eq_mk_lft I z hmn
    _ = Ideal.Quotient.mk (I ^ m) b := Eq.symm (Ideal.Quotient.eq.2 low)

/-- An `I`-adic Cauchy sequence in `B` determines an element of the completion. -/
noncomputable def ofSeq (s : ℕ → B)
    (hs : ∀ i j, i ≤ j → s j - s i ∈ I ^ i) :
    AdicCompletion I B :=
  AdicCompletion.mk I B ⟨s, fun {p q} hpq => by
    have hflip : s p - s q ∈ I ^ p := by
      simpa only [neg_sub] using neg_mem (hs p q hpq)
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    exact hflip⟩

theorem evalₐ_ofSeq (s : ℕ → B)
    (hs : ∀ i j, i ≤ j → s j - s i ∈ I ^ i) (i : ℕ) :
    AdicCompletion.evalₐ I i (ofSeq I s hs) =
      Ideal.Quotient.mk (I ^ i) (s i) := by
  exact AdicCompletion.evalₐ_mk I i _

theorem evalₐ_algebraMap (i : ℕ) (s : B) :
    AdicCompletion.evalₐ I i
        (algebraMap B (AdicCompletion I B) s) =
      Ideal.Quotient.mk (I ^ i) s := by
  rw [AdicCompletion.algebraMap_apply]
  rw [AdicCompletion.evalₐ_of]
  rfl

section Deriv

variable (d : B →+ B)
  (leib : ∀ s t, d (s * t) = s * d t + t * d s)

include leib in
theorem deriv_mem_pow (i : ℕ) :
    ∀ s : B, s ∈ I ^ (i + 1) → d s ∈ I ^ i := by
  induction i with
  | zero =>
    intro s _
    simp [Ideal.one_eq_top]
  | succ i ih =>
    intro s hs
    rw [pow_succ] at hs
    refine Submodule.mul_induction_on hs (fun p hp q hq => ?_) (fun p q hp hq => ?_)
    · rw [leib]
      refine add_mem (Ideal.mul_mem_right _ _ hp) ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul hq (ih p hp)
    · rw [map_add]; exact add_mem hp hq

include leib in
theorem deriv_sub_mem {n : ℕ} {s t : B}
    (hst : s - t ∈ I ^ (n + 1)) :
    d s - d t ∈ I ^ n := by
  rw [← map_sub d]
  exact deriv_mem_pow I d leib n _ hst

/-- The derivation extended to the completion: modulo `I^n`, the component `(∇x)_n` is
`∇(x_{n+1})`. -/
noncomputable def cDerivFun
    (z : AdicCompletion I B) : AdicCompletion I B :=
  ofSeq I (fun i => d (lft I z (i + 1))) (fun i j hij => by
    have shifted : i + 1 ≤ j + 1 := by omega
    have low : lft I z (j + 1) - lft I z (i + 1) ∈ I ^ (i + 1) :=
      Ideal.Quotient.eq.1
        ((evalₐ_eq_mk_lft I z shifted).symm.trans
          (evalₐ_eq_mk_lft I z le_rfl))
    exact deriv_sub_mem I d leib low)

theorem evalₐ_cDerivFun
    {z : AdicCompletion I B} {n : ℕ} {b : B}
    (hz : AdicCompletion.evalₐ I (n + 1) z = Ideal.Quotient.mk (I ^ (n + 1)) b) :
    AdicCompletion.evalₐ I n (cDerivFun I d leib z) =
      Ideal.Quotient.mk (I ^ n) (d b) := by
  have gap : lft I z (n + 1) - b ∈ I ^ (n + 1) :=
    Ideal.Quotient.eq.1 ((evalₐ_eq_mk_lft I z le_rfl).symm.trans hz)
  calc AdicCompletion.evalₐ I n (cDerivFun I d leib z)
      = Ideal.Quotient.mk (I ^ n) (d (lft I z (n + 1))) := evalₐ_ofSeq I _ _ n
    _ = Ideal.Quotient.mk (I ^ n) (d b) :=
        Ideal.Quotient.eq.2 (deriv_sub_mem I d leib gap)

theorem evalₐ_lft
    (z : AdicCompletion I B) (i : ℕ) :
    AdicCompletion.evalₐ I i z =
      Ideal.Quotient.mk (I ^ i) (lft I z i) := by
  exact evalₐ_eq_mk_lft I z (le_refl i)

/-- The additive endomorphism of the completion given by the extended connection. -/
noncomputable def cDeriv :
    AdicCompletion I B →+ AdicCompletion I B where
  toFun := cDerivFun I d leib
  map_zero' := by
    refine AdicCompletion.ext_evalₐ (fun i => ?_)
    refine Eq.trans (evalₐ_cDerivFun I d leib (n := i) (b := 0) ?_) ?_
    · rw [map_zero, map_zero]
    · rw [map_zero, map_zero, map_zero]
  map_add' y z := by
    refine AdicCompletion.ext_evalₐ (fun i => ?_)
    have hy := evalₐ_lft I y (i + 1)
    have hz := evalₐ_lft I z (i + 1)
    have hyz : AdicCompletion.evalₐ I (i + 1) (y + z) =
        Ideal.Quotient.mk (I ^ (i + 1)) (lft I y (i + 1) + lft I z (i + 1)) := by
      rw [map_add, map_add, hy, hz]
    refine (evalₐ_cDerivFun I d leib hyz).trans ?_
    rw [map_add, map_add, map_add,
      evalₐ_cDerivFun I d leib hy, evalₐ_cDerivFun I d leib hz]

theorem evalₐ_cDeriv
    {z : AdicCompletion I B} {n : ℕ} {b : B}
    (hz : AdicCompletion.evalₐ I (n + 1) z = Ideal.Quotient.mk (I ^ (n + 1)) b) :
    AdicCompletion.evalₐ I n (cDeriv I d leib z) =
      Ideal.Quotient.mk (I ^ n) (d b) :=
  evalₐ_cDerivFun I d leib hz

theorem cDeriv_mul (y z : AdicCompletion I B) :
    cDeriv I d leib (y * z) =
      y * cDeriv I d leib z + z * cDeriv I d leib y := by
  refine AdicCompletion.ext_evalₐ (fun i => ?_)
  have hy := evalₐ_lft I y (i + 1)
  have hz := evalₐ_lft I z (i + 1)
  have hyz : AdicCompletion.evalₐ I (i + 1) (y * z) =
      Ideal.Quotient.mk (I ^ (i + 1)) (lft I y (i + 1) * lft I z (i + 1)) := by
    rw [map_mul, map_mul, hy, hz]
  refine (evalₐ_cDeriv I d leib hyz).trans ?_
  rw [leib, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
    evalₐ_cDeriv I d leib hy, evalₐ_cDeriv I d leib hz,
    evalₐ_eq_mk_lft I y (Nat.le_succ i),
    evalₐ_eq_mk_lft I z (Nat.le_succ i)]

theorem cDeriv_algebraMap (s : B) :
    cDeriv I d leib
        (algebraMap B (AdicCompletion I B) s) =
      algebraMap B (AdicCompletion I B) (d s) := by
  refine AdicCompletion.ext_evalₐ (fun i => ?_)
  rw [evalₐ_algebraMap I i (d s)]
  exact evalₐ_cDeriv I d leib (evalₐ_algebraMap I (i + 1) s)

end Deriv

section Map

variable {I I'}
variable (g : B →+* B') (hg : Ideal.map g I ≤ I')

include hg in
theorem map_mem_pow {i : ℕ} {s : B}
    (hs : s ∈ I ^ i) : g s ∈ I' ^ i := by
  have pushed : g s ∈ (I ^ i).map g := Ideal.mem_map_of_mem g hs
  rw [Ideal.map_pow] at pushed
  exact Ideal.pow_right_mono hg i pushed

/-- When `φ(I) ⊆ I'`, the function that `φ` induces between the adic completions. -/
noncomputable def cMapFun
    (z : AdicCompletion I B) : AdicCompletion I' B' :=
  ofSeq I' (fun i => g (lft I z i)) (fun i j hij => by
    have near : lft I z j - lft I z i ∈ I ^ i := by
      rw [← Ideal.Quotient.eq, ← evalₐ_eq_mk_lft I z hij, evalₐ_lft I z i]
    simpa only [map_sub] using map_mem_pow g hg near)

theorem evalₐ_cMapFun
    {z : AdicCompletion I B} {n : ℕ} {b : B}
    (hz : AdicCompletion.evalₐ I n z = Ideal.Quotient.mk (I ^ n) b) :
    AdicCompletion.evalₐ I' n (cMapFun g hg z) =
      Ideal.Quotient.mk (I' ^ n) (g b) := by
  have near : lft I z n - b ∈ I ^ n := by
    rw [← Ideal.Quotient.eq, ← evalₐ_lft I z n, hz]
  have image : g (lft I z n) - g b ∈ I' ^ n := by
    simpa only [map_sub] using map_mem_pow g hg near
  calc AdicCompletion.evalₐ I' n (cMapFun g hg z)
      = Ideal.Quotient.mk (I' ^ n) (g (lft I z n)) := evalₐ_ofSeq I' _ _ n
    _ = Ideal.Quotient.mk (I' ^ n) (g b) := Ideal.Quotient.eq.2 image

/-- The ring homomorphism between completions induced by `φ`. -/
noncomputable def cMap :
    AdicCompletion I B →+* AdicCompletion I' B' where
  toFun := cMapFun g hg
  map_one' := by
    refine AdicCompletion.ext_evalₐ (fun i => ?_)
    refine Eq.trans (evalₐ_cMapFun g hg (n := i) (b := 1) ?_) ?_
    · rw [map_one, map_one]
    · rw [map_one, map_one, map_one]
  map_mul' y z := by
    refine AdicCompletion.ext_evalₐ (fun i => ?_)
    have hy := evalₐ_lft I y i
    have hz := evalₐ_lft I z i
    have hyz : AdicCompletion.evalₐ I i (y * z) =
        Ideal.Quotient.mk (I ^ i) (lft I y i * lft I z i) := by
      rw [map_mul, map_mul, hy, hz]
    refine (evalₐ_cMapFun g hg hyz).trans ?_
    rw [map_mul, map_mul, map_mul,
      evalₐ_cMapFun g hg hy, evalₐ_cMapFun g hg hz]
  map_zero' := by
    refine AdicCompletion.ext_evalₐ (fun i => ?_)
    refine Eq.trans (evalₐ_cMapFun g hg (n := i) (b := 0) ?_) ?_
    · rw [map_zero, map_zero]
    · rw [map_zero, map_zero, map_zero]
  map_add' y z := by
    refine AdicCompletion.ext_evalₐ (fun i => ?_)
    have hy := evalₐ_lft I y i
    have hz := evalₐ_lft I z i
    have hyz : AdicCompletion.evalₐ I i (y + z) =
        Ideal.Quotient.mk (I ^ i) (lft I y i + lft I z i) := by
      rw [map_add, map_add, hy, hz]
    refine (evalₐ_cMapFun g hg hyz).trans ?_
    rw [map_add, map_add, map_add,
      evalₐ_cMapFun g hg hy, evalₐ_cMapFun g hg hz]

theorem evalₐ_cMap
    {z : AdicCompletion I B} {n : ℕ} {b : B}
    (hz : AdicCompletion.evalₐ I n z = Ideal.Quotient.mk (I ^ n) b) :
    AdicCompletion.evalₐ I' n (cMap g hg z) =
      Ideal.Quotient.mk (I' ^ n) (g b) :=
  evalₐ_cMapFun g hg hz

theorem cMap_algebraMap (s : B) :
    cMap g hg (algebraMap B (AdicCompletion I B) s) =
      algebraMap B' (AdicCompletion I' B') (g s) := by
  refine AdicCompletion.ext_evalₐ (fun i => ?_)
  rw [evalₐ_algebraMap I' i (g s)]
  exact evalₐ_cMap g hg (evalₐ_algebraMap I i s)

end Map

end Completion

/-- Completing `Spec B` formally along `V(I)`: the ring is the `I`-adic completion, and the
connection is the one extended from `B`. -/
noncomputable def completion
    (R : DAlgCat c) (J : Ideal R.ring) : DAlgCat c where
  ring := CommRingCat.of (AdicCompletion J R.ring)
  structureMap :=
    (algebraMap R.ring (AdicCompletion J R.ring)).comp R.structureMap
  deriv := cDeriv J R.deriv R.deriv_mul
  deriv_mul := cDeriv_mul J R.deriv R.deriv_mul
  deriv_structureMap s := by
    rw [RingHom.comp_apply, RingHom.comp_apply]
    rw [cDeriv_algebraMap, R.deriv_structureMap]

/-- The horizontal map `B → B^` that restricts functions along `Spf B^ → Spec B`. -/
noncomputable def toCompletion
    (R : DAlgCat c) (J : Ideal R.ring) :
    R ⟶ completion R J where
  toRingHom := algebraMap R.ring (AdicCompletion J R.ring)
  comp_structureMap := rfl
  map_deriv s := (cDeriv_algebraMap J R.deriv R.deriv_mul s).symm

/-- Functoriality of the formal completion: a horizontal map `f` satisfying `f(I) ⊆ I'` extends
to the completions. -/
noncomputable def completionMap
    {R S : DAlgCat c} (g : R ⟶ S)
    {I : Ideal R.ring} {I' : Ideal S.ring}
    (hg : I.map g.toRingHom ≤ I') :
    completion R I ⟶ completion S I' where
  toRingHom := cMap g.toRingHom hg
  comp_structureMap := RingHom.ext fun s => by
    have base : g.toRingHom (R.structureMap s) = S.structureMap s :=
      DFunLike.congr_fun g.comp_structureMap s
    change cMap g.toRingHom hg (algebraMap _ _ (R.structureMap s)) = _
    refine (cMap_algebraMap g.toRingHom hg (R.structureMap s)).trans ?_
    exact congrArg (algebraMap S.ring (AdicCompletion I' S.ring)) base
  map_deriv z := AdicCompletion.ext_evalₐ fun i => by
    have hz := evalₐ_lft I z (i + 1)
    have before :=
      evalₐ_cMap g.toRingHom hg (evalₐ_cDeriv I R.deriv R.deriv_mul hz)
    have after :=
      evalₐ_cDeriv I' S.deriv S.deriv_mul (evalₐ_cMap g.toRingHom hg hz)
    rw [g.map_deriv] at before
    exact before.trans after.symm

theorem toCompletion_completionMap
    {R S : DAlgCat c} (g : R ⟶ S)
    {I : Ideal R.ring} {I' : Ideal S.ring}
    (hg : I.map g.toRingHom ≤ I') :
    toCompletion R I ≫ completionMap g hg =
      g ≫ toCompletion S I' := by
  refine DAlgCat.Hom.ext (RingHom.ext ?_)
  intro s
  exact cMap_algebraMap g.toRingHom hg s

section Invert

open Polynomial

variable {B : Type u} [CommRing B]

/-- The additive map on `B[v]` that applies `D` to every coefficient. -/
noncomputable def polyMap
    (d : B →+ B) : B[X] →+ B[X] where
  toFun f := ⟨⟨Finsupp.mapRange d d.map_zero f.toFinsupp.coeff⟩⟩
  map_zero' := by
    refine Polynomial.ext (fun _ => ?_)
    exact d.map_zero
  map_add' f g := by
    refine Polynomial.ext (fun _ => ?_)
    exact d.map_add _ _

theorem coeff_polyMap
    (d : B →+ B) (f : B[X]) (i : ℕ) :
    (polyMap d f).coeff i = d (f.coeff i) := rfl

theorem polyMap_mul (d : B →+ B)
    (leib : ∀ s t, d (s * t) = s * d t + t * d s)
    (f g : B[X]) :
    polyMap d (f * g) = f * polyMap d g + g * polyMap d f := by
  refine Polynomial.ext (fun i => ?_)
  rw [mul_comm g (polyMap d f)]
  simp only [coeff_add, coeff_polyMap, coeff_mul, map_sum, leib]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  ring

theorem polyMap_C (d : B →+ B) (s : B) :
    polyMap d (C s) = C (d s) := by
  refine Polynomial.ext (fun i => ?_)
  simp only [coeff_polyMap, coeff_C]
  split_ifs <;> simp

theorem polyMap_X (d : B →+ B) (hone : d 1 = 0) :
    polyMap d X = 0 := by
  refine Polynomial.ext (fun i => ?_)
  simp only [coeff_polyMap, coeff_X, coeff_zero]
  split_ifs <;> simp [hone]

/-- The connection on `B[v]` that extends `∇_B` and sends `v` to `h`. -/
noncomputable def polyDeriv
    (d : B →+ B) (w : B[X]) : B[X] →+ B[X] :=
  polyMap d +
    (AddMonoidHom.mulLeft w).comp derivative.toAddMonoidHom

theorem polyDeriv_apply
    (d : B →+ B) (w f : B[X]) :
    polyDeriv d w f = polyMap d f + w * derivative f := rfl

theorem polyDeriv_mul (d : B →+ B)
    (leib : ∀ s t, d (s * t) = s * d t + t * d s)
    (w f g : B[X]) :
    polyDeriv d w (f * g) =
      f * polyDeriv d w g + g * polyDeriv d w f := by
  simp only [polyDeriv_apply, polyMap_mul d leib, derivative_mul]
  ring

theorem polyDeriv_C
    (d : B →+ B) (w : B[X]) (s : B) :
    polyDeriv d w (C s) = C (d s) := by
  rw [polyDeriv_apply, polyMap_C, derivative_C, mul_zero, add_zero]

theorem polyDeriv_X
    (d : B →+ B) (hone : d 1 = 0) (w : B[X]) :
    polyDeriv d w X = w := by
  rw [polyDeriv_apply, polyMap_X d hone, derivative_X, mul_one, zero_add]

/-- To check that a ring map out of `B[v]` is horizontal, it is enough to check it on the
constants `C b` and on the variable `v`. -/
theorem map_polyDeriv (d : B →+ B)
    (leib : ∀ s t, d (s * t) = s * d t + t * d s)
    (hone : d 1 = 0) (w : B[X])
    (R : DAlgCat c) (g : B[X] →+* R.ring)
    (onC : ∀ s, g (C (d s)) = R.deriv (g (C s)))
    (onX : g w = R.deriv (g X)) (f : B[X]) :
    g (polyDeriv d w f) = R.deriv (g f) := by
  induction f using Polynomial.induction_on with
  | C s =>
    rw [polyDeriv_C]
    exact onC s
  | add u v hu hv =>
    rw [map_add, map_add, hu, hv]
    rw [map_add, map_add]
  | monomial i s ih =>
    rw [pow_succ, ← mul_assoc]
    rw [polyDeriv_mul d leib, polyDeriv_X d hone, map_add,
      map_mul g (C s * X ^ i) w, map_mul g X, ih, onX]
    rw [map_mul g (C s * X ^ i) X, R.deriv_mul]

/-- The polynomial `f v − 1`, whose vanishing makes `v` an inverse of `f`. -/
noncomputable abbrev gen (s : B) : B[X] :=
  C s * X - 1

theorem polyDeriv_gen (d : B →+ B)
    (leib : ∀ s t, d (s * t) = s * d t + t * d s)
    (hone : d 1 = 0) (s : B) :
    polyDeriv d (-(X ^ 2 * C (d s))) (gen s) =
      -(X * C (d s)) * gen s := by
  have constOne : polyDeriv d (-(X ^ 2 * C (d s))) (1 : B[X]) = 0 := by
    rw [← C_1, polyDeriv_C, hone, C_0]
  rw [gen, map_sub, constOne, polyDeriv_mul d leib,
    polyDeriv_X d hone, polyDeriv_C]
  ring

theorem polyDeriv_mem_span (d : B →+ B)
    (leib : ∀ s t, d (s * t) = s * d t + t * d s)
    (hone : d 1 = 0) (s : B) :
    ∀ q ∈ Ideal.span {gen s},
      polyDeriv d (-(X ^ 2 * C (d s))) q ∈ Ideal.span {gen s} := by
  intro q hq
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hq
  refine Ideal.mem_span_singleton'.2
    ⟨r * -(X * C (d s)) + polyDeriv d (-(X ^ 2 * C (d s))) r, ?_⟩
  rw [polyDeriv_mul d leib, polyDeriv_gen d leib hone]
  ring

/-- A connection `d` on `A` that preserves the ideal `J` descends to `A ⧸ J`. -/
def quotDeriv
    {A : Type u} [CommRing A]
    (d : A →+ A) (J : Ideal A)
    (stable : ∀ s ∈ J, d s ∈ J) :
    A ⧸ J →+ A ⧸ J where
  toFun q := Quotient.liftOn' q (fun s => Ideal.Quotient.mk J (d s)) fun s t hst => by
    refine Ideal.Quotient.eq.2 ?_
    rw [← map_sub]
    exact stable _ ((Submodule.quotientRel_def _).1 hst)
  map_zero' := by
    change Ideal.Quotient.mk J (d 0) = 0; simp only [map_zero]
  map_add' q r := by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective r
    change Ideal.Quotient.mk J (d (s + t)) =
      Ideal.Quotient.mk J (d s) + Ideal.Quotient.mk J (d t)
    rw [map_add, map_add]

theorem quotDeriv_mk (d : B →+ B) (J : Ideal B)
    (stable : ∀ s ∈ J, d s ∈ J) (s : B) :
    quotDeriv d J stable (Ideal.Quotient.mk J s) =
      Ideal.Quotient.mk J (d s) := rfl

end Invert

/-- The localization `R[s⁻¹]`, presented as `R[v]/(s v − 1)`; its connection is determined by
`∇v = −v² ∇s`. -/
noncomputable def invert
    (R : DAlgCat c) (s : R.ring) : DAlgCat c where
  ring :=
    CommRingCat.of (AdjoinRoot (gen s))
  structureMap :=
    (AdjoinRoot.of _).comp R.structureMap
  deriv :=
    quotDeriv
      (polyDeriv R.deriv
        (-(Polynomial.X ^ 2 * Polynomial.C (R.deriv s))))
      (Ideal.span {gen s})
      (polyDeriv_mem_span R.deriv R.deriv_mul (deriv_one R) s)
  deriv_mul y z := by
    induction y using AdjoinRoot.induction_on with | ih u => ?_
    induction z using AdjoinRoot.induction_on with | ih v => ?_
    change Ideal.Quotient.mk _
        (polyDeriv _ _ (u * v)) =
      Ideal.Quotient.mk _ u *
          Ideal.Quotient.mk _ (polyDeriv _ _ v) +
        Ideal.Quotient.mk _ v *
          Ideal.Quotient.mk _ (polyDeriv _ _ u)
    rw [polyDeriv_mul R.deriv R.deriv_mul,
      map_add, map_mul, map_mul]
    rfl
  deriv_structureMap t := by
    change Ideal.Quotient.mk _ (polyDeriv _ _ (Polynomial.C (R.structureMap t))) =
      Ideal.Quotient.mk _ (Polynomial.C (R.structureMap (c.deriv t)))
    rw [polyDeriv_C]
    rw [R.deriv_structureMap]

/-- The horizontal localization map `R → R[s⁻¹]`, that is, restriction to the locus where `s` is
invertible. -/
noncomputable def toInvert
    (R : DAlgCat c) (s : R.ring) :
    R ⟶ invert R s where
  toRingHom := AdjoinRoot.of _
  comp_structureMap := rfl
  map_deriv t := by
    change Ideal.Quotient.mk _ (Polynomial.C (R.deriv t)) =
      Ideal.Quotient.mk _ (polyDeriv _ _ (Polynomial.C t))
    rw [polyDeriv_C]

theorem of_mul_root
    (R : DAlgCat c) (s : R.ring) :
    AdjoinRoot.of (gen s) s *
      AdjoinRoot.root (gen s) = 1 := by
  have vanish := AdjoinRoot.mk_self (f := gen s)
  rw [gen, map_sub, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_one] at vanish
  exact sub_eq_zero.1 vanish

theorem isUnit_toInvert
    (R : DAlgCat c) (s : R.ring) :
    IsUnit ((toInvert R s).toRingHom s) :=
  isUnit_iff_exists_inv.2 ⟨AdjoinRoot.root (gen s), of_mul_root R s⟩

theorem eval₂_gen
    {R S : DAlgCat c} {f : R.ring} (g : R ⟶ S)
    (w : S.ring) (hw : g.toRingHom f * w = 1) :
    Polynomial.eval₂ g.toRingHom w (gen f) = 0 := by
  rw [gen, Polynomial.eval₂_sub, Polynomial.eval₂_one]
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
  exact sub_eq_zero.2 hw

/-- Given `w` with `g(f) w = 1`, the extension of `g` to `R[f⁻¹]` that sends `v` to `w`. -/
noncomputable def invertLift
    {R S : DAlgCat c} {f : R.ring} (g : R ⟶ S)
    (w : S.ring) (hw : g.toRingHom f * w = 1) :
    invert R f ⟶ S where
  toRingHom :=
    AdjoinRoot.lift g.toRingHom w (eval₂_gen g w hw)
  comp_structureMap := RingHom.ext fun s => by
    change AdjoinRoot.lift g.toRingHom w (eval₂_gen g w hw)
      (AdjoinRoot.of (gen f) (R.structureMap s)) = _
    rw [AdjoinRoot.lift_of]
    exact RingHom.congr_fun g.comp_structureMap s
  map_deriv y := by
    induction y using AdjoinRoot.induction_on with | ih p => ?_
    change AdjoinRoot.lift g.toRingHom w (eval₂_gen g w hw)
        (AdjoinRoot.mk (gen f) (polyDeriv _ _ p)) =
      S.deriv (AdjoinRoot.lift g.toRingHom w (eval₂_gen g w hw) (AdjoinRoot.mk (gen f) p))
    rw [AdjoinRoot.lift_mk]
    rw [AdjoinRoot.lift_mk]
    refine map_polyDeriv R.deriv R.deriv_mul (deriv_one R)
      _ S (Polynomial.eval₂RingHom g.toRingHom w) (fun s => ?_) ?_ p
    · rw [Polynomial.coe_eval₂RingHom]
      rw [Polynomial.eval₂_C, Polynomial.eval₂_C]
      exact g.map_deriv s
    · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      rw [deriv_of_mul_eq_one S hw, Polynomial.eval₂_neg]
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow]
      rw [Polynomial.eval₂_X, Polynomial.eval₂_C, g.map_deriv]
      ring

theorem toInvert_invertLift
    {R S : DAlgCat c} {f : R.ring} (g : R ⟶ S)
    (w : S.ring) (hw : g.toRingHom f * w = 1) :
    toInvert R f ≫ invertLift g w hw = g := by
  refine DAlgCat.Hom.ext (RingHom.ext fun s => ?_)
  exact AdjoinRoot.lift_of (eval₂_gen g w hw)

/-- A horizontal map `g : R → S` making `f` invertible factors through `R → R[f⁻¹]` in exactly
one way. -/
theorem invert_universal
    {R S : DAlgCat c} {f : R.ring} (g : R ⟶ S)
    (hunit : IsUnit (g.toRingHom f)) :
    ∃! k : invert R f ⟶ S, toInvert R f ≫ k = g := by
  obtain ⟨w, hw⟩ := hunit.exists_right_inv
  refine ⟨invertLift g w hw, toInvert_invertLift g w hw, fun l hl => ?_⟩
  have onBase : l.toRingHom (AdjoinRoot.of (gen f) f) = g.toRingHom f := by
    rw [← hl]; rfl
  have onRoot : l.toRingHom (AdjoinRoot.root (gen f)) = w := by
    have inverse :
        l.toRingHom (AdjoinRoot.of (gen f) f) * l.toRingHom (AdjoinRoot.root (gen f)) = 1 :=
      (map_mul l.toRingHom _ _).symm.trans
        ((congrArg l.toRingHom (of_mul_root R f)).trans (map_one l.toRingHom))
    rw [onBase] at inverse
    exact hunit.mul_left_cancel (inverse.trans hw.symm)
  refine DAlgCat.Hom.ext (Ideal.Quotient.ringHom_ext (Polynomial.ringHom_ext (fun s => ?_) ?_))
  · change l.toRingHom (AdjoinRoot.of (gen f) s) =
      AdjoinRoot.lift g.toRingHom w (eval₂_gen g w hw) (AdjoinRoot.of (gen f) s)
    rw [AdjoinRoot.lift_of, ← hl]
    rfl
  · change l.toRingHom (AdjoinRoot.root (gen f)) =
      AdjoinRoot.lift g.toRingHom w
        (eval₂_gen g w hw) (AdjoinRoot.root (gen f))
    rw [AdjoinRoot.lift_root, onRoot]

theorem isUnit_of_map_span
    {Q : Type u} [CommRing Q] {P : Type u} [CommRing P]
    (g : P →+* Q) (s : P)
    (htop : Ideal.map g (Ideal.span {s}) = ⊤) :
    IsUnit (g s) := by
  rw [Ideal.map_span, Set.image_singleton] at htop
  exact Ideal.span_singleton_eq_top.1 htop

theorem map_span_eq_top
    {Q : Type u} [CommRing Q] {P : Type u} [CommRing P]
    (g : P →+* Q) (s : P) (hunit : IsUnit (g s)) :
    Ideal.map g (Ideal.span {s}) = ⊤ := by
  rw [Ideal.map_span, Set.image_singleton]
  exact Ideal.span_singleton_eq_top.2 hunit

/-- The extension of `g` to `R[f⁻¹]` when `g(f)` is known to be a unit, with `v` sent to its
inverse. -/
noncomputable def invertLift'
    {R S : DAlgCat c} {f : R.ring} (g : R ⟶ S)
    (hunit : IsUnit (g.toRingHom f)) :
    invert R f ⟶ S :=
  invertLift g ↑hunit.unit⁻¹
    hunit.mul_val_inv

theorem map_top_of_pow_le
    {P P' Q : Type u} [CommRing P] [CommRing P'] [CommRing Q]
    (g : P →+* P') (k : P' →+* Q)
    {I : Ideal P} {J : Ideal P'} (n : ℕ)
    (hpow : J ^ n ≤ I.map g) (htop : J.map k = ⊤) :
    I.map (k.comp g) = ⊤ := by
  rw [← Ideal.map_map]
  refine top_le_iff.1 ?_
  calc (⊤ : Ideal Q) = (J ^ n).map k := by rw [Ideal.map_pow, htop, Ideal.top_pow]
    _ ≤ (I.map g).map k := Ideal.map_mono hpow

end Generic

open Polynomial

/-- The affine line `X = 𝔸¹ = Spec ℚ[t]` with its standard étale coordinate `t` and the vector
field `d/dt`. -/
noncomputable def ddtQ :
    CurveCoordinate ℚ ℚ[X] where
  coord := X
  deriv := derivative'
  deriv_coord := by simp
  eq_smul_deriv D :=
    derivation_ext (by simp)

section Line

variable {R : Type}
  [CommRing R] [Algebra ℚ R]

/-- The function `t ⊗ 1 − 1 ⊗ r` on `X_R`, which cuts out the graph of the point `t = r`. -/
noncomputable def sR (r : R) :
    ℚ[X] ⊗[ℚ] R :=
  X ⊗ₜ 1 - 1 ⊗ₜ r

/-- The change of coordinate `ℚ[t] ⊗ R → R[s]` centred at `r`: it sends `t` to `s + r`. -/
noncomputable def χ (r : R) :
    ℚ[X] ⊗[ℚ] R →+* R[X] :=
  (Algebra.TensorProduct.productMap
    (aeval (X + C r))
    (IsScalarTower.toAlgHom ℚ R R[X])).toRingHom

/-- The map `R[s] → ℚ[t] ⊗ R` inverse to `χ r`; it sends `s` to `t ⊗ 1 − 1 ⊗ r`. -/
noncomputable def χinv (r : R) :
    R[X] →+* ℚ[X] ⊗[ℚ] R :=
  eval₂RingHom
    Algebra.TensorProduct.includeRight.toRingHom
    (sR r)

theorem χ_tmul (r : R) (f : ℚ[X]) (s : R) :
    χ r (f ⊗ₜ s) =
      aeval (X + C r) f * C s := by
  simp [Algebra.TensorProduct.productMap_apply_tmul, χ]

theorem χ_sR (r : R) :
    χ r (sR r) = X := by
  rw [sR, map_sub]
  rw [χ_tmul, χ_tmul, aeval_X]
  rw [map_one, map_one, one_mul, mul_one]
  exact add_sub_cancel_right _ _

theorem χinv_aeval (r : R) (f : ℚ[X]) :
    χinv r (aeval (X + C r) f) =
      f ⊗ₜ 1 := by
  have agree : (χinv r).comp
      (aeval (X + C r) : ℚ[X] →ₐ[ℚ] R[X]).toRingHom
        = Algebra.TensorProduct.includeLeftRingHom := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · exact RingHom.congr_fun
        (Subsingleton.elim
          (((χinv r).comp _).comp C)
          (Algebra.TensorProduct.includeLeftRingHom.comp C)) q
    · simp [χinv, sR]
  exact RingHom.congr_fun agree f

theorem χinv_χ (r : R) (t : ℚ[X] ⊗[ℚ] R) :
    χinv r (χ r t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul f s =>
    rw [χ_tmul, map_mul, χinv_aeval]
    simp [Algebra.TensorProduct.tmul_mul_tmul, χinv]
  | add u v hu hv => rw [map_add, map_add, hu, hv]

theorem χ_χinv (r : R) (f : R[X]) :
    χ r (χinv r f) = f := by
  have agree : (χ r).comp (χinv r) = RingHom.id _ := by
    refine Polynomial.ringHom_ext (fun s => ?_) ?_
    · simp [χinv, χ_tmul]
    · simp [χinv, χ_sR]
  exact RingHom.congr_fun agree f

theorem mem_span_pow_iff (r : R) (n : ℕ)
    (t : ℚ[X] ⊗[ℚ] R) :
    t ∈ Ideal.span {sR r ^ n} ↔
      X ^ n ∣ χ r t := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨χ r u, by rw [map_mul, map_pow, χ_sR]⟩
  · rintro ⟨f, hf⟩
    refine ⟨χinv r f, ?_⟩
    rw [← χinv_χ r t, hf, map_mul, map_pow]
    simp [χinv]

theorem graphIdeal_eq (pt : ℚ[X] →ₐ[ℚ] R) :
    graphIdeal pt =
      Ideal.span {sR (pt X)} := by
  have factor : (Algebra.TensorProduct.productMap pt (AlgHom.id ℚ R)).toRingHom =
      (evalRingHom 0).comp (χ (pt X)) := by
    refine RingHom.ext fun t => ?_
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | tmul f s =>
      have onLeft :
          (evalRingHom (0 : R)).comp
              (aeval (X + C (pt X)) : ℚ[X] →ₐ[ℚ] R[X]).toRingHom =
            pt.toRingHom := by
        refine Polynomial.ringHom_ext (fun q => ?_) ?_
        · exact RingHom.congr_fun
            (Subsingleton.elim
              (((evalRingHom 0).comp _).comp C)
              (pt.toRingHom.comp C)) q
        · simp
      rw [RingHom.comp_apply, χ_tmul]
      rw [map_mul, ← RingHom.comp_apply (evalRingHom 0)]
      have atf := RingHom.congr_fun onLeft f
      simp only [RingHom.coe_comp, RingHom.coe_coe,
        AlgHom.toRingHom_eq_coe, Function.comp_apply] at atf
      simp [atf, Algebra.TensorProduct.productMap_apply_tmul]
  ext t
  have mem := mem_span_pow_iff (pt X) 1 t
  rw [pow_one, pow_one] at mem
  have att := RingHom.congr_fun factor t
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at att
  rw [graphIdeal, RingHom.mem_ker]
  rw [att, RingHom.comp_apply, ← RingHom.mem_ker, ker_evalRingHom, C_0, sub_zero,
    Ideal.mem_span_singleton, mem]

/-- The equation `f_x = ∏_{a ∈ x} (t ⊗ 1 − 1 ⊗ a(t))` of the union of the graphs of the points
in `x`. -/
noncomputable def fx
    (pts : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    ℚ[X] ⊗[ℚ] R :=
  ∏ pt ∈ pts.2.1.toFinset, sR (pt X)

theorem ranIdeal_eq
    (pts : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    ranIdeal pts = Ideal.span {fx pts} := by
  rw [ranIdeal, fx]
  rw [← Ideal.prod_span_singleton]
  refine Finset.prod_congr rfl ?_
  intro pt _
  exact graphIdeal_eq pt

variable {R' : Type}
  [CommRing R'] [Algebra ℚ R']

/-- Base change along `h` on functions, `1 ⊗ h : ℚ[t] ⊗ R → ℚ[t] ⊗ R'`. This is the ring map
underlying `DAlgCat.curveMap h`. -/
noncomputable def cm (h : R →ₐ[ℚ] R') :
    ℚ[X] ⊗[ℚ] R →+* ℚ[X] ⊗[ℚ] R' :=
  (Algebra.TensorProduct.map
    (AlgHom.id ℚ ℚ[X]) h).toRingHom

theorem curveMap_sR (h : R →ₐ[ℚ] R') (r : R) :
    cm h (sR r) = sR (h r) := by
  simp [cm, sR]

theorem curveMap_fx (h : R →ₐ[ℚ] R')
    (pts : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    cm h (fx pts) =
      ∏ pt ∈ pts.2.1.toFinset, sR ((h.comp pt) X) := by
  rw [fx, map_prod (cm h)]
  refine Finset.prod_congr rfl ?_
  intro pt _
  exact curveMap_sR h _

theorem fx_ranMap (h : R →ₐ[ℚ] R')
    (pts : RanPoints (ℚ[X] →ₐ[ℚ] R))
    [DecidableEq (ℚ[X] →ₐ[ℚ] R')] :
    fx (ranMap h pts) =
      ∏ qt ∈ pts.2.1.toFinset.image (fun pt => h.comp pt),
        sR (qt X) := by
  rw [fx]
  congr 1
  refine Set.Finite.toFinset_image _ _ _

theorem map_ranIdeal_le (h : R →ₐ[ℚ] R')
    (pts : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    (ranIdeal pts).map (cm h) ≤
      ranIdeal (ranMap h pts) := by
  classical
  rw [ranIdeal_eq, ranIdeal_eq]
  rw [Ideal.map_span, Set.image_singleton]
  rw [Ideal.span_singleton_le_span_singleton, curveMap_fx]
  rw [fx_ranMap]
  rw [Finset.prod_comp (s := pts.2.1.toFinset)
    (fun qt : ℚ[X] →ₐ[ℚ] R' => sR (qt X))
    (fun pt => h.comp pt)]
  refine Finset.prod_dvd_prod_of_dvd _ _ ?_
  intro qt hqt
  obtain ⟨pt, hpt, rfl⟩ := Finset.mem_image.1 hqt
  refine dvd_pow_self _ (Finset.card_ne_zero.2 ?_)
  exact ⟨pt, Finset.mem_filter.2 ⟨hpt, rfl⟩⟩

theorem ranIdeal_pow_le (h : R →ₐ[ℚ] R')
    (pts : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    ranIdeal (ranMap h pts) ^ pts.2.1.toFinset.card ≤
      (ranIdeal pts).map (cm h) := by
  classical
  rw [ranIdeal_eq, ranIdeal_eq]
  rw [Ideal.map_span, Set.image_singleton]
  rw [Ideal.span_singleton_pow]
  rw [Ideal.span_singleton_le_span_singleton, curveMap_fx]
  rw [fx_ranMap]
  rw [Finset.prod_comp (s := pts.2.1.toFinset)
    (fun qt : ℚ[X] →ₐ[ℚ] R' => sR (qt X))
    (fun pt => h.comp pt)]
  rw [← Finset.prod_pow]
  refine Finset.prod_dvd_prod_of_dvd _ _ ?_
  intro qt _
  refine pow_dvd_pow _ ?_
  exact Finset.card_filter_le _ _

theorem map_ranIdeal_le' (h : R →ₐ[ℚ] R')
    (pts : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    (ranIdeal pts).map
        (DAlgCat.curveMap (c := ddtQ) h).toRingHom ≤
      ranIdeal (ranMap h pts) :=
  map_ranIdeal_le h pts

theorem ranIdeal_pow_le' (h : R →ₐ[ℚ] R')
    (pts : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    ranIdeal (ranMap h pts) ^ pts.2.1.toFinset.card ≤
      (ranIdeal pts).map
        (DAlgCat.curveMap (c := ddtQ) h).toRingHom :=
  ranIdeal_pow_le h pts

theorem isUnit_of_map
    {P Q : Type u} [CommRing P] [CommRing Q]
    (g : P →+* Q) {I : Ideal P} {f : P}
    (hspan : I = Ideal.span {f}) (htop : I.map g = ⊤) :
    IsUnit (g f) := by
  rw [hspan] at htop
  exact isUnit_of_map_span g f htop

theorem map_eq_top
    {P Q : Type u} [CommRing P] [CommRing Q]
    (g : P →+* Q) {I : Ideal P} {f : P}
    (hspan : I = Ideal.span {f}) (hunit : IsUnit (g f)) :
    I.map g = ⊤ := by
  rw [hspan]
  exact map_span_eq_top g f hunit

/-- The equation `f_x` regarded as an element of the ring `O(X_R)` of `DAlgCat.curve`. -/
noncomputable def fxC
    (pts : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    (DAlgCat.curve ddtQ R).ring :=
  fx pts

theorem ranIdeal_eqC
    (pts : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    (ranIdeal pts : Ideal (DAlgCat.curve ddtQ R).ring) =
      Ideal.span {fxC pts} :=
  ranIdeal_eq pts

variable (R) in
/-- Functions on the formal disk `D_x`, i.e. `ℚ[t] ⊗ R` completed along `I_x`. -/
noncomputable def diskL
    (pts : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    DAlgCat ddtQ :=
  completion
    (DAlgCat.curve ddtQ R)
    (ranIdeal pts)

variable (R) in
/-- Pullback of functions from `X_R` to the disk `D_x`. -/
noncomputable def diskRes
    (pts : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    DAlgCat.curve ddtQ R ⟶ diskL R pts :=
  toCompletion _ _

variable (R) in
/-- Functions on the punctured disk `D_x − x`, obtained from `O(D_x)` by inverting `f_x`. -/
noncomputable def puncturedL
    (pts : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    DAlgCat ddtQ :=
  invert (diskL R pts)
    ((diskRes R pts).toRingHom (fxC pts))

variable (R) in
/-- Pullback of functions from `D_x` to `D_x − x`. -/
noncomputable def punc
    (pts : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    diskL R pts ⟶ puncturedL R pts :=
  toInvert _ _

variable (R) in
/-- Functions on the complement `X_R − x`, obtained from `ℚ[t] ⊗ R` by inverting `f_x`. -/
noncomputable def complementL
    (pts : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    DAlgCat ddtQ :=
  invert
    (DAlgCat.curve ddtQ R)
    (fxC pts)

variable (R) in
/-- Pullback of functions from `X_R` to `X_R − x`. -/
noncomputable def compRes
    (pts : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    DAlgCat.curve ddtQ R ⟶ complementL R pts :=
  toInvert _ _

/-- The map `O(D_x) → O(D_{g x})` induced by a change of base `g`. -/
noncomputable def diskMapL (h : R →ₐ[ℚ] R')
    (pts : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    diskL R pts ⟶ diskL R' (ranMap h pts) :=
  completionMap
    (DAlgCat.curveMap h)
    (map_ranIdeal_le' h pts)

theorem diskRes_diskMapL (h : R →ₐ[ℚ] R')
    (pts : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    diskRes R pts ≫ diskMapL h pts =
      DAlgCat.curveMap h ≫ diskRes R' (ranMap h pts) := by
  exact toCompletion_completionMap _ _

theorem isUnit_punc
    (pts : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    IsUnit
      ((diskRes R pts ≫ punc R pts).toRingHom (fxC pts)) := by
  have hinv : IsUnit
      ((punc R pts).toRingHom ((diskRes R pts).toRingHom (fxC pts))) :=
    isUnit_toInvert _ _
  rw [DAlgCat.comp_toRingHom]
  rw [RingHom.comp_apply]
  exact hinv

theorem isUnit_compRes
    (pts : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    IsUnit ((compRes R pts).toRingHom (fxC pts)) := by
  exact isUnit_toInvert _ _

theorem isUnit_diskMap (h : R →ₐ[ℚ] R')
    (pts : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    IsUnit
      ((diskRes R pts ≫ diskMapL h pts ≫
        punc R' (ranMap h pts)).toRingHom (fxC pts)) := by
  have reroute :
      diskRes R pts ≫ diskMapL h pts ≫ punc R' (ranMap h pts) =
        DAlgCat.curveMap (c := ddtQ) h ≫
          diskRes R' (ranMap h pts) ≫ punc R' (ranMap h pts) := by
    rw [← Category.assoc]
    rw [diskRes_diskMapL, Category.assoc]
  rw [reroute]
  refine isUnit_of_map _ (ranIdeal_eqC pts) ?_
  refine map_top_of_pow_le _ _ _ (ranIdeal_pow_le' h pts) ?_
  exact map_eq_top _ (ranIdeal_eqC _) (isUnit_punc _)

theorem isUnit_complementMap (h : R →ₐ[ℚ] R')
    (pts : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    IsUnit
      ((DAlgCat.curveMap h ≫
        compRes R' (ranMap h pts)).toRingHom (fxC pts)) := by
  refine isUnit_of_map _ (ranIdeal_eqC pts) ?_
  refine map_top_of_pow_le _ _ _ (ranIdeal_pow_le' h pts) ?_
  exact map_eq_top _ (ranIdeal_eqC _) (isUnit_compRes _)

theorem fx_singleton
    (pt : ℚ[X] →ₐ[ℚ] R) :
    fx (RanPoints.singleton pt) = sR (pt X) := by
  rw [fx]
  simp [RanPoints.singleton]

/-- The ring map `χ` with source written as `O(X_R)`. -/
noncomputable def χc (r : R) :
    (DAlgCat.curve ddtQ R).ring →+* R[X] :=
  χ r

/-- The ring map `χinv` with target written as `O(X_R)`. -/
noncomputable def χcinv (r : R) :
    R[X] →+* (DAlgCat.curve ddtQ R).ring :=
  χinv r

/-- The equation `sR` of the graph, regarded as an element of `O(X_R)`. -/
noncomputable def sRc (r : R) :
    (DAlgCat.curve ddtQ R).ring :=
  sR r

theorem χc_χcinv (r : R) (f : R[X]) :
    χc r (χcinv r f) = f := by
  exact χ_χinv r f

section Single

variable (r : R)
  {I : Ideal (DAlgCat.curve ddtQ R).ring}
  (hspan : I = Ideal.span {sRc r})

include hspan in
theorem mem_pow_iff (k : ℕ)
    (u : (DAlgCat.curve ddtQ R).ring) :
    u ∈ I ^ k ↔ X ^ k ∣ χc r u := by
  subst hspan
  rw [Ideal.span_singleton_pow]
  exact mem_span_pow_iff r k u

/-- The underlying function of `O(D_x) → R⟦t⟧`: the `m`-th coefficient is read off, via `χ`,
from a lift modulo `I ^ (m + 1)`. -/
noncomputable def ΦFun
    (u : AdicCompletion I (DAlgCat.curve ddtQ R).ring) :
    PowerSeries R :=
  PowerSeries.mk fun j =>
    (χc r (lft I u (j + 1))).coeff j

include hspan in
theorem coeff_Φ
    {u : AdicCompletion I (DAlgCat.curve ddtQ R).ring}
    {n : ℕ} {b : (DAlgCat.curve ddtQ R).ring}
    (hu : AdicCompletion.evalₐ I n u =
      Ideal.Quotient.mk (I ^ n) b)
    {j : ℕ} (hj : j < n) :
    PowerSeries.coeff j (ΦFun r u) =
      PowerSeries.coeff j ((χc r b : R[X]) : PowerSeries R) := by
  have hdiff := evalₐ_mono I (show j + 1 ≤ n from hj) hu
  rw [evalₐ_lft, Ideal.Quotient.eq, mem_pow_iff r hspan, map_sub (χc r),
    Polynomial.X_pow_dvd_iff] at hdiff
  have hvanish := hdiff j (by omega)
  rw [Polynomial.coeff_sub] at hvanish
  rw [ΦFun, PowerSeries.coeff_mk]
  rw [Polynomial.coeff_coe]
  exact sub_eq_zero.1 hvanish

omit [Algebra ℚ R] in
theorem coeff_mul_congr
    {F F' G G' : PowerSeries R} {k : ℕ}
    (hF : ∀ i ≤ k,
      PowerSeries.coeff i F = PowerSeries.coeff i F')
    (hG : ∀ i ≤ k,
      PowerSeries.coeff i G = PowerSeries.coeff i G') :
    PowerSeries.coeff k (F * G) =
      PowerSeries.coeff k (F' * G') := by
  simp only [PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl ?_
  intro ij hij
  have htotal : ij.1 + ij.2 = k :=
    Finset.HasAntidiagonal.mem_antidiagonal.1 hij
  rw [hF ij.1 (by omega), hG ij.2 (by omega)]

/-- `ΦFun` is multiplicative and additive, so it gives a ring map `O(D_x) → R⟦t⟧`. -/
noncomputable def ΦR :
    AdicCompletion I (DAlgCat.curve ddtQ R).ring →+*
      PowerSeries R where
  toFun := ΦFun r
  map_one' := by
    refine PowerSeries.ext fun j => ?_
    rw [coeff_Φ r hspan (n := j + 1)
      (b := (1 : (DAlgCat.curve ddtQ R).ring))
      (by rw [map_one, map_one]) (by omega)]
    rw [map_one (χc r), Polynomial.coe_one]
  map_mul' u v := by
    refine PowerSeries.ext fun j => ?_
    rw [coeff_Φ r hspan (n := j + 1)
      (b := lft I u (j + 1) * lft I v (j + 1))
      (by rw [map_mul, map_mul, evalₐ_lft I u, evalₐ_lft I v])
      (by omega)]
    rw [map_mul (χc r), Polynomial.coe_mul]
    refine Eq.symm (coeff_mul_congr (fun i hi => ?_) fun i hi => ?_)
    · exact coeff_Φ r hspan (evalₐ_lft I u (j + 1)) (by omega)
    · exact coeff_Φ r hspan (evalₐ_lft I v (j + 1)) (by omega)
  map_zero' := by
    refine PowerSeries.ext fun j => ?_
    rw [coeff_Φ r hspan (n := j + 1)
      (b := (0 : (DAlgCat.curve ddtQ R).ring))
      (by rw [map_zero, map_zero]) (by omega)]
    rw [map_zero (χc r), Polynomial.coe_zero]
  map_add' u v := by
    refine PowerSeries.ext fun j => ?_
    rw [coeff_Φ r hspan (n := j + 1)
      (b := lft I u (j + 1) + lft I v (j + 1))
      (by rw [map_add, map_add, evalₐ_lft I u, evalₐ_lft I v])
      (by omega)]
    rw [map_add (χc r), Polynomial.coe_add, map_add, map_add]
    rw [coeff_Φ r hspan (evalₐ_lft I u (j + 1)) (by omega),
      coeff_Φ r hspan (evalₐ_lft I v (j + 1)) (by omega)]

theorem ΦR_apply
    (u : AdicCompletion I (DAlgCat.curve ddtQ R).ring) :
    ΦR r hspan u = ΦFun r u :=
  rfl

theorem ΦR_algebraMap
    (u : (DAlgCat.curve ddtQ R).ring) :
    ΦR r hspan (algebraMap _ _ u) =
      ((χc r u : R[X]) : PowerSeries R) := by
  refine PowerSeries.ext fun j => ?_
  exact coeff_Φ r hspan (evalₐ_algebraMap I (j + 1) u) (by omega)

theorem ΦR_injective :
    Function.Injective (ΦR r hspan) := by
  intro u v huv
  rw [ΦR_apply, ΦR_apply] at huv
  refine AdicCompletion.ext_evalₐ fun k => ?_
  rw [evalₐ_lft, evalₐ_lft, Ideal.Quotient.eq, mem_pow_iff r hspan, map_sub (χc r),
    Polynomial.X_pow_dvd_iff]
  intro i hi
  have hu := coeff_Φ r hspan (evalₐ_lft I u k) hi
  have hv := coeff_Φ r hspan (evalₐ_lft I v k) hi
  rw [Polynomial.coeff_coe] at hu hv
  rw [Polynomial.coeff_sub, ← hu, ← hv, huv, sub_self]

theorem ΦR_surjective :
    Function.Surjective (ΦR r hspan) := by
  intro F
  have hcauchy : ∀ i j, i ≤ j →
      χcinv r (PowerSeries.trunc j F) - χcinv r (PowerSeries.trunc i F) ∈ I ^ i := by
    intro i j hij
    rw [mem_pow_iff r hspan, Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [map_sub (χc r), χc_χcinv, χc_χcinv, Polynomial.coeff_sub]
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
    rw [if_pos (lt_of_lt_of_le hd hij), if_pos hd, sub_self]
  refine ⟨ofSeq I (fun j => χcinv r (PowerSeries.trunc j F)) hcauchy, ?_⟩
  refine PowerSeries.ext fun k => ?_
  rw [ΦR_apply, coeff_Φ r hspan (evalₐ_ofSeq I _ hcauchy (k + 1)) (by omega)]
  rw [χc_χcinv, Polynomial.coeff_coe]
  rw [PowerSeries.coeff_trunc, if_pos (Nat.lt_add_one k)]

theorem ΦR_sRc :
    ΦR r hspan (algebraMap _ _ (sRc r)) =
      PowerSeries.X := by
  have toX : χc r (sRc r) = X := χ_sR r
  refine (ΦR_algebraMap r hspan (sRc r)).trans ?_
  rw [toX, Polynomial.coe_X]

theorem ΦR_tmul (f : ℚ[X]) :
    ΦR r hspan
        (algebraMap (DAlgCat.curve ddtQ R).ring _
          (f ⊗ₜ[ℚ] (1 : R))) =
      ((aeval (X + C r) f : R[X]) : PowerSeries R) := by
  have shifted : χ r (f ⊗ₜ[ℚ] (1 : R)) = aeval (X + C r) f := by
    rw [χ_tmul, C_1, mul_one]
  refine (ΦR_algebraMap r hspan _).trans ?_
  exact congrArg (fun g : R[X] => (g : PowerSeries R)) shifted

end Single

theorem derivative_aeval_shift
    (r : R) (f : ℚ[X]) :
    derivative (aeval (X + C r) f) =
      aeval (X + C r) (derivative f) := by
  have expand : ∀ g : ℚ[X],
      aeval (X + C r) g = (g.map (algebraMap ℚ R)).comp (X + C r) := by
    intro g
    rw [comp, eval₂_map, aeval_def]
    rfl
  have hshift : derivative (X + C r : R[X]) = 1 := by
    rw [derivative_add, derivative_X, derivative_C, add_zero]
  rw [expand f, expand (derivative f)]
  rw [derivative_comp, hshift, one_mul, derivative_map]

theorem χ_deriv (r : R)
    (u : (DAlgCat.curve ddtQ R).ring) :
    χc r ((DAlgCat.curve ddtQ R).deriv u) =
      derivative (χc r u) := by
  have onTensors : ∀ t : ℚ[X] ⊗[ℚ] R,
      χ r (ddtQ.deriv.toLinearMap.rTensor R t) = derivative (χ r t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul f s =>
      rw [LinearMap.rTensor_tmul, χ_tmul, χ_tmul]
      rw [derivative_mul, derivative_C, mul_zero, add_zero]
      rw [derivative_aeval_shift]
      rfl
    | add v w hv hw => rw [map_add, map_add, map_add, derivative_add, hv, hw]
  exact onTensors u

theorem ΦR_cDeriv (r : R)
    {I : Ideal (DAlgCat.curve ddtQ R).ring}
    (hspan : I = Ideal.span {sRc r})
    (u : AdicCompletion I (DAlgCat.curve ddtQ R).ring)
    (j : ℕ) :
    PowerSeries.coeff j
        (ΦR r hspan
          (cDeriv I (DAlgCat.curve ddtQ R).deriv
            (DAlgCat.curve ddtQ R).deriv_mul u)) =
      PowerSeries.coeff (j + 1) (ΦR r hspan u) *
        (j + 1) := by
  rw [ΦR_apply, ΦR_apply]
  rw [coeff_Φ r hspan (n := j + 1)
    (evalₐ_cDeriv I _ _ (evalₐ_lft I u (j + 1 + 1))) (by omega)]
  rw [coeff_Φ r hspan (evalₐ_lft I u (j + 1 + 1)) (by omega)]
  rw [Polynomial.coeff_coe, Polynomial.coeff_coe]
  rw [χ_deriv, Polynomial.coeff_derivative]

theorem taylor_X
    (fc : FormalCoordinate ddtQ R) :
    fc.taylor X =
      PowerSeries.C (fc.point X) + PowerSeries.X := by
  have succUnit : ∀ i : ℕ, IsUnit ((i : R) + 1) := by
    intro i
    have hi := (algebraMap ℚ R).isUnit_map (isUnit_iff_ne_zero.2
      (Nat.cast_add_one_ne_zero i : ((i : ℚ) + 1) ≠ 0))
    simpa using hi
  have hone : ddtQ.deriv X = 1 := ddtQ.deriv_coord
  have hderiv := fc.taylor_deriv X
  rw [hone, map_one] at hderiv
  have hzeroth := RingHom.congr_fun fc.constantCoeff_taylor X
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hzeroth
  ext i
  rcases i with _ | j
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hzeroth]
    simp
  · have hcoef := congrArg (PowerSeries.coeff j) hderiv
    rw [PowerSeries.coeff_derivative] at hcoef
    rcases j with _ | k
    · simp at hcoef ⊢
      exact hcoef.symm
    · rw [PowerSeries.coeff_one, if_neg (Nat.add_one_ne_zero k)] at hcoef
      rw [map_add, PowerSeries.coeff_C, PowerSeries.coeff_X,
        if_neg (by omega), if_neg (by omega), zero_add (0 : R)]
      exact ((succUnit (k + 1)).mul_left_eq_zero).1 hcoef.symm

theorem coe_aeval_eq_taylor
    (fc : FormalCoordinate ddtQ R) (f : ℚ[X]) :
    ((aeval (X + C (fc.point X)) f : R[X]) : PowerSeries R) =
      fc.taylor f := by
  have agree :
      (Polynomial.coeToPowerSeries.ringHom (R := R)).comp
          (aeval (X + C (fc.point X)) : ℚ[X] →ₐ[ℚ] R[X]).toRingHom =
        (fc.taylor : ℚ[X] →+* PowerSeries R) := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · exact RingHom.congr_fun
        (Subsingleton.elim
          ((RingHom.comp (Polynomial.coeToPowerSeries.ringHom (R := R))
            (aeval (X + C (fc.point X)) : ℚ[X] →ₐ[ℚ] R[X]).toRingHom).comp C)
          ((fc.taylor : ℚ[X] →+* PowerSeries R).comp C)) q
    · rw [RingHom.coe_coe, taylor_X]
      simp [add_comm]
  exact RingHom.congr_fun agree f

section Point

variable
  (x₀ : FormalCoordinate ddtQ R)

theorem ranIdeal_singleton :
    (ranIdeal (RanPoints.singleton x₀.point) :
        Ideal (DAlgCat.curve ddtQ R).ring) =
      Ideal.span
        {sRc (x₀.point X)} := by
  have viaFx : ranIdeal (RanPoints.singleton x₀.point) =
      Ideal.span {sR (x₀.point X)} := by
    rw [ranIdeal_eq, fx_singleton]
  exact viaFx

/-- The comparison `O(D_{x₀}) → R⟦t⟧` respects the `D_X`-algebra structures. -/
noncomputable def diskComp :
    diskL R (RanPoints.singleton x₀.point) ⟶
      x₀.disk where
  toRingHom :=
    ΦR (x₀.point X) (ranIdeal_singleton x₀)
  comp_structureMap := by
    refine RingHom.ext fun f => ?_
    change ΦR (x₀.point X) (ranIdeal_singleton x₀)
      ((diskRes R (RanPoints.singleton x₀.point)).toRingHom
        (f ⊗ₜ[ℚ] (1 : R))) = x₀.taylor f
    exact (ΦR_tmul _ _ f).trans (coe_aeval_eq_taylor x₀ f)
  map_deriv u := by
    refine PowerSeries.ext fun j => ?_
    change PowerSeries.coeff j (ΦR _ (ranIdeal_singleton x₀) (cDeriv _ _ _ u)) =
      PowerSeries.coeff j (PowerSeries.derivative R (ΦR _ (ranIdeal_singleton x₀) u))
    rw [PowerSeries.coeff_derivative]
    exact ΦR_cDeriv _ _ u j

theorem diskComp_bijective :
    Function.Bijective (diskComp x₀).toRingHom := by
  constructor
  · exact ΦR_injective _ (ranIdeal_singleton x₀)
  · exact ΦR_surjective _ (ranIdeal_singleton x₀)

/-- For the one-point set `x = {x₀}`, the disk `D_x` has function ring `R⟦t⟧`. -/
noncomputable def diskSingletonIso :
    diskL R (RanPoints.singleton x₀.point) ≅
      x₀.disk :=
  isoOfBijective
    (diskComp x₀)
    (diskComp_bijective x₀)

omit [Algebra ℚ R] in
theorem derivative_ofPowerSeries
    (F : PowerSeries R) :
    LaurentSeries.derivative (V := R) R
        (HahnSeries.ofPowerSeries ℤ R F) =
      HahnSeries.ofPowerSeries ℤ R
        (PowerSeries.derivative R F) := by
  ext i
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  rw [Nat.cast_one, Ring.choose_one_right]
  split_ifs with hsucc hneg hneg
  · exact smul_zero _
  · exfalso
    omega
  · have hvanish : i + 1 = 0 := by omega
    rw [hvanish, zero_smul]
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hneg)
    have habs₁ : ((j : ℤ) + 1).natAbs = j + 1 := by omega
    have habs : (j : ℤ).natAbs = j := by omega
    rw [habs₁, habs, PowerSeries.coeff_derivative, zsmul_eq_mul]
    push_cast
    ring

/-- The inclusion `R⟦t⟧ → R⸨t⸩` as a morphism of `D_X`-algebras. -/
noncomputable def toLaurent :
    x₀.disk ⟶ x₀.puncturedDisk where
  toRingHom :=
    HahnSeries.ofPowerSeries ℤ R
  comp_structureMap := rfl
  map_deriv G := (derivative_ofPowerSeries G).symm

theorem diskComp_fx :
    (diskComp x₀).toRingHom
        ((diskRes R (RanPoints.singleton x₀.point)).toRingHom
          (fxC (RanPoints.singleton x₀.point))) =
      PowerSeries.X := by
  have atGen : fxC (RanPoints.singleton x₀.point) = sRc (x₀.point X) :=
    fx_singleton _
  have moved := congrArg (fun a => ΦR (x₀.point X) (ranIdeal_singleton x₀)
    ((diskRes R (RanPoints.singleton x₀.point)).toRingHom a)) atGen
  exact moved.trans (ΦR_sRc _ _)

omit [Algebra ℚ R] in
theorem isUnit_laurent_X :
    IsUnit
      (HahnSeries.ofPowerSeries ℤ R
        (PowerSeries.X : PowerSeries R)) :=
  IsLocalization.map_units R⸨X⸩
    (⟨PowerSeries.X, Submonoid.mem_powers _⟩ :
      Submonoid.powers
        (PowerSeries.X : PowerSeries R))

theorem isUnit_punctured_single :
    IsUnit
      ((diskComp x₀ ≫ toLaurent x₀).toRingHom
        ((diskRes R (RanPoints.singleton x₀.point)).toRingHom
          (fxC (RanPoints.singleton x₀.point)))) := by
  rw [DAlgCat.comp_toRingHom,
    RingHom.comp_apply]
  rw [diskComp_fx x₀]
  exact isUnit_laurent_X

/-- The comparison of `D_X`-algebras `O(D_x − x) → R⸨t⸩` for a one-point set `x = {x₀}`. -/
noncomputable def puncturedComp :
    puncturedL R (RanPoints.singleton x₀.point) ⟶
      x₀.puncturedDisk :=
  invertLift'
    (diskComp x₀ ≫ toLaurent x₀)
    (isUnit_punctured_single x₀)

/-- Restricting functions from `X_R` to `D_{x₀}` and then comparing with `R⟦t⟧` is Taylor
expansion at `x₀`, that is `a ⊗ r ↦ taylor a · r`. -/
theorem diskRes_diskComp :
    diskRes R (RanPoints.singleton x₀.point) ≫
        diskComp x₀ =
      x₀.curveToDisk := by
  refine DAlgCat.Hom.ext (RingHom.ext fun w => ?_)
  induction w using TensorProduct.induction_on with
  | zero =>
    exact (map_zero _).trans
      (map_zero _).symm
  | tmul f s =>
    refine (ΦR_algebraMap (x₀.point X)
      (ranIdeal_singleton x₀) _).trans ?_
    change ((χ (x₀.point X) (f ⊗ₜ s) : R[X]) : PowerSeries R) =
      Algebra.TensorProduct.productMap
        x₀.taylor ((Algebra.ofId R (PowerSeries R)).restrictScalars ℚ) (f ⊗ₜ s)
    rw [χ_tmul,
      Polynomial.coe_mul, coe_aeval_eq_taylor,
      Polynomial.coe_C, Algebra.TensorProduct.productMap_apply_tmul]
    rfl
  | add w₁ w₂ ih₁ ih₂ =>
    exact (map_add _ w₁ w₂).trans
      ((congrArg₂ (· + ·) ih₁ ih₂).trans (map_add _ w₁ w₂).symm)

/-- The singleton comparisons identify the puncturing map of `D_{x₀}` with the inclusion
`R⟦t⟧ → R⸨t⸩`. -/
theorem punc_puncturedComp :
    punc R (RanPoints.singleton x₀.point) ≫
        puncturedComp x₀ =
      diskComp x₀ ≫
        x₀.diskToPuncturedDisk :=
  toInvert_invertLift
    _ _ (isUnit_punctured_single x₀).mul_val_inv

end Point

omit [Algebra ℚ R] in
theorem lift_bijective
    {A : Type} [CommRing A] (s : A)
    (Ψ : A →+* PowerSeries R)
    (bij : Function.Bijective Ψ)
    (hs : Ψ s = PowerSeries.X)
    (v : R⸨X⸩)
    (hv : HahnSeries.ofPowerSeries ℤ R (Ψ s) * v = 1)
    (hroot : (gen s).eval₂ ((HahnSeries.ofPowerSeries ℤ R).comp Ψ) v = 0) :
    Function.Bijective
      (AdjoinRoot.lift ((HahnSeries.ofPowerSeries ℤ R).comp Ψ) v hroot) := by
  rw [hs] at hv
  have liftOf : ∀ a, AdjoinRoot.lift ((HahnSeries.ofPowerSeries ℤ R).comp Ψ) v hroot
      (AdjoinRoot.of _ a) = HahnSeries.ofPowerSeries ℤ R (Ψ a) :=
    fun a => AdjoinRoot.lift_of hroot
  have liftRoot : AdjoinRoot.lift ((HahnSeries.ofPowerSeries ℤ R).comp Ψ) v hroot
      (AdjoinRoot.root _) = v :=
    AdjoinRoot.lift_root hroot
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun G => ?_⟩
  · -- after clearing the denominator of `z`, its numerator has to vanish
    haveI := IsLocalization.adjoin_inv s
    obtain ⟨⟨a, e⟩, hae⟩ := IsLocalization.surj (Submonoid.powers s) z
    have mapped := congrArg
      (AdjoinRoot.lift ((HahnSeries.ofPowerSeries ℤ R).comp Ψ) v hroot) hae
    rw [map_mul, hz, zero_mul, AdjoinRoot.algebraMap_eq, liftOf] at mapped
    have hΨa : Ψ a = 0 := HahnSeries.ofPowerSeries_injective
      (mapped.symm.trans (map_zero (HahnSeries.ofPowerSeries ℤ R)).symm)
    have ha : a = 0 := bij.1 (hΨa.trans (map_zero Ψ).symm)
    rw [ha, map_zero] at hae
    exact (IsLocalization.map_units (AdjoinRoot (gen s)) e).mul_left_eq_zero.1 hae
  · -- `G` is a power series divided by some `t ^ n`
    obtain ⟨⟨p, e⟩, hpe⟩ :=
      IsLocalization.surj (Submonoid.powers (PowerSeries.X : PowerSeries R)) G
    obtain ⟨n, hn⟩ := e.2
    obtain ⟨a, rfl⟩ := bij.2 p
    have cancel : (HahnSeries.ofPowerSeries ℤ R PowerSeries.X * v) ^ n = 1 := by
      rw [hv, one_pow]
    refine ⟨AdjoinRoot.of _ a * AdjoinRoot.root _ ^ n, ?_⟩
    rw [map_mul, map_pow, liftOf, liftRoot]
    change algebraMap (PowerSeries R) R⸨X⸩ (Ψ a) * v ^ n = G
    rw [← hpe, ← hn, map_pow, mul_assoc, ← mul_pow]
    change G * (HahnSeries.ofPowerSeries ℤ R PowerSeries.X * v) ^ n = G
    rw [cancel, mul_one]

theorem puncturedComp_bijective
    (fc : FormalCoordinate ddtQ R) :
    Function.Bijective
      (puncturedComp fc).toRingHom :=
  lift_bijective _ (diskComp fc).toRingHom
    (diskComp_bijective fc)
    (diskComp_fx fc) _
    (isUnit_punctured_single fc).mul_val_inv
    (eval₂_gen (diskComp fc ≫ toLaurent fc) _
      (isUnit_punctured_single fc).mul_val_inv)

end Line

/-- Ran test spaces for the affine line `X = 𝔸¹ = Spec ℚ[t]` with `∂ = d/dt`
(GLC IV §5.5.2–5.5.3). The ring of `D_x` is the completion of `ℚ[t] ⊗ R` along `I_x`; inverting
`f_x` there gives `D_x − x`, and inverting it on `X_R` gives `X_R − x`. Restriction and base change
are the evident maps, and for `x = {x₀}` one has `D_x ≅ R⟦t⟧` and `D_x − x ≅ R⸨t⸩`. -/
noncomputable def ranDisksLine :
    RanDiskData ddtQ where
  disk S _ _ y := diskL S y
  puncturedDisk S _ _ y := puncturedL S y
  complement S _ _ y := complementL S y
  curveRestrict S _ _ y := compRes S y
  diskRestrict S _ _ y := diskRes S y
  puncture S _ _ y := punc S y
  complementRestrict S _ _ y := invertLift' _ (isUnit_punc y)
  restrict_comm S _ _ y := toInvert_invertLift _ _ _
  map_curveRestrict S _ _ y :=
    map_eq_top _ (ranIdeal_eqC y) (isUnit_compRes y)
  complement_universal S _ _ y E k hk :=
    invert_universal k (isUnit_of_map _ (ranIdeal_eqC y) hk)
  diskEquiv S _ _ y := RingEquiv.refl _
  diskEquiv_diskRestrict S _ _ y := rfl
  map_puncture S _ _ y :=
    map_eq_top _ (ranIdeal_eqC y) (isUnit_punc y)
  puncturedDisk_universal S _ _ y E k hk :=
    invert_universal k (by
      have inverted := isUnit_of_map _ (ranIdeal_eqC y) hk
      exact inverted)
  diskMap m y := diskMapL m y
  puncturedDiskMap m y := invertLift' _ (isUnit_diskMap m y)
  complementMap m y := invertLift' _ (isUnit_complementMap m y)
  diskRestrict_diskMap m y := diskRes_diskMapL m y
  puncture_puncturedDiskMap m y := toInvert_invertLift _ _ _
  curveRestrict_complementMap m y := toInvert_invertLift _ _ _
  diskSingleton S _ _ fc := diskSingletonIso fc
  puncturedDiskSingleton S _ _ fc :=
    isoOfBijective (puncturedComp fc) (puncturedComp_bijective fc)
  diskRestrict_diskSingleton S _ _ fc := diskRes_diskComp fc
  puncture_puncturedDiskSingleton S _ _ fc := punc_puncturedComp fc

end LineModel

/-- The inclusion `K[t] → K⟦t⟧` as a `K`-algebra map; it is Taylor expansion at `0`. -/
def coeAlgHom (A : Type) [CommRing A] :
    Polynomial A →ₐ[A] PowerSeries A :=
  { Polynomial.coeToPowerSeries.ringHom (R := A) with
    commutes' := fun a => by
      change ((Polynomial.C a : Polynomial A) : PowerSeries A) = PowerSeries.C a
      exact Polynomial.coe_C a }

lemma coeAlgHom_apply (A : Type) [CommRing A]
    (f : Polynomial A) :
    coeAlgHom A f = (f : PowerSeries A) :=
  rfl

/-- The origin of `𝔸¹(ℚ)`, with `t` as formal coordinate, so that the Taylor map is the
inclusion `ℚ[t] → ℚ⟦t⟧`. -/
def x₀Q :
    FormalCoordinate LineModel.ddtQ ℚ where
  point := Polynomial.aeval (0 : ℚ)
  taylor := coeAlgHom ℚ
  taylor_deriv f := (PowerSeries.derivative_coe f).symm
  constantCoeff_taylor := RingHom.ext fun f => by
    simp [coeAlgHom_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_zero_eq_aeval_zero]

/-- The additive map underlying the derivation `d/dt` of `ℚ[t]`. -/
abbrev dtQ :
    Polynomial ℚ →+ Polynomial ℚ :=
  Polynomial.derivative.toAddMonoidHom

lemma dtQ_mul (p q : Polynomial ℚ) :
    dtQ (p * q) = p * dtQ q + q * dtQ p := by
  change Polynomial.derivative (p * q) =
    p * Polynomial.derivative q + q * Polynomial.derivative p
  rw [Polynomial.derivative_mul]
  ring

/-- The constant line `Spec ℚ[t][y]` over `X = Spec ℚ[t]`, whose connection differentiates
the coefficients by `d/dt` and satisfies `∇y = 0`. -/
def constLineQ :
    DAlgCat LineModel.ddtQ where
  ring :=
    CommRingCat.of (Polynomial (Polynomial ℚ))
  structureMap := Polynomial.C
  deriv := LineModel.polyMap dtQ
  deriv_mul f g := LineModel.polyMap_mul dtQ dtQ_mul f g
  deriv_structureMap a := by
    change LineModel.polyMap dtQ (Polynomial.C a) = Polynomial.C (Polynomial.derivative a)
    rw [LineModel.polyMap_C]
    rfl

/-- A horizontal function `v` on `T` (one with `∇v = 0`) gives the horizontal section
`y ↦ v` of the constant line. -/
def constSectionQ (E : DAlgCat LineModel.ddtQ)
    (w : E.ring) (hw : E.deriv w = 0) :
    constLineQ.sections E :=
  ⟨Polynomial.eval₂RingHom E.structureMap w,
    RingHom.ext fun a => Polynomial.eval₂_C _ _,
    fun p => by
      change Polynomial.eval₂ E.structureMap w (LineModel.polyMap dtQ p) =
        E.deriv (Polynomial.eval₂ E.structureMap w p)
      induction p using Polynomial.induction_on with
      | C a =>
        rw [LineModel.polyMap_C, Polynomial.eval₂_C,
          Polynomial.eval₂_C, E.deriv_structureMap]
        rfl
      | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add, Polynomial.eval₂_add,
          Polynomial.eval₂_add, map_add, ih₁, ih₂]
      | monomial n a ih =>
        rw [pow_succ, ← mul_assoc,
          LineModel.polyMap_mul dtQ dtQ_mul, LineModel.polyMap_X dtQ (by simp),
          mul_zero, zero_add,
          Polynomial.eval₂_X_mul, Polynomial.eval₂_mul_X,
          ih, E.deriv_mul, hw, mul_zero, zero_add, mul_comm]⟩

lemma constSectionQ_X (E : DAlgCat LineModel.ddtQ)
    (w : E.ring) (hw : E.deriv w = 0) :
    (constSectionQ E w hw).1 Polynomial.X = w :=
  Polynomial.eval₂_X _ _

/-- Two sections of the constant line agree once they agree on `y`. -/
lemma constLineQ_sections_ext
    {T : DAlgCat LineModel.ddtQ}
    (s₁ s₂ : constLineQ.sections T)
    (hX : s₁.1 Polynomial.X = s₂.1 Polynomial.X) :
    s₁ = s₂ := by
  refine Subtype.ext (Polynomial.ringHom_ext (fun a => ?_) hX)
  have h₁ := RingHom.congr_fun s₁.2.1 a
  have h₂ := RingHom.congr_fun s₂.2.1 a
  exact h₁.trans h₂.symm

/-- Sections of the constant line send `y` to a horizontal function. -/
lemma deriv_section_X
    {T : DAlgCat LineModel.ddtQ}
    (s₁ : constLineQ.sections T) :
    T.deriv (s₁.1 Polynomial.X) = 0 := by
  refine (s₁.2.2 Polynomial.X).symm.trans ?_
  change s₁.1 (LineModel.polyMap dtQ Polynomial.X) = 0
  rw [LineModel.polyMap_X
    dtQ (by simp)]
  exact s₁.1.map_zero

/-- Short name for the Ran test spaces of the line `(ℚ[t], d/dt)`. -/
abbrev lineD :
    RanDiskData LineModel.ddtQ :=
  LineModel.ranDisksLine

/-- The one-point set `{0}`, as an element of `Ran(ℚ)`. -/
abbrev ranZeroQ :
    RanPoints (Polynomial ℚ →ₐ[ℚ] ℚ) :=
  RanPoints.singleton x₀Q.point

variable {R R'' : Type}
  [CommRing R] [Algebra ℚ R]
  [CommRing R''] [Algebra ℚ R'']

/-- `1 ⊗ r` regarded as a function on `X_R`. -/
def oneTmul (c : R) :
    (DAlgCat.curve LineModel.ddtQ R).ring :=
  (1 : Polynomial ℚ) ⊗ₜ[ℚ] c

/-- Scalars as functions on the punctured disk, `R → O(D_x − x)`: the function `1 ⊗ r` on
`X_R`, restricted. -/
def constPD
    (pts : RanPoints (Polynomial ℚ →ₐ[ℚ] R)) :
    R →+* (lineD.puncturedDisk R pts).ring :=
  (lineD.diskRestrict R pts ≫
    lineD.puncture R pts).toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom

lemma constPD_apply
    (pts : RanPoints (Polynomial ℚ →ₐ[ℚ] R)) (c : R) :
    constPD pts c =
      (lineD.diskRestrict R pts ≫ lineD.puncture R pts).toRingHom (oneTmul c) :=
  rfl

lemma deriv_constPD
    (pts : RanPoints (Polynomial ℚ →ₐ[ℚ] R)) (c : R) :
    (lineD.puncturedDisk R pts).deriv (constPD pts c) = 0 := by
  have commutes := (lineD.diskRestrict R pts ≫ lineD.puncture R pts).map_deriv (oneTmul c)
  refine commutes.symm.trans ?_
  change (lineD.diskRestrict R pts ≫ lineD.puncture R pts).toRingHom
    (LineModel.ddtQ.deriv.toLinearMap.rTensor R
      ((1 : Polynomial ℚ) ⊗ₜ[ℚ] c)) = 0
  rw [LinearMap.rTensor_tmul,
    Derivation.coeFn_coe,
    Derivation.map_one_eq_zero, TensorProduct.zero_tmul]
  exact map_zero _

/-- Constants on `D_x − x` are compatible with base change along `g`: `r` goes to `g r`. -/
lemma puncturedDiskMap_constPD
    (k : R →ₐ[ℚ] R'')
    (pts : RanPoints (Polynomial ℚ →ₐ[ℚ] R)) (c : R) :
    (lineD.puncturedDiskMap k pts).toRingHom (constPD pts c) =
      constPD (ranMap k pts) (k c) := by
  have square :
      lineD.diskRestrict R pts ≫ lineD.puncture R pts ≫ lineD.puncturedDiskMap k pts =
        DAlgCat.curveMap k ≫
          lineD.diskRestrict R'' (ranMap k pts) ≫ lineD.puncture R'' (ranMap k pts) := by
    rw [lineD.puncture_puncturedDiskMap,
      ← Category.assoc,
      lineD.diskRestrict_diskMap, Category.assoc]
  refine (RingHom.congr_fun (congrArg DAlgCat.Hom.toRingHom square) (oneTmul c)).trans
    (congrArg
      (lineD.diskRestrict R'' (ranMap k pts) ≫
        lineD.puncture R'' (ranMap k pts)).toRingHom ?_)
  change Algebra.TensorProduct.map
    (AlgHom.id ℚ (Polynomial ℚ)) k ((1 : Polynomial ℚ) ⊗ₜ c) = _
  rw [Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply]
  rfl

/-- Over a `ℚ`-algebra, the only Laurent series with vanishing derivative are the
constants. -/
lemma eq_C_of_derivative_eq_zero
    (F : R⸨X⸩)
    (hF : LaurentSeries.derivative R F = 0) :
    F = HahnSeries.C (F.coeff 0) := by
  ext i
  rw [HahnSeries.C_apply]
  rcases eq_or_ne i 0 with rfl | hi
  · rw [HahnSeries.coeff_single_same]
  · rw [HahnSeries.coeff_single_of_ne hi]
    have atPred := congrArg (fun G : R⸨X⸩ => G.coeff (i - 1)) hF
    simp only [LaurentSeries.derivative_apply,
      LaurentSeries.hasseDeriv_coeff,
      Nat.cast_one, HahnSeries.coeff_zero,
      sub_add_cancel, Ring.choose_one_right] at atPred
    rw [zsmul_eq_mul] at atPred
    -- `R` contains `ℚ`, so the nonzero integer `i` becomes a unit
    have unitCast : IsUnit (i : R) := by
      have overQ := (algebraMap ℚ R).isUnit_map
        (isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hi : (i : ℚ) ≠ 0))
      rwa [map_intCast] at overQ
    exact unitCast.mul_right_eq_zero.1 atPred

/-- Over the singleton at a formal coordinate, the identification `O(D_x − x) ≅ R⸨t⸩`
carries the constant `c` to the constant Laurent series `c`. -/
lemma singleton_constPD
    (fc : FormalCoordinate LineModel.ddtQ R) (c : R) :
    (lineD.puncturedDiskSingleton R fc).hom.toRingHom
        (constPD (RanPoints.singleton fc.point) c) =
      HahnSeries.C c := by
  have path :
      lineD.diskRestrict R (RanPoints.singleton fc.point) ≫
          lineD.puncture R (RanPoints.singleton fc.point) ≫
            (lineD.puncturedDiskSingleton R fc).hom =
        fc.curveToDisk ≫ fc.diskToPuncturedDisk := by
    rw [lineD.puncture_puncturedDiskSingleton,
      ← Category.assoc, lineD.diskRestrict_diskSingleton]
  refine (RingHom.congr_fun (congrArg DAlgCat.Hom.toRingHom path) (oneTmul c)).trans ?_
  change HahnSeries.ofPowerSeries ℤ R
    (Algebra.TensorProduct.productMap fc.taylor
      ((Algebra.ofId R (PowerSeries R)).restrictScalars ℚ)
      ((1 : Polynomial ℚ) ⊗ₜ[ℚ] c)) = _
  rw [Algebra.TensorProduct.productMap_apply_tmul,
    map_one, one_mul]
  exact HahnSeries.ofPowerSeries_C c

/-- When `x` is the singleton at a formal coordinate, distinct elements of `R` give
distinct constants on `D_x − x`. -/
lemma constPD_injective
    (fc : FormalCoordinate LineModel.ddtQ R)
    (pts : RanPoints (Polynomial ℚ →ₐ[ℚ] R))
    (single : pts = RanPoints.singleton fc.point) :
    Function.Injective (constPD pts) := by
  subst single
  intro a b same
  have transported :=
    congrArg (lineD.puncturedDiskSingleton R fc).hom.toRingHom same
  have constants := (singleton_constPD fc a).symm.trans
    (transported.trans (singleton_constPD fc b))
  exact HahnSeries.C_injective constants

/-- When `x` is the singleton at a formal coordinate, a function on `D_x − x` killed by
the derivation comes from `R`. -/
lemma exists_constPD
    (fc : FormalCoordinate LineModel.ddtQ R)
    (pts : RanPoints (Polynomial ℚ →ₐ[ℚ] R))
    (single : pts = RanPoints.singleton fc.point)
    (f : (lineD.puncturedDisk R pts).ring)
    (flat : (lineD.puncturedDisk R pts).deriv f = 0) :
    ∃ c, f = constPD pts c := by
  subst single
  let e := lineD.puncturedDiskSingleton R fc
  -- on the Laurent side, `f` has zero derivative
  have killed : LaurentSeries.derivative R (e.hom.toRingHom f) = 0 := by
    have push := e.hom.map_deriv f
    rw [flat, map_zero] at push
    exact push.symm
  -- nothing is lost in transport, since `e` can be undone
  have faithful : Function.Injective e.hom.toRingHom := by
    intro a b same
    have back := congrArg e.inv.toRingHom same
    rwa [← RingHom.comp_apply,
      ← RingHom.comp_apply,
      ← DAlgCat.comp_toRingHom, e.hom_inv_id,
      DAlgCat.id_toRingHom] at back
  refine ⟨(e.hom.toRingHom f).coeff 0, faithful ?_⟩
  rw [singleton_constPD fc]
  exact eq_C_of_derivative_eq_zero _ killed

/-- Pushing a point of `Ran(ℚ)` to `R` and then along `k` is pushing it straight to the
target of `k`. -/
lemma ranMap_ofId
    (k : R →ₐ[ℚ] R'')
    (pts : RanPoints (Polynomial ℚ →ₐ[ℚ] ℚ)) :
    ranMap k (ranMap (Algebra.ofId ℚ R) pts) =
      ranMap (Algebra.ofId ℚ R'') pts := by
  have unique : k.comp (Algebra.ofId ℚ R) = Algebra.ofId ℚ R'' :=
    Subsingleton.elim _ _
  apply Subtype.ext
  change (fun q => k.comp q) '' ((fun q => (Algebra.ofId ℚ R).comp q) '' pts.1) =
    (fun q => (Algebra.ofId ℚ R'').comp q) '' pts.1
  rw [Set.image_image]
  refine Set.image_congr fun q _ => ?_
  rw [← AlgHom.comp_assoc, unique]

/-- The image of `{0}` in `Ran(R)` is the singleton at the centre of the coordinate `t`
base changed to `R`. -/
lemma ranMap_ranZeroQ :
    ranMap (Algebra.ofId ℚ R) ranZeroQ = RanPoints.singleton
      (x₀Q.map (Algebra.ofId ℚ R)).point := by
  refine Subtype.ext ?_
  exact Set.image_singleton

/-- Loops sending `y` to the same constant `c`, over points that agree, agree. -/
lemma loop_eq
    {pts qts : RanPoints (Polynomial ℚ →ₐ[ℚ] R)}
    (same : pts = qts)
    (s : constLineQ.sections (lineD.puncturedDisk R pts))
    (t : constLineQ.sections (lineD.puncturedDisk R qts))
    (c : R)
    (hs : s.1 Polynomial.X = constPD pts c)
    (ht : t.1 Polynomial.X = constPD qts c) :
    (⟨pts, s⟩ : lineD.horizontalLoops constLineQ R) = ⟨qts, t⟩ := by
  subst same
  rw [constLineQ_sections_ext s t (hs.trans ht.symm)]

/-- The loop at `{0}` attached to a point `ev` of the line, with constant value `ev(y)`. -/
def constLoop
    (A : Type) [CommRing A] [Algebra ℚ A]
    (ev : Polynomial ℚ →ₐ[ℚ] A) :
    lineD.horizontalLoops constLineQ A :=
  ⟨ranMap (Algebra.ofId ℚ A) ranZeroQ,
    constSectionQ _ (constPD _ (ev Polynomial.X)) (deriv_constPD _ _)⟩

/-- MODEL (non-degenerate). Take `X = Spec ℚ[t]` with `∂ = d/dt`, the Ran test spaces
`LineModel.ranDisksLine`, and the constant D-scheme `𝔸¹ = Spec ℚ[t][y]` with `∇y = 0`. Its
horizontal loops at `x = {0}` form the stage `Spec ℚ[y] ≅ L_∇(𝔸¹)_0`: the point `φ` of `𝔸¹`
corresponds to the constant loop `y ↦ φ(y)`. Since each horizontal loop at `0` is constant, this
one stage exhausts `L_∇(𝔸¹)_0`, and the ideal witnessing closedness is `0`. -/
def constLineStage :
    RanDiskData.HorizontalLoopStage lineD constLineQ
      ranZeroQ (Polynomial ℚ) where
  toLoops A _ _ ev := constLoop A ev
  toLoops_fst _ _ _ _ := rfl
  toLoops_comp {A B} _ _ _ _ k ev := by
    refine loop_eq (ranMap_ofId k ranZeroQ).symm _ _ (k (ev Polynomial.X)) ?_ ?_
    · exact constSectionQ_X _ _ (deriv_constPD _ _)
    · exact (congrArg (lineD.puncturedDiskMap k _).toRingHom
        (constSectionQ_X _ _ (deriv_constPD _ _))).trans (puncturedDiskMap_constPD k _ _)
  injective A _ _ ev ev' same := by
    have secs := eq_of_heq (Sigma.mk.inj_iff.1 same).2
    have vals := congrArg (fun s : constLineQ.sections _ => s.1 Polynomial.X) secs
    simp only [constSectionQ_X] at vals
    exact Polynomial.algHom_ext (constPD_injective _ _ ranMap_ranZeroQ vals)
  isClosed A _ _ loop at0 := by
    obtain ⟨c, hc⟩ := exists_constPD (x₀Q.map (Algebra.ofId ℚ A)) loop.1
      (at0.trans ranMap_ranZeroQ) _ (deriv_section_X loop.2)
    refine ⟨⊥, fun B _ _ k => ⟨?_, ?_⟩⟩
    · intro _ a ha
      rw [(Submodule.mem_bot _).1 ha, map_zero]
    · intro _
      refine ⟨Polynomial.aeval (k c), ?_⟩
      refine loop_eq (by rw [at0, ranMap_ofId]) _ _ (k c) ?_ ?_
      · rw [constSectionQ_X,
          Polynomial.aeval_X]
      · change (lineD.puncturedDiskMap k loop.1).toRingHom
          (loop.2.1 Polynomial.X) = _
        rw [hc, puncturedDiskMap_constPD]

end HorizontalStage

end AffineGrassmannian.BeilinsonDrinfeld.Ran
end RT.Witnesses.AlgebraicGeometry

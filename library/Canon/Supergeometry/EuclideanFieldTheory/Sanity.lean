/-
Tests for field theories of dimension 0|1.
-/
import Canon.Lemmas.Checks.Supergeometry.DoubleCircle
import Canon.Lemmas.Checks.Supergeometry.FrameSections
import Canon.Lemmas.Checks.Supergeometry.OddPartTwist
import Canon.Lemmas.Checks.Supergeometry.PointValues
import Canon.Lemmas.Checks.Supergeometry.TopForms
import Canon.Lemmas.Checks.Supergeometry.TwistPowers
import Canon.Lemmas.Checks.Supergeometry.UnitFamilies
import Canon.Lemmas.Supergeometry.Concordance
import Canon.Lemmas.Supergeometry.ConstantPath
import Canon.Lemmas.Supergeometry.ExampleTheories
import Canon.Lemmas.Supergeometry.PlaneForms
import Canon.Lemmas.Supergeometry.UniversalOddPathEquivalence
import Canon.Supergeometry.EuclideanFieldTheory
import Canon.Supergeometry.EuclideanFieldTheory.Bordism.Sanity
import Canon.Lemmas.Checks.Supergeometry.PointFamilies
import Canon.Lemmas.Supergeometry.MultiplierLaws
import Canon.Lemmas.Supergeometry.OddPermutations
import Canon.Lemmas.Supergeometry.OddPullbacks
import Canon.Lemmas.Supergeometry.TwistSections
import Canon.Supergeometry.OddPath.Sanity
import Mathlib.Topology.LocalAtTarget

/-!
# Tests for twists and field theories of dimension `0|1`

The twist `T^n` gives connected families lines.  In odd degree the reflection of the odd line and
the exchange of two lines act by `-1`, and the line on the double covering of the circle is not
trivial; in even degree the twist is trivial.

The theories of degree `n` are the closed forms of the parity of `n`, with the theories of `dt` on
the line and of `dx ∧ dy` on the plane as examples; their values on connected families determine
them up to isomorphism, and their tensor products multiply the values.  Morphisms of theories are
unique isomorphisms.  Pullbacks compose, along a constant map they give the theory at a point, and
homotopic maps give concordant theories.
-/

noncomputable section

open TopologicalSpace Set CategoryTheory
open scoped Manifold ContDiff

universe u

namespace Supermanifold.TheorySanity

open SuperCommAlgebra (OddIsometry)
open EuclideanBordism (single singleHom copies twist generator)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {Y : Type u} [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y]
  {S T : Supermanifold.{u}} {n : ℤ}

/-! ### Twists -/

/-- **A twist takes disjoint unions to tensor products**: the product of the generators of two lines
is the generator of a line. -/
theorem isFreeOn_union : ∀ (T : EuclideanTwist 𝓘(ℝ) ℝ) {S : Supermanifold.{0}}
    {B₁ B₂ B : EuclideanBordism 𝓘(ℝ) ℝ S} (w : EuclideanBordism.Union B₁ B₂ B)
    {x : (T.obj B₁).sections ⊤} {y : (T.obj B₂).sections ⊤}, (T.obj B₁).IsFreeOn x →
      (T.obj B₂).IsFreeOn y → (T.obj B₁).parity ⊤ x = x → (T.obj B₂).parity ⊤ y = y →
        (T.obj B).IsFreeOn ((T.union w).app ⊤ x y) := by
  intro T S B₁ B₂ B w x y hx hy px py U
  let := functionsTopology S U
  let := Unique.mk' (Fin 1 × Fin 1)
  have h := ((T.isTensor_union w).isFrame (hx.isFrame px) (hy.isFrame py)).2 U le_top
  refine (congrArg IsHomeomorph (funext fun a => ?_)).mp
    (h.comp (Homeomorph.funUnique (Fin 1 × Fin 1) (S.functions U)).symm.isHomeomorph)
  simp [Fintype.linearCombination_apply]

/-- A twist takes the empty bordism over the ordinary point to the real numbers. -/
theorem finrank_empty : ∀ (T : EuclideanTwist 𝓘(ℝ) ℝ)
    (B : EuclideanBordism 𝓘(ℝ) ℝ pointSupermanifold), IsEmpty B.total.space →
      Module.finrank ℝ ((T.obj B).sections ⊤) = 1 := fun T B hB => by
  let e := ((T.isFreeOn_one B hB).coordinate.app ⊤).restrictScalars ℝ
  exact (e.trans pointFunctionsEquiv.toLinearEquiv).finrank_eq.trans (Module.finrank_self ℝ)

/-- **Twists may vanish, and may depend on the maps to the manifold**: a closed and open part `P`
has a twist that is a line on the bordisms in `P` and is zero on those whose fibres have points
outside of `P`. -/
theorem exists_twist_part (P : Clopens X) : ∃ T : EuclideanTwist.{u} I X,
    (∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S),
      (∀ x, B.toTarget.toContinuousMap x ∈ P) → ∃ e, (T.obj B).IsFreeOn e) ∧
    ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S),
      (∀ s, ∃ x, B.proj.toContinuousMap x = s ∧ B.toTarget.toContinuousMap x ∉ P) →
        ∀ U, Subsingleton ((T.obj B).sections U) :=
  ⟨.ofPart I P, fun _ h => ⟨_, isFreeOn_cutOne (top_unique fun _ _ =>
    EuclideanBordism.mem_within.2 fun x _ => h x)⟩, fun _ h => subsingleton_cutFunctions
      (eq_bot_iff.2 fun s hs => let ⟨x, hx, hP⟩ := h s; hP (EuclideanBordism.mem_within.1 hs x hx))⟩

/-! ### The powers of the standard twist -/

/-- **The twist gives a connected family a line**, the multiples of the generator. -/
theorem isFreeOn_generator (n : ℤ) (P : OddPath I X S) :
    ((twist.power n).obj (single P)).IsFreeOn (generator n P) :=
  OddFamily.isFreeOn_frameSection _ _ rfl

/-- The line has the parity of the degree. -/
theorem parity_generator (n : ℤ) (P : OddPath I X S) :
    ((twist.power n).obj (single P)).parity ⊤ (generator n P) =
      ((-1 : S.functions ⊤) ^ n.natAbs) • generator n P :=
  (OddFamily.parity_frameSection _ _ rfl).trans (by rw [mul_one]; rfl)

/-- **An isometry `θ ↦ ε θ + η` of the odd line acts on the twist `T^n` by `ε ^ n`.** -/
theorem map_generator {P : OddPath I X T} {Q : OddPath I X S} (f : Supermanifold.Hom T S)
    (g : OddIsometry (T.functions ⊤)) (h : P = (Q.comp f).reparam g) :
    ((twist.power n).map (singleHom f g h)).app ⊤ (generator n Q) =
      (g.sign ^ n.natAbs) • generator n P := by
  refine (OddFamily.twistMap_frameSection _ _ _ (EuclideanBordism.singleFrame P) rfl
    (EuclideanBordism.singleFrame Q) rfl 1 (fun _ => OddFamily.lineIsometry f g)
      fun _ => rfl).trans ?_
  rw [OddFamily.multiplier_one, OddFamily.sign_lineIsometry]
  rfl

/-- **Products of sections on disjoint unions**: the sections with coefficient one in frames of the
parts multiply to that with coefficient one in the frame made up of them. -/
theorem union_frameSection (n : ℤ) {B₁ B₂ B : EuclideanBordism I X S}
    (w : EuclideanBordism.Union B₁ B₂ B) {k₁ k₂ : ℕ} (φ₁ : B₁.Frame S k₁) (h₁ : φ₁.base = .id S)
    (φ₂ : B₂.Frame S k₂) (h₂ : φ₂.base = .id S) (φ : B.Frame S (k₁ + k₂)) (h : φ.base = .id S)
    (e₁ : φ₁.IsImage w.left (Fin.castAdd k₂) φ) (e₂ : φ₂.IsImage w.right (Fin.natAdd k₁) φ) :
    ((twist.power n).union w).app ⊤ (OddFamily.frameSection B₁.isProperMap n φ₁ h₁)
      (OddFamily.frameSection B₂.isProperMap n φ₂ h₂) =
        OddFamily.frameSection B.isProperMap n φ h :=
  OddFamily.twistMul_frameSection _ _ _ w.isUnion.1 φ₁ h₁ φ₂ h₂ φ h e₁ e₂

theorem generator_ne_zero (n : ℤ) (P : OddPath 𝓘(ℝ) ℝ pointSupermanifold) :
    generator n P ≠ 0 := fun h =>
  (isFreeOn_generator n P).ne_neg (by rw [h, neg_zero])

/-- **In odd degree a point has an automorphism that acts by `-1`**, the reflection of the odd
line. -/
theorem exists_reflection {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    (hn : Odd n) (x : X) : ∃ h : single (OddPath.const I pointSupermanifold x) ⟶
      single (OddPath.const I pointSupermanifold x), ∀ s, ((twist.power n).map h).app ⊤ s = -s := by
  let P := OddPath.const I pointSupermanifold x
  refine ⟨singleHom (P := P) (.id _) (.reflection _) (Checks.eq_const_of_point
    ((P.comp (.id _)).reparam (.reflection _))).symm, fun s => ?_⟩
  have hs := (isFreeOn_generator n P).coordinate_smul s
  rw [ModuleSheaf.restrict_refl] at hs
  rw [← hs]
  refine (((twist.power n).map _).app_smul ⊤ _ _).trans ((congrArg (_ • ·) ?_).trans (smul_neg _ _))
  refine (map_generator _ _ _).trans ?_
  refine (congrArg (· • generator n P) (Int.natAbs_odd.2 hn).neg_one_pow).trans ?_
  exact neg_one_smul (pointSupermanifold.functions ⊤) _

/-- In degree one the reflection of a point does not act trivially. -/
theorem exists_map_eq_neg : ∃ (h : single (OddPath.const 𝓘(ℝ) pointSupermanifold (0 : ℝ)) ⟶
      single (OddPath.const 𝓘(ℝ) pointSupermanifold (0 : ℝ)))
    (x : ((twist.power 1).obj (single (OddPath.const 𝓘(ℝ) pointSupermanifold (0 : ℝ)))).sections ⊤),
      x ≠ 0 ∧ ((twist.power 1).map h).app ⊤ x = -x :=
  let ⟨h, hh⟩ := exists_reflection odd_one 0
  ⟨h, _, generator_ne_zero 1 _, hh _⟩

/-- **In even degree the twist is trivial**: all morphisms between two bordisms act in the same
way. -/
theorem map_eq_of_even (hn : Even n) {f : Supermanifold.Hom T S} {B' : EuclideanBordism I X T}
    {B : EuclideanBordism I X S} (h h' : EuclideanBordism.Hom f B' B) (U x) :
    ((twist.power n).map h).app U x = ((twist.power n).map h').app U x := by
  refine (OddFamily.twistEquiv n _ B'.isProperMap _).injective ?_
  refine (OddFamily.twistEquiv_twistMap' _ _ h.existsUnique x).trans
    (Eq.trans ?_ (OddFamily.twistEquiv_twistMap' _ _ h'.existsUnique x).symm)
  let s := OddFamily.twistEquiv n _ B.isProperMap U x
  exact OddFamily.TwistSection.ext fun φ hφ => (s.coeff_of_even hn
    (OddFamily.Isometry.IsFibrewise.frame h'.existsUnique φ)
    (OddFamily.Isometry.IsFibrewise.frame h.existsUnique φ) (r := .id _) rfl hφ hφ).trans
      (Hom.onGlobal_id_apply _)

/-- In degree zero an automorphism of a point acts trivially. -/
theorem map_eq_self : ∀ (h : single (OddPath.const 𝓘(ℝ) pointSupermanifold (0 : ℝ)) ⟶
      single (OddPath.const 𝓘(ℝ) pointSupermanifold (0 : ℝ)))
    (x : ((twist.power 0).obj (single (OddPath.const 𝓘(ℝ) pointSupermanifold (0 : ℝ)))).sections ⊤),
      ((twist.power 0).map h).app ⊤ x = x :=
  fun h x => by
    let P := OddPath.const 𝓘(ℝ) pointSupermanifold (0 : ℝ)
    let i : EuclideanBordism.Hom (.id _) (single P) (single P) := 𝟙 (single P)
    exact (map_eq_of_even .zero h i ⊤ x).trans ((twist.power 0).map_id i rfl ⊤ x)

/-- **In odd degree the exchange of two equal components acts by `-1`.** -/
theorem exists_exchange (hn : Odd n) (P : OddPath I X S) :
    ∃ h : EuclideanBordism.copies (fun _ : Fin 2 => P) ⟶ EuclideanBordism.copies fun _ => P,
      (∀ i, h.map.comp (EuclideanBordism.copiesIncl _ i).map =
        (EuclideanBordism.copiesIncl _ (Equiv.swap 0 1 i)).map) ∧
      ∀ x, ((twist.power n).map h).app ⊤ x = -x := by
  let B := EuclideanBordism.copies fun _ : Fin 2 => P
  let φ : B.Frame S 2 := EuclideanBordism.copiesFrame fun _ => P
  let ψ : B.Frame S 2 := φ.reparam (Equiv.swap 0 1) fun _ => 1
  have hψ (i) : (ψ.map i).map = (φ.map (Equiv.swap 0 1 i)).map :=
    congrArg (φ.map (Equiv.swap 0 1 i)).map.comp (oddLineMap_id S)
  have hP (i) := congrArg B.toTarget.comp (hψ i)
  refine ⟨EuclideanBordism.ofFrame ψ hP, hψ, fun x =>
    OddFamily.eq_of_coeff_eq B.isProperMap φ rfl ?_⟩
  refine (OddFamily.twistEquiv_twistMap B.isProperMap B.isProperMap n _ _ ⊤ x φ ψ
    (EuclideanBordism.isImage_ofFrame ψ hP) le_rfl le_rfl).trans ?_
  refine (BordismSanity.coeff_swap hn _ φ).trans ?_
  exact congrArg (fun s => OddFamily.TwistSection.coeff s φ)
    (map_neg (OddFamily.twistEquiv n _ B.isProperMap ⊤) x).symm

/-- **In odd degree the line may be twisted**: on the connected double covering of the circle the
sections of `T^n` are not the multiples of one of them. -/
theorem not_isFreeOn_double (hn : Odd n) {X : Type} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] (u : SheafMap I X Checks.doubleFamily.total) (x) :
    ¬((twist.power n).obj (⟨Checks.doubleFamily, Checks.isProperMap_doubleFamily, u⟩ :
      EuclideanBordism I X Checks.circle)).IsFreeOn x := fun hx => by
  obtain ⟨t, ht⟩ := Checks.exists_evalAt_coeff_eq_zero hn
    (OddFamily.twistEquiv n _ Checks.isProperMap_doubleFamily ⊤ x)
  exact OddFamily.evalAt_coeff_ne_zero Checks.isProperMap_doubleFamily hx _ t.1 ht

/-- The twist `T` is constant: every bordism has a section of which the others are the multiples,
respected by the morphisms and by disjoint unions.  This is an isomorphism with the constant
twist. -/
def IsConstant (T : EuclideanTwist.{u} I X) : Prop :=
  ∃ e : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S), (T.obj B).sections ⊤,
    (∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S), (T.obj B).IsFreeOn (e B)) ∧
    (∀ {S' S : Supermanifold.{u}} {f : Supermanifold.Hom S' S} {B' : EuclideanBordism I X S'}
      {B : EuclideanBordism I X S} (h : EuclideanBordism.Hom f B' B),
        (T.map h).app ⊤ (e B) = e B') ∧
    ∀ {S : Supermanifold.{u}} {B₁ B₂ B : EuclideanBordism I X S}
      (w : EuclideanBordism.Union B₁ B₂ B), (T.union w).app ⊤ (e B₁) (e B₂) = e B

theorem isConstant_twist (hn : Even n) : IsConstant (twist.power n : EuclideanTwist I X) := by
  let e {S : Supermanifold.{u}} (B : EuclideanBordism I X S) : ((twist.power n).obj B).sections ⊤ :=
    (B.twistEquiv n B.isProperMap ⊤).symm (.ofFunction hn B.toOddFamily 1)
  have he {S : Supermanifold.{u}} (B : EuclideanBordism I X S) {T : Supermanifold.{u}} {k : ℕ}
      (φ : B.Frame T k) : (B.twistEquiv n B.isProperMap ⊤ (e B)).coeff φ = 1 :=
    (congrArg (fun s => OddFamily.TwistSection.coeff s φ)
      ((B.twistEquiv n B.isProperMap ⊤).apply_symm_apply _)).trans
        (map_one (φ.base.pullTo le_rfl).toAlgHom)
  refine ⟨e, fun B => OddFamily.isFreeOn_of_coeff_eq_one B.isProperMap (he B), fun {_ _ _ B' B} h =>
    (B'.twistEquiv n B'.isProperMap _).injective ?_, fun {S B₁ B₂ B} w =>
      (B.twistEquiv n B.isProperMap ⊤).injective ?_⟩
  · refine (OddFamily.twistEquiv_twistMap' _ _ h.existsUnique _).trans ?_
    exact OddFamily.TwistSection.ext fun φ _ => (he B _).trans (he B' φ).symm
  · refine OddFamily.TwistSection.ext_of_union B₁.isProperMap B₂.isProperMap w.isUnion.1
      fun φ₁ φ₂ φ h₁ h₂ h i₁ i₂ => ?_
    refine (OddFamily.isProduct_twistMul _ _ _ n w.isUnion.1 _ _ φ₁ φ₂ φ h₁ h₂ h i₁ i₂).trans ?_
    refine (congrArg₂ (fun a b => a * _^[_] b) (he B₁ φ₁) (he B₂ φ₂)).trans (Eq.trans ?_
      (he B φ).symm)
    exact (one_mul _).trans (Function.iterate_fixed (map_one _) _)

/-- **The twist `T^n` is constant exactly when `n` is even.** -/
theorem isConstant_twist_iff {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    [Nonempty X] : IsConstant (twist.power n : EuclideanTwist I X) ↔ Even n := by
  refine ⟨fun ⟨e, he, hm, _⟩ => by_contra fun hn => ?_, isConstant_twist⟩
  obtain ⟨h, hh⟩ := exists_reflection (I := I) (Int.not_even_iff_odd.1 hn) (Classical.arbitrary X)
  exact (he _).ne_neg ((hm h).symm.trans (hh _))

/-- The twist `T` is the tensor product of `T₁` and `T₂`: on each bordism it is the tensor product
of their families, naturally, and on disjoint unions homogeneous sections of `T₁` and `T₂` that pass
each other change the sign. -/
def IsTensorProduct (T₁ T₂ T : EuclideanTwist.{u} I X) : Prop :=
  ∃ m : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S),
      ModuleSheaf.Bilinear (T₁.obj B) (T₂.obj B) (T.obj B),
    (∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S), (m B).IsTensor) ∧
    (∀ {S' S : Supermanifold.{u}} {f : Supermanifold.Hom S' S} {B' : EuclideanBordism I X S'}
      {B : EuclideanBordism I X S} (h : EuclideanBordism.Hom f B' B) U x y,
        (T.map h).app U ((m B).app U x y) =
          (m B').app _ ((T₁.map h).app U x) ((T₂.map h).app U y)) ∧
    (∀ {S : Supermanifold.{u}} {B₁ B₂ B : EuclideanBordism I X S}
      (w : EuclideanBordism.Union B₁ B₂ B) U x x' y y' p q,
        (T₁.obj B₂).HasDegree x' p → (T₂.obj B₁).HasDegree y q →
        (m B).app U ((T₁.union w).app U x x') ((T₂.union w).app U y y') =
          (-1 : ℤ) ^ (q * p) • (T.union w).app U ((m B₁).app U x y) ((m B₂).app U x' y')) ∧
    ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S) (hB : IsEmpty B.total.space),
      (m B).app ⊤ (T₁.one B hB) (T₂.one B hB) = T.one B hB

/-- **The twists are tensor powers**: `T^(m + n)` is the tensor product of `T^m` and `T^n`. -/
theorem isTensorProduct_twist (m n : ℤ) :
    IsTensorProduct (twist.power m : EuclideanTwist I X) (twist.power n) (twist.power (m + n)) :=
  ⟨fun B => OddFamily.twistTensor B.isProperMap m n, fun _ => OddFamily.isTensor_twistTensor _ m n,
    fun h _ => OddFamily.twistMap_twistTensor _ _ h.existsUnique, fun w _ x _ _ y' _ _ hx hy =>
      OddFamily.twistTensor_twistMul _ _ _ w.isUnion.1 x y' hx hy,
    fun _ => OddFamily.twistTensor_twistOne _⟩

/-- **Over the ordinary point `T^{-1}` of a bordism is the dual of the top exterior power of the odd
functions**: its sections are the alternating forms of top degree, naturally in isometries. -/
theorem exists_equiv_topForms {X : Type} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] (k : ℕ) :
    ∃ e : ∀ B : EuclideanBordism I X pointSupermanifold,
        Module.finrank ℝ (B.total.oddFunctions ⊤) = k →
          (((twist.power (-1)).obj B).sections ⊤ ≃ₗ[ℝ] B.total.oddFunctions ⊤ [⋀^Fin k]→ₗ[ℝ] ℝ),
      ∀ {B B' : EuclideanBordism I X pointSupermanifold} (h : B ⟶ B') hB hB' x,
        (e B hB (((twist.power (-1)).map h).app ⊤ x)).compLinearMap h.map.onOdd = e B' hB' x :=
  Checks.exists_equiv_topForms I X k

/-! ### Theories -/

open EuclideanFieldTheory

/-- **The values of a theory are natural, and an isometry `θ ↦ ε θ + η` of the odd line multiplies
them by `ε ^ n`.** -/
theorem onPath_comp_reparam (Φ : EuclideanFieldTheory n I X) (P : OddPath I X S)
    (f : Supermanifold.Hom T S) (g : OddIsometry (T.functions ⊤)) :
    Φ.onPath ((P.comp f).reparam g) = g.sign ^ n.natAbs * f.onGlobal (Φ.onPath P) :=
  Φ.onPath_comp_reparam P f g

/-- **On a family with several components a theory is the product of its values on them**, by which
the section of the twist with coefficient one multiplies the unit. -/
theorem act_frameSection (Φ : EuclideanFieldTheory n I X) (B : EuclideanBordism I X S) {k : ℕ}
    (φ : B.Frame S k) (hφ : φ.base = .id S) {P : Fin k → OddPath I X S}
    (hP : ∀ i, B.toTarget.comp (φ.map i).map = .ofOddPath (P i)) :
    (Φ.act B).app ⊤ (OddFamily.frameSection B.isProperMap n φ hφ) (Φ.unit S) =
      (List.ofFn fun i => Φ.onPath (P i)).prod • Φ.unit S := by
  let x := OddFamily.frameSection B.isProperMap n φ hφ
  have h : Φ.scalar B ⊤ x = (List.ofFn fun i => Φ.onPath (P i)).prod := by
    have hx := (Φ.pullTo_scalar φ hP le_rfl x).trans ((congrArg (· * _)
      (OddFamily.coeff_frameSection B.isProperMap n φ hφ)).trans (one_mul _))
    obtain ⟨⟨f, m⟩, hm⟩ := φ
    obtain rfl : f = .id S := hφ
    exact (S.restrict_refl _ _).symm.trans hx
  rw [← Φ.unitOn_top]
  exact (Φ.scalar_smul_unitOn x).symm.trans (congrArg (· • _) h)

/-- A theory with the value one on connected families has the value one on all. -/
theorem act_eq_unit : ∀ {Φ : EuclideanFieldTheory 0 𝓘(ℝ) ℝ},
    (∀ {S : Supermanifold.{0}} (P : OddPath 𝓘(ℝ) ℝ S), Φ.onPath P = 1) →
    ∀ {S : Supermanifold.{0}} (B : EuclideanBordism 𝓘(ℝ) ℝ S) {k : ℕ} (φ : B.Frame S k)
      (hφ : φ.base = .id S), (Φ.act B).app ⊤ (OddFamily.frameSection B.isProperMap 0 φ hφ)
        (Φ.unit S) = Φ.unit S :=
  fun {Φ} h {S} B k φ hφ => by
    refine (act_frameSection Φ B φ hφ (P := B.path φ) fun _ => rfl).trans ?_
    rw [funext fun i => h (B.path φ i), List.ofFn_const, List.prod_replicate, one_pow, one_smul]

/-- **In even degree a bordism has a value that is a function on the parameters**, as for theories
without a twist. -/
theorem existsUnique_value (hn : Even n) (Φ : EuclideanFieldTheory n I X)
    (B : EuclideanBordism I X S) : ∃! a : S.functions ⊤, ∀ {T : Supermanifold.{u}} {k : ℕ}
      (φ : B.Frame T k), φ.base.onGlobal a = (List.ofFn fun i => Φ.onPath (B.path φ i)).prod := by
  obtain ⟨a, ha, hu⟩ := (OddFamily.TwistSection.bijective_ofFunction hn B.isProperMap).existsUnique
    (Φ.valueSection B)
  exact ⟨a, fun φ => congrArg (fun s : B.TwistSection n => s.coeff φ) ha, fun b hb =>
    hu b (OddFamily.TwistSection.ext fun φ _ => hb φ)⟩

/-- In odd degree the values on connected families anticommute. -/
theorem onPath_mul_comm (hn : Odd n) (Φ : EuclideanFieldTheory n I X) (P Q : OddPath I X S) :
    Φ.onPath P * Φ.onPath Q = -(Φ.onPath Q * Φ.onPath P) := by
  have h (R : OddPath I X S) : (S.functions ⊤).parity (Φ.onPath R) = -Φ.onPath R := by
    rw [Φ.parity_onPath, hn.neg_one_zpow, neg_one_smul]
  rw [(S.functions ⊤).odd_comm _ _ (h P), h, neg_mul]

/-- No field theory of odd degree has the value one at a point. -/
theorem not_exists_odd_constant : ¬∃ Φ : EuclideanFieldTheory 1 𝓘(ℝ) ℝ,
    Φ.onPath (OddPath.const 𝓘(ℝ) pointSupermanifold (0 : ℝ)) = 1 := by
  rintro ⟨Φ, h⟩
  rw [Checks.onPath_point_eq_zero Φ odd_one] at h
  have h1 := congrArg pointFunctionsEquiv h
  exact zero_ne_one ((map_zero pointFunctionsEquiv).symm.trans
    (h1.trans (map_one pointFunctionsEquiv)))

/-- Acting by zero on every bordism, the empty one too, is no field theory. -/
theorem not_exists_all_zero : ¬∃ Φ : EuclideanFieldTheory 0 𝓘(ℝ) ℝ,
    ∀ {S : Supermanifold.{0}} (B : EuclideanBordism 𝓘(ℝ) ℝ S) U x e, (Φ.act B).app U x e = 0 := by
  rintro ⟨Φ, h⟩
  let B := copies (I := 𝓘(ℝ)) (X := ℝ) (S := pointSupermanifold) (k := 0) isEmptyElim
  have hu : Φ.unit pointSupermanifold = 0 :=
    (Φ.one_act B ⟨fun x => x.1.elim0⟩ ⊤ _).symm.trans (h B ⊤ _ _)
  exact (Φ.isFreeOn_unit _).ne_neg (by rw [hu, neg_zero])

/-- **The value at a point of the manifold is one number**, whatever the parameters are. -/
theorem exists_onPath_const : ∀ Φ : EuclideanFieldTheory 0 𝓘(ℝ) ℝ, ∃ r : ℝ,
    ∀ S : Supermanifold.{0}, Φ.onPath (OddPath.const 𝓘(ℝ) S (0 : ℝ)) = algebraMap ℝ _ r :=
  fun Φ => (Checks.existsUnique_onPath_const Φ 0).exists

/-! ### The empty manifold -/

/-- The unit of the empty manifold is even. -/
theorem parity_unit : ∀ (Φ : EuclideanFieldTheory 0 𝓘(ℝ) ℝ) (S : Supermanifold.{0}),
    (Φ.space S).parity ⊤ (Φ.unit S) = Φ.unit S :=
  fun Φ => Φ.parity_unit

/-- **The families of the empty manifold are pulled back** along maps of the parameters. -/
theorem isPullback_map (Φ : EuclideanFieldTheory n I X) (f : Supermanifold.Hom T S) :
    (Φ.map f).IsPullback :=
  Φ.isPullback_map f

/-- The unit is neutral for the product `m` on the family of `∅ = ∅ ⊔ ∅`. -/
def IsUnital (Φ : EuclideanFieldTheory n I X)
    (m : ModuleSheaf.Bilinear (Φ.space S) (Φ.space S) (Φ.space S)) : Prop :=
  ∀ U x, m.app U ((Φ.space S).restrict le_top (Φ.unit S)) x = x

/-- **A theory is monoidal on objects**: the family of `∅ = ∅ ⊔ ∅` is the tensor square of that of
`∅`, by exactly one product for which the unit is neutral. -/
theorem existsUnique_product (Φ : EuclideanFieldTheory n I X) (S : Supermanifold.{u}) :
    ∃! m : ModuleSheaf.Bilinear (Φ.space S) (Φ.space S) (Φ.space S), m.IsTensor ∧ IsUnital Φ m :=
  Φ.existsUnique_product S

/-! ### Isomorphisms -/

/-- Isomorphic theories have the same values. -/
theorem onPath_eq_of_hom : ∀ {Φ Ψ : EuclideanFieldTheory 0 𝓘(ℝ) ℝ}, (Φ ⟶ Ψ) →
    ∀ {S : Supermanifold.{0}} (P : OddPath 𝓘(ℝ) ℝ S), Φ.onPath P = Ψ.onPath P :=
  fun f _ P => EuclideanFieldTheory.onPath_eq_of_hom f P

/-- Theories with the same values are isomorphic. -/
theorem nonempty_iso : ∀ {Φ Ψ : EuclideanFieldTheory 0 𝓘(ℝ) ℝ},
    (∀ {S : Supermanifold.{0}} (P : OddPath 𝓘(ℝ) ℝ S), Φ.onPath P = Ψ.onPath P) →
      Nonempty (Φ ≅ Ψ) :=
  fun h => ⟨isoOfOnPath h⟩

/-- A theory has only one automorphism. -/
theorem hom_unique : ∀ {Φ : EuclideanFieldTheory 0 𝓘(ℝ) ℝ} (f g : Φ ⟶ Φ), f = g :=
  fun _ _ => Subsingleton.elim _ _

/-- Morphisms are unique and are isomorphisms: **the groupoid of theories is equivalent to a
discrete one.** -/
theorem hom_spec {Φ Ψ : EuclideanFieldTheory n I X} (f g : Φ ⟶ Ψ) : f = g ∧ IsIso f := by
  let e := isoOfOnPath (EuclideanFieldTheory.onPath_eq_of_hom f)
  exact ⟨Subsingleton.elim _ _, Subsingleton.elim e.hom f ▸ inferInstance⟩

/-- **Isomorphic theories may differ**, so that the groupoid is not discrete: `-1` is an isomorphism
from a theory to the one with the opposite unit of the empty manifold. -/
theorem exists_iso_ne (Φ : EuclideanFieldTheory n 𝓘(ℝ) ℝ) :
    ∃ (Ψ : EuclideanFieldTheory n 𝓘(ℝ) ℝ) (_ : Φ ≅ Ψ), Φ ≠ Ψ :=
  ⟨Φ.neg, isoOfOnPath fun P => (Φ.neg_onPath P).symm, Φ.neg_ne⟩

/-- The constant `-1` is even, invertible, natural and commutes with the values of every theory,
but it does not respect the unit, so it is no morphism. -/
theorem neg_one_not_component (Φ : EuclideanFieldTheory n 𝓘(ℝ) ℝ) :
    ¬∃ f : Φ ⟶ Φ, ∀ x, (f.app pointSupermanifold).app ⊤ x = -x := by
  rintro ⟨f, h⟩
  exact (Φ.isFreeOn_unit _).ne_neg ((f.app_unit _).symm.trans (h _))

/-- Isomorphisms respect the products for which the units are neutral. -/
theorem hom_product {Φ Ψ : EuclideanFieldTheory n I X} (f : Φ ⟶ Ψ)
    {m : ModuleSheaf.Bilinear (Φ.space S) (Φ.space S) (Φ.space S)}
    {m' : ModuleSheaf.Bilinear (Ψ.space S) (Ψ.space S) (Ψ.space S)}
    (h : IsUnital Φ m) (h' : IsUnital Ψ m') (U : Opens S.space) (x y : (Φ.space S).sections U) :
    (f.app S).app U (m.app U x y) = m'.app U ((f.app S).app U x) ((f.app S).app U y) := by
  rw [← (Φ.isFreeOn_unit S).coordinate_smul x, m.app_smul_left, h, (f.app S).map_smul,
    (f.app S).map_smul, (f.app S).natural, f.app_unit, m'.app_smul_left, h']

/-- **Naturality follows from the other laws**: linear maps that respect the units are the
components of an isomorphism between theories with the same values. -/
theorem exists_hom_app_eq {Φ Ψ : EuclideanFieldTheory n I X}
    (L : ∀ S : Supermanifold.{u}, ModuleSheaf.Operator (Φ.space S) (Ψ.space S))
    (hu : ∀ S, (L S).app ⊤ (Φ.unit S) = Ψ.unit S)
    (hv : ∀ {S : Supermanifold.{u}} (P : OddPath I X S), Φ.onPath P = Ψ.onPath P) :
    ∃ f : Φ ⟶ Ψ, f.app = L :=
  ⟨homOfOnPath hv, funext fun S => (Φ.isFreeOn_unit S).operator_ext
    (((homOfOnPath hv).app_unit S).trans (hu S).symm)⟩

/-- **Theories have tensor products**: the degrees add, the values on connected families
multiply. -/
theorem exists_tensor {m n : ℤ} (Φ : EuclideanFieldTheory m I X) (Ψ : EuclideanFieldTheory n I X) :
    ∃ Θ : EuclideanFieldTheory (m + n) I X, ∀ {S : Supermanifold.{u}} (P : OddPath I X S),
      Θ.onPath P = Φ.onPath P * Ψ.onPath P := by
  refine ⟨.ofConnected (m + n) (fun P => Φ.onPath P * Ψ.onPath P) (fun P f => ?_) fun {S} P g => ?_,
    fun P => ofConnected_onPath _ _ P⟩
  · rw [Φ.onPath_comp, Ψ.onPath_comp]
    exact (map_mul f.onGlobal.toAlgHom _ _).symm
  · have h : Commute g.sign (Φ.onPath P) := (S.functions ⊤).even_comm _ _ g.parity_sign
    rw [Φ.onPath_reparam, Ψ.onPath_reparam, g.sign_pow_natAbs_add,
      (h.pow_left _).symm.mul_mul_mul_comm]

/-! ### Forms -/

/-- The theory of `dt` on the line has the odd coordinate as its value on every tangent family. -/
theorem onPath_tangent (x : ℝ) :
    (differentialTheory lineCoord).onPath (OddPath.tangent x) = oddCoord ⊤ :=
  (differentialTheory_onPath _ _).trans (OddPathSanity.onGlobal_tangent_id x).2

/-- The theory of `dx ∧ dy` on the plane: of degree zero, its form on the two unit vectors is
one, in every universal family. -/
theorem onPath_plane (U : UniversalOddPath 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :
    (U.forms ((areaTheory (planeCoord (ContinuousLinearMap.fst ℝ ℝ ℝ))
      (planeCoord (ContinuousLinearMap.snd ℝ ℝ ℝ))).onPath U.eval)).1 2 0
        ![((1 : ℝ), (0 : ℝ)), (0, 1)] = 1 := by
  rw [areaTheory_onPath, forms_dx_mul_dy]

/-- A translation of the odd coordinate may change the part free of `θ` of a family of maps to the
line, as over the odd tangent bundle of the plane: there the translation by `dx` takes `y` to
`y + dx dy`. -/
theorem exists_translation_ne : ∃ (S : Supermanifold.{0}) (P : OddPath 𝓘(ℝ) ℝ S)
    (g : OddIsometry (S.functions ⊤)), g.sign = 1 ∧
      ((P.reparam g).onGlobal lineCoord).const ≠ (P.onGlobal lineCoord).const := by
  let U := OddTangent.universalOddPath 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)
  let P : OddPath 𝓘(ℝ) ℝ U.base := U.eval.push (planeCoord (ContinuousLinearMap.snd ℝ ℝ ℝ))
  refine ⟨U.base, P, OddIsometry.ofParts 1
    (U.eval.onGlobal (planeCoord (ContinuousLinearMap.fst ℝ ℝ ℝ))).coeff (map_one _) (one_mul 1)
    (U.eval.parity_onGlobal _).2, rfl, fun h => ?_⟩
  rw [(P.reparam_onGlobal _ lineCoord).1] at h
  have h0 := forms_dx_mul_dy U
  rw [show (U.eval.onGlobal (planeCoord (ContinuousLinearMap.fst ℝ ℝ ℝ))).coeff *
    (U.eval.onGlobal (planeCoord (ContinuousLinearMap.snd ℝ ℝ ℝ))).coeff = 0 from
      add_eq_left.1 h, map_zero] at h0
  exact zero_ne_one h0

/-- **Translations of the odd coordinate are isometries**: there are isometric families of maps to
the line that no reflection alone relates. -/
theorem exists_hom_translation : ∃ (S : Supermanifold.{0}) (P Q : OddPath 𝓘(ℝ) ℝ S),
    Nonempty (single Q ⟶ single P) ∧
      ∀ g : OddIsometry (S.functions ⊤), Q = P.reparam g → g.translation ≠ 0 := by
  obtain ⟨S, P, g, -, hg⟩ := exists_translation_ne
  refine ⟨S, P, P.reparam g, ⟨singleHom (.id S) g rfl⟩, fun g' e hz => hg ?_⟩
  rw [e, (P.reparam_onGlobal _ lineCoord).1, hz, zero_mul, add_zero]

/-- **A form that is not closed is no field theory**: no theory of degree zero gives every family
of maps to the line the part free of `θ` of the coordinate. -/
theorem not_exists_theory_coordinate : ¬∃ Φ : EuclideanFieldTheory 0 𝓘(ℝ) ℝ,
    ∀ (S : Supermanifold.{0}) (P : OddPath 𝓘(ℝ) ℝ S),
      Φ.onPath P = (P.onGlobal lineCoord).const := by
  rintro ⟨Φ, h⟩
  obtain ⟨S, P, g, -, hg⟩ := exists_translation_ne
  refine hg ?_
  rw [← h, ← h, Φ.onPath_reparam, Int.natAbs_zero, pow_zero, one_mul]

/-- **The theories are the closed forms of the parity of the degree**: a function on the universal
family is the value of a theory of degree `n` exactly when its form is closed and has the parity of
`n`. -/
theorem exists_theory_iff_closed [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X]
    [SecondCountableTopology X] (U : UniversalOddPath I X) (n : ℤ) (a : U.base.functions ⊤) :
    (∃ Φ : EuclideanFieldTheory n I X, Φ.onPath U.eval = a) ↔
      (U.forms a).1 ∈ closedFormsOfParity I X n := by
  refine ⟨?_, fun h => U.exists_fieldTheory (U.isTwistInvariant_of_mem h)⟩
  rintro ⟨Φ, rfl⟩
  exact (U.isTwistInvariant_iff (OddTangent.nonempty_universalOddPath _ _) _).1
    (Φ.isTwistInvariant_value U)

/-! ### Pullbacks -/

/-- The pullback along the identity is the theory itself. -/
theorem pullback_id (Φ : EuclideanFieldTheory n I X) : Φ.pullback ⟨id, contMDiff_id⟩ = Φ :=
  rfl

/-- Moving the families over the line by the identity does not change the values of a theory. -/
theorem pullback_id_onPath : ∀ (Φ : EuclideanFieldTheory 0 𝓘(ℝ) ℝ) {S : Supermanifold.{0}}
    (P : OddPath 𝓘(ℝ) ℝ S),
      (Φ.pullback (⟨id, contMDiff_id⟩ : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯)).onPath P = Φ.onPath P :=
  fun _ _ _ => rfl

/-- Pullbacks compose contravariantly. -/
theorem pullback_comp {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {G' : Type*}
    [TopologicalSpace G'] {K : ModelWithCorners ℝ F' G'} {Z : Type u} [TopologicalSpace Z]
    [ChartedSpace G' Z] [IsManifold K ∞ Z] (Φ : EuclideanFieldTheory n I X)
    (g : C^∞⟮J, Y; I, X⟯) (h : C^∞⟮K, Z; J, Y⟯) :
    (Φ.pullback g).pullback h = Φ.pullback (g.comp h) :=
  rfl

/-- The value of the pullback on a connected family is that on the composed family. -/
theorem pullback_onPath (Φ : EuclideanFieldTheory n I X) (g : C^∞⟮J, Y; I, X⟯)
    (P : OddPath J Y S) : (Φ.pullback g).onPath P = Φ.onPath (P.push g) :=
  rfl

/-- The source's theory `E_x`: pulled back along the constant map at `x`, a theory gives every
family its value on the constant family at `x`. -/
theorem pullback_const (Φ : EuclideanFieldTheory n I X) (x : X) (P : OddPath J Y S) :
    (Φ.pullback (⟨fun _ => x, contMDiff_const⟩ : C^∞⟮J, Y; I, X⟯)).onPath P =
      Φ.onPath (OddPath.const I S x) :=
  Φ.pullback_const_onPath x P

/-- **The pullback of the theory of `df` along `g` is the theory of `d(f ∘ g)`.** -/
theorem pullback_differential (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (g : C^∞⟮J, Y; I, X⟯) :
    (differentialTheory f).pullback g = differentialTheory (f.comp g) :=
  rfl

/-- Scaling the line by `c` pulls the theory of `dt` back to that of `c dt`. -/
theorem pullback_scale (c x : ℝ) :
    ((differentialTheory lineCoord).pullback (c • lineCoord)).onPath (OddPath.tangent x) =
      c • oddCoord ⊤ := by
  rw [pullback_differential, differentialTheory_onPath]
  exact (map_smul (OddPath.tangent x).coeffGlobal c lineCoord).trans
    (congrArg (c • ·) (OddPathSanity.onGlobal_tangent_id x).2)

/-- Homotopic maps pull a theory back to concordant theories. -/
theorem isConcordant_pullback_of_homotopic (Φ : EuclideanFieldTheory n I X)
    {g₀ g₁ : C^∞⟮J, Y; I, X⟯} (h : C^∞⟮J.prod 𝓘(ℝ), Y × ℝ; I, X⟯) (h₀ : ∀ y, h (y, 0) = g₀ y)
    (h₁ : ∀ y, h (y, 1) = g₁ y) : (Φ.pullback g₀).IsConcordant (Φ.pullback g₁) := by
  obtain rfl : h.comp (EuclideanFieldTheory.slice J Y 0) = g₀ := ContMDiffMap.ext h₀
  obtain rfl : h.comp (EuclideanFieldTheory.slice J Y 1) = g₁ := ContMDiffMap.ext h₁
  exact ⟨Φ.pullback h, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩

end Supermanifold.TheorySanity

end

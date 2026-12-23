/-
Tests for bordisms of dimension 0|1 and the sections of the twists on them.
-/
import Canon.Lemmas.Checks.Supergeometry.DoubleCircle
import Canon.Lemmas.Checks.Supergeometry.Flips
import Canon.Lemmas.Checks.Supergeometry.PointFamilies
import Canon.Lemmas.Checks.Supergeometry.TwistPowers
import Canon.Lemmas.RefinedNotions.HarmonicSpinors.Powers
import Canon.Lemmas.Supergeometry.OddPermutations
import Canon.Lemmas.Supergeometry.OddPullbacks
import Canon.Supergeometry.EuclideanFieldTheory.Bordism
import Canon.Supergeometry.OddPath.Sanity
import Canon.Lemmas.Supergeometry.OddHarmonicLine

/-!
# Tests for bordisms of dimension `0|1` and sections of the twists

Bordisms have finitely many components over each point of the parameter space, as many as any
locally constant function says; over the circle there is a connected one with two components over
each point.  They have pullbacks, flips and unique disjoint unions, over the ordinary point they are
the finite collections of points of the manifold, and their automorphisms may exchange components
over a part of the parameter space only.

The sections of the twist `T^n` are those of a line bundle, the tensor power of the top exterior
power of the harmonic spinors or of its dual.  It is trivial in even degree, and on the double
covering of the circle it has no nowhere vanishing section in odd degree.  In odd degree the
reflection of the odd line and the exchange of two lines act by `-1`, and the line is odd, so that
sections which pass each other change the sign of their product.
-/

noncomputable section

open TopologicalSpace Set CategoryTheory
open scoped Manifold ContDiff TensorProduct

universe u

namespace Supermanifold.BordismSanity

open SuperCommAlgebra (OddIsometry)
open EuclideanBordism (single singleHom copies)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {S T : Supermanifold.{u}} {n : ℤ}

theorem one_ne_neg_one : (1 : pointSupermanifold.functions ⊤) ≠ -1 := fun h => by
  have h1 := (map_one pointFunctionsEquiv).symm.trans ((congrArg pointFunctionsEquiv h).trans
    ((map_neg pointFunctionsEquiv 1).trans (congrArg Neg.neg (map_one pointFunctionsEquiv))))
  norm_num at h1

theorem oddCoord_ne_zero : oddCoord ⊤ ≠ 0 := fun h => by
  have e := congrFun (congrArg Subtype.val h) ⟨0, ⟨⟨0, trivial⟩, trivial, rfl⟩⟩
  have h1 := congrFun ((ExteriorAlgebra.ι_inj ℝ _ _).1 (e.trans (map_zero _).symm)) 0
  simp at h1

/-! ### Bordisms -/

/-- A bordism has finitely many components over every point of the parameter space. -/
theorem finite_fibre (B : EuclideanBordism I X S) (s : S.space) :
    {y | B.proj.toContinuousMap y = s}.Finite := by
  obtain ⟨V, k, φ, hs, hφ⟩ := OddFamily.exists_frame B.isProperMap s
  refine (finite_range fun i => (φ.map i).map.toContinuousMap ⟨s, hs⟩).subset fun y hy => ?_
  obtain ⟨i, hi, -⟩ := φ.2 ⟨s, hs⟩ y (hy.trans
    (congrArg (fun f : Supermanifold.Hom (S.sub V) S => f.toContinuousMap ⟨s, hs⟩) hφ).symm)
  exact ⟨i, hi⟩

/-- Over the ordinary point a bordism is finite. -/
theorem finite_point : ∀ B : EuclideanBordism 𝓘(ℝ) ℝ pointSupermanifold, Finite B.total.space :=
  fun B => finite_univ_iff.1 ((finite_fibre B basePoint).subset fun _ _ => Subsingleton.elim _ _)

/-- Over the ordinary point a frame has as many members as the family has points. -/
theorem card_frame : ∀ {Y : OddFamily pointSupermanifold} {k : ℕ},
    Y.Frame pointSupermanifold k → Nat.card Y.total.space = k := by
  intro Y k φ
  have h : Function.Bijective fun i => (φ.map i).map.toContinuousMap basePoint :=
    Function.bijective_iff_existsUnique _ |>.2 fun y =>
      φ.2 basePoint y (Subsingleton.elim _ _)
  rw [← Nat.card_congr (Equiv.ofBijective _ h), Nat.card_fin]

/-- **The number of components may vary with the parameters**: every locally constant function is
the number of components of a bordism, and no other is. -/
theorem exists_card_fibre_iff [Nonempty X] {n : S.space → ℕ} :
    (∃ B : EuclideanBordism I X S, ∀ s, Nat.card {y // B.proj y = s} = n s) ↔
      IsLocallyConstant n :=
  Checks.exists_card_fibre_iff

/-- **The connected double covering of the circle**, mapped to `X`, is a bordism with two components
over each point of the circle.  It is no disjoint union of two copies of the product of the odd line
with the circle: it has no frame over the circle. -/
theorem exists_double {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    (u : SheafMap I X Checks.doubleFamily.total) : ∃ B : EuclideanBordism I X Checks.circle,
      (∀ s, Nat.card {y // B.proj y = s} = 2) ∧
        ∀ (k : ℕ) (φ : B.Frame Checks.circle k), φ.base ≠ .id Checks.circle :=
  ⟨⟨Checks.doubleFamily, Checks.isProperMap_doubleFamily, u⟩, Checks.card_fibre_doubleCovering,
    fun _ φ => Checks.base_ne_id φ⟩

/-- **The components may be exchanged over a part of the parameters**: the automorphisms of a union
of two equal families are more than the permutations with isometries of the odd line. -/
theorem exists_exchange (P : OddPath I X S) (V : Clopens S.space) :
    ∃ h : copies (fun _ : Fin 2 => P) ⟶ copies fun _ => P,
      (∀ t ∈ V, ∀ i, h.map ((EuclideanBordism.copiesIncl _ i).map t) =
        (EuclideanBordism.copiesIncl _ (Equiv.swap 0 1 i)).map t) ∧
      ∀ t ∉ V, ∀ i, h.map ((EuclideanBordism.copiesIncl _ i).map t) =
        (EuclideanBordism.copiesIncl _ i).map t :=
  EuclideanBordism.exists_exchange P V

/-- Every bordism has a pullback along every map of the parameters. -/
theorem exists_pullback (B : EuclideanBordism I X S) (f : Supermanifold.Hom T S) :
    ∃ B' : EuclideanBordism I X T, Nonempty (EuclideanBordism.Hom f B' B) :=
  B.exists_pullback f

/-- The trivial family over the line is the pullback of that over a point. -/
theorem nonempty_hom_toPoint : Nonempty (EuclideanBordism.Hom (toPoint (superDomain 1 0 ⊤))
    (single (OddPath.const 𝓘(ℝ) (superDomain 1 0 ⊤) (0 : ℝ)))
      (single (OddPath.const 𝓘(ℝ) pointSupermanifold (0 : ℝ)))) :=
  ⟨singleHom _ 1 ((Checks.const_comp _ _).symm.trans (OddPath.reparam_one _).symm)⟩

/-- **The flip** of a bordism is an automorphism over the flip of the parameters. -/
theorem exists_flip (B : EuclideanBordism I X S) :
    ∃ h : EuclideanBordism.Hom (parityHom S) B B, h.map = parityHom B.total :=
  ⟨B.flip, rfl⟩

/-- **Any two bordisms have a disjoint union**, and only one up to a unique isometry over `X`. -/
theorem exists_union_unique (B₁ B₂ : EuclideanBordism I X S) :
    ∃ (B : EuclideanBordism I X S) (w : EuclideanBordism.Union B₁ B₂ B),
      ∀ (B' : EuclideanBordism I X S) (w' : EuclideanBordism.Union B₁ B₂ B'), ∃! k : B ⟶ B',
        k.map.comp w.left.map = w'.left.map ∧ k.map.comp w.right.map = w'.right.map := by
  obtain ⟨B, i₁, i₂, h⟩ := EuclideanBordism.exists_isUnion B₁ B₂
  exact ⟨B, ⟨i₁, i₂, h⟩, fun B' w' => h.existsUnique_map w'.isUnion⟩

/-- Over the ordinary point the components of a disjoint union at a point of the line are those of
its parts. -/
theorem card_union : ∀ {B₁ B₂ B : EuclideanBordism 𝓘(ℝ) ℝ pointSupermanifold},
    EuclideanBordism.Union B₁ B₂ B → ∀ x : ℝ, Nat.card {y // B.toTarget.toContinuousMap y = x} =
      Nat.card {y // B₁.toTarget.toContinuousMap y = x} +
        Nat.card {y // B₂.toTarget.toContinuousMap y = x} := by
  intro B₁ B₂ B w x
  have := finite_point B₁
  have := finite_point B₂
  have h₁ (y) : B.toTarget.toContinuousMap (w.left.map.toContinuousMap y) =
      B₁.toTarget.toContinuousMap y :=
    congrArg (fun F : SheafMap 𝓘(ℝ) ℝ B₁.total => F.toContinuousMap y) w.isUnion.2.1
  have h₂ (y) : B.toTarget.toContinuousMap (w.right.map.toContinuousMap y) =
      B₂.toTarget.toContinuousMap y :=
    congrArg (fun F : SheafMap 𝓘(ℝ) ℝ B₂.total => F.toContinuousMap y) w.isUnion.2.2
  rw [← Nat.card_sum]
  refine Nat.card_congr (((Equiv.ofBijective _ w.isUnion.1).subtypeEquiv fun c => ?_).symm.trans
    (Equiv.subtypeSum (p := Sum.elim (fun y => B₁.toTarget.toContinuousMap y = x)
      fun y => B₂.toTarget.toContinuousMap y = x)))
  rcases c with y | y
  exacts [(h₁ y).symm ▸ Iff.rfl, (h₂ y).symm ▸ Iff.rfl]

/-- Constant families at two points are not isometric: isometries commute with the maps to `X`. -/
theorem isEmpty_hom_const :
    IsEmpty (single (OddPath.const 𝓘(ℝ) (superDomain 0 0 ⊤) (0 : ℝ)) ⟶
      single (OddPath.const 𝓘(ℝ) (superDomain 0 0 ⊤) (1 : ℝ))) :=
  ⟨fun h => one_ne_zero (α := ℝ) (congrArg
    (fun F : SheafMap 𝓘(ℝ) ℝ (oddLine (superDomain 0 0 ⊤)) => F.toContinuousMap ⟨0, trivial⟩)
    h.toTarget_comp)⟩

/-- The tangent family and the constant one have the same points, but they are not isometric:
isometries commute with the maps of supermanifolds to `X`. -/
theorem isEmpty_hom_tangent :
    IsEmpty (single (OddPath.tangent 0) ⟶ single (OddPath.const 𝓘(ℝ) oddPoint (0 : ℝ))) := by
  refine ⟨fun h => oddCoord_ne_zero ?_⟩
  obtain ⟨g, hg, -⟩ := EuclideanBordism.exists_eq_reparam h
  refine (OddPathSanity.onGlobal_tangent_id 0).2.symm.trans ((congrArg (fun P : OddPath _ _ _ =>
    (P.onGlobal lineCoord).coeff) hg).trans ((OddPath.reparam_onGlobal _ g lineCoord).2.trans ?_))
  rw [Checks.const_comp, OddPathSanity.onGlobal_const]
  exact mul_zero _

/-- **Over the ordinary point the bordisms are the finite collections of points of the manifold**:
two are isometric exactly when they have equally many components at each point of `X`. -/
theorem nonempty_hom_point_iff {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    (B B' : EuclideanBordism I X pointSupermanifold) : Nonempty (B ⟶ B') ↔ ∀ x,
      Nat.card {y // B.toTarget.toContinuousMap y = x} =
        Nat.card {y // B'.toTarget.toContinuousMap y = x} :=
  Checks.nonempty_hom_point_iff B B'

/-- Over the ordinary point isometric bordisms have equally many components. -/
theorem card_eq_of_hom : ∀ {B B' : EuclideanBordism 𝓘(ℝ) ℝ pointSupermanifold}, (B ⟶ B') →
    Nat.card B.total.space = Nat.card B'.total.space :=
  fun h => Nat.card_congr (Equiv.ofBijective _ h.bijective)

/-- A point of the line, as a bordism over the ordinary point, has exactly two automorphisms: the
identity and the reflection of the odd line. -/
theorem card_automorphisms_point (x : ℝ) :
    Nat.card (single (OddPath.const 𝓘(ℝ) pointSupermanifold x) ⟶
      single (OddPath.const 𝓘(ℝ) pointSupermanifold x)) = 2 := by
  let P := OddPath.const 𝓘(ℝ) pointSupermanifold x
  let a (g : OddIsometry (pointSupermanifold.functions ⊤)) : single P ⟶ single P :=
    singleHom (.id _) g (Checks.eq_const_of_point ((P.comp (.id _)).reparam g)).symm
  refine Nat.card_eq_two_iff.2 ⟨a 1, a (.reflection _), fun e => one_ne_neg_one ?_,
    eq_univ_of_forall fun k => ?_⟩
  · exact (OddFamily.sign_lineIsometry _ _).symm.trans ((congrArg (fun h : single P ⟶ single P =>
      h.toIsometry.sign) e).trans (OddFamily.sign_lineIsometry _ _))
  · obtain ⟨g, -, hg⟩ := EuclideanBordism.exists_eq_reparam k
    obtain rfl : k = a g := EuclideanBordism.Hom.ext (congrArg (·.map) hg)
    exact (SuperCommAlgebra.OddSanity.eq_refl_or_reflection _ pointFunctionsEquiv g).imp
      (congrArg a) (congrArg a)

/-! ### Sections of the twist -/

open OddFamily (Isometry TwistSection)

/-- The frame of the trivial family that consists of the identity. -/
def lineFrame (S : Supermanifold.{u}) : (OddFamily.line S).Frame S 1 :=
  ⟨⟨.id S, fun _ => .id _⟩, fun _ _ h => ⟨0, h.symm, fun _ _ => Subsingleton.elim _ _⟩⟩

/-- The exchange of two lines has the multiplier `-1` in degree one. -/
theorem multiplier_exchange :
    OddFamily.multiplier 1 (Equiv.swap (0 : Fin 2) 1)
      (fun _ => OddFamily.Isometry.id (.line pointSupermanifold)) = -1 := by
  have h : (OddFamily.Isometry.id (.line pointSupermanifold)).sign = 1 :=
    congrArg SuperCommAlgebra.ThetaPair.coeff (Hom.onGlobal_id_apply (oddTheta ⊤))
  simp [OddFamily.multiplier, h]

/-- The reflection of a line has the multiplier `-1` in degree one. -/
theorem multiplier_reflection : OddFamily.multiplier 1 (1 : Equiv.Perm (Fin 1))
    (fun _ => OddFamily.lineIsometry (.id pointSupermanifold) (.reflection _)) = -1 :=
  (OddFamily.multiplier_one 1 _).trans ((pow_one _).trans (OddFamily.sign_lineIsometry _ _))

/-- **The cocycle condition**: the multiplier of a composite is the product of the multipliers. -/
theorem multiplier_comp (n : ℤ) {R : Supermanifold.{u}} {f : Supermanifold.Hom T S}
    {g : Supermanifold.Hom R T} {k : ℕ} (σ τ : Equiv.Perm (Fin k))
    (e : Fin k → OddFamily.Isometry f (.line T) (.line S))
    (e' : Fin k → OddFamily.Isometry g (.line R) (.line T)) :
    OddFamily.multiplier n (σ * τ) (fun i => (e (τ i)).comp (e' i)) =
      OddFamily.multiplier n τ e' * g.onGlobal (OddFamily.multiplier n σ e) :=
  OddFamily.multiplier_comp n σ τ e e'

/-- In odd degree the coefficient of a section changes its sign when two components are
exchanged. -/
theorem coeff_swap (hn : Odd n) {Y : OddFamily S} (s : Y.TwistSection n) (φ : Y.Frame T 2) :
    s.coeff (φ.reparam (Equiv.swap 0 1) fun _ => 1) = -s.coeff φ := by
  rw [TwistSection.coeff_reparam, Equiv.Perm.sign_swap (by decide)]
  simp [(Int.natAbs_odd.2 hn).neg_one_pow]

/-- In odd degree the coefficient of a section changes its sign when a line is reflected. -/
theorem coeff_reflection (hn : Odd n) {Y : OddFamily S} (s : Y.TwistSection n) (φ : Y.Frame T 1) :
    s.coeff (φ.reparam 1 fun _ => .reflection _) = -s.coeff φ := by
  have h : (OddIsometry.reflection (T.functions ⊤)).sign = -1 := rfl
  rw [TwistSection.coeff_reparam]
  simp [h, (Int.natAbs_odd.2 hn).neg_one_pow]

/-- In degree zero there is a section that is one in all frames. -/
theorem exists_section_eq_one : ∃ s : (OddFamily.line pointSupermanifold).TwistSection 0,
    ∀ {T : Supermanifold.{0}} {k : ℕ} (φ : (OddFamily.line pointSupermanifold).Frame T k),
      s.coeff φ = 1 :=
  ⟨TwistSection.ofFunction .zero _ 1, fun φ => map_one φ.base.onGlobal.toAlgHom⟩

/-- No section of `T^1` on a line is one in all frames: the reflected frame changes the sign. -/
theorem not_exists_section_eq_one :
    ¬∃ s : (OddFamily.line pointSupermanifold).TwistSection 1, ∀ {T : Supermanifold.{0}} {k : ℕ}
      (φ : (OddFamily.line pointSupermanifold).Frame T k), s.coeff φ = 1 := by
  rintro ⟨s, h⟩
  exact one_ne_neg_one ((h _).symm.trans ((coeff_reflection odd_one s (lineFrame _)).trans
    (congrArg Neg.neg (h _))))

/-- **The twist is a line bundle**: the sections over an open set with a frame are the functions on
this set. -/
theorem bijective_coeff (n : ℤ) {Y : OddFamily S} {U : Opens S.space} {k : ℕ}
    (φ : Y.Frame (S.sub U) k) (hφ : φ.base = S.incl U) (h : φ.IsOver U) :
    Function.Bijective fun s : Y.TwistSection n U => s.coeff φ h :=
  TwistSection.bijective_coeff_sub n φ hφ h

/-- There is only one section over the empty set. -/
theorem subsingleton_bot : ∀ {Y : OddFamily pointSupermanifold},
    Subsingleton (Y.TwistSection 0 ⊥) :=
  ⟨fun s t => TwistSection.ext fun {T k} φ h => by
    have : IsEmpty T.space := ⟨fun t => h (x := t) trivial⟩
    exact Subsingleton.elim _ _⟩

/-- Sections that agree on the overlaps of open sets can be glued. -/
theorem existsUnique_glue {Y : OddFamily S} {ι : Type u} (U : ι → Opens S.space)
    (x : ∀ i, Y.TwistSection n (U i)) (hx : ∀ i j, (x i).restrict (inf_le_left : U i ⊓ U j ≤ U i) =
      (x j).restrict (inf_le_right : U i ⊓ U j ≤ U j)) :
    ∃! y : Y.TwistSection n (iSup U), ∀ i, y.restrict (le_iSup U i) = x i :=
  TwistSection.existsUnique_glue U x hx

/-- **In even degree the line bundle is trivial**: the sections on a bordism are the functions on
the parameters. -/
theorem bijective_ofFunction (hn : Even n) (B : EuclideanBordism I X S) (U : Opens S.space) :
    Function.Bijective (TwistSection.ofFunction (U := U) hn B.toOddFamily) :=
  TwistSection.bijective_ofFunction hn B.isProperMap

open RefinedNotions (HarmonicSpinor evenElements) in
/-- **The sections of `T^{-1}` are the alternating forms of top degree on the harmonic spinors**, over
all parameters: the value of the form at harmonic spinors is in each frame the coefficient of the
section times their determinant. -/
theorem exists_equiv_topForms (B : EuclideanBordism I X S) {U : Opens S.space} {k : ℕ}
    (hk : ∀ s ∈ U, (B.proj.toContinuousMap ⁻¹' {s}).ncard = k) :
    ∃ e : B.TwistSection (-1) U ≃ₗ[S.functions U]
        HarmonicSpinor B.toOddFamily U [⋀^Fin k]→ₗ[evenElements (S.functions U)] S.functions U,
      ∀ (s : B.TwistSection (-1) U) (ψ : Fin k → HarmonicSpinor B.toOddFamily U)
        {T : Supermanifold.{u}} (φ : B.Frame T k) (h : φ.IsOver U), φ.base.pullTo h (e s ψ) =
          s.coeff φ h * (Matrix.of fun i j => (ψ i).coeff (φ.map j) h).det :=
  RefinedNotions.exists_equiv_topForms B.isProperMap hk

open RefinedNotions (HarmonicSpinor evenElements DetLine) in
open scoped TensorProduct in
/-- **The twists are the tensor powers of the top exterior power of the harmonic spinors and of its
dual**: over an open set with a frame this holds for the sections, with their grading. -/
theorem exists_equiv_tensorPower (B : EuclideanBordism I X S) {U : Opens S.space} {k : ℕ}
    (φ₀ : B.Frame (S.sub U) k) (hφ₀ : φ₀.base = S.incl U) (m : ℕ) :
    (∃ e : S.functions U ⊗[evenElements (S.functions U)]
        (⨂[evenElements (S.functions U)]^m (DetLine B.toOddFamily U k)) ≃ₗ[S.functions U]
          B.TwistSection m U,
      (∀ (c : S.functions U) (ψ : Fin m → Fin k → HarmonicSpinor B.toOddFamily U)
        {T : Supermanifold.{u}} (φ : B.Frame T k) (h : φ.IsOver U),
          (e (c ⊗ₜ PiTensorProduct.tprod _ fun a => exteriorPower.ιMulti _ k (ψ a))).coeff φ h =
            (∏ a, HarmonicSpinor.det φ h (ψ a)) • φ.base.pullTo h c) ∧
      ∀ c x, (e (c ⊗ₜ x)).parity = (-1 : ℤ) ^ (m * k) • e ((S.functions U).parity c ⊗ₜ x)) ∧
    ∃ e : S.functions U ⊗[evenElements (S.functions U)] (⨂[evenElements (S.functions U)]^m
        (Module.Dual (evenElements (S.functions U)) (DetLine B.toOddFamily U k)))
          ≃ₗ[S.functions U] B.TwistSection (-m) U,
      (∀ (c : S.functions U) (α : Fin m → Module.Dual _ (DetLine B.toOddFamily U k))
        (ψ : Fin m → Fin k → HarmonicSpinor B.toOddFamily U) {T : Supermanifold.{u}}
        (φ : B.Frame T k) (h : φ.IsOver U), (∏ a, HarmonicSpinor.det φ h (ψ a)) •
          (e (c ⊗ₜ PiTensorProduct.tprod _ α)).coeff φ h =
            φ.base.pullTo h ((∏ a, α a (exteriorPower.ιMulti _ k (ψ a))) • c)) ∧
      ∀ c x, (e (c ⊗ₜ x)).parity = (-1 : ℤ) ^ (m * k) • e ((S.functions U).parity c ⊗ₜ x) :=
  RefinedNotions.exists_equiv_tensorPower B.isProperMap φ₀ hφ₀ m

/-- **In odd degree the line bundle may be twisted**: on the double covering of the circle every
section has a zero, in a frame over the line that covers the circle. -/
theorem exists_evalAt_coeff_eq_zero (hn : Odd n) (s : Checks.doubleFamily.TwistSection n) :
    ∃ x : (⊤ : Opens realLine.space), realLine.evalAt x (s.coeff Checks.doubleFrame) = 0 :=
  Checks.exists_evalAt_coeff_eq_zero hn s

/-- **Sections of `T^m` and `T^n` have a product in `T^(m+n)`**, in which the odd lines of the
second factor pass those of the first. -/
theorem existsUnique_tensor_section {m n : ℤ} {Y : OddFamily S} (s : Y.TwistSection m)
    (t : Y.TwistSection n) : ∃! r : Y.TwistSection (m + n), ∀ {T : Supermanifold.{u}} {k : ℕ}
      (φ : Y.Frame T k), r.coeff φ = (-1 : ℤ) ^ (m.natAbs * n.natAbs * k.choose 2) •
        (s.coeff φ * (T.functions ⊤).parity^[m.natAbs * k] (t.coeff φ)) :=
  ⟨s.tensor t, fun _ => rfl, fun _ h => TwistSection.ext fun φ _ => h φ⟩

/-- **The lines are those of harmonic spinors**: near each point of the parameters, if these have no
odd coordinates, the harmonic spinors on a bordism have a finite basis, the line of `T^1` is their
top exterior power, and the line of `T^{-1}` is its dual. -/
theorem exists_harmonicSpinor_equiv (hS : S.oddDim = 0) (B : EuclideanBordism I X S) (s : S.space) :
    ∃ (V : Opens S.space) (k : ℕ), s ∈ V ∧
      Nonempty (Module.Basis (Fin k) (S.functions V).evenSubalgebra (B.HarmonicSpinor V)) ∧
      Nonempty (B.TwistSection 1 V ≃ₗ[(S.functions V).evenSubalgebra]
        ⋀[(S.functions V).evenSubalgebra]^k (B.HarmonicSpinor V)) ∧
      Nonempty (B.TwistSection (-1) V ≃ₗ[(S.functions V).evenSubalgebra]
        Module.Dual (S.functions V).evenSubalgebra
          (⋀[(S.functions V).evenSubalgebra]^k (B.HarmonicSpinor V))) := by
  obtain ⟨V, k, hs, hb, h, h'⟩ :=
    OddFamily.HarmonicSpinor.exists_basis_and_bijective hS B.isProperMap s
  exact ⟨V, k, hs, hb, ⟨(LinearEquiv.ofBijective _ h).symm⟩, ⟨LinearEquiv.ofBijective _ h'⟩⟩

/-- The exterior product of `k` harmonic spinors is the section of `T^1` with the determinant of
their values as its coefficient in a frame with `k` members. -/
theorem coeff_ofExterior {Y : OddFamily S} {U : Opens S.space} {k : ℕ}
    (a : Fin k → Y.HarmonicSpinor U) (φ : Y.Frame T k) (h : φ.IsOver U) :
    TwistSection.coeff (OddFamily.HarmonicSpinor.ofExterior Y U k (exteriorPower.ιMulti _ k a))
        φ h =
      (Matrix.det (.of fun i j => (a i).value (φ.map j) h)).1 := by
  rw [OddFamily.HarmonicSpinor.ofExterior_ιMulti]
  exact OddFamily.HarmonicSpinor.coeff_product a φ h

/-- **The other twists are tensor powers**: the line of `T^(m+n)` is the tensor product of those of
`T^m` and `T^n`. -/
theorem exists_tensor_equiv (hS : S.oddDim = 0) {Y : OddFamily S} {U : Opens S.space} {k : ℕ}
    (φ : Y.Frame (S.sub U) k) (hφ : φ.base = S.incl U) (m n : ℤ) :
    ∃ e : Y.TwistSection m U ⊗[(S.functions U).evenSubalgebra] Y.TwistSection n U
        ≃ₗ[(S.functions U).evenSubalgebra] Y.TwistSection (m + n) U,
      ∀ s t (h : φ.IsOver U), (e (s ⊗ₜ t)).coeff φ h = s.coeff φ h * t.coeff φ h :=
  ⟨LinearEquiv.ofBijective _ (TwistSection.bijective_lift_timesMap hS φ hφ m n), fun _ _ _ => rfl⟩

/-- An odd function times the section with coefficient one has this function as its coefficient. -/
theorem exists_oddCoord_smul : ∃ s : (OddFamily.line oddPoint).TwistSection 1,
    s.coeff (lineFrame _) = 1 ∧ (oddCoord ⊤ • s).coeff (lineFrame _) = oddCoord ⊤ := by
  obtain ⟨s, hs⟩ := TwistSection.exists_coeff_eq 1 (lineFrame oddPoint) rfl 1
  exact ⟨s, hs, (congrArg₂ (· * ·) (Hom.onGlobal_id_apply _) hs).trans (mul_one _)⟩

/-- **The twist of degree one has an odd line for each component**: the section with coefficient one
on a line is odd. -/
theorem exists_parity_eq_neg : ∃ s : (OddFamily.line pointSupermanifold).TwistSection 1,
    s.coeff (lineFrame _) = 1 ∧ s.parity = -s := by
  obtain ⟨s, hs⟩ := TwistSection.exists_coeff_eq 1 (lineFrame pointSupermanifold) rfl 1
  refine ⟨s, hs, (TwistSection.bijective_coeff 1 (lineFrame _) rfl).1 ?_⟩
  refine (congrArg (fun a => (-1) ^ 1 * (pointSupermanifold.functions ⊤).parity a) hs).trans ?_
  refine Eq.trans ?_ (congrArg Neg.neg hs).symm
  simp

/-- **The twist takes disjoint unions to products**: sections on the two parts of a disjoint union
have exactly one product. -/
theorem existsUnique_isProduct : ∀ {S : Supermanifold.{0}} {n : ℤ} {Y₁ Y₂ Y : OddFamily S}
    {U : Opens S.space} {i₁ : Isometry (.id S) Y₁ Y} {i₂ : Isometry (.id S) Y₂ Y},
      IsProperMap Y₁.proj.toContinuousMap → IsProperMap Y₂.proj.toContinuousMap →
        Function.Bijective (Sum.elim i₁.map.toContinuousMap i₂.map.toContinuousMap) →
          ∀ (s₁ : Y₁.TwistSection n U) (s₂ : Y₂.TwistSection n U),
            ∃! s : Y.TwistSection n U, TwistSection.IsProduct i₁ i₂ s₁ s₂ s :=
  fun h₁ h₂ h s₁ s₂ => TwistSection.existsUnique_isProduct h₁ h₂ h s₁ s₂

/-- The family without points. -/
def emptyFamily (S : Supermanifold.{u}) : OddFamily S :=
  .disjointUnion (ι := Fin 0) (fun _ => .line S) (p := S.evenDim) (q := S.oddDim + 1)
    (fun _ => rfl) fun _ => rfl

/-- **The lines are odd**: a function on the parameters is a section on the family without points,
and an odd one that passes the section with coefficient one on a line changes its sign. -/
theorem exists_isProduct_neg : ∃ (i : Isometry (.id _) (emptyFamily oddPoint) (.line oddPoint))
    (s : (OddFamily.line oddPoint).TwistSection 1) (t : (emptyFamily oddPoint).TwistSection 1),
      s.coeff (lineFrame _) = 1 ∧
        (∀ φ : (emptyFamily oddPoint).Frame oddPoint 0, t.coeff φ = φ.base.onGlobal (oddCoord ⊤)) ∧
          TwistSection.IsProduct (.id _) i s t (-(oddCoord ⊤ • s)) := by
  have h₀ : IsEmpty (emptyFamily oddPoint).total.space :=
    inferInstanceAs (IsEmpty (Σ _ : Fin 0, oddPoint.space))
  have h₁ : (Hom.id oddPoint).onGlobal (oddCoord ⊤) = oddCoord ⊤ := Hom.onGlobal_id_apply _
  obtain ⟨s, hs⟩ := TwistSection.exists_coeff_eq 1 (lineFrame oddPoint) rfl 1
  let t : (emptyFamily oddPoint).TwistSection 1 := oddCoord ⊤ • .one 1 _ h₀
  let φ₀ : (emptyFamily oddPoint).Frame oddPoint 0 :=
    ⟨⟨.id _, Fin.elim0⟩, fun _ x => (h₀.false x).elim⟩
  have ht : t.coeff φ₀ = oddCoord ⊤ := (mul_one _).trans h₁
  let i : Isometry (.id _) (emptyFamily oddPoint) (.line oddPoint) :=
    OddFamily.disjointUnionDesc (Y := fun _ : Fin 0 => .line oddPoint) fun i => i.elim0
  obtain ⟨r, hr, -⟩ := TwistSection.existsUnique_isProduct (i₁ := .id _) (i₂ := i) isProperMap_id
    (isProperMap_sigma fun _ : Fin 0 => isProperMap_id (X := oddPoint.space))
    ⟨(Sum.elim_injective ..).2 ⟨Function.injective_id, fun x => (h₀.false x).elim,
      fun _ y => (h₀.false y).elim⟩, fun x => ⟨.inl x, rfl⟩⟩ s t
  have e : r.coeff (lineFrame oddPoint) = -oddCoord ⊤ := by
    have := hr (lineFrame _) φ₀ (lineFrame _) le_rfl le_rfl le_rfl ⟨rfl, fun _ => rfl⟩
      ⟨rfl, Fin.rec0⟩
    rw [hs, ht, one_mul] at this
    exact this.trans (parity_oddCoord ⊤)
  have e' : r = -(oddCoord ⊤ • s) := (TwistSection.bijective_coeff 1 (lineFrame oddPoint) rfl).1
    (e.trans (congrArg Neg.neg ((congrArg₂ (· * ·) h₁ hs).trans (mul_one _)).symm))
  exact ⟨i, s, t, hs, fun φ => mul_one _, fun {_ _ _} => e' ▸ hr⟩

/-- **The sign rule**: the products of two homogeneous sections in either order differ by the sign
of their degrees. -/
theorem isProduct_comm {B₁ B₂ B : EuclideanBordism I X S}
    {i₁ : Isometry (.id S) B₁.toOddFamily B.toOddFamily}
    {i₂ : Isometry (.id S) B₂.toOddFamily B.toOddFamily} (hi : EuclideanBordism.IsUnion i₁ i₂)
    {s₁ : B₁.TwistSection n} {s₂ : B₂.TwistSection n} {s s' : B.TwistSection n} {p q : ℕ}
    (h : TwistSection.IsProduct i₁ i₂ s₁ s₂ s) (h' : TwistSection.IsProduct i₂ i₁ s₂ s₁ s')
    (hp : s₁.parity = (-1 : ℤ) ^ p • s₁) (hq : s₂.parity = (-1 : ℤ) ^ q • s₂) :
    s = (-1 : ℤ) ^ (p * q) • s' :=
  h.comm B₁.isProperMap B₂.isProperMap hi.1 h' hp hq

end Supermanifold.BordismSanity

end

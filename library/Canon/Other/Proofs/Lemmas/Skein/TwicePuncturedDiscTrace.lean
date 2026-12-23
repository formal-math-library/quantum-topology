import Canon.Other.Proofs.CharacterVariety.Basic
import Canon.Other.Proofs.Lemmas.Skein.LoopClass
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.Basic
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.PlaneCoordinate
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.PunctureDirection
import Canon.Other.Proofs.Skein.LoopClass
import Canon.Other.Proofs.Skein.TwicePuncturedDisc
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Homotopy.Lifting

/-!
# A representation that sees the left loop of the twice-punctured disc

The twice-punctured disc is path connected, and the direction seen from the left puncture maps it
to the circle, so that a diagonal representation of the group of the circle gives the left loop a
trace other than two.
-/

noncomputable section

open scoped Manifold ContDiff MatrixGroups
open Real TopologicalSpace CategoryTheory

namespace Canon.Skein.TwicePuncturedDisc

open CharacterVariety

lemma pathConnectedSpace_twicePuncturedDisc : PathConnectedSpace twicePuncturedDisc := by
  let P : Set ℂ := {punctureCoord, -punctureCoord}
  have himg : Complex.equivRealProdCLM '' (discSqueeze 1 '' Pᶜ) =
      (twicePuncturedDisc : Set (ℝ × ℝ)) := by
    ext q
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      simp only [P, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
      exact discSqueeze_one_mem_planeRegion.2 hz
    · intro hq
      have hm : Complex.equivRealProdCLM.symm q ∈ planeRegion := by simpa [planeRegion] using hq
      have h4 := discSqueeze_planeCoord (mem_planeRegion.1 hm).1
      refine ⟨_, ⟨planeCoord (Complex.equivRealProdCLM.symm q), ?_, h4⟩, by simp⟩
      simp only [P, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      rw [← h4] at hm
      exact discSqueeze_one_mem_planeRegion.1 hm
  refine isPathConnected_iff_pathConnectedSpace.1 ?_
  show IsPathConnected (twicePuncturedDisc : Set (ℝ × ℝ))
  rw [← himg]
  exact (((Set.toFinite P).countable.isPathConnected_compl_of_one_lt_rank (by simp)).image
    (contDiff_discSqueeze.continuous.comp (continuous_const.prodMk continuous_id))).image
    Complex.equivRealProdCLM.continuous

/-- The direction of a point seen from the left puncture. -/
def direction : C(twicePuncturedDisc, Circle) :=
  ⟨punctureDirection notMem_puncture_left, continuous_punctureDirection _⟩

lemma direction_loopLeft (t : ℝ) : direction (loopLeft t) = Circle.exp (2 * π * t) := by
  apply Subtype.ext
  have e : axisOffset (-2) (circlePoint (-2) 1 t) = (Circle.exp (2 * π * t) : ℂ) := by
    apply Complex.ext <;> simp [axisOffset, circlePoint, Complex.exp_re, Complex.exp_im]
  show axisOffset (-2) (circlePoint (-2) 1 t) / (‖axisOffset (-2) (circlePoint (-2) 1 t)‖ : ℂ) = _
  rw [e]
  simp [Complex.norm_exp]

/-- Continuous maps carry represented elements to represented elements. -/
lemma loopRepresents_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {γ : ℝ → X} {x₀ : X} {y₀ : Y} (hy : f x₀ = y₀) {g : FundamentalGroup X x₀}
    (h : LoopRepresents γ g) : LoopRepresents (f ∘ γ) (FundamentalGroup.mapOfEq f hy g) :=
  h.mapOfEq f hy

/-- The diagonal matrix with entries `exp a`, `exp (-a)`. -/
def diagExp : Multiplicative ℝ →* SL(2, ℂ) where
  toFun a := ⟨!![Complex.exp a.toAdd, 0; 0, Complex.exp (-a.toAdd)], by
    simp [Matrix.det_fin_two, ← Complex.exp_add]⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    refine Subtype.ext (Eq.trans ?_ (Matrix.SpecialLinearGroup.coe_mul _ _).symm)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Complex.exp_add, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

lemma trace_diagExp (a : Multiplicative ℝ) :
    (diagExp a : Matrix (Fin 2) (Fin 2) ℂ).trace =
      Complex.exp a.toAdd + Complex.exp (-a.toAdd) := by
  show Matrix.trace !![Complex.exp a.toAdd, 0; 0, Complex.exp (-a.toAdd)] = _
  simp [Matrix.trace_fin_two]

/-- A representation of the group of the circle with trace `2` at the identity alone. -/
def circleRep : FundamentalGroup Circle 1 →* SL(2, ℂ) :=
  diagExp.comp (((AddSubgroup.zmultiples (2 * π)).subtype.toMultiplicative).comp
    (MulOpposite.opMulEquiv.symm.toMonoidHom.comp
      (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv
        ⟨0, Circle.exp_zero⟩).toMonoidHom))

lemma character_circleRep_ne_two {g : FundamentalGroup Circle 1} (hg : g ≠ 1) :
    character circleRep g ≠ 2 := by
  intro h
  set a : ℝ := ((MulOpposite.opMulEquiv.symm
    (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv
      ⟨0, Circle.exp_zero⟩ g)).toAdd).1 with ha
  have ha0 : a ≠ 0 := by
    intro h0
    apply hg
    apply (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv ⟨0, Circle.exp_zero⟩).injective
    rw [map_one]
    apply MulOpposite.opMulEquiv.symm.injective
    rw [map_one]
    exact Multiplicative.toAdd.injective (Subtype.ext h0)
  have h' : Complex.exp a + Complex.exp (-a) = 2 := (trace_diagExp _).symm.trans h
  have hr : Real.cosh a = 1 := by
    rw [Real.cosh_eq]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp] at h'
    have : Real.exp a + Real.exp (-a) = 2 := by exact_mod_cast h'
    linarith
  exact (Real.one_lt_cosh.2 ha0).ne' hr

/-- The curve once round the circle does not represent the neutral element. -/
lemma not_loopRepresents_exp_one :
    ¬ LoopRepresents (fun t : ℝ => Circle.exp (2 * π * t)) (1 : FundamentalGroup Circle 1) := by
  rintro ⟨ℓ, p, hℓ, h⟩
  have e : Path.Homotopic.Quotient.mk ℓ = Path.Homotopic.Quotient.mk (Path.refl _) := by
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h
    let P : FundamentalGroupoid.mk (1 : Circle) ⟶ FundamentalGroupoid.mk (Circle.exp (2 * π * 0)) :=
      Path.Homotopic.Quotient.mk p
    let L : FundamentalGroupoid.mk (Circle.exp (2 * π * 0)) ⟶
      FundamentalGroupoid.mk (Circle.exp (2 * π * 0)) := Path.Homotopic.Quotient.mk ℓ
    have h' : (P ≫ L) ≫ CategoryTheory.Groupoid.inv P = 𝟙 _ := h.symm
    have h'' := congrArg (fun q => CategoryTheory.Groupoid.inv P ≫ q ≫ P) h'
    show L = 𝟙 _
    simpa [CategoryTheory.Groupoid.inv_eq_inv] using h''
  let lift : C(unitInterval, ℝ) := ⟨fun t => 2 * π * t, by fun_prop⟩
  have key := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel
    (γ₀ := ℓ.toContinuousMap) (γ₁ := (Path.refl (Circle.exp (2 * π * 0))).toContinuousMap)
    (Path.Homotopic.Quotient.eq.mp e) 0 (by simp) (by simp)
  have hl : Circle.isCoveringMap_exp.liftPath ℓ.toContinuousMap 0 (by simp) = lift :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' (by simp)).mpr
      ⟨by ext t; exact congrArg Subtype.val (hℓ t).symm, by simp [lift]⟩ |>.symm
  have hr : Circle.isCoveringMap_exp.liftPath (Path.refl (Circle.exp (2 * π * 0))).toContinuousMap 0
      (by simp) =
      (⟨fun _ => 0, continuous_const⟩ : C(unitInterval, ℝ)) :=
    ((Circle.isCoveringMap_exp.eq_liftPath_iff' (γ := (Path.refl
      (Circle.exp (2 * π * 0))).toContinuousMap)
      (Γ := (⟨fun _ => 0, continuous_const⟩ : C(unitInterval, ℝ))) (by simp)).mpr
      ⟨funext fun t => by simp, rfl⟩).symm
  rw [hl, hr] at key
  simp [lift, Real.pi_ne_zero] at key

/-- Every element that the left loop represents has trace other than two in some representation. -/
lemma exists_character_ne_two {g : FundamentalGroup twicePuncturedDisc (loopLeft 0)}
    (hg : LoopRepresents loopLeft.toFun g) :
    ∃ ρ : FundamentalGroup twicePuncturedDisc (loopLeft 0) →* SL(2, ℂ), character ρ g ≠ 2 := by
  have hb : direction (loopLeft 0) = 1 := by simp [direction_loopLeft]
  have himg := loopRepresents_map direction hb hg
  refine ⟨circleRep.comp (FundamentalGroup.mapOfEq direction hb),
    character_circleRep_ne_two fun h1 => not_loopRepresents_exp_one ?_⟩
  rwa [h1, show direction ∘ loopLeft.toFun = fun t : ℝ => Circle.exp (2 * π * t) from
    funext direction_loopLeft] at himg

/-- The left loop bounds a disc of the plane around the left puncture. -/
lemma isPeripheralAt_loopLeft : loopLeft.IsPeripheralAt ((-2, 0) : ℝ × ℝ) := by
  refine ⟨fun z => (-2 + z.1.re, z.1.im), ?_, ?_, ?_⟩
  · refine (Continuous.isClosedEmbedding (by fun_prop) fun z w h => ?_).isEmbedding
    simp only [Prod.mk.injEq] at h
    exact Subtype.ext (Complex.ext (by linarith [h.1]) (by linarith [h.2]))
  · ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : ‖(z : ℂ)‖ = 1 := hz
      refine ⟨loopLeft (Complex.arg z / (2 * π)), ⟨_, rfl⟩, ?_⟩
      have e : 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z := by field_simp
      show circlePoint (-2) 1 _ = _
      simp only [circlePoint, e]
      rw [← Complex.norm_mul_cos_arg, ← Complex.norm_mul_sin_arg, hz']
    · rintro ⟨-, ⟨t, rfl⟩, rfl⟩
      refine ⟨⟨Circle.exp (2 * π * t), by simp [Complex.norm_exp]⟩,
        by simp [Complex.norm_exp], ?_⟩
      show _ = circlePoint (-2) 1 t
      ext <;> simp [circlePoint, Complex.exp_re, Complex.exp_im]
  · ext p
    simp only [Set.mem_sdiff, Set.mem_range, SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨z, rfl⟩, hp⟩
      by_contra hne
      have hz := mem_closedBall_zero_iff.1 z.2
      have hre := (Complex.abs_re_le_norm z.1).trans hz
      have hsq : z.1.re ^ 2 + z.1.im ^ 2 ≤ 1 := by
        have := Complex.sq_norm z.1
        rw [Complex.normSq_apply] at this
        nlinarith [norm_nonneg z.1]
      rw [abs_le] at hre
      refine hp (mem_twicePuncturedDisc.2 ⟨by nlinarith, fun h => ?_, hne⟩)
      simp only [Prod.mk.injEq] at h
      linarith [h.1]
    · rintro rfl
      exact ⟨⟨⟨0, by simp⟩, by simp⟩, fun h => (mem_twicePuncturedDisc.1 h).2.2 rfl⟩

end Canon.Skein.TwicePuncturedDisc

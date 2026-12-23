import Canon.Skein.CharacterVariety.BullockMap
import Canon.Skein.Link.Basic
import Canon.Skein.CharacterVariety.Representation.Sanity
import Canon.Lemmas.CharacterVariety.TraceAlgebra
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.ConjLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

noncomputable section

open Set Skein Kauffman
open scoped Manifold ContDiff
open scoped MatrixGroups

namespace BullockMapSanity

section TraceFunction

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (G : Subgroup SL(2, ℂ))

/-- The trace function of the empty link is the constant function `1`. -/
theorem linkTraceFunction_empty : linkTraceFunction G (FramedLink.empty X) = 1 :=
  Finset.prod_eq_one fun k _ => Empty.elim k

/-- At the trivial representation a link with `n` components has trace function `(-2)^n`. -/
theorem linkTraceFunction_one (L : FramedLink X) :
    linkTraceFunction G L (Quotient.mk _ 1) = (-2) ^ Fintype.card L.ι := by
  simp [linkTraceFunction, Finset.prod_apply, negTraceCharacter]

/-- Lifting the loop `θ ↦ θ` of the circle through `Circle.exp` from `e` ends at `e + 2π`. -/
theorem monodromy_loopPath_id (e : Circle.exp ⁻¹' {ContinuousMap.id Circle 1}) :
    (Circle.isCoveringMap_exp.monodromy (Path.Homotopic.Quotient.mk
      (Canon.Skein.loopPath (ContinuousMap.id Circle))) e : ℝ) = e + 2 * Real.pi := by
  have he : Circle.exp (e : ℝ) = 1 := e.2
  let Γ : C(unitInterval, ℝ) := ⟨fun t => e + 2 * Real.pi * t, by fun_prop⟩
  have hΓ := (Circle.isCoveringMap_exp.eq_liftPath_iff' (Γ := Γ)
    ((Canon.Skein.loopPath (ContinuousMap.id Circle)).source.trans e.2.symm)).2
    ⟨funext fun t => by
      simp only [Function.comp_apply, Γ, ContinuousMap.coe_mk, Circle.exp_add, he, one_mul]
      rfl, by simp [Γ]⟩
  exact (congrArg (fun f : C(unitInterval, ℝ) => f 1) hΓ).symm.trans (by simp [Γ])

/-- Non-vacuity: the class in `π₁(S¹)` of the identity loop of the circle is nontrivial (its
lift through `Circle.exp` is not closed), so `freeLoopClass` is not the trivial class. -/
theorem freeLoopClass_id_circle_ne_one :
    freeLoopClass (X := Circle) (ContinuousMap.id Circle) ≠ 1 := by
  intro h
  set s := PathConnectedSpace.somePath (PathConnectedSpace.nonempty (X := Circle)).some
    (ContinuousMap.id Circle 1)
  set ℓ := Canon.Skein.loopPath (ContinuousMap.id Circle)
  have hq : Path.Homotopic.Quotient.mk ((s.trans ℓ).trans s.symm) =
      Path.Homotopic.Quotient.refl _ := MulOpposite.op_injective h
  obtain ⟨r, hr⟩ := Circle.exp_surjective (PathConnectedSpace.nonempty (X := Circle)).some
  have key := congrArg (fun q => (Circle.isCoveringMap_exp.monodromy q ⟨r, hr⟩ : ℝ)) hq
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Circle.isCoveringMap_exp.monodromy_trans_apply, Circle.isCoveringMap_exp.monodromy_refl,
    id] at key
  have hs := congrFun (congrArg Circle.isCoveringMap_exp.monodromy
    (Path.Homotopic.Quotient.trans_symm (Path.Homotopic.Quotient.mk s))) ⟨r, hr⟩
  rw [Circle.isCoveringMap_exp.monodromy_trans_apply,
    Circle.isCoveringMap_exp.monodromy_refl] at hs
  have h2 := (Circle.isCoveringMap_exp.monodromy_bijective _).1
    ((Subtype.ext key).trans hs.symm)
  have h3 := congrArg Subtype.val h2
  rw [monodromy_loopPath_id] at h3
  linarith [Real.pi_pos]

/-- For `π` trivial, `T(π, G)` is one-dimensional (spanned by `χ_e = -tr I`). -/
theorem traceFunctionAlgebra_unit_finrank :
    Module.finrank ℂ (Subalgebra.toSubmodule (traceFunctionAlgebra Unit G)) = 1 := by
  rw [traceFunctionAlgebra, Submodule.toSubalgebra_toSubmodule, range_unique]
  refine finrank_span_singleton fun h => ?_
  have := congrFun h (Quotient.mk _ 1)
  norm_num [negTraceCharacter] at this

/-- The unipotent matrix `[[1, n], [0, 1]] ∈ SL₂(ℂ)`. -/
def unipotent (n : ℤ) : SL(2, ℂ) := ⟨!![1, (n : ℂ); 0, 1], by simp [Matrix.det_fin_two]⟩

theorem unipotent_coe (n : ℤ) :
    (unipotent n : Matrix (Fin 2) (Fin 2) ℂ) = !![1, (n : ℂ); 0, 1] := rfl

/-- The unipotent representation `n ↦ [[1, n], [0, 1]]` of `ℤ` in `SL₂(ℂ)`. -/
def unipotentRep : Multiplicative ℤ →* (⊤ : Subgroup SL(2, ℂ)) :=
  MonoidHom.codRestrict (MonoidHom.mk' (fun n => unipotent n.toAdd) fun a b =>
    Matrix.SpecialLinearGroup.ext _ _ fun i j => by
      simp only [Matrix.SpecialLinearGroup.coe_mul, unipotent_coe]
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm])
    ⊤ fun _ => Subgroup.mem_top _

/-- Non-instance: `T(ℤ, SL₂(ℂ))` is not all functions on `Hom(ℤ, SL₂(ℂ))/SL₂(ℂ)`: the indicator of
the trivial class is not a trace function (it separates the trivial and the unipotent classes). -/
theorem indicator_not_mem_traceFunctionAlgebra :
    ∃ f, f ∉ traceFunctionAlgebra (Multiplicative ℤ) (⊤ : Subgroup SL(2, ℂ)) := by
  classical
  set x₀ : HomConjQuotient (Multiplicative ℤ) (⊤ : Subgroup SL(2, ℂ)) := Quotient.mk _ 1
  set x₁ : HomConjQuotient (Multiplicative ℤ) (⊤ : Subgroup SL(2, ℂ)) :=
    Quotient.mk _ unipotentRep
  have hne : x₁ ≠ x₀ := fun h => by
    obtain ⟨g, hg⟩ := Quotient.exact h.symm
    have := congrArg (fun A : (⊤ : Subgroup SL(2, ℂ)) =>
      ((A : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 1) (hg (Multiplicative.ofAdd 1))
    simp [unipotentRep, unipotent_coe] at this
  refine ⟨fun x => if x = x₀ then 1 else 0, fun hf => ?_⟩
  have hle : Submodule.span ℂ (range (negTraceCharacter (Multiplicative ℤ) ⊤)) ≤
      LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) x₀ - LinearMap.proj x₁) := by
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    norm_num [x₀, x₁, negTraceCharacter, unipotentRep, unipotent_coe, Matrix.trace_fin_two]
  have := hle (show _ ∈ Submodule.span ℂ _ from hf)
  simp [hne] at this

end TraceFunction

section Chartless

/-- The empty open subset of Euclidean 3-space: an empty smooth 3-manifold on `𝓡 3`. -/
abbrev EmptyBody : Type := ↥(⊥ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))

instance isEmpty_emptyBody : IsEmpty EmptyBody :=
  ⟨fun x => TopologicalSpace.Opens.mem_bot.mp x.2⟩

/-- The empty open subset of the Euclidean plane: an empty smooth surface on `𝓡 2`. -/
abbrev EmptySurface : Type := ↥(⊥ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))

instance isEmpty_emptySurface : IsEmpty EmptySurface :=
  ⟨fun x => TopologicalSpace.Opens.mem_bot.mp x.2⟩

/-- The model vector space of `EmptySurface` has dimension `2`. -/
instance fact_finrank_euclideanPlane :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The chartless orientation of the empty 3-manifold `EmptyBody` (degenerate): there is no point
to orient and `SkeinCube.orientedCharts noChartEmpty = ∅`. -/
def noChartEmpty : ManifoldOrientation (𝓡 3) EmptyBody :=
  ⟨fun x => (isEmpty_emptyBody.false x).elim, fun x => (isEmpty_emptyBody.false x).elim⟩

/-- The chartless orientation of the thickened empty surface `∅ × (-1, 1)` (degenerate). -/
def noChartThick :
    ManifoldOrientation ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EmptySurface × Ioo (-1 : ℝ) 1) :=
  ⟨fun x => (isEmpty_emptySurface.false x.1).elim, fun x => (isEmpty_emptySurface.false x.1).elim⟩

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H}

/-- A chartless orientation has no Kauffman relations at all. The hypothesis says that `o` has no
oriented cube charts. Over the smooth carrier this holds exactly when `M` is empty or not
Hausdorff (every orientation of a non-empty Hausdorff `M` has an oriented cube chart,
`SkeinCube.orientedCharts_nonempty`, and a chart carries the fact that `M` is Hausdorff), so the
statement only has content in those two cases. -/
theorem skeinRelations_eq_empty {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold 𝓜 ∞ M] [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)]
    {o : ManifoldOrientation 𝓜 M}
    (ho : SkeinCube.orientedCharts o = ∅) : Kauffman.skeinRelations M o = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  rcases hx with ⟨β, hβ, -⟩ | ⟨β, hβ, -⟩ <;>
  · rw [ho] at hβ
    exact Set.notMem_empty β hβ

/-- A framed link in an empty space has no components. -/
theorem isEmpty_ι_of_empty (L : FramedLink (EmptySurface × Ioo (-1 : ℝ) 1)) : IsEmpty L.ι :=
  ⟨fun k => isEmpty_emptySurface.false (L.toFun k (1, 0, 0)).1⟩

end Chartless

section Sanov

/-- `A = [[1, 1], [0, 1]] ∈ SL₂(ℂ)`. -/
def sanovA : SL(2, ℂ) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- `B = [[1, 0], [1, 1]] ∈ SL₂(ℂ)`. -/
def sanovB : SL(2, ℂ) := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩

@[simp] theorem coe_sanovA : (sanovA : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 1; 0, 1] := rfl

@[simp] theorem coe_sanovB : (sanovB : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; 1, 1] := rfl

/-- The Sanov representation `a ↦ A`, `b ↦ B` of `F₂ = ⟨a, b⟩`, the fundamental group of the
once-punctured torus, a point of `R(F₂)`. -/
def sanovRep : FreeGroup (Fin 2) →* SL(2, ℂ) := FreeGroup.lift ![sanovA, sanovB]

/-- The Sanov representation with values in `G = ⊤`, a point of `Hom(F₂, G)/G`. -/
def sanovRepTop : FreeGroup (Fin 2) →* (⊤ : Subgroup SL(2, ℂ)) :=
  MonoidHom.codRestrict sanovRep ⊤ fun _ => Subgroup.mem_top _

/-- `tr ρ(ab) = tr [[2, 1], [1, 1]] = 3` at the Sanov representation (the BPS law `Tr_r[K] = -3`
for a knot `K` in the class of `ab`). -/
theorem repTrace_sanov_ab : repTrace (FreeGroup.of 0 * FreeGroup.of 1) sanovRep = 3 := by
  norm_num [repTrace, sanovRep, FreeGroup.lift_apply_of, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_fin_two, Matrix.trace_fin_two_of]

/-- `χ_a[ρ] = -tr A = -2` at the Sanov class. -/
theorem negTraceCharacter_sanov_a :
    negTraceCharacter (FreeGroup (Fin 2)) ⊤ (FreeGroup.of 0) (Quotient.mk _ sanovRepTop) = -2 := by
  norm_num [negTraceCharacter, sanovRepTop, sanovRep, FreeGroup.lift_apply_of,
    Matrix.trace_fin_two_of]

/-- `χ_b[ρ] = -tr B = -2` at the Sanov class. -/
theorem negTraceCharacter_sanov_b :
    negTraceCharacter (FreeGroup (Fin 2)) ⊤ (FreeGroup.of 1) (Quotient.mk _ sanovRepTop) = -2 := by
  norm_num [negTraceCharacter, sanovRepTop, sanovRep, FreeGroup.lift_apply_of,
    Matrix.trace_fin_two_of]

/-- `χ_{ab}[ρ] = -tr AB = -3` at the Sanov class. -/
theorem negTraceCharacter_sanov_ab :
    negTraceCharacter (FreeGroup (Fin 2)) ⊤ (FreeGroup.of 0 * FreeGroup.of 1)
      (Quotient.mk _ sanovRepTop) = -3 := by
  norm_num [negTraceCharacter, sanovRepTop, sanovRep, FreeGroup.lift_apply_of,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_fin_two, Matrix.trace_fin_two_of]

/-- `χ_{a⁻¹b}[ρ] = -tr A⁻¹B = -tr [[0, -1], [1, 1]] = -1` at the Sanov class. -/
theorem negTraceCharacter_sanov_ainv_b :
    negTraceCharacter (FreeGroup (Fin 2)) ⊤ ((FreeGroup.of 0)⁻¹ * FreeGroup.of 1)
      (Quotient.mk _ sanovRepTop) = -1 := by
  norm_num [negTraceCharacter, sanovRepTop, sanovRep, FreeGroup.lift_apply_of,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two_of, Matrix.mul_fin_two, Matrix.trace_fin_two_of]

/-- The trace identity `χ_a χ_b = -χ_{ab} - χ_{a⁻¹b}` at the Sanov class: `4 = 3 + 1`. -/
theorem traceIdentity_sanov :
    negTraceCharacter (FreeGroup (Fin 2)) ⊤ (FreeGroup.of 0) (Quotient.mk _ sanovRepTop) *
        negTraceCharacter (FreeGroup (Fin 2)) ⊤ (FreeGroup.of 1) (Quotient.mk _ sanovRepTop) =
      -negTraceCharacter (FreeGroup (Fin 2)) ⊤ (FreeGroup.of 0 * FreeGroup.of 1)
          (Quotient.mk _ sanovRepTop) -
        negTraceCharacter (FreeGroup (Fin 2)) ⊤ ((FreeGroup.of 0)⁻¹ * FreeGroup.of 1)
          (Quotient.mk _ sanovRepTop) := by
  rw [negTraceCharacter_sanov_a, negTraceCharacter_sanov_b, negTraceCharacter_sanov_ab,
    negTraceCharacter_sanov_ainv_b]
  norm_num

/-- Non-degeneracy of the carrier: the Sanov class is not the trivial class (`χ_{ab}` separates
them, `-3 ≠ -2`). -/
theorem sanov_class_ne_one :
    (Quotient.mk _ sanovRepTop : HomConjQuotient (FreeGroup (Fin 2)) (⊤ : Subgroup SL(2, ℂ))) ≠
      Quotient.mk _ 1 := by
  intro h
  have := congrArg (negTraceCharacter (FreeGroup (Fin 2)) ⊤ (FreeGroup.of 0 * FreeGroup.of 1)) h
  rw [negTraceCharacter_sanov_ab] at this
  norm_num [negTraceCharacter] at this

/-- Bullock's `n_Γ` for the pair of curves `Γ = a ⊔ ab` at the Sanov representation:
`(-tr A)(-tr AB) = (-2)(-3) = 6` (the value `Θ[Γ](ρ)` the law `map_of` prescribes). -/
theorem negTraceProd_sanov :
    negTraceProd ![FreeGroup.of 0, FreeGroup.of 0 * FreeGroup.of 1] sanovRep = 6 := by
  norm_num [negTraceProd, Fin.prod_univ_two, sanovRep, FreeGroup.lift_apply_of,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_fin_two, Matrix.trace_fin_two_of]

end Sanov

section UnknotTree

/-- The standard orientation of `ℝ³` on its model-space chart: at every point the orientation
`v₁, v₂, v₃` of the standard ball. Any orientation of `ℝ³` would serve; this is the usual one.
See more: Bullock, Rings of SL₂(ℂ)-characters and the Kauffman bracket skein module, §2, pdf p. 2
(an orientable 3-manifold `M`, here `ℝ³`, oriented).

Catalogue: qt-def-resolving-tree-skein-module. -/
def stdOrientationR3 : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) where
  toFun _ := Orientation.reindex ℝ (ℝ × ℝ × ℝ)
    (finCongr (Fact.out : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3)).symm
    Canon.Skein.StandardBall.orientation
  eventually_det_pos _ := Filter.Eventually.of_forall fun _ b b' hb hb' => by
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, mfderiv_id]
    exact (b.orientation_eq_iff_det_pos b').1 (hb.trans hb'.symm)

/-- An oriented cube chart of `(ℝ³, stdOrientationR3)`, chosen among those that exist
(`SkeinCube.orientedCharts_nonempty`: `ℝ³` is non-empty and Hausdorff).
See more: Bullock, Rings of SL₂(ℂ)-characters and the Kauffman bracket skein module, §2, pdf p. 2
(the ball in which a relation is seen).

Catalogue: qt-def-resolving-tree-skein-module. -/
def cubeChartR3 : C(SkeinCube, ℝ × ℝ × ℝ) :=
  (SkeinCube.orientedCharts_nonempty stdOrientationR3).some

/-- The thickened unknot `(θ, a, t) ↦ ((a/2 + 1/8) θ, t - 1/2)` in the cube `[-1,1]³`; its ribbon
(`a = band s`, `t = 1/2`) is the flat annulus `Kauffman.unknotRibbon`.
See more: Bullock, Rings of SL₂(ℂ)-characters and the Kauffman bracket skein module, §2, pdf p. 2.

Catalogue: qt-def-resolving-tree-skein-module. -/
def unknotBandR3 : C(Circle × unitInterval × unitInterval, SkeinCube) :=
  ⟨fun p => ⟨(((p.2.1 : ℝ) / 2 + 1 / 8) * (p.1 : ℂ).re, ((p.2.1 : ℝ) / 2 + 1 / 8) * (p.1 : ℂ).im,
      (p.2.2 : ℝ) - 1 / 2), by
    have hr0 : 0 < (p.2.1 : ℝ) / 2 + 1 / 8 := by linarith [p.2.1.2.1]
    have hr1 : (p.2.1 : ℝ) / 2 + 1 / 8 ≤ 5 / 8 := by linarith [p.2.1.2.2]
    have hre : |(p.1 : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (Circle.norm_coe p.1).le
    have him : |(p.1 : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (Circle.norm_coe p.1).le
    have h1 : |((p.2.1 : ℝ) / 2 + 1 / 8) * (p.1 : ℂ).re| ≤ 1 := by
      rw [abs_mul, abs_of_pos hr0]; nlinarith [abs_nonneg (p.1 : ℂ).re]
    have h2 : |((p.2.1 : ℝ) / 2 + 1 / 8) * (p.1 : ℂ).im| ≤ 1 := by
      rw [abs_mul, abs_of_pos hr0]; nlinarith [abs_nonneg (p.1 : ℂ).im]
    have h3 := p.2.2.2
    obtain ⟨h1l, h1u⟩ := abs_le.1 h1
    obtain ⟨h2l, h2u⟩ := abs_le.1 h2
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one] <;>
      linarith [h3.1, h3.2]⟩, by fun_prop⟩

/-- The `0`-framed unknot `O` of `ℝ³`: the flat unknot of the oriented cube chart `cubeChartR3`.
See more: Bullock, Rings of SL₂(ℂ)-characters and the Kauffman bracket skein module, §2, pdf p. 2.

Catalogue: qt-def-resolving-tree-skein-module. -/
def unknotR3 : FramedLink (ℝ × ℝ × ℝ) where
  ι := Unit
  toFun _ := cubeChartR3.comp unknotBandR3
  injective := by
    have hβ : Function.Injective cubeChartR3 := by
      obtain ⟨T, hT, h⟩ := SkeinCube.isTameBall_of_mem_orientedCharts stdOrientationR3
        (SkeinCube.orientedCharts_nonempty stdOrientationR3).some_mem
      unfold cubeChartR3
      rw [h]
      refine hT.injective.comp fun p q hpq => Subtype.ext ?_
      exact smul_right_injective (ℝ × ℝ × ℝ) (by norm_num : (1 / 2 : ℝ) ≠ 0)
        (congrArg Subtype.val hpq)
    have hband : Function.Injective unknotBandR3 := by
      rintro ⟨θ, a, t⟩ ⟨θ', a', t'⟩ h
      have h' := congrArg Subtype.val h
      simp only [unknotBandR3, ContinuousMap.coe_mk, Prod.mk.injEq] at h'
      obtain ⟨hx, hy, hz⟩ := h'
      have ha : 0 < (a : ℝ) / 2 + 1 / 8 := by linarith [a.2.1]
      have ha' : 0 < (a' : ℝ) / 2 + 1 / 8 := by linarith [a'.2.1]
      have e (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
        have := Circle.normSq_coe z
        rw [Complex.normSq_apply] at this
        linarith
      have hr2 : ((a : ℝ) / 2 + 1 / 8) ^ 2 = ((a' : ℝ) / 2 + 1 / 8) ^ 2 := by
        have k1 : ((a : ℝ) / 2 + 1 / 8) ^ 2 = (((a : ℝ) / 2 + 1 / 8) * (θ : ℂ).re) ^ 2 +
            (((a : ℝ) / 2 + 1 / 8) * (θ : ℂ).im) ^ 2 := by
          rw [mul_pow, mul_pow, ← mul_add, e θ, mul_one]
        have k2 : ((a' : ℝ) / 2 + 1 / 8) ^ 2 = (((a' : ℝ) / 2 + 1 / 8) * (θ' : ℂ).re) ^ 2 +
            (((a' : ℝ) / 2 + 1 / 8) * (θ' : ℂ).im) ^ 2 := by
          rw [mul_pow, mul_pow, ← mul_add, e θ', mul_one]
        rw [k1, k2, hx, hy]
      have hr := (pow_left_inj₀ ha.le ha'.le two_ne_zero).1 hr2
      have haa : a = a' := Subtype.ext (by linarith)
      subst haa
      have hθ : θ = θ' := Circle.coe_injective
        (Complex.ext (mul_left_cancel₀ ha.ne' hx) (mul_left_cancel₀ ha.ne' hy))
      have ht : t = t' := Subtype.ext (by linarith)
      rw [hθ, ht]
    rintro ⟨⟨⟩, p⟩ ⟨⟨⟩, q⟩ h
    exact congrArg _ (hband (hβ h))

/-- `O = ∅ ⊔ O` in `(ℝ³, stdOrientationR3)`: the unknot `unknotR3` is the empty link together with
the flat unknot of an oriented cube chart (Bullock's framing relation `∅ ⊔ O + (A² + A⁻²) ∅`).
See more: Bullock, Rings of SL₂(ℂ)-characters and the Kauffman bracket skein module, §2, pdf p. 3.

Catalogue: qt-def-resolving-tree-skein-module. -/
theorem empty_isUnionUnknot_unknotR3 :
    (FramedLink.empty (ℝ × ℝ × ℝ)).IsUnionUnknot stdOrientationR3 unknotR3 := by
  have hempty : (FramedLink.empty (ℝ × ℝ × ℝ)).ribbon = ∅ :=
    eq_empty_iff_forall_notMem.2 fun _ ⟨k, _⟩ => (k : Empty).elim
  refine ⟨cubeChartR3, (SkeinCube.orientedCharts_nonempty stdOrientationR3).some_mem,
    by rw [hempty]; exact disjoint_empty _, ?_⟩
  rw [hempty, empty_union]
  have e (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply] at this
    linarith
  have hrib : {p | ∃ (θ : Circle) (s : unitInterval), unknotBandR3 (θ, FramedLink.band s,
      ⟨1 / 2, by norm_num, by norm_num⟩) = p} = unknotRibbon := by
    ext p
    constructor
    · rintro ⟨θ, s, rfl⟩
      have hr : ((FramedLink.band s : ℝ)) / 2 + 1 / 8 = (1 + (s : ℝ)) / 4 := by
        simp only [FramedLink.band]; ring
      have hsq : ((FramedLink.band s : ℝ) / 2 + 1 / 8) ^ 2 * ((θ : ℂ).re ^ 2 + (θ : ℂ).im ^ 2) =
          ((1 + (s : ℝ)) / 4) ^ 2 := by rw [e θ, mul_one, hr]
      refine ⟨?_, ?_, ?_⟩
      · simp [unknotBandR3]
      · change 1 / 16 ≤ (((FramedLink.band s : ℝ) / 2 + 1 / 8) * (θ : ℂ).re) ^ 2 +
          (((FramedLink.band s : ℝ) / 2 + 1 / 8) * (θ : ℂ).im) ^ 2
        nlinarith [s.2.1, s.2.2]
      · change (((FramedLink.band s : ℝ) / 2 + 1 / 8) * (θ : ℂ).re) ^ 2 +
          (((FramedLink.band s : ℝ) / 2 + 1 / 8) * (θ : ℂ).im) ^ 2 ≤ 1 / 4
        nlinarith [s.2.1, s.2.2]
    · rintro ⟨hz, h1, h2⟩
      set w : ℂ := ⟨p.1.1, p.1.2.1⟩ with hw
      have hn : ‖w‖ ^ 2 = p.1.1 ^ 2 + p.1.2.1 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hn0 : 0 ≤ ‖w‖ := norm_nonneg w
      have hlo : 1 / 4 ≤ ‖w‖ := by nlinarith
      have hhi : ‖w‖ ≤ 1 / 2 := by nlinarith
      let θ : Circle := ⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn0,
          div_self (by linarith)])⟩
      let s : unitInterval := ⟨4 * ‖w‖ - 1, by linarith, by linarith⟩
      refine ⟨θ, s, Subtype.ext ?_⟩
      have hr : ((FramedLink.band s : ℝ)) / 2 + 1 / 8 = ‖w‖ := by
        simp only [FramedLink.band, s]; ring
      have hwr : ‖w‖ ≠ 0 := by linarith
      simp only [unknotBandR3, ContinuousMap.coe_mk, hr, θ]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [Complex.div_ofReal_re]; exact mul_div_cancel₀ _ hwr
      · rw [Complex.div_ofReal_im]; exact mul_div_cancel₀ _ hwr
      · simp only [hz]; norm_num
  rw [← hrib]
  ext x
  constructor
  · rintro ⟨_, θ, s, rfl⟩; exact ⟨_, ⟨θ, s, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨θ, s, rfl⟩, rfl⟩; exact ⟨(), θ, s, rfl⟩

end UnknotTree

section TraceAlgebraValues

variable {π : Type} [Group π] (G : Subgroup SL(2, ℂ))

/-- Every `χ_t` is a trace function. -/
theorem negTraceCharacter_mem_traceFunctionAlgebra (t : π) :
    negTraceCharacter π G t ∈ traceFunctionAlgebra π G :=
  Submodule.subset_span ⟨t, rfl⟩

/-- A product of two characters and a multiple of a third form a trace function of the free
group `⟨a, b⟩`. -/
theorem mul_add_smul_mem_traceFunctionAlgebra :
    negTraceCharacter (FreeGroup (Fin 2)) ⊤ (FreeGroup.of 0) *
        negTraceCharacter (FreeGroup (Fin 2)) ⊤ (FreeGroup.of 1) +
      (3 : ℂ) • negTraceCharacter (FreeGroup (Fin 2)) ⊤ (FreeGroup.of 0 * FreeGroup.of 1) ∈
        traceFunctionAlgebra (FreeGroup (Fin 2)) (⊤ : Subgroup SL(2, ℂ)) :=
  add_mem (mul_mem (negTraceCharacter_mem_traceFunctionAlgebra _ _)
    (negTraceCharacter_mem_traceFunctionAlgebra _ _))
    (Subalgebra.smul_mem _ (negTraceCharacter_mem_traceFunctionAlgebra _ _) _)

/-- The trace function `χ_a χ_b + 3 χ_{ab}` of the free group `⟨a, b⟩` takes the value
`(-2)(-2) + 3(-3) = -5` at the class of the Sanov representation. -/
theorem mul_add_smul_apply_sanov :
    (negTraceCharacter (FreeGroup (Fin 2)) ⊤ (FreeGroup.of 0) *
        negTraceCharacter (FreeGroup (Fin 2)) ⊤ (FreeGroup.of 1) +
      (3 : ℂ) • negTraceCharacter (FreeGroup (Fin 2)) ⊤ (FreeGroup.of 0 * FreeGroup.of 1))
        (Quotient.mk _ sanovRepTop) = -5 := by
  rw [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, negTraceCharacter_sanov_a,
    negTraceCharacter_sanov_b, negTraceCharacter_sanov_ab]
  norm_num

/-- The classes of the unipotent representation `n ↦ [[1, n], [0, 1]]` of `ℤ` and of the trivial
representation are two different points of `Hom(ℤ, SL₂(ℂ))/SL₂(ℂ)`. -/
theorem unipotent_class_ne_trivial_class :
    (Quotient.mk _ unipotentRep : HomConjQuotient (Multiplicative ℤ) (⊤ : Subgroup SL(2, ℂ))) ≠
      Quotient.mk _ 1 := fun h => by
  obtain ⟨g, hg⟩ := Quotient.exact h.symm
  have := congrArg (fun A : (⊤ : Subgroup SL(2, ℂ)) =>
    ((A : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 1) (hg (Multiplicative.ofAdd 1))
  simp [unipotentRep, unipotent_coe] at this

/-- Trace functions do not separate a representation from its semisimplification: every element
of `T(ℤ, SL₂(ℂ))` takes the same value at the class of the unipotent representation and at the
trivial class. -/
theorem traceFunctionAlgebra_unipotent_eq_trivial
    (f : HomConjQuotient (Multiplicative ℤ) (⊤ : Subgroup SL(2, ℂ)) → ℂ)
    (hf : f ∈ traceFunctionAlgebra (Multiplicative ℤ) (⊤ : Subgroup SL(2, ℂ))) :
    f (Quotient.mk _ unipotentRep) = f (Quotient.mk _ 1) := by
  set x₀ : HomConjQuotient (Multiplicative ℤ) (⊤ : Subgroup SL(2, ℂ)) := Quotient.mk _ 1
  set x₁ : HomConjQuotient (Multiplicative ℤ) (⊤ : Subgroup SL(2, ℂ)) :=
    Quotient.mk _ unipotentRep
  have hle : Submodule.span ℂ (range (negTraceCharacter (Multiplicative ℤ) ⊤)) ≤
      LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) x₀ - LinearMap.proj x₁) := by
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    norm_num [x₀, x₁, negTraceCharacter, unipotentRep, unipotent_coe, Matrix.trace_fin_two]
  have := hle (show _ ∈ Submodule.span ℂ _ from hf)
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.proj_apply, LinearMap.proj_apply,
    sub_eq_zero] at this
  exact this.symm

/-- The algebra `T(π, G)` is the trace-function algebra `CharacterVariety.traceAlgebra` of the
matrix group `G ⊆ SL₂(ℂ)`, read on the quotient by conjugation: a function on `Hom(π, G)/G` is in
`T(π, G)` exactly when its pullback to `Hom(π, G)` is in the algebra generated by the functions
`ρ ↦ tr ρ(t)`. -/
theorem mem_traceFunctionAlgebra_iff_mem_traceAlgebra (f : HomConjQuotient π G → ℂ) :
    f ∈ traceFunctionAlgebra π G ↔
      (fun ρ : π →* G => f (Quotient.mk _ ρ)) ∈ CharacterVariety.traceAlgebra
        (Matrix.SpecialLinearGroup.coeMonoidHom.comp G.subtype) π := by
  have hdet : ∀ g : G, ((Matrix.SpecialLinearGroup.coeMonoidHom.comp G.subtype) g).det = 1 :=
    fun g => (g : SL(2, ℂ)).2
  have hP : ∀ t : π, LinearMap.funLeft ℂ ℂ (Quotient.mk (homConjSetoid π G))
      (negTraceCharacter π G t) =
        -CharacterVariety.traceFun (Matrix.SpecialLinearGroup.coeMonoidHom.comp G.subtype) t :=
    fun t => funext fun ρ => rfl
  have hmap : Submodule.map (LinearMap.funLeft ℂ ℂ (Quotient.mk (homConjSetoid π G)))
      (Submodule.span ℂ (range (negTraceCharacter π G))) =
      Submodule.span ℂ (range (CharacterVariety.traceFun (Γ := π)
        (Matrix.SpecialLinearGroup.coeMonoidHom.comp G.subtype))) := by
    rw [Submodule.map_span]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      rw [hP]
      exact neg_mem (Submodule.subset_span ⟨t, rfl⟩)
    · rintro _ ⟨t, rfl⟩
      have h := neg_mem (Submodule.subset_span (R := ℂ) (Set.mem_image_of_mem
        (LinearMap.funLeft ℂ ℂ (Quotient.mk (homConjSetoid π G)))
        (Set.mem_range_self (f := negTraceCharacter π G) t)))
      rwa [hP, neg_neg] at h
  have hinj : Function.Injective (LinearMap.funLeft ℂ ℂ (Quotient.mk (homConjSetoid π G))) :=
    LinearMap.funLeft_injective_of_surjective _ _ _ Quotient.mk_surjective
  rw [← Subalgebra.mem_toSubmodule (S := CharacterVariety.traceAlgebra _ π),
    CharacterVariety.traceAlgebra_toSubmodule_eq_span _ hdet, ← hmap]
  constructor
  · intro hf
    exact Submodule.mem_map_of_mem hf
  · rintro ⟨f', hf', h⟩
    rwa [← hinj h]

end TraceAlgebraValues

section SpecialUnitary

open Skein.RepresentationSanity

/-- The case `G = SU(2)` of the source: `χ_1² + χ_2` is a trace function of `ℤ` with values in
`SU(2)`, and at the class of the unitary representation `n ↦ diag(i, -i)ⁿ` it takes the value
`0 · 0 + 2 = 2`. -/
theorem sq_add_mem_traceFunctionAlgebra_su2 :
    negTraceCharacter (Multiplicative ℤ) su2 (Multiplicative.ofAdd 1) *
        negTraceCharacter (Multiplicative ℤ) su2 (Multiplicative.ofAdd 1) +
      negTraceCharacter (Multiplicative ℤ) su2 (Multiplicative.ofAdd 2) ∈
        traceFunctionAlgebra (Multiplicative ℤ) su2 ∧
    (negTraceCharacter (Multiplicative ℤ) su2 (Multiplicative.ofAdd 1) *
        negTraceCharacter (Multiplicative ℤ) su2 (Multiplicative.ofAdd 1) +
      negTraceCharacter (Multiplicative ℤ) su2 (Multiplicative.ofAdd 2))
        (Quotient.mk _ (zpowersHom su2 diagI)) = 2 := by
  refine ⟨add_mem (mul_mem (negTraceCharacter_mem_traceFunctionAlgebra _ _)
    (negTraceCharacter_mem_traceFunctionAlgebra _ _))
    (negTraceCharacter_mem_traceFunctionAlgebra _ _), ?_⟩
  rw [Pi.add_apply, Pi.mul_apply, negTraceCharacter_su2_diagI.1, negTraceCharacter_su2_diagI.2]
  norm_num

/-- Every trace function of a group with values in `SU(2)` is bounded: for `G = SU(2)` the
algebra `T(π, G)` consists of bounded functions, since each `χ_t` takes values in `[-2, 2]`. -/
theorem exists_bound_of_mem_traceFunctionAlgebra_su2 {π : Type} [Group π]
    (f : HomConjQuotient π su2 → ℂ) (hf : f ∈ traceFunctionAlgebra π su2) :
    ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  refine Submodule.span_induction (p := fun f _ => ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) ?_ ?_ ?_ ?_
    (show f ∈ Submodule.span ℂ (range (negTraceCharacter π su2)) from hf)
  · rintro _ ⟨t, rfl⟩
    refine ⟨2, fun x => ?_⟩
    obtain ⟨h1, h2⟩ := negTraceCharacter_su2_mem_Icc t x
    have h3 : negTraceCharacter π su2 t x = ((negTraceCharacter π su2 t x).re : ℂ) :=
      Complex.ext rfl (by simpa using h1)
    rw [h3, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.2 h2
  · exact ⟨0, fun x => by simp⟩
  · rintro f g _ _ ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩
  · rintro c f _ ⟨C, hC⟩
    refine ⟨‖c‖ * C, fun x => ?_⟩
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)

/-- For `G = SL₂(ℂ)` the trace functions are not bounded: `χ_1` takes the value `-(z + z⁻¹)` at
the class of the diagonal representation `n ↦ diag(zⁿ, z⁻ⁿ)` of `ℤ`. -/
theorem not_exists_bound_negTraceCharacter_top :
    ¬ ∃ C : ℝ, ∀ x : HomConjQuotient (Multiplicative ℤ) (⊤ : Subgroup SL(2, ℂ)),
      ‖negTraceCharacter (Multiplicative ℤ) ⊤ (Multiplicative.ofAdd 1) x‖ ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 1)
  have hn1 : (1 : ℝ) < n := (le_max_right C 1).trans_lt hn
  have hn0 : (n : ℂ) ≠ 0 := by
    intro h0
    rw [Nat.cast_eq_zero] at h0
    rw [h0, Nat.cast_zero] at hn1
    linarith
  have h := hC (Quotient.mk _ (diagRep (Units.mk0 (n : ℂ) hn0)))
  rw [negTraceCharacter_diagRep, Units.val_mk0, norm_neg, zpow_one, zpow_neg, zpow_one] at h
  have h2 : ‖((n : ℂ) + (n : ℂ)⁻¹)‖ = (n : ℝ) + (n : ℝ)⁻¹ := by
    have h3 : ((n : ℂ) + (n : ℂ)⁻¹) = (((n : ℝ) + (n : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [h3, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [h2] at h
  have h4 : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  linarith [le_max_left C 1]

end SpecialUnitary

section FreeLoop

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X]

/-- Conjugate elements of a group are conjugate in the opposite group. -/
theorem isConj_op {H : Type*} [Group H] {a b : H} (h : IsConj a b) :
    IsConj (MulOpposite.op a) (MulOpposite.op b) := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  refine isConj_iff.2 ⟨MulOpposite.op c⁻¹, ?_⟩
  rw [← hc, ← MulOpposite.op_inv, ← MulOpposite.op_mul, ← MulOpposite.op_mul, inv_inv, mul_assoc]

omit [PathConnectedSpace X] in
/-- The class of the loop that runs along any path `p` from the base point to `γ 1`, once around
`γ` and back along `p` lies in the conjugacy class determined by the free loop `γ`. -/
theorem representsLoop_mk (γ : C(Circle, X)) {x : X} (p : Path x (γ 1)) :
    FundamentalGroup.RepresentsLoop (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((p.trans (Canon.Skein.loopPath γ)).trans p.symm))) γ := by
  refine ⟨p, ?_⟩
  have h := FundamentalGroup.mk_trans_trans_symm p (FundamentalGroup.circleLoop γ)
  have h2 := FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply p.symm
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop γ)))
  rw [Path.symm_symm] at h2
  exact (congrArg _ h).trans h2

/-- Link with `FundamentalGroup.RepresentsLoop`: the element picked by `freeLoopClass` lies in
the conjugacy class of the fundamental group determined by the free loop `γ`. -/
theorem representsLoop_freeLoopClass (γ : C(Circle, X)) :
    FundamentalGroup.RepresentsLoop (freeLoopClass γ).unop γ :=
  representsLoop_mk γ _

/-- The choice of the connecting path is harmless: the loop that runs along any other path `p`
from the base point to `γ 1`, around `γ` and back gives a conjugate of `freeLoopClass γ`. -/
theorem isConj_freeLoopClass_mk (γ : C(Circle, X))
    (p : Path (PathConnectedSpace.nonempty (X := X)).some (γ 1)) :
    IsConj (freeLoopClass γ)
      (FundamentalGroup.Concat.mk ((p.trans (Canon.Skein.loopPath γ)).trans p.symm)) :=
  isConj_op ((representsLoop_freeLoopClass γ).isConj (representsLoop_mk γ p))

/-- Up to conjugacy `freeLoopClass γ` depends only on the free homotopy class of `γ`. -/
theorem isConj_freeLoopClass_of_homotopic {γ γ' : C(Circle, X)} (h : γ.Homotopic γ') :
    IsConj (freeLoopClass γ) (freeLoopClass γ') :=
  isConj_op (((representsLoop_freeLoopClass γ).of_homotopic h).isConj
    (representsLoop_freeLoopClass γ'))

/-- Running the loop backwards inverts the class, up to conjugacy. -/
theorem isConj_freeLoopClass_inv (γ : C(Circle, X)) :
    IsConj (freeLoopClass (γ.comp ⟨fun z => z⁻¹, continuous_inv⟩)) (freeLoopClass γ)⁻¹ :=
  isConj_op (((representsLoop_freeLoopClass _).isConj
    ((representsLoop_freeLoopClass γ).inv fun _ => rfl)))

/-- A constant loop has the trivial class. -/
theorem freeLoopClass_const (x : X) : freeLoopClass (ContinuousMap.const Circle x) = 1 :=
  MulOpposite.unop_injective
    ((FundamentalGroup.representsLoop_const_iff x).1 (representsLoop_freeLoopClass _)).2

/-- The class of a loop is trivial exactly when the loop is homotopic to a constant map. -/
theorem freeLoopClass_eq_one_iff (γ : C(Circle, X)) :
    freeLoopClass γ = 1 ↔ γ.Nullhomotopic :=
  (MulOpposite.unop_injective.eq_iff (b := 1)).symm.trans
    (representsLoop_freeLoopClass γ).eq_one_iff_nullhomotopic

/-- The trace function of the class of a loop depends only on its free homotopy class. -/
theorem negTraceCharacter_freeLoopClass_of_homotopic (G : Subgroup SL(2, ℂ))
    {γ γ' : C(Circle, X)} (h : γ.Homotopic γ') :
    negTraceCharacter (PathConnectedSpace.FundamentalGroup X) G (freeLoopClass γ) =
      negTraceCharacter (PathConnectedSpace.FundamentalGroup X) G (freeLoopClass γ') := by
  obtain ⟨c, hc⟩ := isConj_iff.1 (isConj_freeLoopClass_of_homotopic h)
  rw [← hc, Skein.RepresentationSanity.negTraceCharacter_conj]

/-- Value: in the circle the class of a self-map `γ` is its degree, under the winding number
isomorphism of the fundamental group of the circle with `ℤ`; it is counted counterclockwise. -/
theorem fundamentalGroupEquiv_freeLoopClass (γ : C(Circle, Circle)) :
    Circle.fundamentalGroupEquiv _ (freeLoopClass γ).unop =
      Multiplicative.ofAdd (Circle.degree γ) :=
  (Circle.representsLoop_iff γ _).1 (representsLoop_freeLoopClass γ)

/-- Value: the identity loop of the circle has winding number `1`. -/
theorem fundamentalGroupEquiv_freeLoopClass_id :
    Circle.fundamentalGroupEquiv _ (freeLoopClass (ContinuousMap.id Circle)).unop =
      Multiplicative.ofAdd 1 := by
  rw [fundamentalGroupEquiv_freeLoopClass, Circle.degree_id]

/-- Value: the loop `z ↦ zⁿ` of the circle has winding number `n`. -/
theorem fundamentalGroupEquiv_freeLoopClass_zpow (n : ℤ) :
    Circle.fundamentalGroupEquiv _
      (freeLoopClass (⟨fun z : Circle => z ^ n, continuous_zpow n⟩ : C(Circle, Circle))).unop =
      Multiplicative.ofAdd n := by
  rw [fundamentalGroupEquiv_freeLoopClass, Circle.degree_zpow]

end FreeLoop

end BullockMapSanity

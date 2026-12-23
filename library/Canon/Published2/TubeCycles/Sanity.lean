/-
Tests for the meridian cycles and the longitude cycles of a tubular neighbourhood.
-/
import Canon.Lemmas.FoamCategories.Kirby.UnknotTube
import Canon.Lemmas.Links2.SingularHomology.IntegralChains
import Canon.Lemmas.SingularHomology.LoopChain
import Canon.Published2.TubeCycles

/-!
# Tests for meridian and longitude cycles
-/

namespace Published2.TubeCyclesSanity

open AlgebraicTopology CategoryTheory Opposite Simplicial TubeCycles
open scoped Manifold

section Links

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) (i : Fin n)

/-- Link: the meridian cycle of radius one over the parameter zero is the knot `Knot.Tube.meridian`,
run once in its direction. -/
theorem meridian_one (σ : C(stdSimplex ℝ (Fin 2), M))
    (hσ : ∀ x, σ x = T.meridian i 0 (2 * Real.pi * x 1)) :
    meridian T i 0 1 =
      Finsupp.single ((TopCat.toSSetObjEquiv (.of M) (op ⦋1⦌)).symm σ) (1 : ℤ) := by
  refine congrArg
    (fun c => Finsupp.single ((TopCat.toSSetObjEquiv (.of M) (op ⦋1⦌)).symm c) (1 : ℤ))
    (ContinuousMap.ext fun x => ?_)
  rw [hσ]
  change T i (0, _) = T i (0, _)
  congr 2
  push_cast
  rw [one_mul]
  rfl

/-- Link: the longitude cycle through `1` is the knot `Knot.Tube.parallel`, run once in its
direction. -/
theorem longitude_one (σ : C(stdSimplex ℝ (Fin 2), M))
    (hσ : ∀ x, σ x = T.parallel i 0 (2 * Real.pi * x 1)) :
    longitude T i 1 = Finsupp.single ((TopCat.toSSetObjEquiv (.of M) (op ⦋1⦌)).symm σ) (1 : ℤ) :=
  congrArg (fun c => Finsupp.single ((TopCat.toSSetObjEquiv (.of M) (op ⦋1⦌)).symm c) (1 : ℤ))
    (ContinuousMap.ext fun x => (hσ x).symm)

/-- Value: the longitude cycle through the centre of the disc is the component itself. -/
theorem longitude_zero (σ : C(stdSimplex ℝ (Fin 2), M)) (hσ : ∀ x, σ x = L i (2 * Real.pi * x 1)) :
    longitude T i 0 = Finsupp.single ((TopCat.toSSetObjEquiv (.of M) (op ⦋1⦌)).symm σ) (1 : ℤ) :=
  congrArg (fun c => Finsupp.single ((TopCat.toSSetObjEquiv (.of M) (op ⦋1⦌)).symm c) (1 : ℤ))
    (ContinuousMap.ext fun x => (T.core i _).trans (hσ x).symm)

end Links

section Cycles

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) (i : Fin n)

/-- The meridian of radius `r`, as a closed curve. -/
private def meridianCurve (t r : ℝ) : C(Circle, M) :=
  ⟨fun z => T i (t, r * z), (T.contMDiff i).continuous.comp (by fun_prop)⟩

private theorem meridian_eq (t r : ℝ) : meridian T i t r = loopChain (meridianCurve T i t r) := by
  refine congrArg
    (fun c => Finsupp.single ((TopCat.toSSetObjEquiv (.of M) (op ⦋1⦌)).symm c) (1 : ℤ))
    (ContinuousMap.ext fun x => ?_)
  change T i (t, _) = T i (t, r * (Circle.loopSimplex x : ℂ))
  rw [Circle.loopSimplex_apply, Circle.coe_exp]
  push_cast
  rfl

private theorem exp_arg_periodic (s : ℝ) (w : ℂ) :
    T i (Complex.arg (Circle.exp s), w) = T i (s, w) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp s))
  have hp : Function.Periodic (fun s => T i (s, w)) (2 * Real.pi) := fun s => T.periodic i s w
  rw [hk]
  exact hp.int_mul k s

private theorem continuous_arg : Continuous fun p : Circle × ℂ => T i (Complex.arg p.1, p.2) := by
  have hq : IsOpenQuotientMap (Prod.map Circle.exp (id : ℂ → ℂ)) :=
    .prodMap ⟨fun z => ⟨_, Circle.exp_arg z⟩, Circle.exp.continuous,
      isLocalHomeomorph_circleExp.isOpenMap⟩ .id
  refine hq.isQuotientMap.continuous_iff.2 ?_
  have h : (fun p : Circle × ℂ => T i (Complex.arg p.1, p.2)) ∘ Prod.map Circle.exp id = T i :=
    funext fun p => exp_arg_periodic T i p.1 p.2
  rw [h]
  exact (T.contMDiff i).continuous

/-- The longitude through `w`, as a closed curve. -/
private noncomputable def longitudeCurve (w : ℂ) : C(Circle, M) :=
  ⟨fun z => T i (Complex.arg z, w), (continuous_arg T i).comp (.prodMk_left w)⟩

private theorem longitude_eq (w : ℂ) : longitude T i w = loopChain (longitudeCurve T i w) := by
  refine congrArg
    (fun c => Finsupp.single ((TopCat.toSSetObjEquiv (.of M) (op ⦋1⦌)).symm c) (1 : ℤ))
    (ContinuousMap.ext fun x => ?_)
  change T i (_, w) = T i (Complex.arg (Circle.loopSimplex x), w)
  rw [Circle.loopSimplex_apply, exp_arg_periodic]
  rfl

/-- Property: the meridian cycle is a cycle. -/
theorem d_meridian (t r : ℝ) :
    ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of M)).d 1 0 (meridian T i t r) = 0 := by
  rw [meridian_eq]
  exact (DFunLike.congr_fun (SingularHomology.d_int (X := M) 0) _).trans
    (singularChainBoundary_loopChain _)

/-- Property: the longitude cycle is a cycle. -/
theorem d_longitude (w : ℂ) :
    ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of M)).d 1 0 (longitude T i w) = 0 := by
  rw [longitude_eq]
  exact (DFunLike.congr_fun (SingularHomology.d_int (X := M) 0) _).trans
    (singularChainBoundary_loopChain _)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A closed curve that is constant is a boundary. -/
private theorem exists_boundary_const (x : M) :
    ∃ b, singularChainBoundary M 2 b = loopChain (ContinuousMap.const Circle x) := by
  refine ⟨Finsupp.single (Hurewicz.mapSimplex 2 (ContinuousMap.const _ x)) 1, ?_⟩
  simp only [singularChainBoundary, LinearMap.sum_apply, LinearMap.smul_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Hurewicz.δ_mapSimplex, loopChain]
  rw [Fin.sum_univ_three]
  simp [ContinuousMap.const_comp]

/-- Property: the meridian cycle bounds in the ambient manifold, where the disc of the fibre fills
it. -/
theorem exists_d_eq_meridian (t r : ℝ) :
    ∃ b, ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of M)).d 2 1 b = meridian T i t r := by
  obtain ⟨b, hb⟩ := exists_boundary_const (T i (t, 0))
  let G : C(unitInterval × Circle, M) :=
    ⟨fun p => T i (t, (p.1 : ℝ) * (r * p.2)), (T.contMDiff i).continuous.comp (by fun_prop)⟩
  have hG := singularChainBoundary_annulusChain G (.const _ (T i (t, 0))) (meridianCurve T i t r)
    (fun z => by simp [G]) fun z => by simp [G, meridianCurve]
  have h : singularChainBoundary M 2 (b + annulusChain G) = meridian T i t r := by
    rw [map_add, hb, hG, add_sub_cancel, meridian_eq]
  exact ⟨_, (DFunLike.congr_fun (SingularHomology.d_int (X := M) 1) _).trans h⟩

/-- Property: any two longitude cycles of a component are homologous in the ambient manifold. -/
theorem exists_d_eq_longitude_sub (w w' : ℂ) :
    ∃ b, ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of M)).d 2 1 b =
      longitude T i w' - longitude T i w := by
  let G : C(unitInterval × Circle, M) :=
    ⟨fun p => T i (Complex.arg p.2, w + (p.1 : ℝ) * (w' - w)), (continuous_arg T i).comp
      (by fun_prop : Continuous fun p : unitInterval × Circle =>
        (p.2, w + (p.1 : ℝ) * (w' - w)))⟩
  have hG := singularChainBoundary_annulusChain G (longitudeCurve T i w) (longitudeCurve T i w')
    (fun z => by simp [G, longitudeCurve]) fun z => by simp [G, longitudeCurve]
  rw [longitude_eq, longitude_eq]
  exact ⟨_, (DFunLike.congr_fun (SingularHomology.d_int (X := M) 1) _).trans hG⟩

end Cycles

section Unknot

open FoamCat.KirbyColour.HandledUnknot Real

/-- Example: around the round unknot of the horizontal plane, the meridian cycle of radius `r` runs
once through the vertical curve `(e^(r cos θ), 0, r sin θ)`. -/
theorem meridian_unknotTube (r : ℝ) (σ : C(stdSimplex ℝ (Fin 2), EuclideanSpace ℝ (Fin 3)))
    (hσ : ∀ x, σ x = !₂[exp (r * cos (2 * π * x 1)), 0, r * sin (2 * π * x 1)]) :
    meridian unknotTube 0 0 r =
      Finsupp.single ((TopCat.toSSetObjEquiv (.of _) (op ⦋1⦌)).symm σ) (1 : ℤ) := by
  refine congrArg
    (fun c => Finsupp.single ((TopCat.toSSetObjEquiv (.of _) (op ⦋1⦌)).symm c) (1 : ℤ))
    (ContinuousMap.ext fun x => ?_)
  have h : (r : ℂ) * Complex.exp (2 * π * (x 1 : ℝ) * Complex.I) =
      ⟨r * cos (2 * π * x 1), r * sin (2 * π * x 1)⟩ := by
    apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im]
  rw [hσ]
  refine (congrArg (fun w => unknotTube 0 (0, w)) h).trans ?_
  rw [unknotTube_apply, cos_zero, sin_zero, mul_one, mul_zero]

/-- Example: the longitude cycle of the round unknot through `w = 1` runs once through the circle of
radius `e` in the horizontal plane. -/
theorem longitude_unknotTube (σ : C(stdSimplex ℝ (Fin 2), EuclideanSpace ℝ (Fin 3)))
    (hσ : ∀ x, σ x = !₂[exp 1 * cos (2 * π * x 1), exp 1 * sin (2 * π * x 1), 0]) :
    longitude unknotTube 0 1 =
      Finsupp.single ((TopCat.toSSetObjEquiv (.of _) (op ⦋1⦌)).symm σ) (1 : ℤ) := by
  refine congrArg
    (fun c => Finsupp.single ((TopCat.toSSetObjEquiv (.of _) (op ⦋1⦌)).symm c) (1 : ℤ))
    (ContinuousMap.ext fun x => ?_)
  rw [hσ]
  refine (unknotTube_apply _ _).trans ?_
  rw [Complex.one_re, Complex.one_im]
  rfl

end Unknot

end Published2.TubeCyclesSanity

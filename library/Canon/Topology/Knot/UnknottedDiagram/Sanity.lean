import Canon.Topology.Knot.UnknottedDiagram
import Canon.Topology.Knot.Khovanov.Diagram.Widening.CheckIsotopicInSymm
import Canon.Models.CableModels
import Canon.Models.FigureEightCurl
import Canon.Models.PlaneDiagramIsotopy
import Canon.Models.RoundUnknot
import Canon.Models.TrefoilDiagramBridge

/-!
# Tests for unknotted diagrams

A plane diagram is unknotted when an ambient isotopy of `ℝ³` carries its knot to a knot whose
diagram is a single loop without crossings. The tests below check this against the geometry:

* the round circles are unknotted, and so is the figure-eight curl, a diagram with one crossing:
  a quarter turn of space about the second axis carries its knot to a knot over the round circle;
* the two trefoil diagrams are not unknotted, since no homeomorphism of `ℝ³` carries the trefoil
  knot to a round circle;
* a diagram with no component or with two components is not unknotted;
* being unknotted is invariant under ambient isotopy.
-/

namespace Khovanov.PlaneDiagram.UnknottedDiagramSanity

open Set Real

/-- Every diagram is ambient isotopic to itself, by the constant isotopy. -/
theorem isotopicIn_univ_refl (D : PlaneDiagram) : D.IsotopicIn univ D :=
  ⟨fun _ => Homeomorph.refl _, continuous_snd, rfl, fun _ _ _ => rfl, Equiv.refl _,
    fun _ => ⟨Homeomorph.refl ℝ, strictMono_id, fun _ => rfl, fun _ => rfl⟩⟩

/-- An ambient isotopy matches the components of the two diagrams. -/
theorem IsotopicIn.n_eq {K : Set (ℝ × ℝ)} {D D' : PlaneDiagram} (h : D.IsotopicIn K D') :
    D.n = D'.n := by
  obtain ⟨-, -, -, -, σ, -⟩ := h
  simpa using Fintype.card_congr σ

/-- A diagram that is a single loop without crossings is unknotted. -/
theorem isUnknotted_of_isTrivialKnot {D : PlaneDiagram} (h : D.IsTrivialKnot) : D.IsUnknotted :=
  ⟨D, isotopicIn_univ_refl D, h⟩

/-- The round circle of radius `ρ` is unknotted. -/
theorem isUnknotted_circleDiagram (ρ : ℝ) (hρ : 0 < ρ) :
    (RoundUnknotModel.circleDiagram ρ hρ).IsUnknotted :=
  isUnknotted_of_isTrivialKnot ⟨rfl, RoundUnknotModel.circleDiagram_crossings ρ hρ⟩

/-- An unknotted diagram has exactly one component. -/
theorem n_eq_one_of_isUnknotted {D : PlaneDiagram} (h : D.IsUnknotted) : D.n = 1 := by
  obtain ⟨D', hiso, hn, -⟩ := h
  exact (IsotopicIn.n_eq hiso).trans hn

/-- The diagram without components is not unknotted. -/
theorem not_isUnknotted_emptyDiagram : ¬ CableModels.emptyDiagram.IsUnknotted := fun h =>
  absurd (n_eq_one_of_isUnknotted h) (by simp [CableModels.emptyDiagram])

/-- Two concentric circles, a diagram without crossings of the unlink of two components, are not
unknotted. -/
theorem not_isUnknotted_rings_two (r : Fin 2 → ℝ) (hr : ∀ k, 0 < r k)
    (hinj : Function.Injective r) : ¬ (CableModels.rings 2 r hr hinj).IsUnknotted := fun h =>
  absurd (n_eq_one_of_isUnknotted h) (by simp [CableModels.rings])

/-- Being unknotted depends only on the ambient isotopy class of the diagram. -/
theorem isUnknotted_congr {D D' : PlaneDiagram} (h : D.IsotopicIn univ D') :
    D.IsUnknotted ↔ D'.IsUnknotted := by
  constructor
  · rintro ⟨E, hE, hT⟩
    exact ⟨E, PlaneDiagramIsotopy.isotopicIn_trans h.symm hE, hT⟩
  · rintro ⟨E, hE, hT⟩
    exact ⟨E, PlaneDiagramIsotopy.isotopicIn_trans h hE, hT⟩

/-- The turn of `ℝ³` about the second axis by the angle `a`. -/
noncomputable def turn (a : ℝ) : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ) where
  toFun y := ((y.1.1 * cos a + y.2 * sin a, y.1.2), -(y.1.1 * sin a) + y.2 * cos a)
  invFun y := ((y.1.1 * cos a - y.2 * sin a, y.1.2), y.1.1 * sin a + y.2 * cos a)
  left_inv y := by
    have h := sin_sq_add_cos_sq a
    refine Prod.ext (Prod.ext ?_ rfl) ?_
    · show (y.1.1 * cos a + y.2 * sin a) * cos a - (-(y.1.1 * sin a) + y.2 * cos a) * sin a = y.1.1
      linear_combination y.1.1 * h
    · show (y.1.1 * cos a + y.2 * sin a) * sin a + (-(y.1.1 * sin a) + y.2 * cos a) * cos a = y.2
      linear_combination y.2 * h
  right_inv y := by
    have h := sin_sq_add_cos_sq a
    refine Prod.ext (Prod.ext ?_ rfl) ?_
    · show (y.1.1 * cos a - y.2 * sin a) * cos a + (y.1.1 * sin a + y.2 * cos a) * sin a = y.1.1
      linear_combination y.1.1 * h
    · show -((y.1.1 * cos a - y.2 * sin a) * sin a) + (y.1.1 * sin a + y.2 * cos a) * cos a = y.2
      linear_combination y.2 * h
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The point of angle `2πt` of the round unit circle, lifted to the height
`-(sin 2πt cos 2πt)`. -/
noncomputable def liftedFun (t : ℝ) : (ℝ × ℝ) × ℝ :=
  ((RoundUnknotModel.circleFun 1 t).1, -(sin (2 * π * t) * cos (2 * π * t)))

/-- Two points of the lifted circle over one point of the plane coincide. -/
theorem liftedFun_eq_of_fst_eq {s t : ℝ} (h : (liftedFun s).1 = (liftedFun t).1) :
    liftedFun s = liftedFun t := by
  have h1 : cos (2 * π * s) = cos (2 * π * t) := by
    simpa [liftedFun, RoundUnknotModel.circleFun] using congrArg Prod.fst h
  have h2 : sin (2 * π * s) = sin (2 * π * t) := by
    simpa [liftedFun, RoundUnknotModel.circleFun] using congrArg Prod.snd h
  refine Prod.ext h ?_
  show -(sin (2 * π * s) * cos (2 * π * s)) = -(sin (2 * π * t) * cos (2 * π * t))
  rw [h1, h2]

/-- The lifted circle as a plane diagram: its picture is the round unit circle. -/
noncomputable def liftedCircle : PlaneDiagram where
  n := 1
  toFun _ := liftedFun
  smooth _ := by unfold liftedFun RoundUnknotModel.circleFun; fun_prop
  periodic _ t := by
    simp only [liftedFun, RoundUnknotModel.circleFun, mul_add, mul_one, cos_add_two_pi,
      sin_add_two_pi]
  eq i j s t h := by
    have h1 : (RoundUnknotModel.circleFun 1 s).1 = (RoundUnknotModel.circleFun 1 t).1 :=
      (Prod.mk.inj h).1
    exact ⟨Subsingleton.elim i j, ((RoundUnknotModel.circleDiagram 1 one_pos).eq (0 : Fin 1)
      (0 : Fin 1) s t (Prod.ext h1 rfl)).2⟩
  deriv_ne_zero _ t := (RoundUnknotModel.circleDiagram 1 one_pos).deriv_ne_zero (0 : Fin 1) t
  no_triple _ _ _ _ _ _ h _ := Or.inl (liftedFun_eq_of_fst_eq h)
  transverse _ _ _ _ h hne := (hne (liftedFun_eq_of_fst_eq h)).elim
  finite := Set.finite_empty.subset fun _ ⟨_, _, _, _, hs, ht, hne⟩ =>
    hne (liftedFun_eq_of_fst_eq (hs.trans ht.symm))

/-- The lifted circle is a single loop without crossings. -/
theorem liftedCircle_isTrivialKnot : liftedCircle.IsTrivialKnot :=
  ⟨rfl, eq_empty_iff_forall_notMem.2 fun _ ⟨_, _, _, _, hs, ht, hne⟩ =>
    hne (liftedFun_eq_of_fst_eq (hs.trans ht.symm))⟩

/-- A quarter turn of space about the second axis carries the knot of the figure-eight curl to
the lifted circle. -/
theorem curl_isotopicIn_liftedCircle : FigureEightCurl.curl.IsotopicIn univ liftedCircle := by
  refine ⟨fun t => turn ((t : ℝ) * (π / 2)), ?_, ?_, fun t y hy => ?_, Equiv.refl _, fun i =>
    ⟨Homeomorph.refl ℝ, strictMono_id, fun _ => rfl, fun s => ?_⟩⟩
  · show Continuous fun p : unitInterval × ((ℝ × ℝ) × ℝ) =>
      ((p.2.1.1 * cos ((p.1 : ℝ) * (π / 2)) + p.2.2 * sin ((p.1 : ℝ) * (π / 2)), p.2.1.2),
        -(p.2.1.1 * sin ((p.1 : ℝ) * (π / 2))) + p.2.2 * cos ((p.1 : ℝ) * (π / 2)))
    fun_prop
  · refine Homeomorph.ext fun y => ?_
    show ((y.1.1 * cos (((0 : unitInterval) : ℝ) * (π / 2)) +
      y.2 * sin (((0 : unitInterval) : ℝ) * (π / 2)), y.1.2),
        -(y.1.1 * sin (((0 : unitInterval) : ℝ) * (π / 2))) +
          y.2 * cos (((0 : unitInterval) : ℝ) * (π / 2))) = y
    simp
  · rw [interior_univ] at hy
    exact absurd (mem_univ _) hy
  · show ((_ * cos (((1 : unitInterval) : ℝ) * (π / 2)) + _ * sin (((1 : unitInterval) : ℝ) *
      (π / 2)), _), -(_ * sin (((1 : unitInterval) : ℝ) * (π / 2))) +
        _ * cos (((1 : unitInterval) : ℝ) * (π / 2))) = _
    simp [FigureEightCurl.curl, FigureEightCurl.curlFun, liftedCircle, liftedFun,
      RoundUnknotModel.circleFun]

/-- The figure-eight curl, a diagram with one crossing, is unknotted. -/
theorem isUnknotted_curl : FigureEightCurl.curl.IsUnknotted :=
  ⟨liftedCircle, curl_isotopicIn_liftedCircle, liftedCircle_isTrivialKnot⟩

/-- Some unknotted diagram has a crossing: to be unknotted is more than to have no crossing. -/
theorem exists_isUnknotted_and_crossings_nonempty :
    ∃ D : PlaneDiagram, D.IsUnknotted ∧ D.crossings.Nonempty :=
  ⟨FigureEightCurl.curl, isUnknotted_curl, by
    rw [FigureEightCurl.curl_crossings]; exact singleton_nonempty _⟩

/-- The points of the diagram of the torus knot `T(2,3)` with height factor `c`. -/
theorem iUnion_range_torus (c : ℝ) (hc : c ≠ 0) :
    (⋃ i, range ((CableModelsLift.torus c hc).toFun i)) = range (CableModelsLift.torFun c) := by
  ext y
  simp only [mem_iUnion, mem_range]
  exact ⟨fun ⟨_, t, ht⟩ => ⟨t, ht⟩, fun ⟨t, ht⟩ => ⟨(0 : Fin 1), t, ht⟩⟩

/-- The mirror `z ↦ -z` of `ℝ³`. -/
def mirror : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ) where
  toFun y := (y.1, -y.2)
  invFun y := (y.1, -y.2)
  left_inv y := by simp
  right_inv y := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- No unknotted diagram has the trefoil knot `t ↦ ((2 + cos 6πt) (cos 4πt, sin 4πt), sin 6πt)`
or its mirror image for its knot. -/
theorem not_isUnknotted_of_iUnion_range {D : PlaneDiagram} {e : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ)}
    (hD : e '' (⋃ i, range (D.toFun i)) = range (CableModelsLift.torFun 1)) :
    ¬ D.IsUnknotted := by
  rintro ⟨D', hiso, hT⟩
  obtain ⟨g₁, hg₁⟩ := TrefoilDiagramBridge.exists_homeomorph_image_of_isotopicIn hiso
  obtain ⟨g₂, hg₂⟩ := TrefoilDiagramBridge.exists_homeomorph_image_unitCircle_of_isTrivialKnot hT
  refine TrefoilDiagramBridge.not_exists_homeomorph_torusCurve_unitCircle
    ⟨(e.symm.trans g₁).trans g₂, ?_⟩
  have hr : range (fun t : ℝ => (((2 + cos (6 * π * t)) * cos (4 * π * t),
      (2 + cos (6 * π * t)) * sin (4 * π * t)), sin (6 * π * t))) =
      range (CableModelsLift.torFun 1) := by
    congr 1
    funext t
    simp [CableModelsLift.torFun]
  rw [hr, ← hD, ← hg₂, ← hg₁, image_image, image_image]
  simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]

/-- The diagram of the left-handed trefoil is not unknotted. -/
theorem not_isUnknotted_negTrefoil : ¬ CableModelsLift.negTrefoil.IsUnknotted :=
  not_isUnknotted_of_iUnion_range (e := Homeomorph.refl _) (by
    rw [show ⇑(Homeomorph.refl ((ℝ × ℝ) × ℝ)) = id from rfl, image_id]
    exact iUnion_range_torus 1 one_ne_zero)

/-- The diagram of the right-handed trefoil is not unknotted. -/
theorem not_isUnknotted_posTrefoil : ¬ CableModelsLift.posTrefoil.IsUnknotted :=
  not_isUnknotted_of_iUnion_range (e := mirror) (by
    rw [CableModelsLift.posTrefoil, iUnion_range_torus, ← range_comp]
    congr 1
    funext t
    simp [mirror, CableModelsLift.torFun])

/-- Some diagram of one component is not unknotted: there are knotted knots. -/
theorem exists_n_eq_one_and_not_isUnknotted : ∃ D : PlaneDiagram, D.n = 1 ∧ ¬ D.IsUnknotted :=
  ⟨CableModelsLift.negTrefoil, rfl, not_isUnknotted_negTrefoil⟩

end Khovanov.PlaneDiagram.UnknottedDiagramSanity

import Canon.Other.Proofs.Lemmas.Topology.FirstCohomologyExtension
import Canon.Other.Proofs.Lemmas.Topology.TubeClassExtension
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.Site

/-!
# The class of a surface with the points of a grading sphere in a disc

On a decorated surface with the points of a grading sphere put in a disc free of its own points
there is a homomorphism on first homology which is the class of the surface outside the disc and
that of the sphere inside it.

## Main results

* `Canon.SphereHandle.exists_siteHom`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff Real

namespace Canon

/-- A nullhomotopic map kills first homology. -/
theorem singularHomologyMap_one_eq_zero_of_homotopic_const {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, Y)} {c : Y} (h : f.Homotopic (ContinuousMap.const X c))
    (z : singularHomology 1 X) : singularHomologyMap 1 f z = 0 := by
  obtain ⟨x, rfl⟩ := (reducedHomologyEquiv X 0).surjective z
  rw [← reducedHomologyEquiv_naturality, reducedMap_eq_of_homotopic h, reducedMap_const, map_zero]

/-- The class of a logarithm vanishes on what comes from where its function is nullhomotopic. -/
theorem CircleWinding.toHomologyHom_logClass_map_eq_zero {A : Type} [AddCommGroup A]
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {s : Set X}
    (a : C(X, {z : ℂ // z ≠ 0})) (hs : s.Subsingleton) (χ : ℂ →+ A) (q : C(Y, X))
    {c : {z : ℂ // z ≠ 0}} (h : (a.comp q).Homotopic (ContinuousMap.const Y c))
    (z : singularHomology 1 Y) :
    RelativeCohomologyOne.toHomologyHom (logClass a hs χ) (singularHomologyMap 1 q z) = 0 := by
  rw [← RelativeCohomologyOne.toHomologyHom_map q (mapsTo_empty q s),
    map_logClass a hs χ q (mapsTo_empty q s) subsingleton_empty,
    ← ContinuousMap.id_comp (a.comp q),
    ← map_logClass (ContinuousMap.id _) subsingleton_empty χ (a.comp q)
      (mapsTo_empty _ ∅) subsingleton_empty,
    RelativeCohomologyOne.toHomologyHom_map,
    singularHomologyMap_one_eq_zero_of_homotopic_const h, map_zero]

namespace SphereHandle

open DecoratedSurface (gradingSlots gradingCoordinate gradingSphere gradingUnit)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

/-- The degrees form a divisible group. -/
@[instance_reducible]
private def divisibleDegrees : DivisibleBy (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ℤ where
  div a n := QuotientAddGroup.mk (a.out / n)
  div_zero a := by simp
  div_cancel {n} a hn := by
    rw [← QuotientAddGroup.mk_zsmul]
    conv_rhs => rw [← a.out_eq']
    refine congrArg QuotientAddGroup.mk ?_
    rw [zsmul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 hn)]

lemma norm_le_half_of_mem_slotSet {k : ℤ} {x : E2} (hx : x ∈ slotSet k) : ‖x‖ ≤ 1 / 2 := by
  obtain ⟨i, rfl⟩ := hx
  show ‖gradingCoordinate ((gradingSlots k).get i)‖ ≤ _
  generalize (gradingSlots k).get i = j
  refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  fin_cases j <;> norm_num [gradingCoordinate]

/-- A point outside the slots lands off the points of the grading sphere. -/
lemma point_mem_compl_points {k : ℤ} {x : E2} (hx : x ∉ slotSet k) :
    SpherePlane.point x ∈ (gradingSphere r k).pointsᶜ := by
  rintro ⟨i, hi⟩
  refine hx ⟨i, ?_⟩
  have h := congrArg (fun v : UnitSphere 2 ↦ SpherePlane.projection v) hi
  exact ((SpherePlane.projection_embedding _).symm.trans h).trans
    (SpherePlane.projection_embedding x)

/-- Beyond the slots the function of the grading sphere has negative real part. -/
lemma re_gradingUnit_neg {k : ℤ} {x : E2} (hx : 1 / 2 < ‖x‖)
    (h : SpherePlane.point x ∈ (gradingSphere r k).pointsᶜ) :
    ((gradingUnit k ⟨SpherePlane.point x, h⟩ : {z : ℂ // z ≠ 0}) : ℂ).re < 0 := by
  have hsq : (1 / 2 : ℝ) ^ 2 < ‖x‖ ^ 2 := pow_lt_pow_left₀ hx (by norm_num) two_ne_zero
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
  simp only [Real.norm_eq_abs, sq_abs] at hsq
  have hd := SpherePlane.denominator_pos x
  have : (SpherePlane.embedding x) 2 < 3 / 5 := by
    have h1 := SpherePlane.one_add_embedding x
    have h2 : 2 / (1 + (x 0 ^ 2 + x 1 ^ 2)) < 8 / 5 := by
      rw [div_lt_iff₀ hd]
      nlinarith
    linarith
  simpa [gradingUnit, DecoratedSurface.gradingFunction, SpherePlane.point] using this

/-- On a surface with the points of the grading sphere put in a disc there is a homomorphism that
is the class of the surface outside the disc and that of the sphere inside it. -/
theorem exists_siteHom (S : DecoratedSurface r) (k : ℤ) {d : E2 → S.surface.carrier}
    (hd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d) (hdi : Function.Injective d)
    (hdp : ∀ x, d x ∉ S.points) :
    ∃ φ : singularHomology 1 ↥(S.points ∪ d '' slotSet k)ᶜ →+
        ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      (∀ (ι : C(↥(S.points ∪ d '' closedBall 0 (3 / 4))ᶜ, ↥(S.points ∪ d '' slotSet k)ᶜ))
        (j' : C(↥(S.points ∪ d '' closedBall 0 (3 / 4))ᶜ, S.Punctured)),
        (∀ y, (ι y : S.surface.carrier) = y) → (∀ y, (j' y : S.surface.carrier) = y) →
        ∀ z, φ (singularHomologyMap 1 ι z) =
          RelativeCohomologyOne.toHomologyHom S.omega (singularHomologyMap 1 j' z)) ∧
      ∀ (ι : C(↥(ball (0 : E2) 1 \ slotSet k), ↥(S.points ∪ d '' slotSet k)ᶜ))
        (j' : C(↥(ball (0 : E2) 1 \ slotSet k), (gradingSphere r k).Punctured)),
        (∀ x, (ι x : S.surface.carrier) = d x) →
        (∀ x, ((j' x).1 : UnitSphere 2) = SpherePlane.point x) →
        ∀ z, φ (singularHomologyMap 1 ι z) =
          RelativeCohomologyOne.toHomologyHom (gradingSphere r k).omega
            (singularHomologyMap 1 j' z) := by
  have := divisibleDegrees
  have hde : IsOpenEmbedding d := IsLocalDiffeomorph.isOpenEmbedding hd hdi
  set A : Set S.surface.carrier := (S.points ∪ d '' slotSet k)ᶜ
  let U : Set A := Subtype.val ⁻¹' (S.points ∪ d '' closedBall 0 (3 / 4))ᶜ
  let V : Set A := Subtype.val ⁻¹' (d '' ball 0 1)
  have hU : IsOpen U := (((finite_range _).isClosed.union
    ((isCompact_closedBall (0 : E2) _).image hde.continuous).isClosed).isOpen_compl).preimage
      continuous_subtype_val
  have hV : IsOpen V := (hde.isOpenMap _ isOpen_ball).preimage continuous_subtype_val
  have hcov : U ∪ V = univ := eq_univ_of_forall fun y ↦ by
    by_cases h : (y : S.surface.carrier) ∈ S.points ∪ d '' closedBall 0 (3 / 4)
    · rcases h with h | ⟨x, hx, e⟩
      · exact (y.2 (.inl h)).elim
      · exact .inr ⟨x, mem_ball_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 hx]), e⟩
    · exact .inl h
  let crd : C(V, E2) := ⟨fun y ↦ hde.isEmbedding.toHomeomorph.symm
      ⟨y.1.1, image_subset_range d _ y.2⟩,
    hde.isEmbedding.toHomeomorph.symm.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
  have hcrd : ∀ y : V, d (crd y) = y.1.1 := fun y ↦
    congrArg Subtype.val (hde.isEmbedding.toHomeomorph.apply_symm_apply
      ⟨y.1.1, image_subset_range d _ y.2⟩)
  have hball : ∀ y : V, crd y ∈ ball 0 1 \ slotSet k := fun y ↦
    ⟨by obtain ⟨x, hx, e⟩ := y.2; rwa [← hdi (e.trans (hcrd y).symm)],
      fun h ↦ y.1.2 (.inr ⟨_, h, hcrd y⟩)⟩
  let cV : C(V, ↥(ball (0 : E2) 1 \ slotSet k)) :=
    ⟨fun y ↦ ⟨crd y, hball y⟩, crd.continuous.subtype_mk _⟩
  let toU : C(U, S.Punctured) := ⟨fun y ↦ ⟨y.1.1, fun h ↦ y.1.2 (.inl h)⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let pt : C(↥(ball (0 : E2) 1 \ slotSet k), (gradingSphere r k).Punctured) :=
    ⟨fun x ↦ ⟨SpherePlane.point x.1, point_mem_compl_points x.2.2⟩,
      (SpherePlane.contMDiff_point.continuous.comp
        continuous_subtype_val).subtype_mk _⟩
  let iV : C(↥(U ∩ V), V) := ContinuousMap.inclusion inter_subset_right
  let dP : C(E2, S.Punctured) := ⟨fun x ↦ ⟨d x, hdp x⟩, hde.continuous.subtype_mk _⟩
  have hout : ∀ y : ↥(U ∩ V), 3 / 4 < ‖crd (iV y)‖ := fun y ↦ not_le.1 fun h ↦
    y.2.1 (.inr ⟨_, mem_closedBall_zero_iff.2 h, hcrd (iV y)⟩)
  obtain ⟨φ, hφU, hφV⟩ := exists_singularHomology_hom_extension hU hV hcov
    ((RelativeCohomologyOne.toHomologyHom S.omega).comp (singularHomologyMap 1 toU))
    ((RelativeCohomologyOne.toHomologyHom (gradingSphere r k).omega).comp
      ((singularHomologyMap 1 pt).comp (singularHomologyMap 1 cV))) fun z ↦ by
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      ← singularHomologyMap_comp, ← singularHomologyMap_comp, ← singularHomologyMap_comp]
    have h1 : singularHomologyMap 1
        (toU.comp (ContinuousMap.inclusion inter_subset_left)) z = 0 := by
      rw [show toU.comp (ContinuousMap.inclusion inter_subset_left) = dP.comp (crd.comp iV) from
        ContinuousMap.ext fun y ↦ Subtype.ext (hcrd (iV y)).symm]
      refine singularHomologyMap_one_eq_zero_of_homotopic_const (c := dP 0) ⟨{
        toFun := fun p ↦ dP ((1 - (p.1 : ℝ)) • crd (iV p.2))
        continuous_toFun := by fun_prop
        map_zero_left := fun y ↦ by simp
        map_one_left := fun y ↦ by simp }⟩ z
    rw [h1, map_zero]
    refine (CircleWinding.toHomologyHom_logClass_map_eq_zero (gradingUnit k)
      (DecoratedSurface.subsingleton_southPole k) (DecoratedSurface.turnDegree r) _
      (c := ⟨-1, by norm_num⟩) ⟨{
        toFun := fun p ↦ ⟨(1 - (p.1 : ℝ) : ℝ) * (gradingUnit k (pt (cV (iV p.2))) : ℂ) +
          ((p.1 : ℝ) : ℂ) * (-1), ?_⟩
        continuous_toFun := ?_
        map_zero_left := fun y ↦ Subtype.ext (by simp; rfl)
        map_one_left := fun y ↦ Subtype.ext (by simp) }⟩ z).symm
    · intro h0
      have hre := congrArg Complex.re h0
      have hn : ((gradingUnit k (pt (cV (iV p.2))) : {z : ℂ // z ≠ 0}) : ℂ).re < 0 :=
        re_gradingUnit_neg (show (1 : ℝ) / 2 < ‖crd (iV p.2)‖ by linarith [hout p.2]) _
      simp at hre
      rcases p.1.2.2.eq_or_lt with e | e
      · rw [e] at hre; norm_num at hre
      · nlinarith [p.1.2.1, mul_neg_of_pos_of_neg (sub_pos.2 e) hn]
    · refine Continuous.subtype_mk (.add (.mul (by fun_prop) ?_) (by fun_prop)) _
      exact (continuous_subtype_val.comp
        ((gradingUnit k).comp (pt.comp (cV.comp iV))).continuous).comp continuous_snd
  refine ⟨φ, fun ι j' hι hj' z ↦ ?_, fun ι j' hι hj' z ↦ ?_⟩
  · let l : C(↥(S.points ∪ d '' closedBall 0 (3 / 4))ᶜ, U) :=
      ⟨fun y ↦ ⟨ι y, fun h ↦ y.2 (hι y ▸ h)⟩, ι.continuous.subtype_mk _⟩
    rw [show ι = (subtypeInclusion U).comp l from rfl, singularHomologyMap_comp, hφU,
      AddMonoidHom.comp_apply, ← singularHomologyMap_comp,
      show toU.comp l = j' from
        ContinuousMap.ext fun y ↦ Subtype.ext ((hι y).trans (hj' y).symm)]
  · let l : C(↥(ball (0 : E2) 1 \ slotSet k), V) :=
      ⟨fun x ↦ ⟨ι x, x, x.2.1, (hι x).symm⟩, ι.continuous.subtype_mk _⟩
    rw [show ι = (subtypeInclusion V).comp l from rfl, singularHomologyMap_comp, hφV,
      AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← singularHomologyMap_comp,
      ← singularHomologyMap_comp,
      show (pt.comp cV).comp l = j' from ContinuousMap.ext fun x ↦ Subtype.ext (by
        refine Eq.trans ?_ (hj' x).symm
        exact congrArg SpherePlane.point (hdi ((hcrd (l x)).trans (hι x))))]

end SphereHandle

end Canon

end

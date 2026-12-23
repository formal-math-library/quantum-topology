import Canon.Published2.ManifoldSpace.ThomPlanes

/-!
# Tests for the map from the Thom space to the space of submanifolds with structure

The map takes the base point to the empty manifold. It is injective on points, and its values are
the affine planes with constant structure and the empty manifold. Example: the lines of the plane
that are parallel to the first axis.
-/

namespace Published2.ManifoldSpace.ThomPlanesSanity

open CategoryTheory Opposite Set

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {Y : Type} [TopologicalSpace Y]
  (g : C(Y, RealGrassmannian d (EuclideanSpace ℝ ι)))

/-- The base point of the Thom space goes to the empty manifold. -/
theorem thomToPlanes_base (n : ℕ∞) (P : TopCat.{0}ᵒᵖ) :
    (thomToPlanes n g).app P
        (TopCat.ofHom (.const _ (Quot.mk _ (.inr ()) : ThomSpace (normalProjection g)))) =
      emptyFamily n d univ _ P :=
  rfl

/-- A point of the Thom space is the base point or the class of a vector of length less than `1`. -/
theorem eq_base_or_eq_mk (t : ThomSpace (normalProjection g)) : t = Quot.mk _ (.inr ()) ∨
    ∃ q : ThomSpace.disc (normalProjection g), ‖q.1.2‖ < 1 ∧ t = Quot.mk _ (.inl q) := by
  induction t using Quot.ind with
  | _ a =>
    rcases a with q | u
    · rcases q.2.2.lt_or_eq with h | h
      · exact Or.inr ⟨q, h, rfl⟩
      · exact Or.inl (Quot.sound ⟨q, rfl, rfl, h⟩)
    · exact Or.inl rfl

/-- The plane of the class of a vector of length less than `1`. -/
theorem thomPlane_mk {q : ThomSpace.disc (normalProjection g)} (hq : ‖q.1.2‖ < 1) :
    thomPlane (g := g) (Quot.mk _ (.inl q)) = affinePlane (fun y => (g y).toSubmodule) q.1.1
      (WithLp.toLp 2 ((1 - ‖q.1.2‖)⁻¹ • q.1.2)) := by
  have h : thomVector (g := g) (Quot.mk _ (.inl q)) = some q.1 := if_pos hq
  exact congrArg (fun o => o.elim ∅ fun q => affinePlane (fun y => (g y).toSubmodule) q.1
    (WithLp.toLp 2 ((1 - ‖q.2‖)⁻¹ • q.2))) h

/-- The fibre of the disc bundle over `y` consists of the vectors orthogonal to the plane `g y`. -/
theorem mulVec_eq_iff {y : Y} {v : ι → ℝ} :
    (normalProjection g y).mulVec v = v ↔ (g y).1 (WithLp.toLp 2 v) = 0 := by
  have h : WithLp.toLp 2 ((normalProjection g y).mulVec v) = (1 - (g y).1) (WithLp.toLp 2 v) :=
    DFunLike.congr_fun (Matrix.toEuclideanCLM.apply_symm_apply (1 - (g y).1)) _
  rw [← (WithLp.toLp_injective 2).eq_iff, h]
  exact sub_eq_self

omit [DecidableEq ι] in
/-- Two vectors of length less than `1` are equal if their multiples by `1 / (1 - r)` are, where `r`
is the length. -/
theorem eq_of_smul_eq {u v : ι → ℝ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1)
    (h : (1 - ‖u‖)⁻¹ • u = (1 - ‖v‖)⁻¹ • v) : u = v := by
  have hu' : 0 < 1 - ‖u‖ := sub_pos.2 hu
  have hv' : 0 < 1 - ‖v‖ := sub_pos.2 hv
  have h1 := congrArg norm h
  rw [norm_smul, norm_smul, norm_inv, norm_inv, Real.norm_of_nonneg hu'.le,
    Real.norm_of_nonneg hv'.le, inv_mul_eq_div, inv_mul_eq_div,
    div_eq_div_iff hu'.ne' hv'.ne'] at h1
  have h2 : ‖u‖ = ‖v‖ := by linarith
  rw [h2] at h
  exact smul_right_injective _ (inv_ne_zero hv'.ne') h

/-- Different points of the Thom space go to different manifolds with structure. -/
theorem injective_app_point (n : ℕ∞) :
    Function.Injective ((thomToPlanes n g).app (op (TopCat.of PUnit))) := by
  intro s t h
  have h1 : thomPlane (s.hom ()) = thomPlane (t.hom ()) :=
    congrFun (congrArg StructuredFamily.member h) ()
  refine ConcreteCategory.hom_ext _ _ fun _ => ?_
  change s.hom () = t.hom ()
  have hne {q : ThomSpace.disc (normalProjection g)} (hq : ‖q.1.2‖ < 1) :
      (WithLp.toLp 2 ((1 - ‖q.1.2‖)⁻¹ • q.1.2), q.1.1) ∈
        thomPlane (g := g) (Quot.mk _ (.inl q)) := by
    rw [thomPlane_mk g hq]
    exact ⟨by rw [sub_self]; exact zero_mem _, rfl⟩
  rcases eq_base_or_eq_mk g (s.hom ()) with hs | ⟨q, hq, hs⟩ <;>
    rcases eq_base_or_eq_mk g (t.hom ()) with ht | ⟨r, hr, ht⟩ <;> rw [hs, ht] at h1 ⊢
  · exact ((h1.symm.subset (hne hr) : _ ∈ (∅ : Set _))).elim
  · exact ((h1.subset (hne hq) : _ ∈ (∅ : Set _))).elim
  · have h2 := h1.subset (hne hq)
    rw [thomPlane_mk g hr] at h2
    obtain ⟨⟨⟨y, u⟩, hu⟩, ⟨⟨z, v⟩, hv⟩⟩ := q, r
    obtain ⟨h3, rfl : y = z⟩ := h2
    have h4 :
        (g y).1 (WithLp.toLp 2 ((1 - ‖u‖)⁻¹ • u) - WithLp.toLp 2 ((1 - ‖v‖)⁻¹ • v)) = 0 := by
      rw [WithLp.toLp_smul, WithLp.toLp_smul, map_sub, map_smul, map_smul,
        (mulVec_eq_iff g).1 hu.1, (mulVec_eq_iff g).1 hv.1, smul_zero, smul_zero, sub_zero]
    have h5 := (mem_toSubmodule_iff (g y)).1 h3
    have h6 : WithLp.toLp 2 ((1 - ‖u‖)⁻¹ • u) = WithLp.toLp 2 ((1 - ‖v‖)⁻¹ • v) :=
      sub_eq_zero.1 (((sub_eq_zero.1 h5).trans h4))
    obtain rfl := eq_of_smul_eq hq hr (congrArg WithLp.ofLp h6)
    rfl

/-- The values of the map on points are the affine planes and the empty manifold. -/
theorem mem_range_app_point_iff {n : ℕ∞} (W : (structuredFamilies n d univ
    fun y => (g y).toSubmodule).obj (op (TopCat.of PUnit))) :
    W ∈ range ((thomToPlanes n g).app (op (TopCat.of PUnit))) ↔
      W.member () ∈ affinePlanes fun y => (g y).toSubmodule := by
  constructor
  · rintro ⟨f, rfl⟩
    change thomPlane (f.hom ()) ∈ _
    rcases eq_base_or_eq_mk g (f.hom ()) with h | ⟨q, hq, h⟩ <;> rw [h]
    · exact .inl rfl
    · exact .inr ⟨(q.1.1, WithLp.toLp 2 ((1 - ‖q.1.2‖)⁻¹ • q.1.2)), (thomPlane_mk g hq).symm⟩
  · intro hW
    rcases hW with h | ⟨⟨y, w⟩, h⟩
    · exact ⟨TopCat.ofHom (.const _ (Quot.mk _ (.inr ()))),
        StructuredFamily.ext (funext fun _ => h.symm)⟩
    · let a : ι → ℝ := WithLp.ofLp ((1 - (g y).1) w)
      have ha : 0 < 1 + ‖a‖ := by positivity
      have hn : ‖(1 + ‖a‖)⁻¹ • a‖ = ‖a‖ / (1 + ‖a‖) := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, inv_mul_eq_div]
      have hlt : ‖(1 + ‖a‖)⁻¹ • a‖ < 1 := by
        rw [hn, div_lt_one ha]
        linarith
      have hfix : (normalProjection g y).mulVec a = a :=
        (mulVec_eq_iff g).2 (DFunLike.congr_fun (g y).2.1.mul_one_sub_self w)
      let q : ThomSpace.disc (normalProjection g) := ⟨(y, (1 + ‖a‖)⁻¹ • a),
        (Matrix.mulVec_smul _ _ _).trans (congrArg _ hfix), hlt.le⟩
      refine ⟨TopCat.ofHom (.const _ (Quot.mk _ (.inl q))),
        StructuredFamily.ext (funext fun _ => ?_)⟩
      refine (thomPlane_mk g (q := q) hlt).trans (Eq.trans ?_ h)
      have hq : (1 - ‖q.1.2‖)⁻¹ • q.1.2 = a := by
        change (1 - ‖(1 + ‖a‖)⁻¹ • a‖)⁻¹ • (1 + ‖a‖)⁻¹ • a = a
        rw [hn, one_sub_div ha.ne', add_sub_cancel_right, inv_div, div_one, smul_smul,
          mul_inv_cancel₀ ha.ne', one_smul]
      rw [hq]
      have hw : WithLp.toLp 2 a = w - (g y).1 w := rfl
      ext z
      refine and_congr_left fun _ => ?_
      rw [hw, sub_sub_eq_add_sub, add_sub_right_comm]
      exact Submodule.add_mem_iff_left _ ⟨w, rfl⟩

/-! ### Lines parallel to the first axis -/

/-- The first axis of the plane, as the only value of a map to the Grassmannian. -/
noncomputable def axis : C(Unit, RealGrassmannian 1 (EuclideanSpace ℝ (Fin 2))) :=
  .const _ ⟨(ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).starProjection,
    isStarProjection_starProjection, by
      rw [Submodule.range_starProjection]
      exact finrank_span_singleton (by simp)⟩

/-- A vector lies on the axis if its second coordinate vanishes. -/
theorem mem_axis_iff (x : EuclideanSpace ℝ (Fin 2)) : x ∈ (axis ()).toSubmodule ↔ x 1 = 0 := by
  have h : (axis ()).toSubmodule = ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
    Submodule.range_starProjection _
  rw [h, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · intro hx
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i <;> simp [hx]

/-- The vector `(0, 1/2)` in the fibre of the disc bundle over the axis. -/
noncomputable def halfVector : ThomSpace.disc (normalProjection axis) :=
  ⟨((), ![0, 1 / 2]), (mulVec_eq_iff axis).2 <|
    (Submodule.starProjection_apply_eq_zero_iff _).2 <|
      Submodule.mem_orthogonal_singleton_iff_inner_right.2
        (by simp [EuclideanSpace.inner_single_left]), by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    fin_cases i <;> norm_num⟩

/-- The class of the vector `(0, 1/2)` goes to the horizontal line at the height `1`. -/
theorem member_halfVector (n : ℕ∞) :
    ((thomToPlanes n axis).app (op (TopCat.of PUnit)) (TopCat.ofHom
      (.const _ (Quot.mk _ (.inl halfVector) : ThomSpace (normalProjection axis))))).member () =
      {z | z.1 1 = 1} := by
  have hn : ‖halfVector.1.2‖ = 1 / 2 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_) ?_
    · fin_cases i <;> norm_num [halfVector]
    · refine le_trans ?_ (norm_le_pi_norm _ 1)
      norm_num [halfVector]
  refine (thomPlane_mk axis (by rw [hn]; norm_num)).trans ?_
  ext z
  change z.1 - _ ∈ (axis ()).toSubmodule ∧ _ ↔ _
  rw [mem_axis_iff, hn]
  simp [halfVector, sub_eq_zero]
  norm_num

end Published2.ManifoldSpace.ThomPlanesSanity

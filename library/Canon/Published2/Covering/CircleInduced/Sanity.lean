import Canon.Lemmas.Covering.CircleFibreProduct
import Canon.Published2.Covering.CircleInduced
import Canon.Topology.InfiniteCyclicCovering

/-!
# Tests for the infinite cyclic cover induced by a map to the circle

The projection is a covering map onto the base, and the powers of the shift act on its fibres
without fixed points and transitively.  The identity of the circle induces the covering of the
circle by the line, which is an infinite cyclic covering; a constant map induces a covering that
is not connected.
-/

namespace Published2.Covering.CircleInducedSanity

noncomputable section

variable {X : Type*} [TopologicalSpace X] (φ : C(X, AddCircle (1 : ℝ)))

/-- The cover is the fibre product that the library has for circle-valued maps. -/
theorem eq_infiniteCyclicCover : CircleInduced φ = φ.infiniteCyclicCover :=
  rfl

/-- The cover consists of the points of the space, each with a real representative of its value. -/
theorem mem_iff (x : X) (t : ℝ) : (x, t) ∈ CircleInduced φ ↔ φ x = (t : AddCircle (1 : ℝ)) :=
  Iff.rfl

/-- The projection forgets the real value. -/
theorem proj_mk (x : X) (t : ℝ) (h : (x, t) ∈ CircleInduced φ) :
    CircleInduced.proj φ ⟨(x, t), h⟩ = x :=
  rfl

/-- The shift lowers the real value by one and keeps the point of the space. -/
theorem downShift_apply (e : CircleInduced φ) :
    (CircleInduced.downShift φ e : X × ℝ) = ((e : X × ℝ).1, (e : X × ℝ).2 - 1) :=
  rfl

/-- The powers of the shift are the opposite powers of the shift upwards. -/
theorem downShift_zpow (n : ℤ) (e : CircleInduced φ) :
    (CircleInduced.downShift φ ^ n) e = (AddCircle.pullbackShift φ ^ (-n)) e :=
  congrArg (fun f => f e) (inv_zpow' (AddCircle.pullbackShift φ) n)

/-- The projection is a covering map. -/
theorem isCoveringMap_proj : IsCoveringMap (CircleInduced.proj φ) :=
  AddCircle.isCoveringMap_pullback_fst φ

/-- The covering reaches every point of the space. -/
theorem proj_surjective : Function.Surjective (CircleInduced.proj φ) :=
  AddCircle.pullback_fst_surjective φ

/-- Two points lie over the same point exactly when a power of the shift takes one to the other. -/
theorem proj_eq_proj_iff (d e : CircleInduced φ) :
    CircleInduced.proj φ d = CircleInduced.proj φ e ↔
      ∃ n : ℤ, (CircleInduced.downShift φ ^ n) d = e := by
  refine (AddCircle.pullback_fst_eq_iff φ d e).trans
    ⟨fun ⟨n, h⟩ => ⟨-n, ?_⟩, fun ⟨n, h⟩ => ⟨-n, (downShift_zpow φ n d).symm.trans h⟩⟩
  exact (downShift_zpow φ (-n) d).trans ((neg_neg n).symm ▸ h)

/-- Only the trivial power of the shift has a fixed point. -/
theorem eq_zero_of_downShift_zpow (n : ℤ) (e : CircleInduced φ)
    (h : (CircleInduced.downShift φ ^ n) e = e) : n = 0 :=
  neg_eq_zero.1 (AddCircle.eq_zero_of_pullbackShift_zpow_apply_eq one_ne_zero φ
    ((downShift_zpow φ n e).symm.trans h))

/-- A connected cover is an infinite cyclic covering in the sense of the library. -/
theorem isInfiniteCyclicCovering [PathConnectedSpace (CircleInduced φ)] :
    IsInfiniteCyclicCovering (CircleInduced.proj φ) (CircleInduced.downShift φ) :=
  ⟨isCoveringMap_proj φ, proj_surjective φ, inferInstance, proj_eq_proj_iff φ,
    eq_zero_of_downShift_zpow φ⟩

/-- Over the class of `t` the cover that the identity of the circle induces has the point `t`. -/
theorem mk_mem_id (t : ℝ) : ((t : AddCircle (1 : ℝ)), t) ∈ CircleInduced (.id _) :=
  rfl

/-- The cover that the identity of the circle induces is the line. -/
def line : CircleInduced (ContinuousMap.id (AddCircle (1 : ℝ))) ≃ₜ ℝ where
  toFun e := (e : AddCircle (1 : ℝ) × ℝ).2
  invFun t := ⟨(t, t), mk_mem_id t⟩
  left_inv e := Subtype.ext (Prod.ext e.2.symm rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.snd
  continuous_invFun :=
    ((AddCircle.continuous_mk' (1 : ℝ)).prodMk continuous_id).subtype_mk fun _ => rfl

/-- Under this identification the projection is the quotient map of the line onto the circle. -/
theorem proj_line_symm (t : ℝ) :
    CircleInduced.proj (ContinuousMap.id _) (line.symm t) = (t : AddCircle (1 : ℝ)) :=
  rfl

/-- Under this identification the shift is the translation of the line by minus one. -/
theorem downShift_line_symm (t : ℝ) :
    CircleInduced.downShift (ContinuousMap.id _) (line.symm t) = line.symm (t - 1) :=
  Subtype.ext (Prod.ext (by
    change (t : AddCircle (1 : ℝ)) = ((t - 1 : ℝ) : AddCircle (1 : ℝ))
    simp [AddCircle.coe_period]) rfl)

/-- The shift takes the point with the real value zero to the one with minus one. -/
theorem downShift_zero (h : ((0 : AddCircle (1 : ℝ)), (0 : ℝ)) ∈ CircleInduced (.id _)) :
    (CircleInduced.downShift (.id _) ⟨(0, 0), h⟩ : AddCircle (1 : ℝ) × ℝ).2 = -1 :=
  zero_sub 1

/-- The covering of the circle by the line is an infinite cyclic covering. -/
theorem isInfiniteCyclicCovering_id :
    IsInfiniteCyclicCovering (CircleInduced.proj (ContinuousMap.id (AddCircle (1 : ℝ))))
      (CircleInduced.downShift (ContinuousMap.id (AddCircle (1 : ℝ)))) :=
  have := line.symm.surjective.pathConnectedSpace line.symm.continuous
  isInfiniteCyclicCovering _

/-- A constant map induces the product of the space with the integers, which is not connected. -/
theorem not_isInfiniteCyclicCovering_const [Nonempty X] :
    ¬ IsInfiniteCyclicCovering (CircleInduced.proj (.const X (0 : AddCircle (1 : ℝ))))
      (CircleInduced.downShift (.const X (0 : AddCircle (1 : ℝ)))) := by
  rintro ⟨_, _, h, _⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  have hmem (n : ℤ) : (x, (n : ℝ)) ∈ CircleInduced (.const X (0 : AddCircle (1 : ℝ))) :=
    ((AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨n, by simp⟩).symm
  have hc : Continuous fun e : CircleInduced (.const X (0 : AddCircle (1 : ℝ))) =>
    (e : X × ℝ).2 := continuous_subtype_val.snd
  obtain ⟨⟨⟨y, t⟩, he⟩, ht⟩ := mem_range_of_exists_le_of_exists_ge (c := (1 / 2 : ℝ)) hc
    ⟨⟨_, hmem 0⟩, by norm_num⟩ ⟨⟨_, hmem 1⟩, by norm_num⟩
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 (mem_iff _ _ _ |>.1 he).symm
  have h2 : (n : ℝ) = 1 / 2 := by
    rw [← zsmul_one, hn]
    exact ht
  have h3 : (2 * n : ℤ) = 1 := by
    have : (2 * n : ℝ) = 1 := by
      rw [h2]
      norm_num
    exact_mod_cast this
  omega

end

end Published2.Covering.CircleInducedSanity

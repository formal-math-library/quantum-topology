/-
Tests for unit normal fields and the push of a surface along a normal field.
-/
import Canon.Published3.Surface.NormalPush
import Canon.Knot.SeifertMatrix
import Canon.Knot.Standard
import Canon.Lemmas.Knot.SurfaceTangentCone
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# Tests for `Published3.UnitNormalField` and `Published3.normalPush`

* Unit normal fields. Examples: the outward normal of the unit sphere, a unit vector orthogonal to a
  flat surface, the positive normal of an oriented surface whose boundary is a link. The field is
  orthogonal to the segments that lie in the surface, and a surface in three-space has at each point
  only two unit normal vectors. Non-example: an open set has no such field.
* The push. The level zero is the surface; a point is pushed by the distance `|t|`, towards its
  normal vector for `t > 0`; the opposite field exchanges the two sides.
* The pushes of the unit sphere with `|t| < 1` are an open embedding onto the ball of radius two
  without its centre, and the push with `t = -1` is constant.
* The flat disc that the unknot bounds, without its boundary circle: with the width
  `w = 1 - x² - y²` the bicollar `(b, s) ↦ normalPush ν (b, s w(b))`, `|s| < 1`, is an open
  embedding, and it misses the unknot.
* A surface in three-space with a bicollar of this kind is two-sided.
* The push-off of a curve by which Seifert matrices are defined is a value of this map.
-/

noncomputable section

namespace Published3.NormalPushSanity

open Metric Set Topology Filter
open scoped Manifold

section Field

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : Set V}

/-- The opposite of a unit normal field. -/
def neg (ν : UnitNormalField F) : UnitNormalField F where
  toFun b := -ν.toFun b
  continuous_toFun := ν.continuous_toFun.neg
  norm_eq_one b := by rw [norm_neg, ν.norm_eq_one]
  inner_eq_zero b v hv := by rw [inner_neg_left, ν.inner_eq_zero b v hv, neg_zero]

/-- Example. The outward unit normal field of the unit sphere. -/
def sphereNormal (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    UnitNormalField (sphere (0 : V) 1) where
  toFun b := b
  continuous_toFun := continuous_subtype_val
  norm_eq_one b := by simp
  inner_eq_zero b v hv := by
    obtain ⟨α, l, hl, c, d, hd, hmem, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
    have h1 : Tendsto (fun n => inner ℝ (b : V) (c n • d n)) l (𝓝 (inner ℝ (b : V) v)) :=
      tendsto_const_nhds.inner hcd
    have h2 : Tendsto (fun n => -(1 / 2) * inner ℝ (d n) (c n • d n)) l
        (𝓝 (-(1 / 2) * inner ℝ (0 : V) v)) := (hd.inner hcd).const_mul _
    rw [inner_zero_left, mul_zero] at h2
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    filter_upwards [hmem] with n hn
    rw [mem_sphere_zero_iff_norm] at hn
    have h3 := norm_add_sq_real (b : V) (d n)
    rw [hn, norm_eq_of_mem_sphere b] at h3
    rw [inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    linear_combination (-c n / 2) * h3

/-- Example. A unit vector `a` gives a unit normal field of every subset of a hyperplane orthogonal
to `a`. -/
def flatNormal (F : Set V) (a : V) (ha : ‖a‖ = 1) (hF : ∀ b ∈ F, inner ℝ a b = 0) :
    UnitNormalField F where
  toFun _ := a
  continuous_toFun := continuous_const
  norm_eq_one _ := ha
  inner_eq_zero b v hv := by
    obtain ⟨α, l, hl, c, d, hd, hmem, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
    refine tendsto_nhds_unique ((tendsto_const_nhds (x := a)).inner hcd)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [hmem] with n hn
    have h := hF _ hn
    rw [inner_add_right, hF b b.2, zero_add] at h
    rw [inner_smul_right, h, mul_zero]

/-- The field is orthogonal to the segments that lie in the surface. -/
theorem inner_sub_eq_zero (ν : UnitNormalField F) (b : F) (x : V) (h : segment ℝ (b : V) x ⊆ F) :
    inner ℝ (ν.toFun b) (x - b) = 0 :=
  ν.inner_eq_zero b _ (mem_tangentConeAt_of_segment_subset h)

/-- Non-example. An open set that is not empty has no unit normal field: all vectors are tangent
to it. -/
theorem isEmpty_of_isOpen (hF : IsOpen F) (hne : F.Nonempty) : IsEmpty (UnitNormalField F) := by
  refine ⟨fun ν => ?_⟩
  obtain ⟨b, hb⟩ := hne
  have h := ν.inner_eq_zero ⟨b, hb⟩ (ν.toFun ⟨b, hb⟩)
    (by rw [tangentConeAt_of_mem_nhds (hF.mem_nhds hb)]; trivial)
  rw [real_inner_self_eq_norm_sq, ν.norm_eq_one] at h
  norm_num at h

/-- Example. The positive normal field of a compact oriented surface in three-space whose boundary
is a link, as in the definition of Seifert matrices, is a unit normal field. -/
def ofIsOrientedSurface {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : Knot.IsSeifertMatrix.IsOrientedSurface L F ν) : UnitNormalField F where
  toFun b := ν b
  continuous_toFun := h.2.2.2.1.continuous.comp continuous_subtype_val
  norm_eq_one b := h.2.2.2.2.1 b b.2
  inner_eq_zero b v hv := by
    refine Knot.inner_eq_zero_of_mem_tangentConeAt (C := L.carrier) b.2 ?_ (fun γ w hγ h0 hw => ?_) hv
    · by_cases hb : (b : EuclideanSpace ℝ (Fin 3)) ∈ L.carrier
      · exact Or.inr (h.2.2.1 b hb)
      · exact Or.inl (h.2.1 b ⟨b.2, hb⟩)
    · have := (h.2.2.2.2.2 γ w hγ hw).1
      rwa [h0] at this

/-- A smooth surface in three-space has at each point only two unit normal vectors: two fields agree
there up to sign. -/
theorem eq_or_eq_neg {F : Set (EuclideanSpace ℝ (Fin 3))} (ν ν' : UnitNormalField F) (b : F)
    (hb : Knot.IsSurfaceAt F b) : ν'.toFun b = ν.toFun b ∨ ν'.toFun b = -ν.toFun b :=
  Knot.eq_or_eq_neg_of_tangentConeAt (C := ∅) b.2 (Or.inl hb) (ν.norm_eq_one b) (ν'.norm_eq_one b)
    (ν.inner_eq_zero b) (ν'.inner_eq_zero b)

end Field

section Push

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : Set V}

/-- The level zero is the surface. -/
theorem normalPush_zero (ν : UnitNormalField F) (b : F) : normalPush ν (b, 0) = b := by
  simp [normalPush]

/-- A point is pushed by the distance `|t|`. -/
theorem dist_normalPush (ν : UnitNormalField F) (b : F) (t : ℝ) :
    dist (normalPush ν (b, t)) b = |t| := by
  rw [normalPush, dist_eq_norm, add_sub_cancel_left, norm_smul, ν.norm_eq_one, mul_one,
    Real.norm_eq_abs]

/-- A point that is pushed moves with the velocity `ν b`, so the positive levels lie on the side of
the normal vector. -/
theorem hasDerivAt_normalPush (ν : UnitNormalField F) (b : F) (t : ℝ) :
    HasDerivAt (fun t => normalPush ν (b, t)) (ν.toFun b) t := by
  have h := ((hasDerivAt_id t).smul_const (ν.toFun b)).const_add (b : V)
  rwa [one_smul] at h

/-- The opposite normal field exchanges the two sides. -/
theorem normalPush_neg (ν : UnitNormalField F) (b : F) (t : ℝ) :
    normalPush (neg ν) (b, t) = normalPush ν (b, -t) := by
  simp [normalPush, neg]

/-- A surface in three-space is two-sided if for some width `w` the pushes `(b, s w(b))` with
`|s| < 1` are an open embedding, that is, a bicollar. -/
theorem isTwoSided_of_isOpenEmbedding {F : Set (EuclideanSpace ℝ (Fin 3))} (ν : UnitNormalField F)
    (w : F → ℝ) (h : IsOpenEmbedding fun p : F × Ioo (-1 : ℝ) 1 =>
      normalPush ν (p.1, (p.2 : ℝ) * w p.1)) : Manifold3.IsTwoSided F := by
  have h' := Manifold3.isTwoSided_range_of_isOpenEmbedding_real
    (h.comp (IsOpenEmbedding.id.prodMap (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding))
  have h0 : ((orderIsoIooNegOneOne ℝ 0 : Ioo (-1 : ℝ) 1) : ℝ) = 0 := by
    rw [orderIsoIooNegOneOne]
    exact zero_div _
  convert h'
  ext x
  simp [h0, normalPush_zero]

end Push

section Sphere

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem normalPush_sphere (b : sphere (0 : V) 1) (t : ℝ) :
    normalPush (sphereNormal V) (b, t) = (1 + t) • (b : V) := by
  simp [normalPush, sphereNormal, add_smul]

/-- The shift `t ↦ 1 + t` of the levels `|t| < 1` into the positive numbers is an open
embedding. -/
theorem isOpenEmbedding_shift :
    IsOpenEmbedding fun t : Ioo (-1 : ℝ) 1 =>
      (⟨1 + t, by have := t.2.1; simp only [mem_Ioi]; linarith⟩ : Ioi (0 : ℝ)) := by
  refine IsOpenEmbedding.of_comp _ isOpen_Ioi.isOpenEmbedding_subtypeVal ?_
  exact (Homeomorph.addLeft (1 : ℝ)).isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal

/-- Example. The pushes of the unit sphere with `|t| < 1` are an open embedding. -/
theorem isOpenEmbedding_normalPush_sphere :
    IsOpenEmbedding fun p : sphere (0 : V) 1 × Ioo (-1 : ℝ) 1 =>
      normalPush (sphereNormal V) (p.1, (p.2 : ℝ)) := by
  have h := isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
    ((homeomorphUnitSphereProd V).symm.isOpenEmbedding.comp
      (IsOpenEmbedding.id.prodMap isOpenEmbedding_shift))
  convert h using 2 with p
  simp [normalPush_sphere]

/-- Example. They fill the ball of radius two without its centre. -/
theorem range_normalPush_sphere :
    (range fun p : sphere (0 : V) 1 × Ioo (-1 : ℝ) 1 =>
      normalPush (sphereNormal V) (p.1, (p.2 : ℝ))) = ball 0 2 \ {0} := by
  ext x
  constructor
  · rintro ⟨⟨b, t⟩, rfl⟩
    have ht := t.2
    have hn : ‖(1 + (t : ℝ)) • (b : V)‖ = 1 + t := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith [ht.1])]
    simp only [normalPush_sphere, Set.mem_sdiff, mem_ball_zero_iff, mem_singleton_iff, hn]
    exact ⟨by linarith [ht.2], fun h0 => by rw [h0, norm_zero] at hn; linarith [ht.1]⟩
  · rintro ⟨hx, h0⟩
    rw [mem_ball_zero_iff] at hx
    have hpos : 0 < ‖x‖ := norm_pos_iff.2 h0
    refine ⟨(⟨‖x‖⁻¹ • x, by simp [norm_smul, hpos.ne']⟩, ⟨‖x‖ - 1, by
      constructor <;> linarith⟩), ?_⟩
    simp only [normalPush_sphere, smul_smul]
    rw [add_sub_cancel, mul_inv_cancel₀ hpos.ne', one_smul]

/-- The push of the unit sphere inwards by the distance one is constant: the pushes are an embedding
only for small `t`. -/
theorem normalPush_sphere_neg_one (b : sphere (0 : V) 1) :
    normalPush (sphereNormal V) (b, -1) = 0 := by
  simp [normalPush_sphere]

end Sphere

section Disc

/-- The open flat disc that the unknot bounds: a Seifert surface without its boundary curve. -/
def openDisc : Set (EuclideanSpace ℝ (Fin 3)) := {p | p 2 = 0 ∧ p 0 ^ 2 + p 1 ^ 2 < 1}

/-- The bicollar of the open flat disc along the vertical field, with the width `1 - x² - y²`. -/
def discCollar (q : openDisc × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  normalPush (flatNormal openDisc (EuclideanSpace.single 2 1) (by simp)
    fun b hb => by simp [EuclideanSpace.inner_single_left, hb.1])
    (q.1, q.2 * (1 - ((q.1 : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
      (q.1 : EuclideanSpace ℝ (Fin 3)) 1 ^ 2)))

theorem discCollar_apply (b : openDisc) (s : ℝ) :
    discCollar (b, s) 0 = (b : EuclideanSpace ℝ (Fin 3)) 0 ∧
    discCollar (b, s) 1 = (b : EuclideanSpace ℝ (Fin 3)) 1 ∧
    discCollar (b, s) 2 = s * (1 - ((b : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
      (b : EuclideanSpace ℝ (Fin 3)) 1 ^ 2)) := by
  have h := b.2.1
  simp [discCollar, normalPush, flatNormal, h]

/-- The open region between two paraboloids over the disc. -/
def lens : Set (EuclideanSpace ℝ (Fin 3)) := {p | |p 2| < 1 - (p 0 ^ 2 + p 1 ^ 2)}

theorem mem_lens {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ lens ↔ |p 2| < 1 - (p 0 ^ 2 + p 1 ^ 2) := Iff.rfl

theorem lens_pos (p : lens) : 0 < 1 - ((p : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
    (p : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) :=
  (abs_nonneg _).trans_lt (mem_lens.1 p.2)

/-- The bicollar of the open flat disc is a homeomorphism onto the region between the
paraboloids. -/
def discHomeo : openDisc × Ioo (-1 : ℝ) 1 ≃ₜ lens where
  toFun p := ⟨discCollar (p.1, (p.2 : ℝ)), by
    obtain ⟨h0, h1, h2⟩ := discCollar_apply p.1 p.2
    have hb := p.1.2.2
    have hs := abs_lt.2 p.2.2
    rw [mem_lens, h0, h1, h2, abs_mul, abs_of_pos (sub_pos.2 hb)]
    exact mul_lt_of_lt_one_left (sub_pos.2 hb) hs⟩
  invFun p := (⟨!₂[(p : EuclideanSpace ℝ (Fin 3)) 0, (p : EuclideanSpace ℝ (Fin 3)) 1, 0],
      by simp, by simpa using sub_pos.1 (lens_pos p)⟩,
    ⟨(p : EuclideanSpace ℝ (Fin 3)) 2 / (1 - ((p : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
      (p : EuclideanSpace ℝ (Fin 3)) 1 ^ 2)), by
      rw [mem_Ioo, ← abs_lt, abs_div, abs_of_pos (lens_pos p), div_lt_one (lens_pos p)]
      exact mem_lens.1 p.2⟩)
  left_inv p := by
    obtain ⟨h0, h1, h2⟩ := discCollar_apply p.1 p.2
    have hb := p.1.2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · ext i
      fin_cases i <;> simp [h0, h1, hb.1]
    · simp only [h0, h1, h2]
      exact mul_div_cancel_right₀ _ (sub_pos.2 hb.2).ne'
  right_inv p := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    · exact (discCollar_apply _ _).1
    · exact (discCollar_apply _ _).2.1
    · exact (discCollar_apply _ _).2.2.trans (div_mul_cancel₀ _ (lens_pos p).ne')
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold discCollar normalPush flatNormal
    fun_prop
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · fun_prop
    · exact Continuous.div (by fun_prop) (by fun_prop) fun p => (lens_pos p).ne'

/-- Example. With the width `1 - x² - y²` the pushes of the open flat disc are a bicollar. -/
theorem isOpenEmbedding_discCollar :
    IsOpenEmbedding fun p : openDisc × Ioo (-1 : ℝ) 1 => discCollar (p.1, (p.2 : ℝ)) :=
  (IsOpen.isOpenEmbedding_subtypeVal (isOpen_lt (by fun_prop) (by fun_prop) : IsOpen lens)).comp
    discHomeo.isOpenEmbedding

/-- Example. The bicollar of the open flat disc keeps off the boundary curve, the unknot. -/
theorem discCollar_notMem_unknot (b : openDisc) (s : ℝ) :
    discCollar (b, s) ∉ Knot.unknot.carrier := by
  intro h
  obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
  have h0 := congrFun (congrArg WithLp.ofLp ht) 0
  have h1 := congrFun (congrArg WithLp.ofLp ht) 1
  have ht' : Knot.unknot i t = !₂[Real.cos t, Real.sin t, 0] := rfl
  rw [ht', (discCollar_apply b s).1] at h0
  rw [ht', (discCollar_apply b s).2.1] at h1
  have hb := b.2.2
  rw [← h0, ← h1] at hb
  simp at hb

end Disc

/-- The push-off of a curve of a Seifert surface by `ε`, by which the Seifert matrices of a link are
defined, is the push along the positive normal field at the level `ε`. -/
theorem pushOff_eq_normalPush {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : Knot.IsSeifertMatrix.IsOrientedSurface L F ν) (ε : ℝ) (c : ℝ → F) (t : ℝ) :
    Knot.IsSeifertMatrix.pushOff ν ε (fun t => c t) t =
      normalPush (ofIsOrientedSurface h) (c t, ε) := rfl

end Published3.NormalPushSanity

end

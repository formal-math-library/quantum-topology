/-
The closed disc with three marked points on its boundary, as an ideal triangle.
-/
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Surface.DiscTriangle
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Manifold.Models.ClosedBallOrientation
import Mathlib.Tactic

/-!
# The disc with three marked points on its boundary is an ideal triangle

The closed unit disc `Manifold.ClosedBall 2` is a compact smooth oriented surface with boundary.
Mark the three points `(1, 0)`, `(-3/5, 4/5)` and `(-3/5, -4/5)` of its boundary circle.  The
complement of the marked points is an ideal triangle: its vertices are the marked points and its
sides are the three arcs into which they cut the circle.  This file gives the homeomorphism
explicitly and proves that the triangle is smooth and positively oriented.

A point of the closed triangle with barycentric coordinates `(x₀, x₁, x₂)` first goes to the point
`z = x₀ (1, 0) + x₁ (-3/5, 4/5) + x₂ (-3/5, -4/5)` of the triangle inscribed in the circle, and
then to `z / √(|z|² + x₀ x₁ x₂)`.  The correction `x₀ x₁ x₂` vanishes on the sides, which
therefore go to the circle, and along every ray from the point `(3/8, 5/16, 5/16)` over the
centre the quotient grows from `0` to `1`: the map is a bijection from the closed triangle onto
the closed disc.  The real analysis is in `Canon/Lemmas/Surface/DiscTriangle.lean`.

## Main definitions and statements

* `Surface.MarkedDisc.simplexHomeomorph`: the homeomorphism from the closed triangle onto the
  closed disc.
* `Surface.MarkedDisc.marks`, `Surface.MarkedDisc.opens`: the three marked points and their
  complement, as an open subset of the disc.
* `Surface.MarkedDisc.triangulation`: the ideal triangulation of `opens` by one triangle, whose
  three edges are boundary edges.
* `Surface.MarkedDisc.planeFace`, `contMDiffOn_planeFace`,
  `exists_basis_mfderivWithin_planeFace`: the face read in the plane is smooth up to its sides,
  and its differential sends the standard basis of the plane to a positive basis for the
  standard orientation of the disc.  These are the clauses of
  `Surface.IdealTriangulation.IsSmooth` for the orientation
  `(Manifold.ClosedBall.orientation 2).restrictOpens opens`.
* `Manifold.ClosedBall.contMDiffOn_of_val`: a map into the closed ball is smooth on a set as
  soon as it is smooth as a map into Euclidean space.
-/

open scoped Manifold ContDiff Topology
open Manifold Module Set EuclideanGeometry

noncomputable section

/-! ### Smooth maps into the closed ball, and positive bases -/

namespace Manifold.ClosedBall

variable {n : ℕ} [NeZero n]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- A map into the closed ball is `C^m` within a set at a point as soon as its composite with the
inclusion of the ball into Euclidean space is. -/
theorem contMDiffWithinAt_of_val {f : M → ClosedBall n} {m : ℕ∞} {s : Set M} {p : M}
    (hf : ContMDiffWithinAt I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) m (fun q => (f q).val) s p) :
    ContMDiffWithinAt I' (𝓡∂ n) m f s p := by
  have hc : ContinuousWithinAt f s p :=
    isEmbedding_val.isInducing.continuousWithinAt_iff.2 hf.continuousWithinAt
  obtain ⟨U, hU⟩ : ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      U (f p).val ≠ pole n := by
    by_cases h : (f p).val = pole n
    · exact ⟨LinearIsometryEquiv.neg ℝ, by simpa [h] using neg_pole_ne_pole⟩
    · exact ⟨LinearIsometryEquiv.refl ℝ _, by simpa using h⟩
  have hmax : chart U ∈ IsManifold.maximalAtlas (𝓡∂ n) m (ClosedBall n) :=
    IsManifold.maximalAtlas_subset_of_le (by exact_mod_cast le_top) (chart_mem_maximalAtlas U)
  have hsrc : f p ∈ (chart U).source := hU
  rw [contMDiffWithinAt_iff_target_of_mem_maximalAtlas hmax hsrc]
  refine ⟨hc, ?_⟩
  have hg : ContDiffAt ℝ m
      (fun v : EuclideanSpace ℝ (Fin n) => inversion (pole n) (Real.sqrt 2) (U v)) (f p).val :=
    ContDiffAt.inversion contDiffAt_const contDiffAt_const U.contDiff.contDiffAt hU
  have h1 : ContMDiffWithinAt I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) m
      ((fun v : EuclideanSpace ℝ (Fin n) => inversion (pole n) (Real.sqrt 2) (U v)) ∘
        fun q => (f q).val) s p :=
    ContDiffAt.comp_contMDiffWithinAt (f := fun q => (f q).val) (x := p) hg hf
  refine h1.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hc ((chart U).open_source.mem_nhds hsrc)] with z hz
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      modelWithCornersEuclideanHalfSpace_toFun]
    exact val_chart_apply U hz
  · simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      modelWithCornersEuclideanHalfSpace_toFun]
    exact val_chart_apply U hsrc

/-- A map into the closed ball is `C^m` on a set as soon as its composite with the inclusion of
the ball into Euclidean space is. -/
theorem contMDiffOn_of_val {f : M → ClosedBall n} {m : ℕ∞} {s : Set M}
    (hf : ContMDiffOn I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) m (fun q => (f q).val) s) :
    ContMDiffOn I' (𝓡∂ n) m f s :=
  fun p hp => contMDiffWithinAt_of_val (hf p hp)

end Manifold.ClosedBall

namespace Manifold

/-- Let `A` be a linear equivalence which carries the orientation `o` to the orientation of a
basis `e`, up to the identification of the index types.  A family of vectors whose images under
`A` have positive determinant with respect to `e` is a basis which defines the orientation
`o`. -/
theorem exists_basis_orientation_eq_of_det_pos {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {n m m' : ℕ} (hn : m = n) (hn' : m' = n) (hmm : m = m')
    (e : Basis (Fin n) ℝ W) (A : V ≃ₗ[ℝ] W) (o : _root_.Orientation ℝ V (Fin m))
    (hAo : _root_.Orientation.reindex ℝ W (finCongr hmm) (_root_.Orientation.map (Fin m) A o) =
      (e.reindex (finCongr hn'.symm)).orientation)
    (w : Fin n → V) (hdet : 0 < e.det fun i => A (w i)) :
    ∃ b : Basis (Fin n) ℝ V, (∀ i, b i = w i) ∧ (b.reindex (finCongr hn.symm)).orientation = o := by
  obtain ⟨hli, hsp⟩ := e.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 hdet.ne')
  have hb : ∀ i, (Basis.mk hli hsp.ge).map A.symm i = w i := by
    intro i
    simp
  refine ⟨(Basis.mk hli hsp.ge).map A.symm, hb, ?_⟩
  have hdet' : 0 < e.det fun i => A ((Basis.mk hli hsp.ge).map A.symm i) := by
    simp only [hb]
    exact hdet
  have h1 := (reindex_map_orientation_eq_iff hn hn' hmm _ e A).2 hdet'
  exact (_root_.Orientation.map (Fin m) A).injective
    ((_root_.Orientation.reindex ℝ W (finCongr hmm)).injective (h1.trans hAo.symm))

end Manifold

namespace Surface

namespace MarkedDisc

open DiscTriangle

/-! ### The map from the closed triangle onto the closed disc -/

/-- The values of the two coordinates at the vertex `0` of the triangle. -/
theorem disc_vertex_zero {x : Fin 3 → ℝ} (h0 : x 0 = 1) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    discX x = 1 ∧ discY x = 0 := by
  have hd : den x = 1 := by
    simp only [den, zx, zy, h0, h1, h2]
    norm_num
  simp only [discX, discY, hd, zx, zy, h0, h1, h2]
  norm_num

/-- The values of the two coordinates at the vertex `1` of the triangle. -/
theorem disc_vertex_one {x : Fin 3 → ℝ} (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 0) :
    discX x = -(3 / 5) ∧ discY x = 4 / 5 := by
  have hd : den x = 1 := by
    simp only [den, zx, zy, h0, h1, h2]
    norm_num
  simp only [discX, discY, hd, zx, zy, h0, h1, h2]
  norm_num

/-- The values of the two coordinates at the vertex `2` of the triangle. -/
theorem disc_vertex_two {x : Fin 3 → ℝ} (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 1) :
    discX x = -(3 / 5) ∧ discY x = -(4 / 5) := by
  have hd : den x = 1 := by
    simp only [den, zx, zy, h0, h1, h2]
    norm_num
  simp only [discX, discY, hd, zx, zy, h0, h1, h2]
  norm_num

/-- A vector of the plane whose coordinates have squares of sum at most one has norm at most
one. -/
theorem norm_le_one_of_sq_add_sq_le {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_one.2 ?_
  simpa [sq_abs] using h

/-- The map from the closed triangle onto the closed unit disc: the point with barycentric
coordinates `x` goes to the point `(discX x, discY x)`. -/
def toDisc (x : stdSimplex ℝ (Fin 3)) : ClosedBall 2 :=
  ClosedBall.mk !₂[discX x.1, discY x.1] (norm_le_one_of_sq_add_sq_le (sq_add_sq_le x.2))

/-- The first coordinate of the image of a point of the closed triangle. -/
theorem toDisc_val_zero (x : stdSimplex ℝ (Fin 3)) : (toDisc x).val 0 = discX x.1 := rfl

/-- The second coordinate of the image of a point of the closed triangle. -/
theorem toDisc_val_one (x : stdSimplex ℝ (Fin 3)) : (toDisc x).val 1 = discY x.1 := rfl

/-- A point of the closed disc is determined by its two coordinates. -/
theorem disc_ext {y z : ClosedBall 2} (h0 : y.val 0 = z.val 0) (h1 : y.val 1 = z.val 1) :
    y = z := by
  apply ClosedBall.ext
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The square of the norm of a point of the plane. -/
theorem norm_sq_eq (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp [sq_abs]

/-- The map from the closed triangle to the closed disc is continuous. -/
theorem continuous_toDisc : Continuous toDisc := by
  have hc : ∀ i : Fin 3, Continuous fun x : stdSimplex ℝ (Fin 3) => x.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have hzx : Continuous fun x : stdSimplex ℝ (Fin 3) => zx x.1 := by
    unfold zx
    exact (hc 0).sub (continuous_const.mul ((hc 1).add (hc 2)))
  have hzy : Continuous fun x : stdSimplex ℝ (Fin 3) => zy x.1 := by
    unfold zy
    exact continuous_const.mul ((hc 1).sub (hc 2))
  have hden : Continuous fun x : stdSimplex ℝ (Fin 3) => Real.sqrt (den x.1) := by
    unfold den
    exact Real.continuous_sqrt.comp
      (((hzx.pow 2).add (hzy.pow 2)).add (((hc 0).mul (hc 1)).mul (hc 2)))
  have hne : ∀ x : stdSimplex ℝ (Fin 3), Real.sqrt (den x.1) ≠ 0 := fun x =>
    (Real.sqrt_pos.2 (den_pos x.2)).ne'
  have h : Continuous fun x : stdSimplex ℝ (Fin 3) =>
      (![discX x.1, discY x.1] : Fin 2 → ℝ) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact hzx.div hden hne
    · exact hzy.div hden hne
  exact Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp h) _

/-- The map from the closed triangle to the closed disc is injective. -/
theorem injective_toDisc : Function.Injective toDisc := by
  intro x y h
  apply Subtype.ext
  refine eq_of_disc_eq x.2 y.2 ?_ ?_
  · rw [← toDisc_val_zero, ← toDisc_val_zero, h]
  · rw [← toDisc_val_one, ← toDisc_val_one, h]

/-- The map from the closed triangle to the closed disc is surjective. -/
theorem surjective_toDisc : Function.Surjective toDisc := by
  intro y
  have hy : y.val 0 ^ 2 + y.val 1 ^ 2 ≤ 1 := by
    rw [← norm_sq_eq]
    have h1 := y.norm_val_le
    have h0 := norm_nonneg y.val
    nlinarith
  obtain ⟨x, hx, h0, h1⟩ := exists_disc_eq hy
  exact ⟨⟨x, hx⟩, disc_ext h0 h1⟩

/-- The closed triangle is homeomorphic to the closed unit disc. -/
def simplexHomeomorph : stdSimplex ℝ (Fin 3) ≃ₜ ClosedBall 2 :=
  continuous_toDisc.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective toDisc ⟨injective_toDisc, surjective_toDisc⟩)

/-- The homeomorphism from the closed triangle onto the closed disc is the map `toDisc`. -/
theorem simplexHomeomorph_apply (x : stdSimplex ℝ (Fin 3)) : simplexHomeomorph x = toDisc x :=
  rfl

/-- The norm of the image of a point of the closed triangle is one exactly on the three sides
of the triangle. -/
theorem norm_toDisc_eq_one_iff (x : stdSimplex ℝ (Fin 3)) :
    ‖(toDisc x).val‖ = 1 ↔ x.1 0 * x.1 1 * x.1 2 = 0 := by
  rw [← sq_add_sq_eq_one_iff x.2, ← toDisc_val_zero, ← toDisc_val_one, ← norm_sq_eq]
  constructor
  · intro h
    rw [h]
    norm_num
  · intro h
    have h0 := norm_nonneg (toDisc x).val
    nlinarith

/-! ### The marked points -/

/-- The three marked points of the closed disc: the points `(1, 0)`, `(-3/5, 4/5)` and
`(-3/5, -4/5)` of the unit circle. -/
def marks : Set (ClosedBall 2) :=
  {y | (y.val 0 = 1 ∧ y.val 1 = 0) ∨ (y.val 0 = -(3 / 5) ∧ y.val 1 = 4 / 5) ∨
    (y.val 0 = -(3 / 5) ∧ y.val 1 = -(4 / 5))}

/-- The marked points lie on the boundary circle. -/
theorem marks_subset_boundary : marks ⊆ (𝓡∂ 2).boundary (ClosedBall 2) := by
  intro y hy
  rw [ClosedBall.boundary_eq]
  have h : ‖y.val‖ ^ 2 = 1 := by
    rw [norm_sq_eq]
    rcases hy with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> norm_num
  have h0 := norm_nonneg y.val
  change ‖y.val‖ = 1
  nlinarith

/-- The set of marked points is closed. -/
theorem isClosed_marks : IsClosed marks := by
  have hc : ∀ i : Fin 2, Continuous fun y : ClosedBall 2 => y.val i := fun i =>
    (EuclideanSpace.proj i).continuous.comp ClosedBall.continuous_val
  exact ((isClosed_eq (hc 0) continuous_const).inter (isClosed_eq (hc 1) continuous_const)).union
    (((isClosed_eq (hc 0) continuous_const).inter (isClosed_eq (hc 1) continuous_const)).union
      ((isClosed_eq (hc 0) continuous_const).inter (isClosed_eq (hc 1) continuous_const)))

/-- The complement of the three marked points in the closed disc. -/
def opens : TopologicalSpace.Opens (ClosedBall 2) :=
  ⟨marksᶜ, isClosed_marks.isOpen_compl⟩

/-- The complement of `opens` consists of the three marked points. -/
theorem compl_opens : ((opens : Set (ClosedBall 2))ᶜ) = marks :=
  compl_compl _

/-- A point of the closed triangle goes to a marked point exactly when it is a vertex. -/
theorem toDisc_mem_marks_iff (x : stdSimplex ℝ (Fin 3)) :
    toDisc x ∈ marks ↔ ∃ i, x.1 i = 1 := by
  have a0 : 0 ≤ x.1 0 := x.2.1 0
  have a1 : 0 ≤ x.1 1 := x.2.1 1
  have a2 : 0 ≤ x.1 2 := x.2.1 2
  have hs : x.1 0 + x.1 1 + x.1 2 = 1 := sum_three x.2
  have e0 : (![1, 0, 0] : Fin 3 → ℝ) ∈ stdSimplex ℝ (Fin 3) :=
    ⟨fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_three]⟩
  have e1 : (![0, 1, 0] : Fin 3 → ℝ) ∈ stdSimplex ℝ (Fin 3) :=
    ⟨fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_three]⟩
  have e2 : (![0, 0, 1] : Fin 3 → ℝ) ∈ stdSimplex ℝ (Fin 3) :=
    ⟨fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_three]⟩
  constructor
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩)
    · have hv := disc_vertex_zero (x := ![1, 0, 0]) rfl rfl rfl
      have := eq_of_disc_eq x.2 e0 (h0.trans hv.1.symm) (h1.trans hv.2.symm)
      exact ⟨0, congrFun this 0⟩
    · have hv := disc_vertex_one (x := ![0, 1, 0]) rfl rfl rfl
      have := eq_of_disc_eq x.2 e1 (h0.trans hv.1.symm) (h1.trans hv.2.symm)
      exact ⟨1, congrFun this 1⟩
    · have hv := disc_vertex_two (x := ![0, 0, 1]) rfl rfl rfl
      have := eq_of_disc_eq x.2 e2 (h0.trans hv.1.symm) (h1.trans hv.2.symm)
      exact ⟨2, congrFun this 2⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · have hi' : x.1 0 = 1 := hi
      exact Or.inl (disc_vertex_zero hi' (by linarith) (by linarith))
    · have hi' : x.1 1 = 1 := hi
      exact Or.inr (Or.inl (disc_vertex_one (by linarith) hi' (by linarith)))
    · have hi' : x.1 2 = 1 := hi
      exact Or.inr (Or.inr (disc_vertex_two (by linarith) (by linarith) hi'))

/-! ### The triangulation by one ideal triangle -/

/-- The map from the ideal triangle onto the closed disc without its three marked points. -/
def toOpens (x : idealTriangle) : opens :=
  ⟨toDisc (toSimplex x), fun h => by
    obtain ⟨i, hi⟩ := (toDisc_mem_marks_iff _).1 h
    exact x.2.2 i hi⟩

/-- The inverse map, from the closed disc without its three marked points onto the ideal
triangle. -/
def ofOpens (y : opens) : idealTriangle :=
  ⟨(simplexHomeomorph.symm y.1).1, (simplexHomeomorph.symm y.1).2, fun i hi => y.2 (by
    have h := (toDisc_mem_marks_iff (simplexHomeomorph.symm y.1)).2 ⟨i, hi⟩
    rwa [← simplexHomeomorph_apply, Homeomorph.apply_symm_apply] at h)⟩

/-- The point of the closed disc under the image of a point of the ideal triangle. -/
theorem toOpens_coe (x : idealTriangle) : (toOpens x : ClosedBall 2) = toDisc (toSimplex x) :=
  rfl

/-- The point of the closed triangle over a point of the disc without its marked points. -/
theorem toSimplex_ofOpens (y : opens) : toSimplex (ofOpens y) = simplexHomeomorph.symm y.1 :=
  rfl

/-- The ideal triangle is homeomorphic to the closed disc without its three marked points. -/
def triangleHomeomorph : idealTriangle ≃ₜ opens where
  toFun := toOpens
  invFun := ofOpens
  left_inv x := Subtype.ext (by
    change (simplexHomeomorph.symm (toDisc (toSimplex x))).1 = x.1
    rw [← simplexHomeomorph_apply, Homeomorph.symm_apply_apply]
    rfl)
  right_inv y := Subtype.ext (by
    rw [toOpens_coe, toSimplex_ofOpens, ← simplexHomeomorph_apply, Homeomorph.apply_symm_apply])
  continuous_toFun := Continuous.subtype_mk (continuous_toDisc.comp continuous_toSimplex) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_subtype_val.comp (simplexHomeomorph.symm.continuous.comp continuous_subtype_val)) _

/-- The closed disc with its three marked points, triangulated by a single ideal triangle: the
vertices `0, 1, 2` of the triangle are the marked points `(1, 0)`, `(-3/5, 4/5)` and
`(-3/5, -4/5)`, and the side `k` is the arc of the boundary circle from the marked point `k` to
the marked point `k + 1`. -/
def triangulation : Surface.IdealTriangulation opens Unit (Fin 3) where
  side := fun _ k => k
  finite_faces := inferInstance
  side_surjective e := ⟨(), e, rfl⟩
  side_le_two p q r hpq hqr := Or.inl (Prod.ext rfl hpq)
  toHomeomorph :=
    IdealRealization.homeomorphOfIsQuotientMap (fun p => triangleHomeomorph p.2)
      (triangleHomeomorph.isQuotientMap.comp
        (Topology.IsQuotientMap.of_inverse (f := Sigma.mk ()) continuous_sigmaMk
          (continuous_sigma fun _ => continuous_id) fun _ => rfl))
      (fun p q => by
        constructor
        · intro h
          exact Or.inl (Sigma.ext rfl (heq_of_eq (triangleHomeomorph.injective h)))
        · rintro (rfl | h)
          · rfl
          · exact absurd h (not_sideGlued_of_injective
              (fun a b hab => Prod.ext rfl hab) p q))

/-- The face map of the triangulation of the marked disc. -/
theorem triangulation_faceMap (x : idealTriangle) : triangulation.faceMap () x = toOpens x :=
  rfl

/-- The three edges of the triangulation of the marked disc are boundary edges. -/
theorem triangulation_isBoundaryEdge (e : Fin 3) : triangulation.IsBoundaryEdge e :=
  ⟨((), e), rfl, fun _ hp => Prod.ext rfl hp⟩

/-! ### The triangle is smooth and positively oriented -/

/-- A point of the ideal triangle, used as a default value. -/
def basePoint : idealTriangle :=
  ⟨sideAt 0 (1 / 2), sideAt_mem 0 (by norm_num) (by norm_num)⟩

open Classical in
/-- The face of the triangulation of the marked disc, read in the plane through
`Surface.planeToTriangle`. -/
def planeFace (p : EuclideanSpace ℝ (Fin 2)) : opens :=
  if h : planeToTriangle p ∈ idealTriangle then toOpens ⟨planeToTriangle p, h⟩
  else toOpens basePoint

/-- The face map read in the plane, at a point of the plane triangle minus its vertices. -/
theorem planeFace_of_mem {p : EuclideanSpace ℝ (Fin 2)} (hp : planeToTriangle p ∈ idealTriangle) :
    planeFace p = triangulation.faceMap () ⟨planeToTriangle p, hp⟩ :=
  dif_pos hp

/-- The point of the plane under a point of the face read in the plane. -/
theorem planeFace_val {p : EuclideanSpace ℝ (Fin 2)} (hp : planeToTriangle p ∈ idealTriangle) :
    (planeFace p : ClosedBall 2).val = planeMap p := by
  rw [planeFace, dif_pos hp]
  rfl

/-- The face of the triangulation of the marked disc, read in the plane, is smooth on the plane
triangle minus its vertices, sides included. -/
theorem contMDiffOn_planeFace :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ planeFace
      (planeToTriangle ⁻¹' idealTriangle) := by
  intro p hp
  rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
  refine ClosedBall.contMDiffWithinAt_of_val ?_
  have h1 : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      planeMap (planeToTriangle ⁻¹' idealTriangle) p :=
    (contDiffAt_planeMap (den_pos hp.1)).contMDiffAt.contMDiffWithinAt
  refine h1.congr_of_eventuallyEq_of_mem ?_ hp
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact planeFace_val hq

/-- The inclusion of the disc without its marked points into the plane is smooth. -/
theorem contMDiff_opens_val :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun y : opens => (y : ClosedBall 2).val) :=
  ClosedBall.contMDiff_val.comp contMDiff_subtype_val

/-- The inclusion of the disc without its marked points into the plane preserves the standard
orientations. -/
theorem preserves_opens_val :
    ((ClosedBall.orientation 2).restrictOpens opens).Preserves (Orientation.euclidean 2)
      (fun y : opens => (y : ClosedBall 2).val) := by
  intro y
  exact (ClosedBall.preserves_val (y : ClosedBall 2)).comp
    ((ClosedBall.orientation 2).restrictOpens_preserves opens y)
    ((ClosedBall.contMDiff_val (y : ClosedBall 2)).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := 1) y).mdifferentiableAt one_ne_zero)

/-- At every point of the plane triangle minus its vertices, the differential of the face of the
marked disc, read in the plane, sends the standard basis of the plane to a basis of the tangent
space which defines the standard orientation of the disc: the face is immersed and positively
oriented. -/
theorem exists_basis_mfderivWithin_planeFace {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) :
    ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (planeFace p)),
      (∀ i : Fin 2, b i = mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) planeFace
        (planeToTriangle ⁻¹' idealTriangle) p (EuclideanSpace.single i (1 : ℝ))) ∧
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation
        = ((ClosedBall.orientation 2).restrictOpens opens).toFun (planeFace p) := by
  have hιd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun y : opens => (y : ClosedBall 2).val) (planeFace p) :=
    (contMDiff_opens_val (planeFace p)).mdifferentiableAt (by simp)
  have hfd : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) planeFace
      (planeToTriangle ⁻¹' idealTriangle) p :=
    (contMDiffOn_planeFace p hp).mdifferentiableWithinAt (by simp)
  have huniq : UniqueMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (planeToTriangle ⁻¹' idealTriangle) p :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_planeTriangle p hp)
  have hchain := mfderiv_comp_mfderivWithin p hιd hfd huniq
  have hcomp : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      ((fun y : opens => (y : ClosedBall 2).val) ∘ planeFace)
      (planeToTriangle ⁻¹' idealTriangle) p = fderiv ℝ planeMap p := by
    rw [mfderivWithin_eq_fderivWithin]
    have hdiff : DifferentiableAt ℝ planeMap p :=
      (contDiffAt_planeMap (den_pos hp.1)).differentiableAt (by simp)
    rw [← hdiff.fderivWithin (uniqueDiffOn_planeTriangle p hp)]
    exact fderivWithin_congr (fun q hq => planeFace_val hq) (planeFace_val hp)
  obtain ⟨A, hA, hAo⟩ := preserves_opens_val (planeFace p)
  have hdet := det_fderiv_planeMap_pos hp
  have hAw : ∀ i : Fin 2, A (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) planeFace
      (planeToTriangle ⁻¹' idealTriangle) p (EuclideanSpace.single i (1 : ℝ))) =
      fderiv ℝ planeMap p (EuclideanSpace.single i 1) := by
    intro i
    rw [hA, ← hcomp, hchain]
    rfl
  let e : Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      ((fun y : opens => (y : ClosedBall 2).val) (planeFace p))) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  refine exists_basis_orientation_eq_of_det_pos
    (V := TangentSpace (𝓡∂ 2) (planeFace p))
    (W := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      ((fun y : opens => (y : ClosedBall 2).val) (planeFace p)))
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
    A.finrank_eq e A _ ?_ _ ?_
  · exact hAo.trans (Basis.orientation_reindex _ _).symm
  · exact lt_of_lt_of_eq hdet (congrArg e.det (funext fun i => (hAw i).symm))

end MarkedDisc

end Surface

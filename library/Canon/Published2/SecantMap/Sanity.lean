/-
Tests of the secant map of a map on a simplicial complex.
-/
import Canon.Published2.SecantMap
import Canon.Published2.GeometricComplex.Barycentric.Sanity
import Canon.Lemmas.PiecewiseLinear.RealSegment
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Tests of the secant map

The value at a point does not depend on the simplex in which the point is written.  The secant map
is the only map that is affine on every simplex and agrees with the given map at the vertices; on a
finite complex it is piecewise linear.  On complexes with small simplices it is near the given map.
For the square function on an interval the secant maps are the chords of the parabola, and they
change when the interval is subdivided.
-/

namespace Published2.SecantMapSanity

open Geometry Geometry.SimplicialComplex

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {K : SimplicialComplex ℝ E}

/-! ### The value at a point of a simplex -/

/-- The barycentric coordinates of a point in a simplex are unique. -/
theorem weight_unique {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) {w w' : E → ℝ}
    (h : ∑ v ∈ s, w v = ∑ v ∈ s, w' v) (h' : ∑ v ∈ s, w v • v = ∑ v ∈ s, w' v • v) :
    ∀ v ∈ s, w v = w' v := by
  intro v hv
  refine sub_eq_zero.1 (affineIndependent_iff.1 hs Finset.univ (fun v => w v - w' v) ?_ ?_ ⟨v, hv⟩
    (Finset.mem_univ _))
  · rw [Finset.sum_coe_sort s fun v => w v - w' v, Finset.sum_sub_distrib, h, sub_self]
  · rw [Finset.sum_coe_sort s fun v => (w v - w' v) • v]
    simp only [sub_smul, Finset.sum_sub_distrib, h', sub_self]

/-- A sum over a finite set, extended by zero to a larger set. -/
theorem sum_ite_smul {ι : Type*} {s r : Finset ι} [DecidablePred (· ∈ s)] (hsub : s ⊆ r)
    (u : ι → ℝ) (g : ι → F) : ∑ v ∈ r, (if v ∈ s then u v else 0) • g v = ∑ v ∈ s, u v • g v := by
  rw [← Finset.sum_subset hsub fun v _ hv => by rw [if_neg hv, zero_smul]]
  exact Finset.sum_congr rfl fun v hv => by rw [if_pos hv]

/-- Weights on the vertices of a simplex that give a point of a face are zero off the face and are
determined by the weights in the face. -/
theorem sum_eq_of_face {s r : Finset E} (hr : r ∈ K.faces) (hsub : s ⊆ r) {c u : E → ℝ}
    (hc : ∑ v ∈ r, c v = 1) (hu : ∑ v ∈ s, u v = 1) (h : ∑ v ∈ r, c v • v = ∑ v ∈ s, u v • v)
    (f : E → F) : ∑ v ∈ r, c v • f v = ∑ v ∈ s, u v • f v := by
  classical
  have heq := weight_unique (K.indep hr) (w := c) (w' := fun v => if v ∈ s then u v else 0)
    (by rw [hc, ← hu]; simpa using (sum_ite_smul hsub u fun _ => (1 : ℝ)).symm)
    (by rw [h, sum_ite_smul hsub u fun v => v])
  rw [← sum_ite_smul hsub u f]
  exact Finset.sum_congr rfl fun v hv => by rw [heq v hv]

/-- A convex combination of the vertices of a simplex goes to the combination, with the same
weights, of the values at the vertices; in particular the value does not depend on the simplex. -/
theorem secantMap_sum (f : E → F) {s : Finset E} (hs : s ∈ K.faces) {w : E → ℝ}
    (h0 : ∀ v ∈ s, 0 ≤ w v) (h1 : ∑ v ∈ s, w v = 1) :
    secantMap K f (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v • f v := by
  classical
  have h : ∃ t ∈ K.faces, ∃ w' : E → ℝ, (∀ v ∈ t, 0 ≤ w' v) ∧ ∑ v ∈ t, w' v = 1 ∧
      ∑ v ∈ t, w' v • v = ∑ v ∈ s, w v • v := ⟨s, hs, w, h0, h1, rfl⟩
  rw [secantMap, dif_pos h]
  obtain ⟨ht, hw'⟩ := h.choose_spec
  obtain ⟨h0', h1', hx⟩ := hw'.choose_spec
  have hmem : ∑ v ∈ s, w v • v ∈ convexHull ℝ ((s ∩ h.choose : Finset E) : Set E) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull hs ht ⟨Finset.mem_convexHull'.2 ⟨w, h0, h1, rfl⟩,
      Finset.mem_convexHull'.2 ⟨_, h0', h1', hx⟩⟩
  obtain ⟨u, -, hu1, hux⟩ := Finset.mem_convexHull'.1 hmem
  exact (sum_eq_of_face ht Finset.inter_subset_right h1' hu1 (hx.trans hux.symm) f).trans
    (sum_eq_of_face hs Finset.inter_subset_left h1 hu1 hux.symm f).symm

/-- On the polyhedron the secant map is the linear extension of the values at the vertices. -/
theorem secantMap_eq_linearExtension (f : E → F) (x : K.space) :
    secantMap K f x = GeometricComplex.linearExtension K (fun v => f v) x :=
  congrFun (GeometricComplex.BarycentricSanity.eq_linearExtension f (fun x => secantMap K f x)
    fun _ hs _ hw hw1 => secantMap_sum f hs hw hw1) x

/-- At a vertex the secant map agrees with the given map. -/
theorem secantMap_vertex (f : E → F) {v : E} (hv : v ∈ K.vertices) : secantMap K f v = f v := by
  simpa using secantMap_sum f hv (w := fun _ => 1) (by simp) (by simp)

/-- Off the polyhedron the value is zero. -/
theorem secantMap_of_notMem (f : E → F) {x : E} (hx : x ∉ K.space) : secantMap K f x = 0 :=
  dif_neg fun ⟨s, hs, w, h0, h1, h⟩ =>
    hx (mem_space_iff.2 ⟨s, hs, Finset.mem_convexHull'.2 ⟨w, h0, h1, h⟩⟩)

/-! ### The secant map is the affine interpolation -/

/-- An affine map commutes with convex combinations. -/
theorem affineMap_sum (a : E →ᵃ[ℝ] F) {s : Finset E} {w : E → ℝ} (h1 : ∑ v ∈ s, w v = 1) :
    a (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v • a v := by
  have h := s.map_affineCombination (fun v : E => v) w h1 a
  rwa [s.affineCombination_eq_linear_combination _ _ h1,
    s.affineCombination_eq_linear_combination _ _ h1] at h

/-- A map that is affine on every simplex and agrees with `f` at the vertices is the secant map of
`f`. -/
theorem eq_secantMap {f g : E → F} (hg : ∀ s ∈ K.faces, ∃ a : E →ᵃ[ℝ] F,
    ∀ x ∈ convexHull ℝ (s : Set E), g x = a x) (hf : ∀ v ∈ K.vertices, g v = f v) {x : E}
    (hx : x ∈ K.space) : g x = secantMap K f x := by
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
  obtain ⟨a, ha⟩ := hg s hs
  rw [ha x hxs]
  obtain ⟨w, h0, h1, rfl⟩ := Finset.mem_convexHull'.1 hxs
  rw [secantMap_sum f hs h0 h1, affineMap_sum a h1]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [← ha v (subset_convexHull ℝ _ hv),
    hf v (K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v))]

/-- Values at the vertices of a simplex are those of an affine map. -/
theorem exists_affineMap_vertex (f : E → F) {s : Finset E} (hs : s ∈ K.faces) :
    ∃ a : E →ᵃ[ℝ] F, ∀ v ∈ s, a v = f v := by
  obtain ⟨v₀, hv₀⟩ := K.nonempty_of_mem_faces hs
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ _ (⟨v₀, hv₀⟩ : s)).1 (K.indep hs)
  obtain ⟨l, hl⟩ := LinearMap.exists_extend
    ((Finsupp.linearCombination ℝ fun v : {v : s // v ≠ ⟨v₀, hv₀⟩} => f v.1 - f v₀) ∘ₗ
      hli.repr)
  have hl' : ∀ v : {v : s // v ≠ ⟨v₀, hv₀⟩}, l (v.1 - v₀) = f v.1 - f v₀ := fun v => by
    have h := LinearMap.congr_fun hl ⟨v.1 - v₀, Submodule.subset_span ⟨v, rfl⟩⟩
    simpa [hli.repr_eq_single v ⟨v.1 - v₀, Submodule.subset_span ⟨v, rfl⟩⟩ rfl] using h
  refine ⟨(AffineMap.const ℝ E (f v₀ - l v₀)) + l.toAffineMap, fun v hv => ?_⟩
  by_cases h : v = v₀
  · simp [h]
  · have := hl' ⟨⟨v, hv⟩, fun h' => h (congrArg Subtype.val h')⟩
    simp only [map_sub] at this
    simp only [AffineMap.coe_add, AffineMap.coe_const, Pi.add_apply, Function.const_apply,
      LinearMap.coe_toAffineMap]
    rw [sub_add_eq_add_sub, add_sub_assoc, this, add_sub_cancel]

/-- On every simplex the secant map is the restriction of an affine map. -/
theorem exists_affineMap (f : E → F) {s : Finset E} (hs : s ∈ K.faces) :
    ∃ a : E →ᵃ[ℝ] F, ∀ x ∈ convexHull ℝ (s : Set E), secantMap K f x = a x := by
  obtain ⟨a, ha⟩ := exists_affineMap_vertex f hs
  refine ⟨a, fun x hx => ?_⟩
  obtain ⟨w, h0, h1, rfl⟩ := Finset.mem_convexHull'.1 hx
  rw [secantMap_sum f hs h0 h1, affineMap_sum a h1]
  exact Finset.sum_congr rfl fun v hv => by rw [ha v hv]

/-- On a finite complex the secant map of any map is piecewise linear. -/
theorem isPLMap_secantMap (hK : K.faces.Finite) (f : E → F) :
    K.IsPLMap fun x => secantMap K f x :=
  ⟨hK, K, hK, rfl, fun _ hs =>
    let ⟨a, ha⟩ := exists_affineMap f hs
    ⟨a, fun x hx => ha x hx⟩⟩

/-- An affine map is its own secant map. -/
theorem secantMap_affineMap (a : E →ᵃ[ℝ] F) {x : E} (hx : x ∈ K.space) : secantMap K a x = a x :=
  (eq_secantMap (fun _ _ => ⟨a, fun _ _ => rfl⟩) (fun _ _ => rfl) hx).symm

/-- Only the values at the vertices matter. -/
theorem secantMap_congr {f g : E → F} (h : ∀ v ∈ K.vertices, f v = g v) {x : E}
    (hx : x ∈ K.space) : secantMap K f x = secantMap K g x :=
  eq_secantMap (fun _ hs => exists_affineMap f hs) (fun v hv => by
    rw [secantMap_vertex f hv, h v hv]) hx

/-- The secant map of a map with small oscillation on the simplices is near it: if the values at
the vertices of a simplex are within `r` of the value at a point `x` of the simplex, then so is the
value of the secant map at `x`. -/
theorem dist_secantMap_le {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F)
    {s : Finset E} (hs : s ∈ K.faces) {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) {r : ℝ}
    (h : ∀ v ∈ s, dist (f v) (f x) ≤ r) : dist (secantMap K f x) (f x) ≤ r := by
  obtain ⟨w, h0, h1, hwx⟩ := Finset.mem_convexHull'.1 hx
  have : secantMap K f x = ∑ v ∈ s, w v • f v := by rw [← hwx, secantMap_sum f hs h0 h1]
  rw [this]
  exact (convex_closedBall (f x) r).sum_mem h0 h1 fun v hv => Metric.mem_closedBall.2 (h v hv)

/-! ### The chords of the parabola -/

/-- On an interval the secant map of a function is its chord. -/
theorem secantMap_realSegment {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    secantMap (realSegment a b hab) f x = f a + (f b - f a) / (b - a) * (x - a) := by
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  refine (eq_secantMap (g := fun x => f a + (f b - f a) / (b - a) * (x - a)) (fun s _ =>
    ⟨AffineMap.const ℝ ℝ (f a - (f b - f a) / (b - a) * a) +
      (LinearMap.mulLeft ℝ ((f b - f a) / (b - a))).toAffineMap, fun y _ => ?_⟩) (fun v hv => ?_)
    (by rwa [space_realSegment])).symm
  · simp
    ring
  · have hv' := hv.2 (Finset.mem_singleton_self v)
    rcases Finset.mem_insert.1 hv' with rfl | h
    · simp
    · obtain rfl := Finset.mem_singleton.1 h
      rw [div_mul_cancel₀ _ hba]
      ring

/-- The secant map of the square function on the interval from `0` to `1` is the identity: it
differs from the square function inside the interval. -/
theorem secantMap_sq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    secantMap (realSegment 0 1 one_pos) (fun x => x ^ 2) x = x := by
  rw [secantMap_realSegment _ _ hx]
  norm_num

/-- The chord is not continued outside the interval. -/
theorem secantMap_sq_two : secantMap (realSegment 0 1 one_pos) (fun x : ℝ => x ^ 2) 2 = 0 :=
  secantMap_of_notMem _ (by rw [space_realSegment]; norm_num)

/-- When the interval is cut at `1 / 2`, the secant map of the square function at `1 / 4` is
`1 / 8`, the value of the chord from `0` to `1 / 2`, and no longer `1 / 4`. -/
theorem secantMap_sq_broken :
    secantMap (realBrokenSegment 0 (1 / 2) 1 (by norm_num) (by norm_num)) (fun x => x ^ 2) (1 / 4) =
      1 / 8 := by
  have h := secantMap_sum (K := realBrokenSegment 0 (1 / 2) 1 (by norm_num) (by norm_num))
    (fun x : ℝ => x ^ 2) (s := {0, 1 / 2}) ⟨by simp, Or.inl subset_rfl⟩ (w := fun _ => 1 / 2)
    (fun _ _ => by norm_num) (by rw [Finset.sum_pair (by norm_num)]; norm_num)
  rw [Finset.sum_pair (by norm_num), Finset.sum_pair (by norm_num)] at h
  norm_num at h ⊢
  exact h

end Published2.SecantMapSanity

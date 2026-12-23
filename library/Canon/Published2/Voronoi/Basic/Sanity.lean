import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Published2.Voronoi.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests for Voronoi cells

Examples: the cells of the integers on the line, and of the four sites `1`, `i`, `-1`, `-i` in the
plane, with their only Voronoi vertex and their Delaunay graph, in which opposite sites are not
joined although their cells meet. In hyperbolic 3-space the cell of a cyclic group of dilations is
the region between two hemispheres.

Properties: a site lies in its cell; cells are closed; they cover the space when the set of sites is
closed; isometries permute them; in a Euclidean space their interiors are disjoint, and the volume
of the cell of a lattice point is the covolume of the lattice. Comparison with the distance from a
set. In the plane two sites are joined in the Delaunay graph exactly when their cells have more than
one point in common.
-/

namespace Published2.VoronoiSanity

open Published2.Voronoi Set MeasureTheory
open scoped Pointwise

section Metric

variable {E : Type*} [PseudoMetricSpace E]

/-- A site lies in its own cell. -/
theorem self_mem_cell (S : Set E) (p : E) : p ∈ cell S p := fun q _ => by
  rw [dist_self]
  exact dist_nonneg

/-- A Voronoi cell is closed. -/
theorem isClosed_cell (S : Set E) (p : E) : IsClosed (cell S p) := by
  have : cell S p = ⋂ q ∈ S, {x | dist x p ≤ dist x q} := by
    ext x
    simp [cell]
  rw [this]
  exact isClosed_biInter fun q _ => isClosed_le (by fun_prop) (by fun_prop)

/-- The cell of a site consists of the points whose distance from the site is their distance from
the set of all sites. -/
theorem mem_cell_iff_infDist {S : Set E} {p x : E} (hp : p ∈ S) :
    x ∈ cell S p ↔ dist x p = Metric.infDist x S := by
  constructor
  · intro h
    refine le_antisymm ?_ (Metric.infDist_le_dist_of_mem hp)
    exact (Metric.le_infDist ⟨p, hp⟩).2 fun {q} hq => h q hq
  · intro h q hq
    rw [h]
    exact Metric.infDist_le_dist_of_mem hq

/-- The cells of a closed set of sites, for instance of a lattice in a Euclidean space, cover the
whole space. -/
theorem iUnion_cell [ProperSpace E] {S : Set E} (hS : IsClosed S) (hne : S.Nonempty) :
    ⋃ p ∈ S, cell S p = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨p, hp, h⟩ := hS.exists_infDist_eq_dist hne x
  exact mem_biUnion hp ((mem_cell_iff_infDist hp).2 h.symm)

/-- An isometry takes the cells of a set of sites to those of its image. -/
theorem image_cell {F : Type*} [PseudoMetricSpace F] (e : E ≃ᵢ F) (S : Set E) (p : E) :
    e '' cell S p = cell (e '' S) (e p) := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image]
  constructor
  · rintro h _ ⟨b, hb, rfl⟩
    rw [e.dist_eq, e.dist_eq]
    exact h b hb
  · intro h b hb
    have := h _ ⟨b, hb, rfl⟩
    rwa [e.dist_eq, e.dist_eq] at this

/-- On the whole space the restricted cells are the Voronoi cells. -/
theorem restrictedCell_univ (S : Set E) (p : E) : restrictedCell univ S p = cell S p :=
  univ_inter _

/-- For sites that lie on `X` the restricted cells are the Voronoi cells of the metric space `X`. -/
theorem preimage_restrictedCell (X : Set E) (S : Set X) (p : X) :
    (Subtype.val ⁻¹' restrictedCell X (Subtype.val '' S) p : Set X) = cell S p := by
  ext x
  simp [restrictedCell, cell, Subtype.dist_eq]

/-- Two sites have no Voronoi vertex. -/
theorem not_isVertex_pair (X : Set E) (p q x : E) : ¬ IsVertex X {p, q} x := by
  rintro ⟨a, ha, b, hb, c, hc, hab, hac, hbc, -⟩
  simp only [mem_insert_iff, mem_singleton_iff] at ha hb hc
  grind

end Metric

section Euclidean

variable {V : Type*} [NormedAddCommGroup V]

/-- A translation by a vector of a lattice carries the cells of the lattice to each other. -/
theorem vadd_cell (L : Submodule ℤ V) (g p : L) :
    g +ᵥ cell (L : Set V) p = cell (L : Set V) (g + p : L) := by
  ext x
  rw [mem_vadd_set_iff_neg_vadd_mem]
  have hd (q : V) : dist (-g +ᵥ x) q = dist x (g + q) := by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    change -(g : V) + x - q = _
    abel
  constructor
  · intro h q hq
    have := h (q - g) (L.sub_mem hq g.2)
    rwa [hd, hd, add_sub_cancel] at this
  · intro h q hq
    rw [hd, hd]
    exact h _ (L.add_mem g.2 hq)

variable [InnerProductSpace ℝ V]

/-- The cells of two sites meet in points of their perpendicular bisector. -/
theorem cell_inter_cell_subset {S : Set V} {p q : V} (hp : p ∈ S) (hq : q ∈ S) :
    cell S p ∩ cell S q ⊆ AffineSubspace.perpBisector p q := fun _ h =>
  AffineSubspace.mem_perpBisector_iff_dist_eq.2 (le_antisymm (h.1 q hq) (h.2 p hp))

/-- In a Euclidean space the interiors of the cells of different sites are disjoint. -/
theorem disjoint_interior_cell {S : Set V} {p q : V} (hp : p ∈ S) (hq : q ∈ S) (h : p ≠ q) :
    Disjoint (interior (cell S p)) (interior (cell S q)) := by
  rw [disjoint_iff_inter_eq_empty, ← interior_inter, ← not_nonempty_iff_eq_empty]
  intro hne
  refine h (AffineSubspace.perpBisector_eq_top.1 (top_unique ?_))
  rw [← isOpen_interior.affineSpan_eq_top hne]
  exact affineSpan_le.2 (interior_subset.trans (cell_inter_cell_subset hp hq))

/-- The volume of the Voronoi cell of a lattice point is the covolume of the lattice. -/
theorem volume_cell [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (g : L) :
    volume.real (cell (L : Set V) g) = ZLattice.covolume L := by
  have hL : IsClosed (L : Set V) := by
    have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
    exact AddSubgroup.isClosed_of_discrete (H := L.toAddSubgroup)
  refine (ZLattice.covolume_eq_measure_fundamentalDomain L volume
    ⟨(isClosed_cell _ _).measurableSet.nullMeasurableSet, ?_, ?_⟩).symm
  · refine Filter.Eventually.of_forall fun x => ?_
    have hx : x ∈ ⋃ p ∈ (L : Set V), cell (L : Set V) p := by
      rw [iUnion_cell hL ⟨0, L.zero_mem⟩]
      exact mem_univ x
    obtain ⟨p, hp, h⟩ := mem_iUnion₂.1 hx
    refine ⟨-(⟨p, hp⟩ - g), ?_⟩
    rwa [← mem_vadd_set_iff_neg_vadd_mem, vadd_cell, sub_add_cancel]
  · intro a b hab
    change volume ((a +ᵥ cell (L : Set V) g) ∩ (b +ᵥ cell (L : Set V) g)) = 0
    rw [vadd_cell, vadd_cell]
    refine measure_mono_null (cell_inter_cell_subset (a + g).2 (b + g).2) ?_
    refine Measure.addHaar_affineSubspace _ _ fun h => hab ?_
    exact add_right_cancel (Subtype.ext (AffineSubspace.perpBisector_eq_top.1 h))

end Euclidean

/-- On the line with the integers as sites, the cell of `0` is the closed interval between the two
nearest half-integers. -/
theorem cell_int : cell (range ((↑) : ℤ → ℝ)) 0 = Icc (-(1 / 2)) (1 / 2) := by
  ext x
  simp only [cell, mem_ofPred_eq, forall_mem_range, Real.dist_eq, sub_zero, mem_Icc]
  constructor
  · intro h
    have h1 := h 1
    have h2 := h (-1)
    push_cast at h1 h2
    rw [← sq_le_sq] at h1 h2
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩ n
    rw [← sq_le_sq]
    rcases lt_trichotomy n 0 with hn | hn | hn
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
      nlinarith
    · simp [hn]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith

open Hyperbolic in
/-- The Dirichlet domain of the cyclic group generated by the dilation `(z, t) ↦ (e^ℓ z, e^ℓ t)` of
the upper half-space, with centre `(0, 1)`, is the region between the hemispheres of radius
`e^(-ℓ/2)` and `e^(ℓ/2)`. -/
theorem mem_cell_orbit {ℓ : ℝ} (hℓ : 0 < ℓ) (p : UpperHalfSpace) :
    p ∈ cell (MulAction.orbit (Subgroup.zpowers (affineMatrix ℓ 0))
      (UpperHalfSpace.mk 0 1 one_pos)) (UpperHalfSpace.mk 0 1 one_pos) ↔
        ‖p.z‖ ^ 2 + p.t ^ 2 ∈ Icc (Real.exp (-ℓ)) (Real.exp ℓ) := by
  have hd : ∀ {s : ℝ} (hs : 0 < s), dist p (UpperHalfSpace.mk 0 1 one_pos) ≤
      dist p (UpperHalfSpace.mk 0 s hs) ↔ 0 ≤ (s - 1) * (s - (‖p.z‖ ^ 2 + p.t ^ 2)) := by
    intro s hs
    have ht := p.t_pos
    rw [← Real.cosh_strictMonoOn.le_iff_le dist_nonneg dist_nonneg, UpperHalfSpace.cosh_dist,
      UpperHalfSpace.cosh_dist, UpperHalfSpace.mk_z, UpperHalfSpace.mk_t, UpperHalfSpace.mk_z,
      UpperHalfSpace.mk_t, sub_zero, Complex.normSq_eq_norm_sq, add_le_add_iff_left, ← sub_nonneg]
    have h : (‖p.z‖ ^ 2 + (p.t - s) ^ 2) / (2 * p.t * s) - (‖p.z‖ ^ 2 + (p.t - 1) ^ 2) /
        (2 * p.t * 1) = (s - 1) * (s - (‖p.z‖ ^ 2 + p.t ^ 2)) / (2 * p.t * s) := by
      field_simp
      ring
    rw [h, le_div_iff₀ (by positivity), zero_mul]
  let f : Multiplicative ℂ →* Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    ⟨⟨fun u => affineMatrix u.toAdd 0, affineMatrix_zero_zero⟩, fun u v =>
      ((affineMatrix_mul _ _ _ _).trans (by rw [mul_zero, add_zero]; rfl)).symm⟩
  have ho : ∀ k : ℤ, (affineMatrix ℓ 0) ^ k • UpperHalfSpace.mk 0 1 one_pos =
      UpperHalfSpace.mk 0 (Real.exp (k * ℓ)) (Real.exp_pos _) := by
    intro k
    have h : (affineMatrix ℓ 0) ^ k = affineMatrix ((k * ℓ : ℝ) : ℂ) 0 := by
      refine (map_zpow f (.ofAdd (ℓ : ℂ)) k).symm.trans ?_
      rw [← ofAdd_zsmul, zsmul_eq_mul]
      push_cast
      rfl
    rw [h]
    refine UpperHalfSpace.ext ?_ ?_
    · rw [affineMatrix_smul_z, UpperHalfSpace.mk_z, mul_zero, add_zero, UpperHalfSpace.mk_z]
    · rw [affineMatrix_smul_t, UpperHalfSpace.mk_t, mul_one, UpperHalfSpace.mk_t, Complex.ofReal_re]
  have hk : p ∈ cell (MulAction.orbit (Subgroup.zpowers (affineMatrix ℓ 0))
      (UpperHalfSpace.mk 0 1 one_pos)) (UpperHalfSpace.mk 0 1 one_pos) ↔
        ∀ k : ℤ, 0 ≤ (Real.exp (k * ℓ) - 1) * (Real.exp (k * ℓ) - (‖p.z‖ ^ 2 + p.t ^ 2)) := by
    constructor
    · intro h k
      exact (hd (Real.exp_pos _)).1 (ho k ▸ h _ ⟨⟨_, k, rfl⟩, rfl⟩)
    · rintro h _ ⟨⟨_, k, rfl⟩, rfl⟩
      exact ((hd (Real.exp_pos _)).2 (h k)).trans_eq (congrArg _ (ho k).symm)
  rw [hk]
  constructor
  · intro h
    have h1 := h 1
    have h2 := h (-1)
    have h3 : 1 < Real.exp ℓ := Real.one_lt_exp_iff.2 hℓ
    have h4 : Real.exp (-ℓ) < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos hℓ)
    rw [Int.cast_one, one_mul] at h1
    rw [Int.cast_neg, Int.cast_one, neg_one_mul] at h2
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩ k
    rcases lt_trichotomy k 0 with h | rfl | h
    · have h3 : Real.exp (k * ℓ) ≤ Real.exp (-ℓ) := by
        have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        exact Real.exp_le_exp.2 (by nlinarith)
      have h4 : Real.exp (-ℓ) < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos hℓ)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · simp
    · have h3 : Real.exp ℓ ≤ Real.exp (k * ℓ) := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast h
        exact Real.exp_le_exp.2 (by nlinarith)
      have h4 : 1 < Real.exp ℓ := Real.one_lt_exp_iff.2 hℓ
      exact mul_nonneg (by linarith) (by linarith)

section Plane

/-- Distances in the plane are compared through the coordinates. -/
theorem dist_le_dist_iff (z p q : ℂ) : dist z p ≤ dist z q ↔
    (z.re - p.re) ^ 2 + (z.im - p.im) ^ 2 ≤ (z.re - q.re) ^ 2 + (z.im - q.im) ^ 2 := by
  rw [Complex.dist_eq_re_im, Complex.dist_eq_re_im, Real.sqrt_le_sqrt_iff (by positivity)]

/-- For finitely many sites in the plane two different ones are joined in the Delaunay graph exactly
when their cells have more than one point in common. -/
theorem adj_plane_iff {S : Set ℂ} (hS : S.Finite) (p q : S) :
    (delaunayGraph univ S).Adj p q ↔ p ≠ q ∧ (cell S p ∩ cell S q).Nontrivial := by
  refine and_congr_right fun hpq => ?_
  simp only [restrictedCell_univ]
  constructor
  · rintro ⟨x, hx, hr⟩
    have hlt : ∀ r ∈ S, r ≠ p → r ≠ q → dist x p < dist x r := by
      intro r hrS hp hq
      by_contra h
      have : x ∈ cell S r := fun s hs => (not_lt.1 h).trans (hx.1 s hs)
      rcases hr ⟨r, hrS⟩ this with h | h
      · exact hp (congrArg Subtype.val h)
      · exact hq (congrArg Subtype.val h)
    set g : ℝ → ℂ := fun t => x + t * (Complex.I * (q - p)) with hg
    have hgc : Continuous g := by fun_prop
    have hg0 : g 0 = x := by simp [hg]
    have hev : ∀ᶠ t in nhds (0 : ℝ), ∀ r ∈ S, r ≠ p → r ≠ q → dist (g t) p < dist (g t) r := by
      refine (hS.eventually_all).2 fun r hrS => ?_
      by_cases h : r ≠ p ∧ r ≠ q
      · have h1 : ∀ᶠ t in nhds (0 : ℝ), dist (g t) p < dist (g t) r := by
          refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
          rw [hg0]
          exact hlt r hrS h.1 h.2
        exact h1.mono fun t ht _ _ => ht
      · exact Filter.Eventually.of_forall fun t h1 h2 => absurd ⟨h1, h2⟩ h
    obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
    have heq : dist (g t) p = dist (g t) q := by
      have h1 := (dist_le_dist_iff _ _ _).1 (hx.1 q q.2)
      have h2 := (dist_le_dist_iff _ _ _).1 (hx.2 p p.2)
      refine le_antisymm ((dist_le_dist_iff _ _ _).2 ?_) ((dist_le_dist_iff _ _ _).2 ?_)
      all_goals
        simp [hg]
        nlinarith
    have hle : ∀ r ∈ S, dist (g t) p ≤ dist (g t) r := by
      intro r hrS
      by_cases h1 : r = p
      · rw [h1]
      by_cases h2 : r = q
      · rw [h2, heq]
      exact (ht r hrS h1 h2).le
    refine ⟨x, hx, g t, ⟨hle, fun r hrS => heq ▸ hle r hrS⟩, fun h => ?_⟩
    have : (t : ℂ) * (Complex.I * (q - p)) = 0 := by
      have : x + 0 = x + t * (Complex.I * (q - p)) := by rw [add_zero]; exact h
      exact (add_left_cancel this).symm
    simp only [mul_eq_zero, Complex.ofReal_eq_zero, Complex.I_ne_zero, false_or,
      sub_eq_zero] at this
    rcases this with h | h
    · exact ht0 h
    · exact hpq (Subtype.ext h.symm)
  · rintro ⟨x, hx, y, hy, hxy⟩
    have hmre : ((x + y) / 2).re = (x.re + y.re) / 2 := by simp
    have hmim : ((x + y) / 2).im = (x.im + y.im) / 2 := by simp
    refine ⟨(x + y) / 2, ⟨fun r hr => ?_, fun r hr => ?_⟩, fun r hr => ?_⟩
    · have h1 := (dist_le_dist_iff _ _ _).1 (hx.1 r hr)
      have h2 := (dist_le_dist_iff _ _ _).1 (hy.1 r hr)
      rw [dist_le_dist_iff, hmre, hmim]
      linarith
    · have h1 := (dist_le_dist_iff _ _ _).1 (hx.2 r hr)
      have h2 := (dist_le_dist_iff _ _ _).1 (hy.2 r hr)
      rw [dist_le_dist_iff, hmre, hmim]
      linarith
    · have h1 := (dist_le_dist_iff _ _ _).1 (hx.1 r r.2)
      have h2 := (dist_le_dist_iff _ _ _).1 (hy.1 r r.2)
      have h3 := (dist_le_dist_iff _ _ _).1 (hr p p.2)
      rw [hmre, hmim] at h3
      have h4 : dist x r = dist x p :=
        le_antisymm ((dist_le_dist_iff _ _ _).2 (by linarith)) (hx.1 r r.2)
      have h5 : dist y r = dist y p :=
        le_antisymm ((dist_le_dist_iff _ _ _).2 (by linarith)) (hy.1 r r.2)
      have h6 := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
        Complex.finrank_real_complex hxy (Subtype.coe_injective.ne hpq)
        (dist_comm _ _) ((dist_comm _ _).trans (le_antisymm (hx.2 p p.2) (hx.1 q q.2)))
        ((dist_comm _ _).trans h4) (dist_comm _ _)
        ((dist_comm _ _).trans (le_antisymm (hy.2 p p.2) (hy.1 q q.2))) ((dist_comm _ _).trans h5)
      exact h6.imp Subtype.ext Subtype.ext

/-- The four sites `1`, `i`, `-1` and `-i` in the plane. -/
def cross : Set ℂ := {1, Complex.I, -1, -Complex.I}

/-- The cells of the four sites are the quarters of the plane between the diagonals. -/
theorem mem_cell_cross (z : ℂ) : (z ∈ cell cross 1 ↔ |z.im| ≤ z.re) ∧
    (z ∈ cell cross Complex.I ↔ |z.re| ≤ z.im) ∧ (z ∈ cell cross (-1) ↔ |z.im| ≤ -z.re) ∧
    (z ∈ cell cross (-Complex.I) ↔ |z.re| ≤ -z.im) := by
  simp only [cell, cross, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, forall_eq_or_imp,
    forall_eq, dist_le_dist_iff, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals
    rintro ⟨h1, h2⟩
    first
    | (obtain ⟨h2, h3, h4⟩ := h2; constructor <;> nlinarith)
    | (refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith)

/-- The origin is the only Voronoi vertex of the four sites in the plane. -/
theorem isVertex_cross (z : ℂ) : IsVertex univ cross z ↔ z = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_cell_cross z
  have h0 (a b : ℝ) (h : |a| ≤ b) (h' : |a| ≤ -b) : a = 0 ∧ b = 0 := by
    have := abs_nonneg a
    exact ⟨abs_eq_zero.1 (by linarith), by linarith⟩
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hab, hac, hbc, za, zb, zc⟩
    rw [restrictedCell_univ] at za zb zc
    simp only [cross, mem_insert_iff, mem_singleton_iff] at ha hb hc
    have : z ∈ cell cross 1 ∧ z ∈ cell cross (-1) ∨
        z ∈ cell cross Complex.I ∧ z ∈ cell cross (-Complex.I) := by grind
    rcases this with ⟨h, h'⟩ | ⟨h, h'⟩
    · obtain ⟨e, e'⟩ := h0 _ _ (h1.1 h) (h3.1 h')
      exact Complex.ext e' e
    · obtain ⟨e, e'⟩ := h0 _ _ (h2.1 h) (h4.1 h')
      exact Complex.ext e e'
  · rintro rfl
    refine ⟨1, by simp [cross], Complex.I, by simp [cross], -1, by simp [cross], ?_, ?_, ?_, ?_⟩
    · simp [Complex.ext_iff]
    · simp [Complex.ext_iff]
      norm_num
    · simp [Complex.ext_iff]
    · simp only [restrictedCell_univ]
      simp [h1, h2, h3]

/-- On the unit circle the four sites have no Voronoi vertex. -/
theorem not_isVertex_circle (z : ℂ) : ¬ IsVertex {w | ‖w‖ = 1} cross z := by
  rintro ⟨a, ha, b, hb, c, hc, hab, hac, hbc, za, zb, zc⟩
  have : z = 0 := (isVertex_cross z).1 ⟨a, ha, b, hb, c, hc, hab, hac, hbc, ⟨trivial, za.2⟩,
    ⟨trivial, zb.2⟩, ⟨trivial, zc.2⟩⟩
  have h := za.1
  rw [this] at h
  simp at h

/-- Neighbouring sites of the four are joined in the Delaunay graph. -/
theorem adj_cross : (delaunayGraph univ cross).Adj ⟨1, by simp [cross]⟩
    ⟨Complex.I, by simp [cross]⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_cell_cross (1 + Complex.I)
  refine ⟨fun h => ?_, 1 + Complex.I, ?_, ?_⟩
  · simpa using congrArg (Complex.re ∘ Subtype.val) h
  · simp only [restrictedCell_univ]
    simp [h1, h2]
  · rintro ⟨r, hr⟩ h
    simp only [restrictedCell_univ] at h
    simp only [cross, mem_insert_iff, mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · have := h3.1 h
      simp at this
      linarith
    · have := h4.1 h
      simp at this
      linarith

/-- Opposite sites of the four are not joined in the Delaunay graph, although their cells meet. -/
theorem not_adj_cross : ¬ (delaunayGraph univ cross).Adj ⟨1, by simp [cross]⟩
    ⟨-1, by simp [cross]⟩ ∧ (cell cross 1 ∩ cell cross (-1)).Nonempty := by
  constructor
  · rintro ⟨-, x, ⟨hx, hx'⟩, h⟩
    obtain ⟨h1, h2, h3, h4⟩ := mem_cell_cross x
    simp only [restrictedCell_univ] at hx hx' h
    have h5 := h1.1 hx
    have h6 := h3.1 hx'
    have h7 := abs_nonneg x.im
    have h8 : x.re = 0 := by linarith
    rw [h8] at h5
    have := h ⟨Complex.I, by simp [cross]⟩ (h2.2 (by rw [h8, abs_nonpos_iff.1 h5, abs_zero]))
    rcases this with h | h
    · simpa using congrArg (Complex.re ∘ Subtype.val) h
    · simpa using congrArg (Complex.re ∘ Subtype.val) h
  · obtain ⟨h1, h2, h3, h4⟩ := mem_cell_cross 0
    exact ⟨0, h1.2 (by simp), h3.2 (by simp)⟩

end Plane

end Published2.VoronoiSanity

import Canon.Lemmas.PiecewiseLinear.LineTriangulation
import Canon.Published3.Topology.EquivariantTriangulation
import Canon.Topology.PiecewiseLinear.PiecewiseLinearMap.Sanity
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme

/-!
# Tests for equivariant triangulations

* The elements of the group permute the simplices; for a periodic map it is enough that the map
  itself is simplicial.
* The line with the integers as vertices is equivariant for the reflection at `0`, and for a group
  of translations by multiples of `c` if and only if `c` is an integer. It is not equivariant for an
  involution that permutes the simplices without being linear on them.
-/

namespace Published3.EquivariantTriangulation

open Set Geometry.SimplicialComplex PiecewiseLinearMapSanity

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The vertices of a simplex are extreme points of it. -/
theorem mem_extremePoints_of_mem {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) {v : E}
    (hv : v ∈ s) : v ∈ (convexHull ℝ (s : Set E)).extremePoints ℝ := by
  classical
  refine mem_extremePoints_iff_left.2 ⟨subset_convexHull ℝ _ hv, fun x hx y hy h => ?_⟩
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
  obtain ⟨u, hu0, hu1, rfl⟩ := Finset.mem_convexHull'.1 hy
  obtain ⟨a, b, ha, hb, hab, h⟩ := h
  have key := affineIndependent_iff.1 hs Finset.univ
    (fun z => a * w z + b * u z - if (z : E) = v then 1 else 0)
    (by
      rw [Finset.sum_coe_sort s fun z => a * w z + b * u z - if z = v then 1 else 0,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1,
        hu1]
      simp [hv, hab])
    (by
      rw [Finset.sum_coe_sort s fun z => (a * w z + b * u z - if z = v then 1 else 0) • z]
      simp_rw [sub_smul, add_smul, mul_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.smul_sum, h]
      simp [hv])
  have h0 : ∀ z ∈ s, z ≠ v → w z = 0 := fun z hz hzv => by
    have h1 := key ⟨z, hz⟩ (Finset.mem_univ _)
    simp only [hzv, if_false, sub_zero] at h1
    have h2 := mul_nonneg hb.le (hu0 z hz)
    have h3 := mul_nonneg ha.le (hw0 z hz)
    exact (mul_eq_zero.1 (by linarith : a * w z = 0)).resolve_left ha.ne'
  rw [Finset.sum_eq_single_of_mem v hv fun z hz hzv => by rw [h0 z hz hzv, zero_smul]]
  rw [Finset.sum_eq_single_of_mem v hv h0] at hw1
  rw [hw1, one_smul]

variable {G : Type*} [Group G] [MulAction G X] {T : SpaceTriangulation X E}

/-- The simplices are permuted: an element of the group takes a simplex onto a simplex of the same
dimension. -/
theorem exists_image_simplex (h : IsEquivariantTriangulation G T) (g : G) {s : Finset E}
    (hs : s ∈ T.complex.faces) : ∃ t ∈ T.complex.faces, t.card = s.card ∧
      (fun x => g • T.homeo x) '' {x | x.1 ∈ convexHull ℝ (s : Set E)} =
        T.homeo '' {x | x.1 ∈ convexHull ℝ (t : Set E)} := by
  classical
  obtain ⟨t, ht, a, ha⟩ := h g s hs
  obtain ⟨t', ht', b, hb⟩ := h g⁻¹ t ht
  have hsub := fun {r} (hr : r ∈ T.complex.faces) => convexHull_subset_space (K := T.complex) hr
  have hba : ∀ x ∈ convexHull ℝ (s : Set E), b (a x) = x := fun x hx => by
    have h1 := ha ⟨x, hsub hs hx⟩ hx
    have h2 := hb ⟨a x, hsub ht h1.2⟩ h1.2
    rw [← h2.1]
    have h3 : (⟨a x, hsub ht h1.2⟩ : T.complex.space) =
      T.homeo.symm (g • T.homeo ⟨x, hsub hs hx⟩) := Subtype.ext h1.1.symm
    rw [h3]
    refine congrArg Subtype.val (?_ : T.homeo.symm (g⁻¹ • T.homeo (T.homeo.symm
      (g • T.homeo ⟨x, hsub hs hx⟩))) = ⟨x, hsub hs hx⟩)
    rw [T.homeo.apply_symm_apply, inv_smul_smul]
    exact T.homeo.symm_apply_apply _
  have hinj : ∀ x ∈ convexHull ℝ (t : Set E), ∀ y ∈ convexHull ℝ (t : Set E), b x = b y → x = y :=
    fun x hx y hy hxy => by
      have h1 := (hb ⟨x, hsub ht hx⟩ hx).1.trans
        (hxy.trans (hb ⟨y, hsub ht hy⟩ hy).1.symm)
      have h2 := T.homeo.injective
        (MulAction.injective g⁻¹ (T.homeo.symm.injective (Subtype.ext h1)))
      exact congrArg Subtype.val h2
  have himage : s.image a ⊆ t := fun y hy => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
    have hv' := subset_convexHull ℝ (s : Set E) hv
    have h1 := (ha ⟨v, hsub hs hv'⟩ hv').2
    have h2 : v ∈ t' := (T.complex.vertex_mem_convexHull_iff (T.complex.down_closed hs
      (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)) ht').1
        (hba v hv' ▸ (hb ⟨a v, hsub ht h1⟩ h1).2)
    refine extremePoints_convexHull_subset (mem_extremePoints_iff_left.2
      ⟨h1, fun x hx z hz h4 => hinj x hx _ h1 ?_⟩)
    rw [hba v hv']
    refine (mem_extremePoints_iff_left.1 (mem_extremePoints_of_mem (T.complex.indep ht') h2)).2
      _ (hb ⟨x, hsub ht hx⟩ hx).2 _ (hb ⟨z, hsub ht hz⟩ hz).2 ?_
    rw [← hba v hv']
    exact image_openSegment ℝ b x z ▸ mem_image_of_mem b h4
  refine ⟨s.image a, T.complex.down_closed ht himage
    ((T.complex.nonempty_of_mem_faces hs).image a),
    Finset.card_image_of_injOn fun x hx y hy hxy => ?_, ?_⟩
  · rw [← hba x (subset_convexHull ℝ _ hx), hxy, hba y (subset_convexHull ℝ _ hy)]
  · rw [Finset.coe_image, ← a.image_convexHull]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨T.homeo.symm (g • T.homeo x), ⟨x.1, hx, (ha x hx).1.symm⟩, by simp⟩
    · rintro ⟨z, ⟨x, hx, hz⟩, rfl⟩
      refine ⟨⟨x, hsub hs hx⟩, hx, ?_⟩
      rw [← T.homeo.symm_apply_eq]
      exact Subtype.ext ((ha ⟨x, hsub hs hx⟩ hx).1.trans hz)

/-- For a periodic map the definition says that the map is simplicial. -/
theorem zpowers_iff {e : Equiv.Perm X} {p : ℕ} (hp : 0 < p) (he : e ^ p = 1) :
    IsEquivariantTriangulation (Subgroup.zpowers e) T ↔
      T.complex.IsSimplexwiseLinear T.complex fun x => T.homeo.symm (e (T.homeo x)) := by
  refine ⟨fun h => h ⟨e, Subgroup.mem_zpowers e⟩, fun h => ?_⟩
  have key : ∀ n : ℕ, T.complex.IsSimplexwiseLinear T.complex fun x =>
      T.homeo.symm ((e ^ n) (T.homeo x)) := fun n => by
    induction n with
    | zero =>
      refine Eq.mp (congrArg _ (funext fun x => ?_)) (isSimplexwiseLinear_id T.complex)
      exact (T.homeo.symm_apply_apply x).symm
    | succ n ih =>
      refine Eq.mp (congrArg _ (funext fun x => ?_)) (isSimplexwiseLinear_comp ih h)
      exact congrArg (fun y => T.homeo.symm (e y)) (T.homeo.apply_symm_apply _) |>.trans
        (by rw [pow_succ', Equiv.Perm.mul_apply])
  rintro ⟨g, hg⟩
  obtain ⟨n, rfl⟩ := (isOfFinOrder_iff_pow_eq_one.2 ⟨p, hp, he⟩).mem_powers_iff_mem_zpowers.2 hg
  exact key n

/-! ### Groups that act on the line

The line is triangulated with the integers as vertices. -/

/-- The line with the integers as vertices. -/
noncomputable def line : SpaceTriangulation ℝ ℝ :=
  IntLineTriangulation.triangulation (.refl ℝ)

/-- On the line the definition says that each element of the group is affine on every interval
between consecutive integers, with values in another one. -/
theorem line_iff {G : Type*} [Group G] [MulAction G ℝ] : IsEquivariantTriangulation G line ↔
    ∀ (g : G) (k : ℤ), ∃ (l : ℤ) (a : ℝ →ᵃ[ℝ] ℝ), ∀ x ∈ Icc (k : ℝ) (k + 1),
      g • x = a x ∧ a x ∈ Icc (l : ℝ) (l + 1) := by
  have hmem : ∀ x, x ∈ line.complex.space := fun x => space_intLine.ge (mem_univ x)
  refine forall_congr' fun g => ⟨fun h k => ?_, fun h s ⟨_, k, hk⟩ => ?_⟩
  · obtain ⟨t, ⟨_, l, hl⟩, a, ha⟩ := h _ (pair_mem_faces_intLine k)
    refine ⟨l, a, fun x hx => ?_⟩
    have h1 := ha ⟨x, hmem x⟩ ((convexHull_pair_intLine k).ge hx)
    exact ⟨h1.1, (convexHull_pair_intLine l).le (convexHull_mono (Finset.coe_subset.2 hl) h1.2)⟩
  · obtain ⟨l, a, ha⟩ := h k
    refine ⟨_, pair_mem_faces_intLine l, a, fun x hx => ?_⟩
    have h1 := ha x ((convexHull_pair_intLine k).le (convexHull_mono (Finset.coe_subset.2 hk) hx))
    exact ⟨h1.1, (convexHull_pair_intLine l).ge h1.2⟩

/-- The reflection at `0`, a linear map of period two, is simplicial. -/
theorem isEquivariantTriangulation_reflection : IsEquivariantTriangulation ℤˣ line := by
  refine line_iff.2 fun g k => ?_
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact ⟨k, .id ℝ ℝ, fun x hx => ⟨one_smul _ _, hx⟩⟩
  · refine ⟨-k - 1, (-LinearMap.id : ℝ →ₗ[ℝ] ℝ).toAffineMap, fun x hx => ⟨?_, ?_⟩⟩
    · simp [Units.smul_def]
    · have h1 := hx.1
      have h2 := hx.2
      constructor <;> simp <;> linarith

/-- The group of translations that is generated by the translation by `c` acts simplicially if and
only if `c` is an integer. -/
theorem translations_iff (c : ℝ) :
    IsEquivariantTriangulation (Multiplicative (AddSubgroup.zmultiples c)) line ↔
      ∃ n : ℤ, c = n := by
  refine line_iff.trans ⟨fun h => ?_, ?_⟩
  · obtain ⟨l, a, ha⟩ := h (.ofAdd ⟨c, AddSubgroup.mem_zmultiples c⟩) 0
    have h0 := ha 0 (by simp)
    have h1 := ha 1 (by simp)
    rw [← h0.1] at h0
    rw [← h1.1] at h1
    have h0' : c + 0 ∈ Icc (l : ℝ) (l + 1) := h0.2
    have h1' : c + 1 ∈ Icc (l : ℝ) (l + 1) := h1.2
    exact ⟨l, le_antisymm (by linarith [h1'.2]) (by linarith [h0'.1])⟩
  · rintro ⟨n, rfl⟩ ⟨_, m, rfl⟩ k
    refine ⟨m * n + k, AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ (m * n : ℝ), fun x hx => ⟨?_, ?_⟩⟩
    · refine (show _ = m • (n : ℝ) + x from rfl).trans ?_
      simp [add_comm]
    · constructor <;> simp <;> linarith [hx.1, hx.2]

/-- An involution of the line that is not linear on the unit interval, which it reverses. -/
noncomputable def bend (x : ℝ) : ℝ := if x ∈ Icc 0 1 then (1 - x) / (1 + x) else 1 - x

/-- The map is an involution. -/
theorem bend_involutive : Function.Involutive bend := by
  intro x
  by_cases hx : x ∈ Icc 0 1
  · have h0 : 0 < 1 + x := by linarith [hx.1]
    have h1 : (1 - x) / (1 + x) ∈ Icc 0 1 :=
      ⟨div_nonneg (sub_nonneg.2 hx.2) h0.le, (div_le_one h0).2 (by linarith [hx.1])⟩
    rw [bend, bend, if_pos hx, if_pos h1]
    field_simp
    ring
  · have h1 : 1 - x ∉ Icc 0 1 := fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [bend, bend, if_neg hx, if_neg h1, sub_sub_cancel]

/-- The simplices have to be mapped linearly: the group generated by the involution permutes the
simplices, but the triangulation is not equivariant for it. -/
theorem not_isEquivariantTriangulation_bend : ¬ IsEquivariantTriangulation
    (Subgroup.zpowers (bend_involutive.toPerm bend)) line := by
  intro h
  obtain ⟨l, a, ha⟩ := line_iff.1 h ⟨_, Subgroup.mem_zpowers _⟩ 0
  have key : ∀ x ∈ Icc (0 : ℝ) 1, a x = (1 - x) / (1 + x) := fun x hx =>
    (ha x (by simpa using hx)).1.symm.trans (if_pos hx)
  have h0 := key 0 (by simp)
  have h1 := key 1 (by simp)
  have h2 := key (midpoint ℝ 0 1)
    ⟨by simp [midpoint_eq_smul_add], by norm_num [midpoint_eq_smul_add]⟩
  rw [a.map_midpoint, h0, h1] at h2
  norm_num [midpoint_eq_smul_add] at h2

end Published3.EquivariantTriangulation

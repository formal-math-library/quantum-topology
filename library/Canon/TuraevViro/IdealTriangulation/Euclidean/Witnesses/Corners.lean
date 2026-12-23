/-
The corners of a tetrahedron that is cut by four planes.
-/
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tetrahedra cut by four planes

A plane near each of its vertices cuts a tetrahedron in `ℝ³`.  If the four corners that are cut off
are disjoint, what is left is the convex hull of the twelve points in which the planes meet the
edges, and its surface consists of four hexagons and four triangles.
-/

namespace ComparisonTheorems.IdealTriangulation.EuclideanSanity

open Set Topology

/-- The Euclidean space of dimension three. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

section Affine

variable (V : AffineBasis (Fin 4) ℝ E3) (f : E3 →ᵃ[ℝ] ℝ)

/-- An affine function in barycentric coordinates. -/
theorem affine_apply_eq_sum (x : E3) : f x = ∑ b, V.coord b x * f (V b) := by
  have h : Finset.univ.affineCombination ℝ V (fun b => V.coord b x) = x :=
    V.affineCombination_coord_eq_self x
  conv_lhs => rw [← h]
  rw [Finset.map_affineCombination _ _ _ (V.sum_coord_apply_eq_one x),
    Finset.affineCombination_eq_linear_combination _ _ _ (V.sum_coord_apply_eq_one x)]
  simp [smul_eq_mul]

/-- An affine function along a straight line. -/
theorem affine_apply_add_smul (x w : E3) (t : ℝ) : f (x + t • w) = f x + t * f.linear w := by
  have h := f.map_vadd x (t • w)
  rw [vadd_eq_add, vadd_eq_add, map_smul, smul_eq_mul] at h
  rw [add_comm x, h, add_comm]

/-- A condition `0 ≤ f` that holds strictly at `x`, or that does not change in the direction `w`,
still holds at points near `x` in the directions `w` and `-w`. -/
theorem eventually_nonneg {x w : E3} (h : 0 < f x ∨ 0 ≤ f x ∧ f.linear w = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ f (x + t • w) := by
  simp only [affine_apply_add_smul]
  rcases h with h | ⟨h, hw⟩
  · have hc : Continuous fun t : ℝ => f x + t * f.linear w := by fun_prop
    have := hc.tendsto 0
    simp only [zero_mul, add_zero] at this
    filter_upwards [this.eventually (lt_mem_nhds h)] with t ht using ht.le
  · simp [hw, h]

/-- A point of a set that can be moved a little within the set in a direction and in the opposite
one is not an extreme point. -/
theorem notMem_extremePoints {S : Set E3} {x w : E3} (hw : w ≠ 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • w ∈ S) : x ∉ S.extremePoints ℝ := by
  intro hx
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  have h1 : x + (ε / 2) • w ∈ S := hball (by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith)
  have h2 : x + (-(ε / 2)) • w ∈ S := hball (by
    rw [dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]; linarith)
  have h3 := (mem_extremePoints.1 hx).2 _ h1 _ h2
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have h4 : (ε / 2) • w = 0 := by simpa using h3.1
  rcases smul_eq_zero.1 h4 with h5 | h5
  · linarith
  · exact hw h5

/-- The points of a set at which an affine function takes the value zero, if it is nowhere negative
on the set, form an extreme set. -/
theorem isExtreme_of_nonneg {S : Set E3} (hf : ∀ x ∈ S, 0 ≤ f x) :
    IsExtreme ℝ S {x | x ∈ S ∧ f x = 0} := by
  refine ⟨fun x hx => hx.1, fun y hy z hz x hx hyz => ⟨hy, ?_⟩⟩
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hyz
  have h := hx.2
  rw [Convex.combo_affine_apply hst, smul_eq_mul, smul_eq_mul] at h
  have h3 := mul_nonneg hs.le (hf y hy)
  have h4 := mul_nonneg ht.le (hf z hz)
  exact (mul_eq_zero.1 (by linarith)).resolve_left hs.ne'

end Affine

/-! ### Planes that cut off the corners -/

/-- Four planes that cut disjoint corners off a tetrahedron. -/
def IsCut (v : AffineBasis (Fin 4) ℝ E3) (cut : Fin 4 → E3 →ᵃ[ℝ] ℝ) : Prop :=
  (∀ a, cut a (v a) < 0) ∧
    ∀ a b, a ≠ b → ∀ x ∈ convexHull ℝ (range v), cut a x ≤ 0 → 0 < cut b x

/-- What the planes leave of the tetrahedron. -/
def solid (v : AffineBasis (Fin 4) ℝ E3) (cut : Fin 4 → E3 →ᵃ[ℝ] ℝ) : Set E3 :=
  {x | x ∈ convexHull ℝ (range v) ∧ ∀ a, 0 ≤ cut a x}

variable {v : AffineBasis (Fin 4) ℝ E3} {cut : Fin 4 → E3 →ᵃ[ℝ] ℝ}

/-- The points of a truncated tetrahedron in barycentric coordinates. -/
theorem mem_solid_iff {x : E3} :
    x ∈ solid v cut ↔ (∀ b, 0 ≤ v.coord b x) ∧ ∀ a, 0 ≤ cut a x := by
  unfold solid
  rw [v.convexHull_eq_nonneg_coord]
  rfl

/-- The point in which the edge from the vertex `a` to the vertex `b` meets the plane that cuts off
the vertex `a`. -/
noncomputable def corner (v : AffineBasis (Fin 4) ℝ E3) (cut : Fin 4 → E3 →ᵃ[ℝ] ℝ)
    (a b : Fin 4) : E3 :=
  AffineMap.lineMap (v a) (v b) (cut a (v a) / (cut a (v a) - cut a (v b)))

namespace IsCut

/-- The plane that cuts off a vertex has the other three vertices on its other side. -/
theorem vertex_pos (P : IsCut v cut) {a b : Fin 4} (h : a ≠ b) : 0 < cut a (v b) :=
  P.2 b a h.symm _ (subset_convexHull _ _ (mem_range_self b)) (P.1 b).le

/-- The corners are the points of the edges that lie in the cutting planes. -/
theorem eq_corner_iff (P : IsCut v cut) {a b : Fin 4} (h : a ≠ b) {x : E3} :
    x = corner v cut a b ↔ (∀ c, c ≠ a → c ≠ b → v.coord c x = 0) ∧ cut a x = 0 := by
  have hu := P.1 a
  have hv := P.vertex_pos h
  have hc : (∀ c, c ≠ a → c ≠ b → v.coord c (corner v cut a b) = 0) ∧
      cut a (corner v cut a b) = 0 := by
    refine ⟨fun c hca hcb => ?_, ?_⟩
    · rw [corner, AffineMap.apply_lineMap, v.coord_apply_ne hca, v.coord_apply_ne hcb,
        AffineMap.lineMap_same_apply]
    · rw [corner, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring']
      have : cut a (v a) - cut a (v b) ≠ 0 := by linarith
      field_simp
      ring
  have key : ∀ y : E3, (∀ c, c ≠ a → c ≠ b → v.coord c y = 0) ∧ cut a y = 0 →
      v.coord a y + v.coord b y = 1 ∧
        v.coord a y * cut a (v a) + v.coord b y * cut a (v b) = 0 := by
    rintro y ⟨hy, hy'⟩
    have h1 := v.sum_coord_apply_eq_one y
    rw [affine_apply_eq_sum v] at hy'
    rw [Finset.sum_eq_add_of_mem a b (Finset.mem_univ _) (Finset.mem_univ _) h
      fun c _ hc => by simp [hy c hc.1 hc.2]] at h1 hy'
    exact ⟨h1, hy'⟩
  constructor
  · rintro rfl
    exact hc
  · intro hx
    obtain ⟨h1, h2⟩ := key _ hx
    obtain ⟨h3, h4⟩ := key _ hc
    have hb : v.coord b x = v.coord b (corner v cut a b) := by
      have : (v.coord b x - v.coord b (corner v cut a b)) * (cut a (v b) - cut a (v a)) = 0 := by
        linear_combination h2 - h4 - cut a (v a) * (h1 - h3)
      rcases mul_eq_zero.1 this with h5 | h5 <;> linarith
    refine v.ext_elem fun c => ?_
    by_cases hca : c = a
    · subst hca; linarith
    · by_cases hcb : c = b
      · subst hcb; exact hb
      · rw [hx.1 c hca hcb, hc.1 c hca hcb]

/-- A corner lies between the ends of its edge. -/
theorem corner_part_mem (P : IsCut v cut) {a b : Fin 4} (h : a ≠ b) :
    cut a (v a) / (cut a (v a) - cut a (v b)) ∈ Ioo (0 : ℝ) 1 := by
  have hu := P.1 a
  have hv := P.vertex_pos h
  refine ⟨div_pos_of_neg_of_neg hu (by linarith), ?_⟩
  rw [div_lt_one_of_neg (by linarith)]
  linarith

/-- A corner lies between the ends of its edge. -/
theorem corner_mem_openSegment (P : IsCut v cut) {a b : Fin 4} (h : a ≠ b) :
    corner v cut a b ∈ openSegment ℝ (v a) (v b) := by
  rw [openSegment_eq_image_lineMap]
  exact mem_image_of_mem _ (P.corner_part_mem h)

/-- The coordinates of a corner at the two ends of its edge are positive. -/
theorem coord_corner_pos (P : IsCut v cut) {a b : Fin 4} (h : a ≠ b) :
    0 < v.coord a (corner v cut a b) ∧ 0 < v.coord b (corner v cut a b) := by
  obtain ⟨h1, h2⟩ := P.corner_part_mem h
  rw [corner, AffineMap.apply_lineMap, AffineMap.apply_lineMap, v.coord_apply_eq,
    v.coord_apply_eq, v.coord_apply_ne h, v.coord_apply_ne h.symm,
    AffineMap.lineMap_apply_ring', AffineMap.lineMap_apply_ring']
  constructor <;> linarith

/-- The corners are points of the truncated tetrahedron. -/
theorem corner_mem_solid (P : IsCut v cut) {a b : Fin 4} (h : a ≠ b) :
    corner v cut a b ∈ solid v cut := by
  obtain ⟨h1, h2⟩ := (P.eq_corner_iff h).1 rfl
  have h3 := P.coord_corner_pos h
  have h4 : ∀ c, 0 ≤ v.coord c (corner v cut a b) := fun c => by
    by_cases hca : c = a
    · subst hca; exact h3.1.le
    · by_cases hcb : c = b
      · subst hcb; exact h3.2.le
      · exact (h1 c hca hcb).ge
  refine mem_solid_iff.2 ⟨h4, fun c => ?_⟩
  by_cases hca : c = a
  · subst hca; exact h2.ge
  · refine (P.2 a c (Ne.symm hca) _ ?_ h2.le).le
    rw [v.convexHull_eq_nonneg_coord]
    exact h4

/-- The extreme points of a truncated tetrahedron are the points in which the edges of the
tetrahedron meet the planes that cut off their ends. -/
theorem mem_extremePoints_iff (P : IsCut v cut) {x : E3} :
    x ∈ (solid v cut).extremePoints ℝ ↔ ∃ a b, a ≠ b ∧ x = corner v cut a b := by
  constructor
  · intro hx
    have hxc := mem_solid_iff.1 hx.1
    by_contra hne
    push Not at hne
    -- a direction in which the point can be moved
    suffices h : ∃ w : E3, w ≠ 0 ∧
        (∀ c, v.coord c x = 0 → (v.coord c).linear w = 0) ∧
        ∀ c, cut c x = 0 → (cut c).linear w = 0 by
      obtain ⟨w, hw, h1, h2⟩ := h
      refine notMem_extremePoints hw ?_ hx
      have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ c, 0 ≤ v.coord c (x + t • w) :=
        Filter.eventually_all.2 fun c => eventually_nonneg _ <| by
          rcases (hxc.1 c).lt_or_eq with h | h
          · exact .inl h
          · exact .inr ⟨h.le, h1 c h.symm⟩
      have h4 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ c, 0 ≤ cut c (x + t • w) :=
        Filter.eventually_all.2 fun c => eventually_nonneg _ <| by
          rcases (hxc.2 c).lt_or_eq with h | h
          · exact .inl h
          · exact .inr ⟨h.le, h2 c h.symm⟩
      filter_upwards [h3, h4] with t h5 h6 using mem_solid_iff.2 ⟨h5, h6⟩
    have hsum := v.sum_coord_apply_eq_one x
    -- some other vertex has a positive coordinate
    have hother : ∀ a, ∃ b, b ≠ a ∧ 0 < v.coord b x := by
      intro a
      by_contra hall
      push Not at hall
      have h0 : ∀ b, b ≠ a → v.coord b x = 0 := fun b hb => le_antisymm (hall b hb) (hxc.1 b)
      have hxa : x = v a := v.ext_elem fun c => by
        by_cases hca : c = a
        · subst hca
          rw [Finset.sum_eq_single c (fun b _ hb => h0 b hb) (by simp)] at hsum
          rw [hsum, v.coord_apply_eq]
        · rw [h0 c hca, v.coord_apply_ne hca]
      have := hxc.2 a
      rw [hxa] at this
      exact absurd (P.1 a) (not_lt.2 this)
    have hlin : ∀ (f : E3 →ᵃ[ℝ] ℝ) (p q : E3), f.linear (p - q) = f p - f q := fun f p q =>
      f.linearMap_vsub p q
    by_cases hcut : ∃ a, cut a x = 0
    · obtain ⟨a, ha⟩ := hcut
      obtain ⟨b, hba, hb⟩ := hother a
      have hd : ∃ d, d ≠ a ∧ d ≠ b ∧ 0 < v.coord d x := by
        by_contra hall
        push Not at hall
        exact hne a b hba.symm ((P.eq_corner_iff hba.symm).2
          ⟨fun c hca hcb => le_antisymm (hall c hca hcb) (hxc.1 c), ha⟩)
      obtain ⟨d, hda, hdb, hd⟩ := hd
      obtain ⟨h1, h2⟩ := (P.eq_corner_iff hba.symm).1 rfl
      obtain ⟨h3, h4⟩ := (P.eq_corner_iff hda.symm).1 rfl
      refine ⟨corner v cut a b - corner v cut a d, fun h => ?_, fun c hc => ?_, fun c hc => ?_⟩
      · have h5 := (P.coord_corner_pos hba.symm).2
        rw [sub_eq_zero.1 h, h3 b hba hdb.symm] at h5
        exact lt_irrefl _ h5
      · have hca : c ≠ a := by
          rintro rfl
          have h5 := affine_apply_eq_sum v (cut c) x
          rw [ha] at h5
          have h6 : 0 < ∑ e, v.coord e x * cut c (v e) := by
            refine Finset.sum_pos' (fun e _ => ?_) ⟨b, Finset.mem_univ _, mul_pos hb
              (P.vertex_pos hba.symm)⟩
            by_cases hec : e = c
            · subst hec; rw [hc, zero_mul]
            · exact mul_nonneg (hxc.1 e) (P.vertex_pos (Ne.symm hec)).le
          exact h6.ne h5
        have hcb : c ≠ b := by rintro rfl; exact hb.ne' hc
        have hcd : c ≠ d := by rintro rfl; exact hd.ne' hc
        rw [hlin, h1 c hca hcb, h3 c hca hcd, sub_zero]
      · have hca : c = a := by
          by_contra hca
          have := P.2 a c (Ne.symm hca) x hx.1.1 ha.le
          exact this.ne' hc
        subst hca
        rw [hlin, h2, h4, sub_zero]
    · push Not at hcut
      obtain ⟨b, -, hb⟩ := hother 0
      obtain ⟨d, hdb, hd⟩ := hother b
      refine ⟨v b - v d, fun h => ?_, fun c hc => ?_, fun c hc => absurd hc (hcut c)⟩
      · exact hdb (v.ind.injective (sub_eq_zero.1 h)).symm
      · have hcb : c ≠ b := by rintro rfl; exact hb.ne' hc
        have hcd : c ≠ d := by rintro rfl; exact hd.ne' hc
        rw [hlin, v.coord_apply_ne hcb, v.coord_apply_ne hcd, sub_zero]
  · rintro ⟨a, b, h, rfl⟩
    obtain ⟨h1, h2⟩ := (P.eq_corner_iff h).1 rfl
    refine mem_extremePoints_iff_left.2 ⟨P.corner_mem_solid h, fun y hy z hz hyz => ?_⟩
    have hs := fun c => isExtreme_of_nonneg (S := solid v cut) (v.coord c) fun x hx =>
      (mem_solid_iff.1 hx).1 c
    have hs' := isExtreme_of_nonneg (S := solid v cut) (cut a) fun x hx => (mem_solid_iff.1 hx).2 a
    exact (P.eq_corner_iff h).2 ⟨fun c hca hcb =>
      ((hs c).2 hy hz ⟨P.corner_mem_solid h, h1 c hca hcb⟩ hyz).2,
      (hs'.2 hy hz ⟨P.corner_mem_solid h, h2⟩ hyz).2⟩

/-- Different edges, or different ends of one edge, have different corners. -/
theorem corner_injective (P : IsCut v cut) {a b a' b' : Fin 4} (h : a ≠ b) (h' : a' ≠ b')
    (he : corner v cut a b = corner v cut a' b') : a = a' ∧ b = b' := by
  obtain ⟨h1, h2⟩ := (P.eq_corner_iff h').1 he
  have h3 : cut a (corner v cut a b) = 0 := ((P.eq_corner_iff h).1 rfl).2
  have haa : a = a' := by
    by_contra hne
    exact (P.2 a a' hne _ (P.corner_mem_solid h).1 h3.le).ne' h2
  subst haa
  refine ⟨rfl, ?_⟩
  by_contra hne
  exact (P.coord_corner_pos h).2.ne' (h1 b h.symm hne)

/-- The number of points in a set of corners. -/
theorem ncard_eq_card (P : IsCut v cut) {S : Set E3} (F : Finset (Fin 4 × Fin 4))
    (hF : ∀ p ∈ F, p.1 ≠ p.2) (hS : ∀ x, x ∈ S ↔ ∃ p ∈ F, x = corner v cut p.1 p.2) :
    S.ncard = F.card := by
  have h : S = (fun p : Fin 4 × Fin 4 => corner v cut p.1 p.2) '' F := by
    ext x
    simp only [hS, mem_image, Finset.mem_coe, eq_comm]
  rw [h, InjOn.ncard_image, ncard_coe_finset]
  intro p hp q hq hpq
  exact Prod.ext_iff.2 (P.corner_injective (hF p hp) (hF q hq) hpq)

/-- The set of the corners with some of the pairs of vertices is finite. -/
theorem finite_corners (Q : Fin 4 → Fin 4 → Prop) :
    {x | ∃ a b, Q a b ∧ x = corner v cut a b}.Finite :=
  (finite_range fun p : Fin 4 × Fin 4 => corner v cut p.1 p.2).subset <| by
    rintro _ ⟨a, b, -, rfl⟩
    exact ⟨(a, b), rfl⟩

/-- What is left of the tetrahedron is convex. -/
theorem convex_solid : Convex ℝ (solid v cut) := by
  intro x hx y hy s t hs ht hst
  rw [mem_solid_iff] at hx hy ⊢
  have key : ∀ f : E3 →ᵃ[ℝ] ℝ, 0 ≤ f x → 0 ≤ f y → 0 ≤ f (s • x + t • y) := fun f h h' => by
    rw [Convex.combo_affine_apply hst]
    exact add_nonneg (mul_nonneg hs h) (mul_nonneg ht h')
  exact ⟨fun b => key _ (hx.1 b) (hy.1 b), fun a => key _ (hx.2 a) (hy.2 a)⟩

/-- What is left of the tetrahedron is compact. -/
theorem isCompact_solid : IsCompact (solid v cut) := by
  have h : solid v cut = convexHull ℝ (range v) ∩ ⋂ a, {x | 0 ≤ cut a x} := by
    ext x
    simp [solid]
  rw [h]
  exact ((finite_range v).isCompact_convexHull ℝ).inter_right <| isClosed_iInter fun a =>
    isClosed_le continuous_const (cut a).continuous_of_finiteDimensional

/-- A face of what is left of the tetrahedron, on which an affine function that is nowhere negative
vanishes, is the convex hull of its corners. -/
theorem face_eq_convexHull (P : IsCut v cut) {f : E3 →ᵃ[ℝ] ℝ} (hf : ∀ x ∈ solid v cut, 0 ≤ f x) :
    {x | x ∈ solid v cut ∧ f x = 0} =
      convexHull ℝ {x | ∃ a b, (a ≠ b ∧ f (corner v cut a b) = 0) ∧ x = corner v cut a b} := by
  have hcomp : IsCompact {x | x ∈ solid v cut ∧ f x = 0} :=
    isCompact_solid.inter_right (isClosed_eq f.continuous_of_finiteDimensional continuous_const)
  have hconv : Convex ℝ {x | x ∈ solid v cut ∧ f x = 0} := fun x hx y hy s t hs ht hst =>
    ⟨convex_solid hx.1 hy.1 hs ht hst, by
      rw [Convex.combo_affine_apply hst, hx.2, hy.2, smul_zero, smul_zero, add_zero]⟩
  have hext : {x | x ∈ solid v cut ∧ f x = 0}.extremePoints ℝ =
      {x | ∃ a b, (a ≠ b ∧ f (corner v cut a b) = 0) ∧ x = corner v cut a b} := by
    rw [(isExtreme_of_nonneg f hf).extremePoints_eq]
    ext x
    rw [mem_inter_iff, P.mem_extremePoints_iff]
    constructor
    · rintro ⟨hx, a, b, h, rfl⟩
      exact ⟨a, b, ⟨h, hx.2⟩, rfl⟩
    · rintro ⟨a, b, ⟨h, h'⟩, rfl⟩
      exact ⟨⟨P.corner_mem_solid h, h'⟩, a, b, h, rfl⟩
  rw [← closure_convexHull_extremePoints hcomp hconv, hext,
    ((finite_corners _).isClosed_convexHull ℝ).closure_eq]

/-- What is left of the tetrahedron is the convex hull of its corners. -/
theorem solid_eq_convexHull (P : IsCut v cut) :
    solid v cut = convexHull ℝ {x | ∃ a b, a ≠ b ∧ x = corner v cut a b} := by
  simpa using P.face_eq_convexHull (f := AffineMap.const ℝ E3 0) (by simp)

/-- The triangle in the place of a vertex is the convex hull of the corners near it. -/
theorem triangle_eq_convexHull (P : IsCut v cut) (a : Fin 4) :
    {x | x ∈ solid v cut ∧ cut a x = 0} =
      convexHull ℝ {x | ∃ b, a ≠ b ∧ x = corner v cut a b} := by
  rw [P.face_eq_convexHull fun x hx => (mem_solid_iff.1 hx).2 a]
  congr 1
  ext x
  constructor
  · rintro ⟨c, b, ⟨h, h'⟩, rfl⟩
    by_cases hca : c = a
    · subst hca
      exact ⟨b, h, rfl⟩
    · have h2 := ((P.eq_corner_iff h).1 rfl).2
      exact absurd h' (P.2 c a hca _ (P.corner_mem_solid h).1 h2.le).ne'
  · rintro ⟨b, h, rfl⟩
    exact ⟨a, b, ⟨h, ((P.eq_corner_iff h).1 rfl).2⟩, rfl⟩

/-- The inner points of what is left of the tetrahedron. -/
theorem interior_solid (P : IsCut v cut) :
    interior (solid v cut) = {x | (∀ b, 0 < v.coord b x) ∧ ∀ a, 0 < cut a x} := by
  refine subset_antisymm (fun x hx => ?_) (interior_maximal (fun x hx => ?_) ?_)
  · have hxs := mem_solid_iff.1 (interior_subset hx)
    -- in every direction one stays in the solid for a while
    have hmove : ∀ w : E3, ∃ t : ℝ, 0 < t ∧ x + t • w ∈ solid v cut := by
      intro w
      have hc : Continuous fun t : ℝ => x + t • w := by fun_prop
      have h0 := hc.tendsto 0
      simp only [zero_smul, add_zero] at h0
      have h1 := h0.eventually (mem_interior_iff_mem_nhds.1 hx)
      obtain ⟨t, ht, ht'⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      exact ⟨t, ht', ht⟩
    have key : ∀ f : E3 →ᵃ[ℝ] ℝ, (∀ y ∈ solid v cut, 0 ≤ f y) → (∃ y, f y < 0) → 0 < f x := by
      rintro f hf ⟨y, hy⟩
      refine (hf x (interior_subset hx)).lt_of_ne fun h => ?_
      obtain ⟨t, ht, hxt⟩ := hmove (y - x)
      have h1 := hf _ hxt
      have h2 : f.linear (y - x) = f y - f x := f.linearMap_vsub y x
      rw [affine_apply_add_smul, h2, ← h, zero_add, sub_zero] at h1
      exact absurd h1 (not_le.2 (mul_neg_of_pos_of_neg ht hy))
    refine ⟨fun b => key _ (fun y hy => (mem_solid_iff.1 hy).1 b) ?_,
      fun a => key _ (fun y hy => (mem_solid_iff.1 hy).2 a) ⟨v a, P.1 a⟩⟩
    obtain ⟨c, hc⟩ := exists_ne b
    refine ⟨AffineMap.lineMap (v b) (v c) (2 : ℝ), ?_⟩
    rw [AffineMap.apply_lineMap, v.coord_apply_eq, v.coord_apply_ne hc.symm,
      AffineMap.lineMap_apply_ring']
    norm_num
  · exact mem_solid_iff.2 ⟨fun b => (hx.1 b).le, fun a => (hx.2 a).le⟩
  · simp only [ofPred_and, ofPred_forall]
    exact (isOpen_iInter_of_finite fun b => isOpen_lt continuous_const
      (v.coord b).continuous_of_finiteDimensional).inter
      (isOpen_iInter_of_finite fun a => isOpen_lt continuous_const
        (cut a).continuous_of_finiteDimensional)

/-- What is left of the tetrahedron has inner points. -/
theorem interior_solid_nonempty (P : IsCut v cut) : (interior (solid v cut)).Nonempty := by
  have h1 : ∀ {a b : Fin 4}, a ≠ b → ∀ c, 0 ≤ v.coord c (corner v cut a b) := fun h =>
    (mem_solid_iff.1 (P.corner_mem_solid h)).1
  have h2 : ∀ {a b : Fin 4}, a ≠ b → ∀ c, c ≠ a → 0 < cut c (corner v cut a b) := fun h c hc =>
    P.2 _ c hc.symm _ (P.corner_mem_solid h).1 ((P.eq_corner_iff h).1 rfl).2.le
  have h3 : ∀ {a b : Fin 4}, a ≠ b → cut a (corner v cut a b) = 0 := fun h =>
    ((P.eq_corner_iff h).1 rfl).2
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  refine ⟨midpoint ℝ (corner v cut 0 1) (corner v cut 2 3), ?_⟩
  have hmid : ∀ f : E3 →ᵃ[ℝ] ℝ, f (midpoint ℝ (corner v cut 0 1) (corner v cut 2 3)) =
      (f (corner v cut 0 1) + f (corner v cut 2 3)) / 2 := fun f => by
    rw [f.map_midpoint, midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]
    ring
  rw [P.interior_solid]
  refine ⟨fun c => ?_, fun c => ?_⟩
  · rw [hmid]
    have h4 := h1 h01 c
    have h5 := h1 h23 c
    have h6 := P.coord_corner_pos h01
    have h7 := P.coord_corner_pos h23
    fin_cases c
    · exact div_pos (add_pos_of_pos_of_nonneg h6.1 h5) two_pos
    · exact div_pos (add_pos_of_pos_of_nonneg h6.2 h5) two_pos
    · exact div_pos (add_pos_of_nonneg_of_pos h4 h7.1) two_pos
    · exact div_pos (add_pos_of_nonneg_of_pos h4 h7.2) two_pos
  · rw [hmid]
    fin_cases c
    · exact div_pos (add_pos_of_nonneg_of_pos (h3 h01).ge (h2 h23 0 (by decide))) two_pos
    · exact div_pos (add_pos (h2 h01 1 (by decide)) (h2 h23 1 (by decide))) two_pos
    · exact div_pos (add_pos_of_pos_of_nonneg (h2 h01 2 (by decide)) (h3 h23).ge) two_pos
    · exact div_pos (add_pos (h2 h01 3 (by decide)) (h2 h23 3 (by decide))) two_pos

/-- The surface of what is left of the tetrahedron consists of the four hexagons that are left of
its faces and of the four triangles in the place of its vertices. -/
theorem frontier_solid (P : IsCut v cut) :
    frontier (solid v cut) =
      (⋃ a, {x | x ∈ solid v cut ∧ v.coord a x = 0}) ∪
        ⋃ a, {x | x ∈ solid v cut ∧ cut a x = 0} := by
  rw [frontier, isCompact_solid.isClosed.closure_eq, P.interior_solid]
  ext x
  simp only [mem_sdiff, mem_ofPred_eq, not_and_or, not_forall, not_lt, mem_union, mem_iUnion]
  constructor
  · rintro ⟨hx, ⟨b, hb⟩ | ⟨a, ha⟩⟩
    · exact .inl ⟨b, hx, le_antisymm hb ((mem_solid_iff.1 hx).1 b)⟩
    · exact .inr ⟨a, hx, le_antisymm ha ((mem_solid_iff.1 hx).2 a)⟩
  · rintro (⟨b, hx, hb⟩ | ⟨a, hx, ha⟩)
    · exact ⟨hx, .inl ⟨b, hb.le⟩⟩
    · exact ⟨hx, .inr ⟨a, ha.le⟩⟩

end IsCut

/-! ### Planes through given points of the edges -/

/-- The affine function with given values at the vertices. -/
noncomputable def affineOf (v : AffineBasis (Fin 4) ℝ E3) (w : Fin 4 → ℝ) : E3 →ᵃ[ℝ] ℝ :=
  (∑ b, w b • (LinearMap.proj b : (Fin 4 → ℝ) →ₗ[ℝ] ℝ)).toAffineMap.comp v.coords

/-- The affine function with given values at the vertices has these values. -/
theorem affineOf_vertex (w : Fin 4 → ℝ) (a : Fin 4) : affineOf v w (v a) = w a := by
  simp [affineOf, AffineBasis.coords_apply, AffineBasis.coord_apply]

/-- The affine function that is `-1` at the vertex `a` and vanishes, for each other vertex `b`, at
the point of the edge from `a` to `b` that lies at the part `t a b` of the edge. -/
noncomputable def planeThrough (v : AffineBasis (Fin 4) ℝ E3) (t : Fin 4 → Fin 4 → ℝ)
    (a : Fin 4) : E3 →ᵃ[ℝ] ℝ :=
  affineOf v fun b => if b = a then -1 else (t a b)⁻¹ - 1

/-- Planes that meet each edge in two points, in the right order, cut off disjoint corners. -/
theorem isCut_planeThrough {t : Fin 4 → Fin 4 → ℝ}
    (ht : ∀ a b, a ≠ b → 0 < t a b ∧ t a b + t b a < 1) : IsCut v (planeThrough v t) := by
  have hself : ∀ a, planeThrough v t a (v a) = -1 := fun a => by
    rw [planeThrough, affineOf_vertex, if_pos rfl]
  have hne : ∀ a b, b ≠ a → planeThrough v t a (v b) = (t a b)⁻¹ - 1 := fun a b h => by
    rw [planeThrough, affineOf_vertex, if_neg h]
  have hpos : ∀ a b, b ≠ a → 0 < planeThrough v t a (v b) := fun a b h => by
    rw [hne a b h, sub_pos]
    exact (one_lt_inv₀ (ht a b h.symm).1).2 (by linarith [(ht a b h.symm).2, (ht b a h).1])
  refine ⟨fun a => by rw [hself]; norm_num, fun a b hab x hx hxa => ?_⟩
  rw [v.convexHull_eq_nonneg_coord] at hx
  obtain ⟨h1, h2⟩ := ht a b hab
  obtain ⟨h3, -⟩ := ht b a hab.symm
  -- a positive combination of the two affine functions is positive at every vertex
  have hv : ∀ c, 0 < t a b * planeThrough v t a (v c) + t b a * planeThrough v t b (v c) := by
    intro c
    by_cases hca : c = a
    · subst hca
      rw [hself, hne b c hab, mul_sub, mul_inv_cancel₀ h3.ne']
      linarith
    · by_cases hcb : c = b
      · subst hcb
        rw [hself, hne a c hca, mul_sub, mul_inv_cancel₀ h1.ne']
        linarith
      · exact add_pos (mul_pos h1 (hpos a c hca)) (mul_pos h3 (hpos b c hcb))
  have hsum : 0 < ∑ c, v.coord c x *
      (t a b * planeThrough v t a (v c) + t b a * planeThrough v t b (v c)) := by
    obtain ⟨c, hc⟩ : ∃ c, 0 < v.coord c x := by
      by_contra hall
      push Not at hall
      have h4 := v.sum_coord_apply_eq_one x
      have h5 : ∑ c, v.coord c x ≤ 0 := Finset.sum_nonpos fun c _ => hall c
      linarith
    exact Finset.sum_pos' (fun c _ => mul_nonneg (hx c) (hv c).le)
      ⟨c, Finset.mem_univ _, mul_pos hc (hv c)⟩
  have hval : ∑ c, v.coord c x *
      (t a b * planeThrough v t a (v c) + t b a * planeThrough v t b (v c)) =
      t a b * planeThrough v t a x + t b a * planeThrough v t b x := by
    rw [affine_apply_eq_sum v (planeThrough v t a) x, affine_apply_eq_sum v (planeThrough v t b) x,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [hval] at hsum
  have h6 : 0 < t b a * planeThrough v t b x := by
    linarith [mul_nonpos_of_nonneg_of_nonpos h1.le hxa]
  exact (mul_pos_iff_of_pos_left h3).1 h6

/-- The corners for the planes through given points of the edges are these points. -/
theorem corner_planeThrough {t : Fin 4 → Fin 4 → ℝ} {a b : Fin 4} (h : a ≠ b) (ht : 0 < t a b) :
    corner v (planeThrough v t) a b = AffineMap.lineMap (v a) (v b) (t a b) := by
  rw [corner, planeThrough, affineOf_vertex, affineOf_vertex, if_pos rfl, if_neg h.symm]
  congr 1
  have := ht.ne'
  field_simp
  ring

end ComparisonTheorems.IdealTriangulation.EuclideanSanity

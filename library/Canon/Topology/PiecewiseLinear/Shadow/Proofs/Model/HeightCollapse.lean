/-
Collapses of regions between heights, of boxes and of bands.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Polyhedra
import Canon.Lemmas.HandleCalculus.Collapse.Prism
import Canon.Lemmas.Topology.PiecewiseLinear.PolytopeCut
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.Chart
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Pieces

/-!
# Collapses of heights, boxes and bands

The collapse calculus in the form used for the cube model: on compact polyhedra, with piecewise
affine heights, and for subsets of `ℝ³` thickened in the fourth coordinate.

* `HandleCalculus.Shadow.collapse_heights`: a region between two piecewise affine heights.
* `HandleCalculus.Shadow.collapse_pieces`: pieces that collapse one by one.
* `HandleCalculus.Shadow.collapse_box_le`, `HandleCalculus.Shadow.collapse_box_ge`: boxes.
* `HandleCalculus.Shadow.band`: bands, and their collapses.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon
open Canon.GluingSpines

namespace HandleCalculus.Shadow

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A collapse of polyhedra starts and ends at compact polyhedra. -/
theorem isCompactPolyhedron_of_collapse {P Q : Set E} (h : PolyhedronCollapses P Q) :
    IsCompactPolyhedron P ∧ IsCompactPolyhedron Q := by
  obtain ⟨S, L, hS, rfl, rfl, hcol⟩ := h
  exact ⟨⟨S, hS, rfl⟩, L, finite_of_reflTransGen hcol hS, rfl⟩

/-- A compact polyhedron collapses onto itself. -/
theorem collapse_refl {P : Set E} (h : IsCompactPolyhedron P) : PolyhedronCollapses P P := by
  obtain ⟨T, hT, rfl⟩ := h
  exact polyhedronCollapses_refl T hT

/-- Gluing a compact polyhedron to a collapse. -/
theorem collapse_union {Q R Z : Set E} (h : PolyhedronCollapses Q R) (hZ : IsCompactPolyhedron Z)
    (hQZ : Q ∩ Z ⊆ R) : PolyhedronCollapses (Q ∪ Z) (R ∪ Z) := by
  obtain ⟨T, hT, rfl⟩ := hZ
  exact polyhedronCollapses_union h T hT hQZ

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The empty set is a compact polyhedron. -/
theorem isCompactPolyhedron_empty : IsCompactPolyhedron (∅ : Set E) :=
  ⟨⊥, by simp [faces_bot], space_bot⟩

/-- A finite union of compact polyhedra is one. -/
theorem isCompactPolyhedron_biUnion {ι : Type*} (s : Finset ι) {X : ι → Set E}
    (h : ∀ i ∈ s, IsCompactPolyhedron (X i)) : IsCompactPolyhedron (⋃ i ∈ s, X i) := by
  rw [show ⋃ i ∈ s, X i = ⋃ i : s, X i from by ext; simp]
  exact isCompactPolyhedron_iUnion fun i => h i i.2

/-- **Pieces.** If each piece collapses onto a part of `Z` which contains its intersections with
`Z` and with the other pieces, then `Z` with all pieces collapses onto `Z`. -/
theorem collapse_pieces {ι : Type*} (s : Finset ι) (P R : ι → Set E) {Z : Set E}
    (hZ : IsCompactPolyhedron Z) (hP : ∀ i ∈ s, PolyhedronCollapses (P i) (R i))
    (hR : ∀ i ∈ s, R i ⊆ Z) (hPZ : ∀ i ∈ s, P i ∩ Z ⊆ R i)
    (hPP : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i ∩ P j ⊆ R i) :
    PolyhedronCollapses (Z ∪ ⋃ i ∈ s, P i) Z := by
  have h := polyhedronCollapses_iUnion (ι := s) (P := fun i => P i) (Q := fun i => R i)
    (fun i => hP i i.2) hZ (fun i => hPZ i i.2) fun i j hij =>
      hPP i i.2 j j.2 fun e => hij (Subtype.ext e)
  rw [union_eq_left.2 (iUnion_subset fun i : s => hR i i.2)] at h
  rwa [show (⋃ i : s, P i) = ⋃ i ∈ s, P i from by ext; simp] at h

/-- **Regions between piecewise affine heights** over a compact polyhedron collapse onto their
bottom and the columns over a polyhedron in it. -/
theorem collapse_heights {X Y : Set E} (hX : IsCompactPolyhedron X) (hY : IsCompactPolyhedron Y)
    (hYX : Y ⊆ X) (d : E) {lo hi : E → ℝ} (hlo : IsPiecewiseAffineOn lo X)
    (hhi : IsPiecewiseAffineOn hi X) (hle : ∀ x ∈ X, lo x ≤ hi x)
    (hd : ∀ x ∈ X, ∀ x' ∈ X, ∀ t : ℝ, x + t • d = x' → t = 0) :
    PolyhedronCollapses {z | ∃ x ∈ X, ∃ t ∈ Icc (lo x) (hi x), z = x + t • d}
      {z | ∃ x ∈ X, ∃ t ∈ Icc (lo x) (hi x), (t = lo x ∨ x ∈ Y) ∧ z = x + t • d} := by
  classical
  obtain ⟨TY, hTY, rfl⟩ := hY
  obtain ⟨T, hT, rfl⟩ := hX
  obtain ⟨T₁, hT₁, hsub₁, haff₁⟩ := exists_subdivision_affineOn hT hlo
  obtain ⟨T₂, hT₂, hsub₂, haff₂⟩ :=
    exists_subdivision_affineOn hT₁ (hhi.mono hsub₁.space_eq.le)
  have hsp : T₂.space = T.space := hsub₂.space_eq.trans hsub₁.space_eq
  rw [← hsp] at hYX hle hd ⊢
  refine polyhedronCollapses_between T₂ TY hT₂ hTY hYX d lo hi (fun c hc => ?_)
    (fun c hc => ?_) hle hd
  · obtain ⟨t, ht, hct⟩ := hsub₂.exists_face c hc
    obtain ⟨f, hf⟩ := haff₁ t ht
    exact ⟨f, hf.mono (convexHull_min hct (convex_convexHull ℝ _))⟩
  · obtain ⟨f, hf⟩ := haff₂ c hc
    exact ⟨f, hf⟩

/-- A region between piecewise affine heights over a compact polyhedron is a compact
polyhedron. -/
theorem isCompactPolyhedron_heights {X : Set E} (hX : IsCompactPolyhedron X) (d : E)
    {lo hi : E → ℝ} (hlo : IsPiecewiseAffineOn lo X) (hhi : IsPiecewiseAffineOn hi X)
    (hle : ∀ x ∈ X, lo x ≤ hi x) (hd : ∀ x ∈ X, ∀ x' ∈ X, ∀ t : ℝ, x + t • d = x' → t = 0) :
    IsCompactPolyhedron {z | ∃ x ∈ X, ∃ t ∈ Icc (lo x) (hi x), z = x + t • d} :=
  (isCompactPolyhedron_of_collapse
    (collapse_heights hX isCompactPolyhedron_empty (empty_subset X) d hlo hhi hle hd)).1

end General

section Boxes

variable {n : ℕ} {lo hi : Fin n → ℝ} {i : Fin n} {v : ℝ}

/-- A point of a box moved along an axis. -/
theorem mem_Icc_update_iff {p : Fin n → ℝ} {s t : ℝ} :
    p ∈ Icc (update lo i s) (update hi i t) ↔
      (∀ k, k ≠ i → lo k ≤ p k ∧ p k ≤ hi k) ∧ s ≤ p i ∧ p i ≤ t := by
  simp only [mem_Icc, Pi.le_def, update_apply]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun k hk => ⟨by simpa [hk] using h1 k, by simpa [hk] using h2 k⟩,
      by simpa using h1 i, by simpa using h2 i⟩
  · rintro ⟨h, h1, h2⟩
    refine ⟨fun k => ?_, fun k => ?_⟩ <;> split_ifs with hk
    exacts [hk ▸ h1, (h k hk).1, hk ▸ h2, (h k hk).2]

/-- The box cut at a level collapses onto its two parts' union with the upper one removed. -/
theorem collapse_slab (hv : v ∈ Icc (lo i) (hi i)) {c : ℝ} (hc : c = 1 ∨ c = -1) :
    PolyhedronCollapses (Icc lo hi)
      {p ∈ Icc lo hi | c * p i ≤ c * v} := by
  classical
  set r : ℝ := max (c * hi i) (c * lo i) - c * v with hr
  have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hr0 : 0 ≤ r := by
    rcases hc with rfl | rfl <;> simp only [hr, one_mul, neg_mul, sub_nonneg]
    · exact hv.2.trans (le_max_left _ _)
    · exact (neg_le_neg hv.1).trans (le_max_right _ _)
  have hd : ∀ x ∈ Icc (update lo i v) (update hi i v), ∀ x' ∈ Icc (update lo i v) (update hi i v),
      ∀ t : ℝ, x + t • (Pi.single i c : Fin n → ℝ) = x' → t = 0 := by
    intro x hx x' hx' t e
    have e' := congrFun e i
    rw [mem_Icc_update_iff] at hx hx'
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul] at e'
    rw [le_antisymm hx.2.2 hx.2.1, le_antisymm hx'.2.2 hx'.2.1] at e'
    have : t * c = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right fun h => by simp [h] at hcc
  obtain ⟨TX, hTX, hTXsp⟩ := isCompactPolyhedron_Icc (update lo i v) (update hi i v)
  have h := collapse_heights ⟨TX, hTX, hTXsp⟩ isCompactPolyhedron_empty (empty_subset _)
    (Pi.single i c : Fin n → ℝ) (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousAffineMap.const ℝ (Fin n → ℝ) (0 : ℝ)) _)
    (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ (Fin n → ℝ) r) _)
    (fun _ _ => hr0) hd
  simp only [ContinuousAffineMap.coe_const, Function.const_apply, mem_empty_iff_false,
    or_false] at h
  have hlow : {p ∈ Icc lo hi | c * p i ≤ c * v} =
      Icc (update lo i (if c = 1 then lo i else v)) (update hi i (if c = 1 then v else hi i)) := by
    ext p
    rw [mem_ofPred_eq, mem_Icc_update_iff]
    rcases hc with rfl | rfl
    · simp only [if_true, one_mul]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨fun k _ => ⟨h1 k, h2 k⟩, h1 i, h3⟩, fun ⟨h, h1, h2⟩ =>
        ⟨⟨fun k => if hk : k = i then hk ▸ h1 else (h k hk).1,
          fun k => if hk : k = i then hk ▸ h2.trans hv.2 else (h k hk).2⟩, h2⟩⟩
    · simp only [show ((-1 : ℝ) = 1) = False by norm_num, if_false, neg_mul, one_mul,
        neg_le_neg_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨fun k _ => ⟨h1 k, h2 k⟩, h3, h2 i⟩, fun ⟨h, h1, h2⟩ =>
        ⟨⟨fun k => if hk : k = i then hk ▸ hv.1.trans h1 else (h k hk).1,
          fun k => if hk : k = i then hk ▸ h2 else (h k hk).2⟩, h1⟩⟩
  have hother : ∀ p : Fin n → ℝ, ∀ k, k ≠ i → ∀ t : ℝ,
      (p + t • (Pi.single i c : Fin n → ℝ)) k = p k := fun p k hk t => by simp [hk]
  have hslab : ∀ z, (∃ x ∈ Icc (update lo i v) (update hi i v), ∃ t ∈ Icc 0 r,
      z = x + t • (Pi.single i c : Fin n → ℝ)) →
      z ∈ Icc lo hi ∧ c * v ≤ c * z i := by
    rintro z ⟨x, hx, t, ht, rfl⟩
    rw [mem_Icc_update_iff] at hx
    have hxi : x i = v := le_antisymm hx.2.2 hx.2.1
    have hzi : (x + t • (Pi.single i c : Fin n → ℝ)) i = v + t * c := by simp [hxi]
    have hb : lo i ≤ v + t * c ∧ v + t * c ≤ hi i := by
      rcases hc with rfl | rfl <;>
        constructor <;>
        rcases max_choice (1 * hi i) (1 * lo i) with e | e <;>
        rcases max_choice (-1 * hi i) (-1 * lo i) with e' | e' <;>
        simp only [hr, e, e'] at ht <;> linarith [ht.1, ht.2, hv.1, hv.2]
    refine ⟨⟨fun k => ?_, fun k => ?_⟩, ?_⟩
    · by_cases hk : k = i
      · subst hk; rw [hzi]; exact hb.1
      · rw [hother x k hk]; exact (hx.1 k hk).1
    · by_cases hk : k = i
      · subst hk; rw [hzi]; exact hb.2
      · rw [hother x k hk]; exact (hx.1 k hk).2
    · rw [hzi, mul_add, mul_left_comm, hcc, mul_one]
      linarith [ht.1]
  have h' := collapse_union h (hlow ▸ isCompactPolyhedron_Icc _ _ :
    IsCompactPolyhedron {p ∈ Icc lo hi | c * p i ≤ c * v}) fun z ⟨hz, hz'⟩ => by
      obtain ⟨x, hx, t, ht, rfl⟩ := hz
      refine ⟨x, hx, t, ht, ?_, rfl⟩
      have h1 := hz'.2
      rw [mem_Icc_update_iff] at hx
      have hzi : (x + t • (Pi.single i c : Fin n → ℝ)) i = v + t * c := by
        simp [le_antisymm hx.2.2 hx.2.1]
      rw [hzi, mul_add, mul_left_comm, hcc, mul_one] at h1
      linarith [ht.1]
  have e1 : {z | ∃ x ∈ Icc (update lo i v) (update hi i v), ∃ t ∈ Icc 0 r,
      z = x + t • (Pi.single i c : Fin n → ℝ)} ∪ {p ∈ Icc lo hi | c * p i ≤ c * v} = Icc lo hi := by
    ext p
    refine ⟨fun hp => hp.elim (fun h => (hslab p h).1) fun h => h.1, fun hp => ?_⟩
    rcases le_total (c * p i) (c * v) with hle | hle
    · exact Or.inr ⟨hp, hle⟩
    refine Or.inl ⟨update p i v, ?_, c * p i - c * v, ⟨by linarith, ?_⟩, ?_⟩
    · rw [mem_Icc_update_iff]
      exact ⟨fun k hk => by simpa [hk] using And.intro (hp.1 k) (hp.2 k), by simp, by simp⟩
    · rcases hc with rfl | rfl <;> simp [hr, hp.1 i, hp.2 i]
    · funext k
      by_cases hk : k = i
      · subst hk
        simp only [Pi.add_apply, update_self, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
        linear_combination (v - p k) * hcc
      · rw [hother _ k hk, update_of_ne hk]
  rw [e1, union_eq_right.2 ?_] at h'
  · exact h'
  · rintro z ⟨x, hx, t, ht, rfl, rfl⟩
    have hz := (hslab _ ⟨x, hx, 0, ht, rfl⟩).1
    refine ⟨hz, le_of_eq ?_⟩
    rw [mem_Icc_update_iff] at hx
    simp [le_antisymm hx.2.2 hx.2.1]

/-- A box collapses onto the part below a level in one coordinate. -/
theorem collapse_box_le (hv : v ∈ Icc (lo i) (hi i)) :
    PolyhedronCollapses (Icc lo hi) {p ∈ Icc lo hi | p i ≤ v} := by
  simpa using collapse_slab hv (c := 1) (Or.inl rfl)

/-- A box collapses onto the part above a level in one coordinate. -/
theorem collapse_box_ge (hv : v ∈ Icc (lo i) (hi i)) :
    PolyhedronCollapses (Icc lo hi) {p ∈ Icc lo hi | v ≤ p i} := by
  simpa using collapse_slab hv (c := -1) (Or.inr rfl)

end Boxes

/-- The points of `ℝ⁴` over `Z` with last coordinate between `s` and `t`. -/
def band (Z : Set (Fin 3 → ℝ)) (s t : ℝ) : Set (Fin 4 → ℝ) :=
  {y | Fin.init y ∈ Z ∧ y 3 ∈ Icc s t}

/-- The fourth unit vector. -/
def axis : Fin 4 → ℝ := Pi.single 3 1

/-- Moving along the last axis keeps the first three coordinates. -/
theorem init_add_axis (y : Fin 4 → ℝ) (t : ℝ) :
    (Fin.init (y + t • axis) : Fin 3 → ℝ) = Fin.init y ∧ (y + t • axis) 3 = y 3 + t := by
  refine ⟨?_, by simp [axis]⟩
  ext k
  fin_cases k <;> simp [axis, Fin.init]

/-- Bands as prisms on the flat copy of their base. -/
theorem band_eq_heights (Z : Set (Fin 3 → ℝ)) (s t : ℝ) :
    band Z s t = {z | ∃ x ∈ flat Z, ∃ u ∈ Icc s t, z = x + u • axis} := by
  ext y
  constructor
  · rintro ⟨hy, ht⟩
    obtain ⟨h1, h2⟩ := init_add_axis y (-(y 3))
    refine ⟨y + (-(y 3)) • axis, ⟨by rw [h2, add_neg_cancel], h1.symm ▸ hy⟩, y 3, ht, ?_⟩
    module
  · rintro ⟨x, ⟨hx3, hx⟩, u, hu, rfl⟩
    obtain ⟨h1, h2⟩ := init_add_axis x u
    exact ⟨h1.symm ▸ hx, by rwa [h2, hx3, zero_add]⟩

/-- The flat copy is the image under the hyperplane map. -/
theorem image_hyperplane (Z : Set (Fin 3 → ℝ)) : hyperplane '' Z = flat Z := by
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [hyperplane_apply]
    refine ⟨by simp, ?_⟩
    have : ![q 0, q 1, q 2] = q := by ext i; fin_cases i <;> rfl
    simpa [this] using hq
  · rintro ⟨h3, hy⟩
    refine ⟨Fin.init y, hy, ?_⟩
    rw [hyperplane_apply]
    ext i
    fin_cases i <;> simp [h3]

/-- The hyperplane map embeds a compact polyhedron. -/
theorem isPLEmbeddingOn_hyperplane {Z : Set (Fin 3 → ℝ)} (hZ : IsCompactPolyhedron Z) :
    IsPLEmbeddingOn Z hyperplane :=
  isPLEmbeddingOn_of_injOn hZ ((isPiecewiseAffineOn_continuousAffineMap
    (ContinuousAffineMap.mk hyperplane hyperplane.continuous_of_finiteDimensional) Z).congr
      fun _ _ => rfl) injective_hyperplane.injOn

/-- The flat copy of a compact polyhedron is one. -/
theorem isCompactPolyhedron_flat {Z : Set (Fin 3 → ℝ)} (hZ : IsCompactPolyhedron Z) :
    IsCompactPolyhedron (flat Z) :=
  (isCompactPolyhedron_of_collapse (image_hyperplane Z ▸
    polyhedronCollapses_image (isPLEmbeddingOn_hyperplane hZ) subset_rfl (collapse_refl hZ))).1

/-- Flat points moved along the last axis stay flat only when not moved. -/
theorem eq_zero_of_add_axis {Z : Set (Fin 3 → ℝ)} :
    ∀ x ∈ flat Z, ∀ x' ∈ flat Z, ∀ t : ℝ, x + t • axis = x' → t = 0 := by
  rintro x ⟨hx, -⟩ _ ⟨hx', -⟩ t rfl
  rwa [(init_add_axis x t).2, hx, zero_add] at hx'

/-- A band on a compact polyhedron is a compact polyhedron. -/
theorem isCompactPolyhedron_band {Z : Set (Fin 3 → ℝ)} (hZ : IsCompactPolyhedron Z) {s t : ℝ}
    (hst : s ≤ t) : IsCompactPolyhedron (band Z s t) :=
  band_eq_heights Z s t ▸ isCompactPolyhedron_heights (isCompactPolyhedron_flat hZ) axis
    (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ _ s) _)
    (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ _ t) _)
    (fun _ _ => hst) eq_zero_of_add_axis

/-- The ends of bands are translates of the flat copy of their base. -/
theorem image_add_axis (Z : Set (Fin 3 → ℝ)) (u : ℝ) :
    (· + u • axis) '' flat Z = band Z u u := by
  rw [band_eq_heights]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, u, left_mem_Icc.2 le_rfl, rfl⟩
  · rintro ⟨x, hx, u', hu', rfl⟩
    exact ⟨x, hx, by rw [le_antisymm hu'.2 hu'.1]⟩

/-- A band collapses onto its lower end and the band on a polyhedron in its base. -/
theorem collapse_band_bot {Z Y : Set (Fin 3 → ℝ)} (hZ : IsCompactPolyhedron Z)
    (hY : IsCompactPolyhedron Y) (hYZ : Y ⊆ Z) {s t : ℝ} (hst : s ≤ t) :
    PolyhedronCollapses (band Z s t) (band Z s s ∪ band Y s t) := by
  obtain ⟨TZ, hTZ, hZsp⟩ := isCompactPolyhedron_flat hZ
  obtain ⟨TY, hTY, hYsp⟩ := isCompactPolyhedron_flat hY
  have h := polyhedronCollapses_prism TZ TY hTZ hTY
    (by rw [hZsp, hYsp]; exact fun y hy => ⟨hy.1, hYZ hy.2⟩) axis hst
    (hZsp.symm ▸ eq_zero_of_add_axis)
  rw [hZsp, hYsp] at h
  rw [image_add_axis] at h
  simpa only [prism, ← band_eq_heights] using h

/-- A band collapses onto its upper end and the band on a polyhedron in its base. -/
theorem collapse_band_top {Z Y : Set (Fin 3 → ℝ)} (hZ : IsCompactPolyhedron Z)
    (hY : IsCompactPolyhedron Y) (hYZ : Y ⊆ Z) {s t : ℝ} (hst : s ≤ t) :
    PolyhedronCollapses (band Z s t) (band Z t t ∪ band Y s t) := by
  obtain ⟨TZ, hTZ, hZsp⟩ := isCompactPolyhedron_flat hZ
  obtain ⟨TY, hTY, hYsp⟩ := isCompactPolyhedron_flat hY
  have h := polyhedronCollapses_prism TZ TY hTZ hTY
    (by rw [hZsp, hYsp]; exact fun y hy => ⟨hy.1, hYZ hy.2⟩) (-axis) (neg_le_neg hst)
    fun x hx x' hx' u e => neg_eq_zero.1
      (eq_zero_of_add_axis x (hZsp ▸ hx) x' (hZsp ▸ hx') (-u) (by rw [← e]; module))
  rw [hZsp, hYsp] at h
  have hprism : ∀ W : Set (Fin 3 → ℝ), ∀ a b : ℝ,
      prism (flat W) (-axis) (-b) (-a) = band W a b := fun W a b => by
    rw [band_eq_heights]
    ext y
    constructor <;> rintro ⟨x, hx, u, hu, rfl⟩
    · exact ⟨x, hx, -u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by module⟩
    · exact ⟨x, hx, -u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by module⟩
  rw [hprism, hprism] at h
  simpa only [smul_neg, neg_smul, neg_neg, image_add_axis] using h

/-- If `A` collapses onto `K`, a band on `A` collapses onto its ends and the band on `K`. -/
theorem collapse_band_ends {A K : Set (Fin 3 → ℝ)} (h : PolyhedronCollapses A K) {s t : ℝ}
    (hst : s ≤ t) :
    PolyhedronCollapses (band A s t) (band A s s ∪ band A t t ∪ band K s t) := by
  have h' := polyhedronCollapses_image
    (isPLEmbeddingOn_hyperplane (isCompactPolyhedron_of_collapse h).1) subset_rfl h
  rw [image_hyperplane, image_hyperplane] at h'
  have h'' := polyhedronCollapses_prism_ends h' axis
    (LinearMap.proj 3 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ).toAffineMap (fun y hy => hy.1)
    (by simp [axis]) hst
  rw [image_add_axis, image_add_axis] at h''
  simpa only [prism, ← band_eq_heights] using h''

end HandleCalculus.Shadow

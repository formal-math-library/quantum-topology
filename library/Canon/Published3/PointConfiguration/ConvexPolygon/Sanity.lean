/-
Tests for the corners of convex polygons.
-/
import Canon.Published3.PointConfiguration.ConvexPolygon
import Canon.Published3.PointConfiguration.Flip
import Canon.Lemmas.Links3.Convex.AffineDependence
import Canon.Lemmas.Links3.Convex.PolygonArea

/-!
# Convex polygons: tests

* `isConvexPolygon_comp_iff`, `exists_plane`: injective affine maps carry convex polygons to convex
  polygons, and every convex polygon arises in this way from one in the coordinate plane.
* `isConvexPolygon_iff_area`: the points of a plane are the corners of a convex polygon in their
  cyclic order exactly when all triangles of them in increasing order have the same orientation.
* `notMem_convexHull`: every point is a corner.
* `isCircuit`: the diagonals `i k` and `j l` cross when `i < j < k < l`.
* `isConvexPolygon_parabola`, `isConvexPolygon_square`: examples.
* `not_isConvexPolygon_crossed`, `not_isConvexPolygon_midpoint`, `eq_three_of_affineIndependent`:
  the corners of a square in another order, points with one on a side, and the corners of a
  tetrahedron are no convex polygons.
-/

namespace Published3

namespace ConvexPolygonSanity

open PolygonArea AffineDependence PointConfiguration

section General

variable {n : ℕ} {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {v : Fin n → E}

/-- A convex polygon has at least three corners. -/
theorem three_le (h : IsConvexPolygon v) : 3 ≤ n := by
  rcases n with - | n
  · have h1 := h.finrank_vectorSpan
    rw [Set.range_eq_empty, vectorSpan_empty, finrank_bot] at h1
    omega
  · have h1 := finrank_vectorSpan_range_le ℝ v (Fintype.card_fin (n + 1))
    rw [h.finrank_vectorSpan] at h1
    omega

/-- **Affine maps**: an injective affine map carries convex polygons to convex polygons, and only
these. -/
theorem isConvexPolygon_comp_iff {φ : E →ᵃ[ℝ] F} (hφ : Function.Injective φ) :
    IsConvexPolygon (φ ∘ v) ↔ IsConvexPolygon v := by
  have hlin : Function.Injective φ.linear := φ.linear_injective_iff.mpr hφ
  have hrank : Module.finrank ℝ (vectorSpan ℝ (Set.range (φ ∘ v))) =
      Module.finrank ℝ (vectorSpan ℝ (Set.range v)) := by
    rw [Set.range_comp, ← AffineMap.map_vectorSpan]
    exact (Submodule.equivMapOfInjective _ hlin _).finrank_eq.symm
  obtain ⟨g, hg⟩ := φ.linear.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hlin)
  have hψ (x : E) : (g.toAffineMap + AffineMap.const ℝ F (-g (φ 0))) (φ x) = x := by
    have h1 := LinearMap.congr_fun hg x
    simp only [AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap, AffineMap.const_apply]
    rw [congrFun φ.decomp x, Pi.add_apply, map_add, add_neg_cancel_right]
    exact h1
  constructor
  · intro h
    refine ⟨hrank ▸ h.finrank_vectorSpan, fun i => ?_⟩
    obtain ⟨f, h1, h2, h3⟩ := h.exists_side i
    exact ⟨f.comp φ, h1, h2, h3⟩
  · intro h
    refine ⟨hrank.trans h.finrank_vectorSpan, fun i => ?_⟩
    obtain ⟨f, h1, h2, h3⟩ := h.exists_side i
    refine ⟨f.comp (g.toAffineMap + AffineMap.const ℝ F (-g (φ 0))), ?_, ?_, fun j hj hj' => ?_⟩
    · rw [Function.comp_apply, AffineMap.comp_apply, hψ, h1]
    · rw [Function.comp_apply, AffineMap.comp_apply, hψ, h2]
    · rw [Function.comp_apply, AffineMap.comp_apply, hψ]
      exact h3 j hj hj'

/-- **Every point is a corner**: it lies outside the convex hull of the other points. -/
theorem notMem_convexHull (h : IsConvexPolygon v) (i : Fin n) :
    v i ∉ convexHull ℝ (v '' {j | j ≠ i}) := by
  obtain ⟨f, h1, h1', h2⟩ := h.exists_side i
  obtain ⟨g, h3, h4, h5⟩ := h.exists_side ((finRotate n).symm i)
  rw [Equiv.apply_symm_apply] at h4 h5
  have hne : finRotate n i ≠ (finRotate n).symm i := by
    have hn := three_le h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [Ne, Equiv.eq_symm_apply, finRotate_apply, finRotate_apply, add_assoc, add_eq_left]
    intro h0
    have h6 := congrArg Fin.val h0
    simp only [Fin.val_add, Fin.val_one, Fin.val_zero] at h6
    rw [Nat.mod_eq_of_lt (by omega)] at h6
    omega
  intro hi
  have hpos : convexHull ℝ (v '' {j | j ≠ i}) ⊆ (f + g) ⁻¹' Set.Ioi 0 := by
    refine convexHull_min ?_ ((convex_Ioi 0).affine_preimage _)
    rintro _ ⟨j, hj, rfl⟩
    change 0 < f (v j) + g (v j)
    by_cases hji : j = finRotate n i
    · have h6 := h5 j (hji ▸ hne) hj
      rwa [hji, h1', zero_add, ← hji]
    · have h6 := h2 j hj hji
      by_cases hji' : j = (finRotate n).symm i
      · rwa [hji', h3, add_zero, ← hji']
      · exact add_pos h6 (h5 j hji' hj)
  have h6 : 0 < f (v i) + g (v i) := hpos hi
  rw [h1, h4, add_zero] at h6
  exact h6.false

/-- A convex polygon with affinely independent corners is a triangle. -/
theorem eq_three_of_affineIndependent (h : IsConvexPolygon v) (hv : AffineIndependent ℝ v) :
    n = 3 := by
  have h1 := three_le h
  have h2 := hv.finrank_vectorSpan (n := n - 1) (by rw [Fintype.card_fin]; omega)
  rw [h.finrank_vectorSpan] at h2
  omega

end General

section Plane

variable {n : ℕ} {q : Fin n → ℝ × ℝ}

/-- No three of the points lie on a line when all triangles of points in increasing order have one
orientation. -/
theorem area_ne_zero {ε : ℝ} (hε : ∀ i j k, i < j → j < k → 0 < ε * area (q i) (q j) (q k))
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : area (q i) (q j) (q k) ≠ 0 := by
  intro h0
  unfold area at hε h0
  rcases hij.lt_or_gt with h1 | h1 <;> rcases hik.lt_or_gt with h2 | h2 <;>
    rcases hjk.lt_or_gt with h3 | h3
  · exact (hε i j k h1 h3).ne' (by linear_combination ε * h0)
  · exact (hε i k j h2 h3).ne' (by linear_combination -ε * h0)
  · omega
  · exact (hε k i j h2 h1).ne' (by linear_combination ε * h0)
  · exact (hε j i k h1 h2).ne' (by linear_combination -ε * h0)
  · omega
  · exact (hε j k i h3 h2).ne' (by linear_combination ε * h0)
  · exact (hε k j i h3 h1).ne' (by linear_combination -ε * h0)

/-- Three points are affinely independent when all triangles of points in increasing order have one
orientation. -/
theorem affineIndependent_of_ncard {ε : ℝ}
    (hε : ∀ i j k, i < j → j < k → 0 < ε * area (q i) (q j) (q k)) {S : Set (Fin n)}
    (hS : S.ncard = 3) : AffineIndependent ℝ fun y : S => q y := by
  refine affineIndependent_of_affineMap fun y => ?_
  obtain ⟨a, b, hab, h⟩ : ∃ a b, a ≠ b ∧ S \ {(y : Fin n)} = {a, b} := by
    have h1 := Set.ncard_sdiff_singleton_add_one y.2
    exact Set.ncard_eq_two.mp (by omega)
  have ha : a ∈ S \ {(y : Fin n)} := h ▸ Or.inl rfl
  have hb : b ∈ S \ {(y : Fin n)} := h ▸ Or.inr rfl
  obtain ⟨f, hf⟩ := exists_affineMap_area (q a) (q b)
  refine ⟨f, hf _ ▸ area_ne_zero hε hab ha.2 hb.2, fun z hz => ?_⟩
  have h1 : (z : Fin n) ∈ S \ {(y : Fin n)} := ⟨z.2, fun h0 => hz (Subtype.ext h0)⟩
  rw [h] at h1
  rcases h1 with h1 | h1
  · rw [hf, h1]
    simp [area]
  · rw [hf, h1]
    simp [area]

/-- **Convex polygons of the plane**: at least three points are the corners of a convex polygon in
their cyclic order exactly when all triangles of them in increasing order have one orientation. -/
theorem isConvexPolygon_iff_area :
    IsConvexPolygon q ↔ 3 ≤ n ∧
      ∃ ε : ℝ, ∀ i j k, i < j → j < k → 0 < ε * area (q i) (q j) (q k) := by
  constructor
  · intro h
    refine ⟨three_le h, ?_⟩
    rcases orientation (three_le h) h.exists_side with h1 | h1
    · exact ⟨1, by simpa using h1⟩
    · exact ⟨-1, by simpa using h1⟩
  · rintro ⟨hn, ε, hε⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    refine ⟨le_antisymm ((Submodule.finrank_le _).trans_eq (by simp)) ?_, fun i => ?_⟩
    · have h1 : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Set (Fin (n + 3))).ncard = 3 :=
        Set.ncard_eq_three.mpr ⟨_, _, _, by simp, by simp, by simp, rfl⟩
      have h2 := (affineIndependent_of_ncard hε h1).finrank_vectorSpan (n := 2) (by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, h1])
      rw [← h2]
      exact Submodule.finrank_mono (vectorSpan_mono ℝ (Set.range_comp_subset_range _ q))
    · obtain ⟨f, hf⟩ := exists_affineMap_area (q i) (q (finRotate _ i))
      refine ⟨ε • f, ?_, ?_, fun j hj hj' => ?_⟩
      · simp [hf, area]
      · simp [hf, area]
      · change 0 < ε * f (q j)
        rw [hf]
        by_cases hi : i = Fin.last (n + 2)
        · rw [hi] at hj hj' ⊢
          rw [finRotate_last] at hj' ⊢
          rw [← area_rotate]
          exact hε 0 j _ (Fin.pos_of_ne_zero hj') (Fin.lt_last_iff_ne_last.mpr hj)
        · have h1 : (finRotate (n + 3) i : ℕ) = i + 1 := coe_finRotate_of_ne_last hi
          have h2 : i < finRotate _ i := Fin.lt_def.mpr (by omega)
          rcases lt_or_gt_of_ne hj with h3 | h3
          · rw [area_rotate]
            exact hε j i _ h3 h2
          · exact hε i _ j h2 (Fin.lt_def.mpr (by
              have h4 := Fin.lt_def.mp h3
              have h5 := Fin.val_ne_iff.mpr hj'
              omega))

/-- The diagonals `i k` and `j l` with `i < j < k < l` cross and are the parts of a circuit when all
triangles of points in increasing order have one orientation. -/
theorem isCircuit_of_area {ε : ℝ}
    (hε : ∀ i j k, i < j → j < k → 0 < ε * area (q i) (q j) (q k)) {i j k l : Fin n} (hij : i < j)
    (hjk : j < k) (hkl : k < l) : IsCircuit q {i, k} {j, l} := by
  have hdisj : Disjoint ({i, k} : Set (Fin n)) {j, l} := by
    simp only [Set.disjoint_insert_left, Set.disjoint_singleton_left, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    omega
  refine ⟨hdisj, ?_, fun x hx => affineIndependent_of_ncard hε ?_⟩
  · rw [Set.image_pair, Set.image_pair, convexHull_pair, convexHull_pair]
    have ha := hε j k l hjk hkl
    have hb := hε i k l (hij.trans hjk) hkl
    have hc := hε i j l hij (hjk.trans hkl)
    have hd := hε i j k hij hjk
    have hs : ε * area (q j) (q k) (q l) + ε * area (q i) (q j) (q l) =
        ε * area (q i) (q k) (q l) + ε * area (q i) (q j) (q k) := by
      unfold area
      ring
    have hac := add_pos ha hc
    refine ⟨_, ⟨ε * area (q j) (q k) (q l) /
        (ε * area (q j) (q k) (q l) + ε * area (q i) (q j) (q l)),
      ε * area (q i) (q j) (q l) / (ε * area (q j) (q k) (q l) + ε * area (q i) (q j) (q l)),
      by positivity, by positivity, by rw [← add_div, div_self hac.ne'], rfl⟩,
      ε * area (q i) (q k) (q l) / (ε * area (q i) (q k) (q l) + ε * area (q i) (q j) (q k)),
      ε * area (q i) (q j) (q k) / (ε * area (q i) (q k) (q l) + ε * area (q i) (q j) (q k)),
      by positivity, by positivity, by rw [← add_div, div_self (add_pos hb hd).ne'], ?_⟩
    rw [← hs]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp <;> unfold area <;> ring
  · have h1 := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    rw [Set.ncard_pair (hij.trans hjk).ne, Set.ncard_pair (hjk.trans hkl).ne] at h1
    have h2 := Set.ncard_sdiff_singleton_add_one hx
    omega

end Plane

section Space

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] {v : Fin n → E}

/-- Every convex polygon is the image of a convex polygon of the coordinate plane. -/
theorem exists_plane (h : IsConvexPolygon v) : ∃ (ψ : ℝ × ℝ →ᵃ[ℝ] E) (q : Fin n → ℝ × ℝ),
    Function.Injective ψ ∧ IsConvexPolygon q ∧ v = ψ ∘ q := by
  have hn := three_le h
  have : Module.Finite ℝ (vectorSpan ℝ (Set.range v)) :=
    Module.finite_of_finrank_pos (by rw [h.finrank_vectorSpan]; omega)
  let e : vectorSpan ℝ (Set.range v) ≃ₗ[ℝ] ℝ × ℝ :=
    LinearEquiv.ofFinrankEq _ _ (by rw [h.finrank_vectorSpan]; simp)
  let ψ : ℝ × ℝ →ᵃ[ℝ] E := ((Submodule.subtype _).comp e.symm.toLinearMap).toAffineMap +
    AffineMap.const ℝ _ (v ⟨0, by omega⟩)
  have hψ : Function.Injective ψ := fun a b hab =>
    e.symm.injective (Subtype.ext (add_right_cancel hab))
  have hv : v = ψ ∘ fun i => e ⟨v i - v ⟨0, by omega⟩,
      vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self _)⟩ := by
    funext i
    simp [ψ]
  exact ⟨ψ, _, hψ, (isConvexPolygon_comp_iff hψ).mp (hv ▸ h), hv⟩

/-- **The diagonals of a convex polygon**: the diagonal from `i` to `k` crosses the diagonal from
`j` to `l` when `i < j < k < l`, and these are the parts of a circuit. -/
theorem isCircuit (h : IsConvexPolygon v) {i j k l : Fin n} (hij : i < j) (hjk : j < k)
    (hkl : k < l) : IsCircuit v {i, k} {j, l} := by
  obtain ⟨ψ, q, hψ, hq, rfl⟩ := exists_plane h
  obtain ⟨-, ε, hε⟩ := isConvexPolygon_iff_area.mp hq
  have h1 := isCircuit_of_area hε hij hjk hkl
  refine ⟨h1.disjoint, ?_, fun x hx => (h1.affineIndependent x hx).map' ψ hψ⟩
  rw [Set.image_comp, Set.image_comp, ← AffineMap.image_convexHull, ← AffineMap.image_convexHull]
  exact h1.nonempty_inter.image ψ |>.mono (Set.image_inter_subset _ _ _)

end Space

section Examples

/-- **A polygon inscribed in a parabola.** -/
theorem isConvexPolygon_parabola {n : ℕ} (hn : 3 ≤ n) :
    IsConvexPolygon fun i : Fin n => ((i : ℝ), (i : ℝ) ^ 2) := by
  refine isConvexPolygon_iff_area.mpr ⟨hn, 1, fun i j k hij hjk => ?_⟩
  have h1 : (i : ℝ) < j := Nat.cast_lt.mpr hij
  have h2 : (j : ℝ) < k := Nat.cast_lt.mpr hjk
  have h3 : area ((i : ℝ), (i : ℝ) ^ 2) ((j : ℝ), (j : ℝ) ^ 2) ((k : ℝ), (k : ℝ) ^ 2) =
      (j - i) * (k - j) * (k - i) := by
    unfold area
    ring
  rw [one_mul, h3]
  exact mul_pos (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)) (sub_pos.mpr (h1.trans h2))

/-- The corners of a square, listed along its boundary. -/
theorem isConvexPolygon_square :
    IsConvexPolygon (![(0, 0), (1, 0), (1, 1), (0, 1)] : Fin 4 → ℝ × ℝ) := by
  refine isConvexPolygon_iff_area.mpr ⟨by omega, 1, fun i j k hij hjk => ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [area] at hij hjk ⊢

/-- The corners of a square in an order with crossing sides are no convex polygon. -/
theorem not_isConvexPolygon_crossed :
    ¬ IsConvexPolygon (![(0, 0), (1, 1), (1, 0), (0, 1)] : Fin 4 → ℝ × ℝ) := by
  intro h
  obtain ⟨-, ε, hε⟩ := isConvexPolygon_iff_area.mp h
  have h1 := hε 0 1 2 (by decide) (by decide)
  have h2 := hε 0 1 3 (by decide) (by decide)
  simp [area] at h1 h2
  linarith

/-- A point on a side is no corner. -/
theorem not_isConvexPolygon_midpoint :
    ¬ IsConvexPolygon (![(0, 0), (1, 0), (2, 0), (0, 1)] : Fin 4 → ℝ × ℝ) := by
  intro h
  obtain ⟨-, ε, hε⟩ := isConvexPolygon_iff_area.mp h
  have h1 := hε 0 1 2 (by decide) (by decide)
  simp [area] at h1

end Examples

end ConvexPolygonSanity

end Published3

import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.SlabComplement
import Canon.Other.Proofs.Lemmas.Manifold.Stellar.Linearize
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Circles

/-!
# The slabs of the triangles in the body near the tetrahedra

In the body near the triangles and tetrahedra each triangle carries a slab: the points of its two
tetrahedra that weigh at most `1/20` at the opposite vertex. Its slices are triangles, affine in
the weights, and the middle one has the circle of the triangle as its rim. Outside the open slabs
the body falls into one convex cell for each tetrahedron.

## Main definitions

* `sideTet s b`: the tetrahedron on a side of a triangle;
* `lowerSlab s`: the slab of a triangle;
* `lowerCell τ`: the cell of a tetrahedron.

## Main results

* `slabsInBody_lowerSlab`, `lowerSlab_image_rim`;
* `connectedComponentIn_lowerSlab`, `nonempty_homeomorph_lowerCell`;
* `slabFace_lowerSlab_mem`.
-/

noncomputable section

open Set Function Metric

namespace Canon.Kuperberg.TriangulationDiagram

open OrderedSimplicialComplex

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

/-! ### The two sides of a triangle -/

/-- The tetrahedron on a side of a triangle: on the side `true` the one inducing the sign `1`. -/
def sideTet (s : T.Simplex 2) (b : Bool) : T.Simplex 3 :=
  (coface T s (if b then 1 else -1)).1

/-- The vertex of the tetrahedron on a side opposite to the triangle. -/
def oppositeVertex (s : T.Simplex 2) (b : Bool) : V :=
  (sideTet s b).1 (coface T s (if b then 1 else -1)).2

theorem vertices_sideTet (s : T.Simplex 2) (b : Bool) :
    (sideTet s b).vertices = insert (oppositeVertex s b) s.vertices := by
  conv_rhs => arg 2; rw [← coface_face T s (if b then 1 else -1), Simplex.vertices_face]
  exact (Finset.insert_erase (Finset.mem_image_of_mem _ (Finset.mem_univ _))).symm

theorem oppositeVertex_notMem (s : T.Simplex 2) (b : Bool) : oppositeVertex s b ∉ s.vertices := by
  intro h
  conv at h => arg 1; rw [← coface_face T s (if b then 1 else -1), Simplex.vertices_face]
  exact (Finset.mem_erase.1 h).1 rfl

theorem oppositeVertex_true_ne_false (s : T.Simplex 2) : oppositeVertex s true ≠
    oppositeVertex s false :=
    fun h => by
  have ht : sideTet s true = sideTet s false := Simplex.eq_of_vertices_eq
    (by rw [vertices_sideTet, vertices_sideTet, h])
  have hk : (coface T s 1).2 = (coface T s (-1)).2 := (sideTet s false).injective (by
    have h' : (sideTet s true).1 (coface T s 1).2 = (sideTet s false).1 (coface T s (-1)).2 := h
    rwa [ht] at h')
  have h1 := inducedSign_coface T s 1
  rw [show coface T s 1 = coface T s (-1) from Prod.ext ht hk, inducedSign_coface] at h1
  exact absurd h1 (by decide)

/-- A vertex of the tetrahedron on a side is the opposite one or a vertex of the triangle. -/
theorem sideTet_apply_cases (s : T.Simplex 2) (b : Bool) (j : Fin 4) :
    (sideTet s b).1 j = oppositeVertex s b ∨ ∃ k, (sideTet s b).1 j = s.1 k := by
  have h : (sideTet s b).1 j ∈ insert (oppositeVertex s b) s.vertices :=
    vertices_sideTet s b ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  refine (Finset.mem_insert.1 h).imp id fun h => ?_
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
  exact ⟨k, hk.symm⟩

/-! ### Pairs of weights -/

theorem simplex_apply_mem {n : ℕ} (τ : T.Simplex n) (j : Fin (n + 1)) : τ.1 j ∈ τ.vertices :=
  Finset.mem_image_of_mem _ (Finset.mem_univ j)

theorem nonneg_and_sum_eq_one {x : V → ℝ}
    (hx : x ∈ geometricRealization T.toAbstractSimplicialComplex) :
    (∀ w, 0 ≤ x w) ∧ ∑ w, x w = 1 := by
  obtain ⟨s, -, h, -⟩ := mem_iUnion₂.1 hx
  exact h

theorem sum_simplex {n : ℕ} (τ : T.Simplex n) {x : V → ℝ}
    (hτ : ∀ w ∉ τ.vertices, x w = 0) : ∑ j, x (τ.1 j) = ∑ w, x w := by
  rw [← Finset.sum_subset (Finset.subset_univ τ.vertices) fun w _ hw => hτ w hw,
    Simplex.vertices, Finset.sum_image fun a _ b _ h => τ.injective h]

/-- The greatest sum of two weights of a point in a tetrahedron comes from two of its vertices. -/
theorem exists_pairMax_le (τ : T.Simplex 3) {x : V → ℝ} (h0 : ∀ w, 0 ≤ x w)
    (hτ : ∀ w ∉ τ.vertices, x w = 0) :
    ∃ j k, j ≠ k ∧ pairMax x ≤ x (τ.1 j) + x (τ.1 k) := by
  have : Nonempty V := ⟨τ.1 0⟩
  obtain ⟨⟨u, w⟩, he⟩ := exists_eq_ciSup_of_finite
    (f := fun p : V × V => if p.1 = p.2 then (0 : ℝ) else x p.1 + x p.2)
  have other : ∀ j : Fin 4, ∃ k, j ≠ k ∧ x (τ.1 j) ≤ x (τ.1 j) + x (τ.1 k) := fun j => by
    obtain ⟨k, hk⟩ := exists_ne j
    exact ⟨k, hk.symm, le_add_of_nonneg_right (h0 _)⟩
  rw [show pairMax x = if u = w then 0 else x u + x w from he.symm]
  split_ifs with huw
  · exact ⟨0, 1, by decide, add_nonneg (h0 _) (h0 _)⟩
  by_cases hu : u ∈ τ.vertices <;> by_cases hw : w ∈ τ.vertices
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hw
    exact ⟨j, k, fun e => huw (congrArg τ.1 e), le_rfl⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨k, hk, hle⟩ := other j
    exact ⟨j, k, hk, by rwa [hτ w hw, add_zero]⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨k, hk, hle⟩ := other j
    exact ⟨j, k, hk, by rwa [hτ u hu, zero_add]⟩
  · exact ⟨0, 1, by decide, by rw [hτ u hu, hτ w hw, add_zero]; exact add_nonneg (h0 _) (h0 _)⟩

/-- Every point of the body lies in a tetrahedron. -/
theorem exists_simplex_of_mem_lowerBody [Nontrivial V]
    {x : geometricRealization T.toAbstractSimplicialComplex} (hx : x ∈ lowerBody T) :
    ∃ τ : T.Simplex 3, ∀ w ∉ τ.vertices, x.1 w = 0 := by
  obtain ⟨h0, h1⟩ := nonneg_and_sum_eq_one x.2
  obtain ⟨v, -, hv⟩ : ∃ v ∈ Finset.univ, 0 < x.1 v :=
    Finset.exists_lt_of_sum_lt (by simp [h1])
  obtain ⟨w, hw⟩ := exists_ne v
  have hp : 0 < pairMax x.1 := by linarith [add_le_pairMax x.1 hw.symm, h0 w]
  obtain ⟨F, hF⟩ := exists_isSorted x.2 ⟨hp, lt_of_le_of_lt hx (by norm_num)⟩
  refine ⟨F.1, fun w hw => ?_⟩
  rw [hF.eq_place]
  exact place_apply_of_ne fun k hk => hw (hk ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))

/-! ### The points of a slab -/

/-- The weight at a vertex of the triangle in the slice at height `u`. -/
def triangleWeight (u : ℝ) (p : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  1 / 4 - |u| + p k * (1 / 4 + 2 * |u|)

/-- The height on a side. -/
def sideHeight (b : Bool) (u : ℝ) : ℝ := if b then max u 0 else max (-u) 0

/-- The point of the slab at height `u` with coordinates `p` in its slice. -/
def slabPoint (s : T.Simplex 2) (u : ℝ) (p : Fin 3 → ℝ) (w : V) : ℝ :=
  (∑ k, if s.1 k = w then triangleWeight u p k else 0) +
    ∑ b, if oppositeVertex s b = w then sideHeight b u else 0

variable (s : T.Simplex 2) (u : ℝ) (p : Fin 3 → ℝ)

theorem slabPoint_vertex (k : Fin 3) : slabPoint s u p (s.1 k) = triangleWeight u p k := by
  rw [slabPoint, Finset.sum_eq_single k (fun j _ hj => if_neg fun h => hj (s.injective h))
      (fun h => absurd (Finset.mem_univ k) h), if_pos rfl,
    Finset.sum_eq_zero fun b _ => if_neg fun h =>
      oppositeVertex_notMem s b (by rw [h]; exact simplex_apply_mem s k), add_zero]

theorem slabPoint_oppositeVertex (b : Bool) :
    slabPoint s u p (oppositeVertex s b) = sideHeight b u := by
  have hinj : ∀ c, oppositeVertex s c = oppositeVertex s b → c = b := by
    rintro (_ | _) h <;> cases b <;>
      first | rfl | exact absurd h (oppositeVertex_true_ne_false s) |
        exact absurd h.symm (oppositeVertex_true_ne_false s)
  rw [slabPoint, Finset.sum_eq_zero fun k _ => if_neg fun h =>
      oppositeVertex_notMem s b (by rw [← h]; exact simplex_apply_mem s k),
    Finset.sum_eq_single b (fun c _ hc => if_neg fun h => hc (hinj c h))
      (fun h => absurd (Finset.mem_univ b) h), if_pos rfl, zero_add]

theorem slabPoint_of_notMem {w : V} (hw : w ∉ s.vertices) (h : ∀ b, oppositeVertex s b ≠ w) :
    slabPoint s u p w = 0 := by
  rw [slabPoint, Finset.sum_eq_zero fun k _ => if_neg fun hk => hw (by
      rw [← hk]; exact simplex_apply_mem s k),
    Finset.sum_eq_zero fun b _ => if_neg (h b), add_zero]

variable {u p}

theorem triangleWeight_bounds (hu : |u| ≤ 1 / 20) (hp : p ∈ stdSimplex ℝ (Fin 3)) (k : Fin 3) :
    1 / 5 ≤ triangleWeight u p k ∧ triangleWeight u p k ≤ 1 / 2 + |u| := by
  have h1 : p k ≤ 1 := by
    rw [← hp.2]; exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ k)
  have h2 := hp.1 k
  have h3 := abs_nonneg u
  constructor <;> unfold triangleWeight <;> nlinarith

theorem sum_triangleWeight (hp : p ∈ stdSimplex ℝ (Fin 3)) :
    ∑ k, triangleWeight u p k = 1 - |u| := by
  have h := hp.2
  simp only [triangleWeight, Fin.sum_univ_three] at h ⊢
  linear_combination (1 / 4 + 2 * |u|) * h

/-- A side on which the slice lies. -/
theorem exists_sideHeight (u : ℝ) : ∃ b, sideHeight b u = |u| ∧ sideHeight (!b) u = 0 := by
  rcases le_total 0 u with h | h
  · exact ⟨true, by simp [sideHeight, h, abs_of_nonneg h], by simp [sideHeight, h]⟩
  · exact ⟨false, by simp [sideHeight, h, abs_of_nonpos h], by simp [sideHeight, h]⟩

/-- A point of a slab lies in the tetrahedron on one side, has weights `1/4 - |u|` or more at the
triangle and `|u|` at the opposite vertex. -/
theorem slabPoint_support : ∃ b, slabPoint s u p (oppositeVertex s b) = |u| ∧
    ∀ w ∉ (sideTet s b).vertices, slabPoint s u p w = 0 := by
  obtain ⟨b, hb, hb'⟩ := exists_sideHeight u
  refine ⟨b, (slabPoint_oppositeVertex s u p b).trans hb, fun w hw => ?_⟩
  rw [vertices_sideTet, Finset.mem_insert, not_or] at hw
  by_cases h : oppositeVertex s (!b) = w
  · rw [← h, slabPoint_oppositeVertex, hb']
  refine slabPoint_of_notMem s u p hw.2 fun c hc => ?_
  by_cases hcb : c = b
  · exact hw.1 (hc.symm.trans (congrArg _ hcb))
  · exact h ((Bool.eq_not.2 hcb) ▸ hc)

theorem slabPoint_mem (hu : |u| ≤ 1 / 20) (hp : p ∈ stdSimplex ℝ (Fin 3)) :
    slabPoint s u p ∈ geometricRealization T.toAbstractSimplicialComplex := by
  obtain ⟨b, -, hb⟩ := slabPoint_support s (u := u) (p := p)
  refine mem_iUnion₂.2 ⟨_, (sideTet s b).2.2, ⟨fun w => ?_, ?_⟩, hb⟩
  · refine add_nonneg (Finset.sum_nonneg fun k _ => ?_) (Finset.sum_nonneg fun c _ => ?_)
    · split_ifs
      exacts [by linarith [(triangleWeight_bounds hu hp k).1], le_rfl]
    · split_ifs
      · cases c <;> simp [sideHeight]
      · exact le_rfl
  · have e1 : ∑ w, (∑ k, if s.1 k = w then triangleWeight u p k else 0) = 1 - |u| := by
      rw [Finset.sum_comm]
      exact (Finset.sum_congr rfl fun k _ => by simp).trans (sum_triangleWeight hp)
    have e2 : ∑ w, (∑ c, if oppositeVertex s c = w then sideHeight c u else 0) =
        ∑ c, sideHeight c u := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => by simp
    simp only [slabPoint, Finset.sum_add_distrib]
    rw [e1, e2, Fintype.sum_bool]
    rcases le_total 0 u with h | h <;> simp [sideHeight, h, abs_of_nonneg, abs_of_nonpos]

/-- The greatest sum of two weights of a point of a slab is at most `3/4`, and `3/4` just when a
coordinate in the slice vanishes. -/
theorem pairMax_slabPoint (hu : |u| ≤ 1 / 20) (hp : p ∈ stdSimplex ℝ (Fin 3)) :
    pairMax (slabPoint s u p) ≤ 3 / 4 ∧
      (3 / 4 ≤ pairMax (slabPoint s u p) ↔ ∃ c, p c = 0) := by
  have hpos : 0 < 1 / 4 + 2 * |u| := by linarith [abs_nonneg u]
  have third : ∀ a a' : Fin 3, a ≠ a' → ∃ c,
      triangleWeight u p a + triangleWeight u p a' = 3 / 4 - p c * (1 / 4 + 2 * |u|) := by
    intro a a' h
    have h1 := hp.2
    simp only [Fin.sum_univ_three] at h1
    fin_cases a <;> fin_cases a' <;> simp at h <;>
      simp only [triangleWeight, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    all_goals first
      | exact ⟨2, by linear_combination (1 / 4 + 2 * |u|) * h1⟩
      | exact ⟨1, by linear_combination (1 / 4 + 2 * |u|) * h1⟩
      | exact ⟨0, by linear_combination (1 / 4 + 2 * |u|) * h1⟩
  obtain ⟨b, hb, hsupp⟩ := slabPoint_support s (u := u) (p := p)
  obtain ⟨j, k, hjk, hmax⟩ := exists_pairMax_le (sideTet s b)
    (nonneg_and_sum_eq_one (slabPoint_mem s hu hp)).1 hsupp
  have hle : pairMax (slabPoint s u p) < 3 / 4 ∨
      ∃ c, pairMax (slabPoint s u p) ≤ 3 / 4 - p c * (1 / 4 + 2 * |u|) := by
    rcases sideTet_apply_cases s b j with hj | ⟨a, hj⟩ <;>
      rcases sideTet_apply_cases s b k with hk | ⟨a', hk⟩ <;> rw [hj, hk] at hmax
    · exact absurd ((sideTet s b).injective (hj.trans hk.symm)) hjk
    · rw [hb, slabPoint_vertex] at hmax
      exact .inl (by linarith [(triangleWeight_bounds hu hp a').2])
    · rw [hb, slabPoint_vertex] at hmax
      exact .inl (by linarith [(triangleWeight_bounds hu hp a).2])
    · rw [slabPoint_vertex, slabPoint_vertex] at hmax
      obtain ⟨c, hc⟩ := third a a' fun e => hjk ((sideTet s b).injective
        (hj.trans ((congrArg s.1 e).trans hk.symm)))
      exact .inr ⟨c, hc ▸ hmax⟩
  refine ⟨?_, fun h => ?_, fun ⟨c, hc⟩ => ?_⟩
  · rcases hle with h | ⟨c, h⟩
    · exact h.le
    · nlinarith [hp.1 c]
  · rcases hle with h' | ⟨c, h'⟩
    · linarith
    · exact ⟨c, by nlinarith [hp.1 c]⟩
  · obtain ⟨a, a', ha, he⟩ : ∃ a a' : Fin 3, a ≠ a' ∧
        triangleWeight u p a + triangleWeight u p a' = 3 / 4 := by
      have h1 := hp.2
      simp only [Fin.sum_univ_three] at h1
      fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hc
      · exact ⟨1, 2, by decide, by
          unfold triangleWeight; linear_combination (1 / 4 + 2 * |u|) * (h1 - hc)⟩
      · exact ⟨0, 2, by decide, by
          unfold triangleWeight; linear_combination (1 / 4 + 2 * |u|) * (h1 - hc)⟩
      · exact ⟨0, 1, by decide, by
          unfold triangleWeight; linear_combination (1 / 4 + 2 * |u|) * (h1 - hc)⟩
    rw [← he, ← slabPoint_vertex s u p a, ← slabPoint_vertex s u p a']
    exact add_le_pairMax _ (s.injective.ne ha)

/-- The vertices of the triangle are the ones with weights above `1/20`. -/
theorem lt_slabPoint_iff (hu : |u| ≤ 1 / 20) (hp : p ∈ stdSimplex ℝ (Fin 3)) (w : V) :
    1 / 20 < slabPoint s u p w ↔ w ∈ s.vertices := by
  refine ⟨fun h => by_contra fun hw => ?_, fun hw => ?_⟩
  · obtain ⟨b, hb, hsupp⟩ := slabPoint_support s (u := u) (p := p)
    by_cases hm : w ∈ (sideTet s b).vertices
    · rw [vertices_sideTet, Finset.mem_insert, or_iff_left hw] at hm
      rw [hm, hb] at h
      linarith
    · rw [hsupp w hm] at h
      linarith
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hw
    rw [slabPoint_vertex]
    linarith [(triangleWeight_bounds hu hp k).1]

/-- A point of the body in the tetrahedron on a side, weighing at most `1/20` at the opposite
vertex, is a point of the slab. -/
theorem exists_slabPoint_eq {x : geometricRealization T.toAbstractSimplicialComplex}
    (hx : x ∈ lowerBody T) (b : Bool) (hb : ∀ w ∉ (sideTet s b).vertices, x.1 w = 0)
    (ho : x.1 (oppositeVertex s b) ≤ 1 / 20) :
    ∃ u p, |u| = x.1 (oppositeVertex s b) ∧ p ∈ stdSimplex ℝ (Fin 3) ∧ slabPoint s u p = x.1 := by
  obtain ⟨h0, h1⟩ := nonneg_and_sum_eq_one x.2
  set d := x.1 (oppositeVertex s b) with hd
  set u : ℝ := if b then d else -d with hu
  have hd0 : 0 ≤ d := h0 _
  have hab : |u| = d := by cases b <;> simp [hu, abs_of_nonneg hd0]
  have hside : sideHeight b u = d ∧ sideHeight (!b) u = 0 := by
    cases b <;> simp [hu, sideHeight, hd0]
  have hsum : d + ∑ k, x.1 (s.1 k) = 1 := by
    rw [← h1, ← Finset.sum_subset (Finset.subset_univ (sideTet s b).vertices)
      fun w _ hw => hb w hw, vertices_sideTet, Finset.sum_insert (oppositeVertex_notMem s b),
      Simplex.vertices, Finset.sum_image fun a _ c _ h => s.injective h]
  rw [Fin.sum_univ_three] at hsum
  have hge : ∀ k, 1 / 4 - d ≤ x.1 (s.1 k) := fun k => by
    have key : ∀ a a', a ≠ a' → x.1 (s.1 a) + x.1 (s.1 a') ≤ 3 / 4 := fun a a' h =>
      (add_le_pairMax x.1 (s.injective.ne h)).trans hx
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · linarith [key 1 2 (by decide)]
    · linarith [key 0 2 (by decide)]
    · linarith [key 0 1 (by decide)]
  have hpos : 0 < 1 / 4 + 2 * d := by linarith
  refine ⟨u, fun k => (x.1 (s.1 k) - (1 / 4 - d)) / (1 / 4 + 2 * d), hab,
    ⟨fun k => div_nonneg (sub_nonneg.2 (hge k)) hpos.le, ?_⟩, funext fun w => ?_⟩
  · rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne', Fin.sum_univ_three]
    linarith
  by_cases hw : w ∈ s.vertices
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hw
    rw [slabPoint_vertex, triangleWeight, hab, div_mul_cancel₀ _ hpos.ne']
    ring
  by_cases hwb : oppositeVertex s b = w
  · rw [← hwb, slabPoint_oppositeVertex, hside.1]
  rw [hb w (by simp [vertices_sideTet, hw, Ne.symm hwb])]
  by_cases hwc : oppositeVertex s (!b) = w
  · rw [← hwc, slabPoint_oppositeVertex, hside.2]
  exact slabPoint_of_notMem s u _ hw fun c hc => by
    by_cases hcb : c = b
    · exact hwb (hcb ▸ hc)
    · exact hwc ((Bool.eq_not.2 hcb) ▸ hc)

omit [DecidableEq V] [Fintype V] in
/-- The disc is the triangle, its rim the points with a coordinate zero. -/
theorem exists_discTriangle : ∃ φ : closedBall (0 : E2) 1 ≃ₜ stdSimplex ℝ (Fin 3),
    ∀ z : closedBall (0 : E2) 1, ‖(z : E2)‖ = 1 ↔ ∃ c, (φ z).1 c = 0 := by
  obtain ⟨φ, -⟩ := exists_homeomorph_closedBall_of_convex (n := 2) convex_cornerSimplex
    isClosed_cornerSimplex nonempty_interior_cornerSimplex isBounded_cornerSimplex
  refine ⟨(stdSimplexHomeomorphCorner.trans φ).symm, fun z => ?_⟩
  rw [← mem_manifoldBoundary_stdSimplex_iff, ← mem_manifoldBoundary_closedBall_iff]
  exact OpenPartialHomeomorph.mem_manifoldBoundary_iff
    (stdSimplexHomeomorphCorner.trans φ).symm.toOpenPartialHomeomorph (mem_univ _)

/-- The disc as a triangle. -/
def discTriangle : closedBall (0 : E2) 1 ≃ₜ stdSimplex ℝ (Fin 3) := exists_discTriangle.choose

theorem abs_div_twenty_le (t : Icc (-1 : ℝ) 1) : |(t : ℝ) / 20| ≤ 1 / 20 := by
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 20 by norm_num)]
  linarith [abs_le.2 t.2]

/-- The slab of a triangle. -/
def lowerSlab (s : T.Simplex 2) (w : closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1) :
    geometricRealization T.toAbstractSimplicialComplex :=
  ⟨slabPoint s ((w.2 : ℝ) / 20) (discTriangle w.1).1,
    slabPoint_mem s (abs_div_twenty_le w.2) (discTriangle w.1).2⟩

theorem lowerSlab_mem (w : closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1) :
    lowerSlab s w ∈ lowerBody T :=
  (pairMax_slabPoint s (abs_div_twenty_le w.2) (discTriangle w.1).2).1

theorem lowerSlab_mem_inter_iff (w : closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1) :
    lowerSlab s w ∈ lowerBody T ∩ upperBody T ↔ ‖(w.1 : E2)‖ = 1 := by
  rw [mem_inter_iff, and_iff_right (lowerSlab_mem s w), exists_discTriangle.choose_spec]
  exact (pairMax_slabPoint s (abs_div_twenty_le w.2) (discTriangle w.1).2).2

theorem continuous_lowerSlab : Continuous (lowerSlab s) := by
  refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
  have hu : Continuous fun w : closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1 => (w.2 : ℝ) / 20 := by
    fun_prop
  have hp : ∀ k, Continuous fun w : closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1 =>
      (discTriangle w.1).1 k := fun k =>
    (continuous_apply k).comp (continuous_subtype_val.comp
      (discTriangle.continuous.comp continuous_fst))
  refine (continuous_finsetSum _ fun k _ => ?_).add (continuous_finsetSum _ fun b _ => ?_)
  · split_ifs
    · exact (continuous_const.sub hu.abs).add
        ((hp k).mul (continuous_const.add (continuous_const.mul hu.abs)))
    · exact continuous_const
  · split_ifs
    · cases b
      exacts [hu.neg.max continuous_const, hu.max continuous_const]
    · exact continuous_const

theorem injective_lowerSlab : Injective (lowerSlab s) := fun a c h => by
  have h' : ∀ v, slabPoint s ((a.2 : ℝ) / 20) (discTriangle a.1).1 v =
      slabPoint s ((c.2 : ℝ) / 20) (discTriangle c.1).1 v := congrFun (congrArg Subtype.val h)
  have hu : (a.2 : ℝ) / 20 = (c.2 : ℝ) / 20 := by
    have h1 := h' (oppositeVertex s true)
    have h2 := h' (oppositeVertex s false)
    simp only [slabPoint_oppositeVertex, sideHeight, if_true, Bool.false_eq_true, if_false] at h1 h2
    linarith [max_zero_sub_eq_self ((a.2 : ℝ) / 20), max_zero_sub_eq_self ((c.2 : ℝ) / 20)]
  refine Prod.ext (discTriangle.injective (Subtype.ext (funext fun k => ?_)))
    (Subtype.ext (by linarith))
  have := h' (s.1 k)
  simp only [slabPoint_vertex, triangleWeight, hu] at this
  nlinarith [abs_nonneg ((c.2 : ℝ) / 20)]

theorem pairwise_disjoint_range_lowerSlab :
    Pairwise (Disjoint on fun s : T.Simplex 2 => range (lowerSlab s)) := by
  intro s s' hne
  rw [Function.onFun, Set.disjoint_left]
  rintro _ ⟨a, rfl⟩ ⟨c, hc⟩
  refine hne (Simplex.eq_of_vertices_eq (Finset.ext fun w => ?_))
  rw [← lt_slabPoint_iff s (abs_div_twenty_le a.2) (discTriangle a.1).2,
    ← lt_slabPoint_iff s' (abs_div_twenty_le c.2) (discTriangle c.1).2]
  exact iff_of_eq (congrArg (fun x : geometricRealization T.toAbstractSimplicialComplex =>
    1 / 20 < x.1 w) hc.symm)

theorem exists_lowerSlab_eq {x : geometricRealization T.toAbstractSimplicialComplex}
    (hx : x ∈ lowerBody T) (b : Bool) (hb : ∀ w ∉ (sideTet s b).vertices, x.1 w = 0)
    (ho : x.1 (oppositeVertex s b) ≤ 1 / 20) :
    ∃ w, lowerSlab s w = x ∧ |(w.2 : ℝ)| = 20 * x.1 (oppositeVertex s b) := by
  obtain ⟨u, p, hu, hp, he⟩ := exists_slabPoint_eq s hx b hb ho
  have h20 : |20 * u| ≤ 1 := by rw [abs_mul, hu, abs_of_pos (by norm_num)]; linarith
  refine ⟨(discTriangle.symm ⟨p, hp⟩, ⟨20 * u, abs_le.1 h20⟩), Subtype.ext ?_, ?_⟩
  · simpa [lowerSlab] using he
  · rw [← hu, abs_mul, abs_of_pos (show (0 : ℝ) < 20 by norm_num)]

/-! ### The cells of the tetrahedra -/

/-- The points of the body weighing at least `1/20` at each vertex of a tetrahedron. -/
def lowerCell (τ : T.Simplex 3) : Set (geometricRealization T.toAbstractSimplicialComplex) :=
  {x | x ∈ lowerBody T ∧ ∀ w ∈ τ.vertices, 1 / 20 ≤ x.1 w}

variable [Nontrivial V]

theorem eq_zero_of_mem_lowerCell {τ : T.Simplex 3}
    {x : geometricRealization T.toAbstractSimplicialComplex} (hx : x ∈ lowerCell τ) {w : V}
    (hw : w ∉ τ.vertices) : x.1 w = 0 := by
  obtain ⟨τ', hτ'⟩ := exists_simplex_of_mem_lowerBody hx.1
  have hsub : τ.vertices ⊆ τ'.vertices := fun v hv => by_contra fun hv' => by
    linarith [hx.2 v hv, hτ' v hv']
  exact hτ' w (Finset.eq_of_subset_of_card_le hsub
    (by rw [Simplex.card_vertices, Simplex.card_vertices]) ▸ hw)

theorem pairwise_disjoint_lowerCell : Pairwise (Disjoint on lowerCell (T := T)) := by
  intro τ τ' hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx hx'
  refine hne (Simplex.eq_of_vertices_eq (Finset.eq_of_subset_of_card_le (fun v hv =>
    by_contra fun hv' => ?_) (by rw [Simplex.card_vertices, Simplex.card_vertices])))
  linarith [hx.2 v hv, eq_zero_of_mem_lowerCell hx' hv']

omit [Nontrivial V] in
theorem isClosed_lowerCell (τ : T.Simplex 3) : IsClosed (lowerCell τ) := by
  have h : lowerCell τ = lowerBody T ∩ ⋂ w ∈ τ.vertices,
      {x : geometricRealization T.toAbstractSimplicialComplex | 1 / 20 ≤ x.1 w} := by
    ext x
    simp [lowerCell]
  rw [h]
  exact isClosed_lowerBody.inter (isClosed_biInter fun w _ =>
    isClosed_le continuous_const ((continuous_apply w).comp continuous_subtype_val))

/-- Each cell is a closed ball. -/
theorem nonempty_homeomorph_lowerCell (τ : T.Simplex 3) :
    Nonempty (lowerCell τ ≃ₜ closedBall (0 : E3) 1) := by
  set f : E3 → Fin 4 → ℝ := fun y => ![y 0, y 1, y 2, 1 - y 0 - y 1 - y 2]
  have hfc : ∀ k, Continuous fun y => f y k := fun k => by fin_cases k <;> simp [f] <;> fun_prop
  have hfs : ∀ y, ∑ k, f y k = 1 := fun y => by
    rw [Fin.sum_univ_four]
    show y 0 + y 1 + y 2 + (1 - y 0 - y 1 - y 2) = 1
    ring
  set C : Set E3 := {y | ∀ k, 1 / 20 ≤ f y k ∧ ∀ j, j ≠ k → f y j + f y k ≤ 3 / 4}
  have hclosed : IsClosed C := by
    simp only [C, Set.ofPred_forall, Set.ofPred_and]
    exact isClosed_iInter fun k => (isClosed_le continuous_const (hfc k)).inter
      (isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le ((hfc j).add (hfc k)) continuous_const)
  have hconv : Convex ℝ C := by
    intro y hy z hz a c ha hc hac k
    have hf : ∀ i, f (a • y + c • z) i = a * f y i + c * f z i := fun i => by
      fin_cases i <;> simp [f]
      linear_combination -hac
    refine ⟨?_, fun j hj => ?_⟩
    · rw [hf]
      nlinarith [mul_le_mul_of_nonneg_left (hy k).1 ha, mul_le_mul_of_nonneg_left (hz k).1 hc]
    · rw [hf, hf]
      nlinarith [mul_le_mul_of_nonneg_left ((hy k).2 j hj) ha,
        mul_le_mul_of_nonneg_left ((hz k).2 j hj) hc]
  have hne : (interior C).Nonempty := by
    have hsub : {y | ∀ k, 1 / 20 < f y k ∧ f y k < 3 / 8} ⊆ C := fun y hy k =>
      ⟨(hy k).1.le, fun j _ => by linarith [(hy j).2, (hy k).2]⟩
    refine ⟨WithLp.toLp 2 fun _ => 1 / 4, interior_maximal hsub ?_ fun k => ?_⟩
    · simp only [Set.ofPred_forall, Set.ofPred_and]
      exact isOpen_iInter_of_finite fun k => (isOpen_lt continuous_const (hfc k)).inter
        (isOpen_lt (hfc k) continuous_const)
    · fin_cases k <;> norm_num [f]
  have hbd : Bornology.IsBounded C := by
    refine isBounded_closedBall.subset (fun y hy => (mem_closedBall_zero_iff (r := 2)).2 ?_)
    have hb : ∀ k, 1 / 20 ≤ f y k ∧ f y k ≤ 1 := fun k => by
      refine ⟨(hy k).1, ?_⟩
      rw [← hfs y]
      exact Finset.single_le_sum (fun i _ => le_trans (by norm_num) (hy i).1) (Finset.mem_univ k)
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num), Fin.sum_univ_three]
    have h0 := hb 0
    have h1 := hb 1
    have h2 := hb 2
    simp [f] at h0 h1 h2
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith
  obtain ⟨φ, -⟩ := exists_homeomorph_closedBall_of_convex hconv hclosed hne hbd
  let F : Flag T := (τ, 1)
  have hv : ∀ k, vertexAt F k = τ.1 k := fun _ => rfl
  have hmem : ∀ y : C, place F (f y) ∈ geometricRealization T.toAbstractSimplicialComplex :=
    fun y => place_mem (fun k => le_trans (by norm_num) (y.2 k).1) (hfs y)
  have hcell : ∀ y : C, (⟨_, hmem y⟩ : geometricRealization T.toAbstractSimplicialComplex) ∈
      lowerCell τ := fun y => by
    refine ⟨?_, fun w hw => ?_⟩
    · obtain ⟨j, k, hjk, h⟩ := exists_pairMax_le τ (nonneg_and_sum_eq_one (hmem y)).1 fun w hw =>
        place_apply_of_ne fun k hk => hw (hk ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rw [← hv j, ← hv k, place_vertexAt, place_vertexAt] at h
      exact h.trans ((y.2 k).2 j hjk)
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hw
      show 1 / 20 ≤ place F (f y) (τ.1 k)
      rw [← hv k, place_vertexAt]
      exact (y.2 k).1
  let g : C → lowerCell τ := fun y => ⟨⟨_, hmem y⟩, hcell y⟩
  have hbij : Bijective g := by
    refine ⟨fun y z h => Subtype.ext (PiLp.ext fun i => ?_), fun x => ?_⟩
    · have h' : place F (f y) = place F (f z) := congrArg (fun a => a.1.1) h
      have hk := fun k => (place_vertexAt F (f y) k).symm.trans
        ((congrFun h' _).trans (place_vertexAt F (f z) k))
      fin_cases i
      exacts [hk 0, hk 1, hk 2]
    · obtain ⟨hlow, hge⟩ := x.2
      have hsum : ∑ j, x.1.1 (τ.1 j) = 1 :=
        (sum_simplex τ fun w hw => eq_zero_of_mem_lowerCell x.2 hw).trans
          (nonneg_and_sum_eq_one x.1.2).2
      rw [Fin.sum_univ_four] at hsum
      set y : E3 := !₂[x.1.1 (τ.1 0), x.1.1 (τ.1 1), x.1.1 (τ.1 2)]
      have hf : ∀ k, f y k = x.1.1 (τ.1 k) := fun k => by
        fin_cases k <;> simp [f, y]
        linarith
      have hy : y ∈ C := fun k => ⟨hf k ▸ hge _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        fun j hj => by
          rw [hf, hf]
          exact (add_le_pairMax _ (τ.injective.ne hj)).trans hlow⟩
      refine ⟨⟨y, hy⟩, Subtype.ext (Subtype.ext (funext fun w => ?_))⟩
      show place F (f y) w = x.1.1 w
      by_cases hw : w ∈ τ.vertices
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hw
        show place F (f y) (vertexAt F k) = x.1.1 (τ.1 k)
        rw [place_vertexAt, hf]
      · rw [eq_zero_of_mem_lowerCell x.2 hw,
          place_apply_of_ne fun k hk => hw (by rw [← hk]; exact simplex_apply_mem τ k)]
  have hg : Continuous g := Continuous.subtype_mk (Continuous.subtype_mk ((continuous_place F).comp
    ((continuous_pi hfc).comp continuous_subtype_val)) _) _
  have : CompactSpace C :=
    isCompact_iff_compactSpace.1 (Metric.isCompact_of_isClosed_isBounded hclosed hbd)
  exact ⟨(hg.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hbij)).symm.trans φ⟩

theorem isConnected_lowerCell (τ : T.Simplex 3) : IsConnected (lowerCell τ) := by
  obtain ⟨φ⟩ := nonempty_homeomorph_lowerCell τ
  have : ConnectedSpace (closedBall (0 : E3) 1) :=
    Subtype.connectedSpace ((convex_closedBall 0 1).isConnected ⟨0, by simp⟩)
  exact isConnected_iff_connectedSpace.2
    (φ.symm.surjective.connectedSpace φ.symm.continuous)

variable {m : ℕ} (no : Fin m ≃ T.Simplex 2)

/-- Outside the open slabs the body consists of the cells. -/
theorem slabComplement_lowerSlab :
    slabComplement (fun i => lowerSlab (no i)) (lowerBody T) = ⋃ τ, lowerCell τ := by
  ext x
  constructor
  · rintro ⟨hx, hnot⟩
    obtain ⟨τ, hτ⟩ := exists_simplex_of_mem_lowerBody hx
    refine mem_iUnion.2 ⟨τ, hx, fun w hw => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨b, hb⟩ : ∃ b : Bool, (if b then 1 else -1 : ℤˣ) = T.inducedSign (τ, i) := by
      rcases Int.units_eq_one_or (T.inducedSign (τ, i)) with h | h <;> rw [h]
      exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
    have hco : coface T (τ.face i) (if b then 1 else -1) = (τ, i) :=
      (eq_coface T (q := (τ, i)) rfl hb.symm).symm
    have hτb : sideTet (τ.face i) b = τ := congrArg Prod.fst hco
    have hob : oppositeVertex (τ.face i) b = τ.1 i := by
      simp only [oppositeVertex, hτb, congrArg Prod.snd hco]
    obtain ⟨w, hw, habs⟩ := exists_lowerSlab_eq (τ.face i) hx b
      (fun v hv => hτ v (hτb ▸ hv)) (hob ▸ hlt.le)
    refine hnot (mem_iUnion.2 ⟨no.symm (τ.face i), w, ?_, ?_⟩)
    · show |(w.2 : ℝ)| < 1
      rw [habs, hob]
      linarith
    · show lowerSlab (no (no.symm (τ.face i))) w = x
      rw [no.apply_symm_apply, hw]
  · intro hmem
    obtain ⟨τ, hx⟩ := mem_iUnion.1 hmem
    refine ⟨hx.1, fun hin => ?_⟩
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hin
    obtain ⟨b, hb, hsupp⟩ := slabPoint_support (no i) (u := (w.2 : ℝ) / 20)
      (p := (discTriangle w.1).1)
    have hsub : τ.vertices ⊆ (sideTet (no i) b).vertices := fun v hv => by_contra fun hv' => by
      have h1 := hx.2 v hv
      have h2 : (lowerSlab (no i) w).1 v = 0 := hsupp v hv'
      linarith
    have ho : oppositeVertex (no i) b ∈ τ.vertices := by
      rw [Finset.eq_of_subset_of_card_le hsub
          (by rw [Simplex.card_vertices, Simplex.card_vertices]),
        vertices_sideTet]
      exact Finset.mem_insert_self _ _
    have h1 := hx.2 _ ho
    have h2 : (lowerSlab (no i) w).1 (oppositeVertex (no i) b) = |(w.2 : ℝ) / 20| := hb
    rw [h2, abs_div, abs_of_pos (show (0 : ℝ) < 20 by norm_num)] at h1
    linarith [show |(w.2 : ℝ)| < 1 from hw]

/-- The components outside the open slabs are the cells. -/
theorem connectedComponentIn_lowerSlab {τ : T.Simplex 3}
    {x : geometricRealization T.toAbstractSimplicialComplex} (hx : x ∈ lowerCell τ) :
    connectedComponentIn (slabComplement (fun i => lowerSlab (no i)) (lowerBody T)) x =
      lowerCell τ := by
  rw [slabComplement_lowerSlab]
  refine subset_antisymm (fun y hy => ?_)
    ((isConnected_lowerCell τ).isPreconnected.subset_connectedComponentIn hx
      (subset_iUnion _ τ))
  by_contra hyτ
  obtain ⟨τ', hy'⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hy)
  obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
    (lowerCell τ) (⋃ σ : {σ // σ ≠ τ}, lowerCell σ.1) (isClosed_lowerCell τ)
    (isClosed_iUnion_of_finite fun σ => isClosed_lowerCell σ.1)
    (fun z hz => by
      obtain ⟨σ, hσ⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hz)
      rcases eq_or_ne σ τ with rfl | h
      exacts [Or.inl hσ, Or.inr (mem_iUnion.2 ⟨⟨σ, h⟩, hσ⟩)])
    ⟨x, mem_connectedComponentIn (mem_iUnion.2 ⟨τ, hx⟩), hx⟩
    ⟨y, hy, mem_iUnion.2 ⟨⟨τ', fun h => hyτ (h ▸ hy')⟩, hy'⟩⟩
  obtain ⟨σ, hσ⟩ := mem_iUnion.1 hz'
  exact Set.disjoint_left.1 (pairwise_disjoint_lowerCell σ.2) hσ hz

/-- All components outside the open slabs are closed balls. -/
theorem nonempty_homeomorph_component_lowerSlab :
    ∀ z ∈ slabComplement (fun i => lowerSlab (no i)) (lowerBody T),
      Nonempty (connectedComponentIn (slabComplement (fun i => lowerSlab (no i)) (lowerBody T)) z
        ≃ₜ closedBall (0 : E3) 1) := fun z hz => by
  rw [slabComplement_lowerSlab] at hz
  obtain ⟨τ, hτ⟩ := mem_iUnion.1 hz
  rw [connectedComponentIn_lowerSlab no hτ]
  exact nonempty_homeomorph_lowerCell τ

omit [Nontrivial V] in
/-- A face of a slab lies in the cell of the tetrahedron on its side. -/
theorem slabFace_lowerSlab_mem (i : Fin m) (b : Bool) (z : closedBall (0 : E2) 1) :
    slabFace (fun i => lowerSlab (no i)) (i, b) z ∈ lowerCell (sideTet (no i) b) := by
  refine ⟨lowerSlab_mem _ _, fun w hw => ?_⟩
  show 1 / 20 ≤ slabPoint (no i) ((faceLevel b : ℝ) / 20) (discTriangle z).1 w
  rw [vertices_sideTet, Finset.mem_insert] at hw
  rcases hw with rfl | hw
  · rw [slabPoint_oppositeVertex]
    cases b <;> norm_num [sideHeight, faceLevel]
  · exact ((lt_slabPoint_iff _ (abs_div_twenty_le (faceLevel b)) (discTriangle z).2 w).2 hw).le

omit [Nontrivial V] in
/-- The slabs of the triangles lie in the body. -/
theorem slabsInBody_lowerSlab (hM : IsTopologicalManifoldWithBoundary 3 (lowerBody T))
    (hb : Subtype.val '' manifoldBoundary 3 (lowerBody T) = lowerBody T ∩ upperBody T) :
    SlabsInBody (fun i => lowerSlab (no i)) (lowerBody T) (lowerBody T ∩ upperBody T) where
  isManifold := hM
  isCompact := by
    have : CompactSpace (geometricRealization T.toAbstractSimplicialComplex) :=
      isCompact_iff_compactSpace.1 (Stellar.isCompact_geometricRealization _)
    exact isClosed_lowerBody.isCompact
  boundary_eq := hb
  isEmbedding i :=
    ((continuous_lowerSlab (no i)).isClosedEmbedding (injective_lowerSlab (no i))).isEmbedding
  range_subset i := range_subset_iff.2 (lowerSlab_mem (no i))
  mem_iff i w := lowerSlab_mem_inter_iff (no i) w
  disjoint := fun i j h => pairwise_disjoint_range_lowerSlab (no.injective.ne h)

omit [Nontrivial V] in
/-- The rim in the middle of a slab is the circle of its triangle. -/
theorem lowerSlab_image_rim (s : T.Simplex 2) :
    lowerSlab s '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} =
      (fun x : Surface T => collar T (x, 0)) '' lowerCircle s := by
  ext y
  constructor
  · rintro ⟨w, ⟨h1, h0⟩, rfl⟩
    obtain ⟨hlo, hup⟩ := (lowerSlab_mem_inter_iff s w).2 h1
    refine ⟨⟨(lowerSlab s w).1, (lowerSlab s w).2, le_antisymm hlo hup⟩, fun v hv => ?_,
      Subtype.ext (collar_zero _)⟩
    show slabPoint s ((w.2 : ℝ) / 20) (discTriangle w.1).1 v = 0
    by_cases h : ∃ b, oppositeVertex s b = v
    · obtain ⟨b, rfl⟩ := h
      rw [slabPoint_oppositeVertex]
      cases b <;> simp [sideHeight, h0]
    · exact slabPoint_of_notMem s _ _ hv (not_exists.1 h)
  · rintro ⟨x, hx, rfl⟩
    set z := collar T (x, 0) with hz
    have hz' : z.1 = x.1 := collar_zero x
    have hlo : z ∈ lowerBody T := (collar_mem_lowerBody_iff _).2 le_rfl
    have ho : z.1 (oppositeVertex s true) = 0 := hz' ▸ hx _ (oppositeVertex_notMem s true)
    obtain ⟨w, hw, habs⟩ := exists_lowerSlab_eq s hlo true
      (fun v hv => hz' ▸ hx v fun h => hv (by simp [vertices_sideTet, h])) (by rw [ho]; norm_num)
    rw [ho, mul_zero, abs_eq_zero] at habs
    refine ⟨w, ⟨(lowerSlab_mem_inter_iff s w).1 ?_, habs⟩, hw⟩
    rw [hw]
    exact ⟨hlo, (collar_mem_upperBody_iff _).2 le_rfl⟩

end Canon.Kuperberg.TriangulationDiagram

end

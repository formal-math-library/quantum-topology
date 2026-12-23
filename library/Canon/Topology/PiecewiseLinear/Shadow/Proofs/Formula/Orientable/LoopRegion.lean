/-
The region bounded by a loop that winds once and crosses itself once.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Polyhedra
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.PlaneGeneric

/-!
# The region inside a loop

Seven points of the plane, near those of `loopVertex`, are joined by six segments.  The second and
the last cross, and with the three between them they bound a region that holds the rest of the
segments and a small square round the origin.  Along its border the region is on the left.

* `HandleCalculus.Shadow.loopRegion`: the region.
* `HandleCalculus.Shadow.IsLoopShape`: the finitely many inequalities that give the picture.
* `HandleCalculus.Shadow.IsLoopShape.exists_halfPlane`: the region on the border.
-/

noncomputable section

open Set Filter Topology
open Canon.Link (planeCross)
open Canon.GluingSpines
open Geometry.SimplicialComplex (IsCompactPolyhedron)

namespace HandleCalculus.Shadow

/-- The corners of the loop in space, with the two points at its feet. -/
def loopVertex : Fin 7 → Fin 3 → ℝ :=
  ![![0, 0, 1 / 10], ![2 / 5, -3 / 10, 1 / 5], ![2 / 5, 2 / 5, 3 / 10], ![-2 / 5, 2 / 5, 2 / 5],
    ![-2 / 5, -2 / 5, 1 / 2], ![4 / 5, -2 / 5, 3 / 5], ![-1 / 50, -1 / 25, 1 / 10]]

/-- The corners of the loop are distinct. -/
theorem loopVertex_injective : Function.Injective loopVertex := by
  intro i j h
  have h0 := congrFun h 0
  have h2 := congrFun h 2
  fin_cases i <;> fin_cases j <;> first | rfl | (simp [loopVertex] at h0 h2 <;> norm_num at *)

/-- Their projections. -/
def loopPoint (k : Fin 7) : ℝ × ℝ := (loopVertex k 0, loopVertex k 1)

/-- The table of the projections. -/
theorem loopPoint_eq : loopPoint 0 = (0, 0) ∧ loopPoint 1 = (2 / 5, -3 / 10) ∧
    loopPoint 2 = (2 / 5, 2 / 5) ∧ loopPoint 3 = (-2 / 5, 2 / 5) ∧
    loopPoint 4 = (-2 / 5, -2 / 5) ∧ loopPoint 5 = (4 / 5, -2 / 5) ∧
    loopPoint 6 = (-1 / 50, -1 / 25) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The segments that bound the region, by their first ends: the three between the crossing ones,
and these two. -/
def borderStart : Fin 5 → Fin 6 := ![2, 3, 4, 1, 5]

/-- The function that is positive on the left of the line from `a` to `b`. -/
def leftOf (a b : ℝ × ℝ) : ℝ × ℝ →ᴬ[ℝ] ℝ :=
  ((b.1 - a.1) • (ContinuousLinearMap.snd ℝ ℝ ℝ)).toContinuousAffineMap -
    ((b.2 - a.2) • (ContinuousLinearMap.fst ℝ ℝ ℝ)).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (ℝ × ℝ) ((b.2 - a.2) * a.1 - (b.1 - a.1) * a.2)

/-- It is the determinant. -/
theorem leftOf_apply (a b p : ℝ × ℝ) : leftOf a b p = planeCross (b - a) (p - a) := by
  simp [leftOf, planeCross]
  ring

/-- The left of a border segment. -/
def loopSide (c : Fin 7 → ℝ × ℝ) (j : Fin 5) : ℝ × ℝ →ᴬ[ℝ] ℝ :=
  leftOf (c (borderStart j).castSucc) (c (borderStart j).succ)

/-- The region inside the loop. -/
def loopRegion (c : Fin 7 → ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ loopSide c 0 p ∧ 0 ≤ loopSide c 1 p ∧ 0 ≤ loopSide c 2 p ∧
    (0 ≤ loopSide c 3 p ∨ 0 ≤ loopSide c 4 p)}

/-- The points make the picture of the loop. -/
structure IsLoopShape (c : Fin 7 → ℝ × ℝ) : Prop where
  /-- The corners of the small square are inside, left of the second segment. -/
  square : ∀ i j : Bool, ∀ k ∈ ({0, 1, 2, 3} : Finset (Fin 5)),
    0 < loopSide c k (if i then 1 / 20 else -1 / 20, if j then 1 / 20 else -1 / 20)
  /-- The feet are in the small square. -/
  foot : ∀ k ∈ ({0, 6} : Finset (Fin 7)), |(c k).1| < 1 / 20 ∧ |(c k).2| < 1 / 20
  /-- The first corner is inside the large square. -/
  first : |(c 1).1| < 9 / 10 ∧ |(c 1).2| < 9 / 10
  /-- The first corner is inside, left of the last segment. -/
  inner : ∀ k ∈ ({0, 1, 2, 4} : Finset (Fin 5)), 0 < loopSide c k (c 1)
  /-- The corners are left of the lines they are not on. -/
  corner : 0 < loopSide c 1 (c 2) ∧ 0 < loopSide c 2 (c 2) ∧ loopSide c 4 (c 2) < 0 ∧
    0 < loopSide c 2 (c 3) ∧ 0 < loopSide c 3 (c 3) ∧
    0 < loopSide c 0 (c 4) ∧ 0 < loopSide c 3 (c 4) ∧ 0 < loopSide c 4 (c 4) ∧
    0 < loopSide c 0 (c 5) ∧ 0 < loopSide c 1 (c 5) ∧ loopSide c 3 (c 5) < 0
  /-- Along the top the last side grows towards the left. -/
  slope : loopSide c 4 (c 2) < loopSide c 4 (c 3)
  /-- Four sides of a large square, the right one in two halves, are outside. -/
  outside : loopSide c 0 (-9 / 10, 9 / 10) < 0 ∧ loopSide c 0 (9 / 10, 9 / 10) < 0 ∧
    loopSide c 1 (-9 / 10, 9 / 10) < 0 ∧ loopSide c 1 (-9 / 10, -9 / 10) < 0 ∧
    loopSide c 2 (-9 / 10, -9 / 10) < 0 ∧ loopSide c 2 (9 / 10, -9 / 10) < 0 ∧
    loopSide c 3 (9 / 10, 9 / 10) < 0 ∧ loopSide c 3 (9 / 10, -9 / 10) < 0 ∧
    loopSide c 4 (9 / 10, 9 / 10) < 0 ∧ loopSide c 4 (9 / 10, -43 / 100) < 0 ∧
    loopSide c 2 (9 / 10, -43 / 100) < 0

/-- The value at a point on the way between two. -/
theorem apply_add_smul (ℓ : ℝ × ℝ →ᴬ[ℝ] ℝ) (a b : ℝ × ℝ) (t : ℝ) :
    ℓ (a + t • (b - a)) = (1 - t) * ℓ a + t * ℓ b := by
  have h := (ℓ : (ℝ × ℝ) →ᵃ[ℝ] ℝ).apply_lineMap a b t
  rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_ring, ContinuousAffineMap.coe_toAffineMap] at h
  rw [add_comm a]
  exact h

/-- The line of a segment contains it. -/
theorem leftOf_self (a b : ℝ × ℝ) (t : ℝ) : leftOf a b (a + t • (b - a)) = 0 := by
  simp [leftOf_apply, planeCross]
  ring

/-- The lines of the border. -/
theorem loopSide_eq (c : Fin 7 → ℝ × ℝ) :
    loopSide c 0 = leftOf (c 2) (c 3) ∧ loopSide c 1 = leftOf (c 3) (c 4) ∧
      loopSide c 2 = leftOf (c 4) (c 5) ∧ loopSide c 3 = leftOf (c 1) (c 2) ∧
      loopSide c 4 = leftOf (c 5) (c 6) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The picture persists under small motions. -/
theorem eventually_isLoopShape : ∀ᶠ c in 𝓝 loopPoint, IsLoopShape c := by
  have hc : ∀ (j : Fin 5) (f : (Fin 7 → ℝ × ℝ) → ℝ × ℝ), Continuous f →
      Continuous fun c => loopSide c j (f c) := fun j f hf => by
    simp only [loopSide, leftOf_apply, planeCross]
    fun_prop
  have hp : ∀ j f, Continuous f → 0 < loopSide loopPoint j (f loopPoint) →
      ∀ᶠ c in 𝓝 loopPoint, 0 < loopSide c j (f c) := fun j f hf h =>
    ((hc j f hf).tendsto loopPoint).eventually (lt_mem_nhds h)
  have hn : ∀ j f, Continuous f → loopSide loopPoint j (f loopPoint) < 0 →
      ∀ᶠ c in 𝓝 loopPoint, loopSide c j (f c) < 0 := fun j f hf h =>
    ((hc j f hf).tendsto loopPoint).eventually (gt_mem_nhds h)
  have hfix : ∀ j p, loopSide loopPoint j p < 0 → ∀ᶠ c in 𝓝 loopPoint, loopSide c j p < 0 :=
    fun j p => hn j (fun _ => p) continuous_const
  have hat : ∀ j k, 0 < loopSide loopPoint j (loopPoint k) →
      ∀ᶠ c in 𝓝 loopPoint, 0 < loopSide c j (c k) :=
    fun j k => hp j (fun c => c k) (continuous_apply k)
  have hat' : ∀ j k, loopSide loopPoint j (loopPoint k) < 0 →
      ∀ᶠ c in 𝓝 loopPoint, loopSide c j (c k) < 0 :=
    fun j k => hn j (fun c => c k) (continuous_apply k)
  have e1 : ∀ᶠ c in 𝓝 loopPoint, ∀ i j : Bool, ∀ k ∈ ({0, 1, 2, 3} : Finset (Fin 5)),
      0 < loopSide c k (if i then 1 / 20 else -1 / 20, if j then 1 / 20 else -1 / 20) :=
    eventually_all.2 fun i => eventually_all.2 fun j => (eventually_all_finset _).2 fun k hk =>
      hp _ (fun _ => _) continuous_const (by
        cases i <;> cases j <;> fin_cases hk <;>
          norm_num [loopSide_eq, loopPoint_eq, leftOf_apply, planeCross])
  have e2 : ∀ᶠ c in 𝓝 loopPoint, ∀ k ∈ ({0, 6} : Finset (Fin 7)),
      |(c k).1| < 1 / 20 ∧ |(c k).2| < 1 / 20 :=
    (eventually_all_finset _).2 fun k hk =>
      (((continuous_apply k).fst.abs.tendsto loopPoint).eventually (gt_mem_nhds (by
        fin_cases hk <;> norm_num [loopPoint_eq]))).and
      (((continuous_apply k).snd.abs.tendsto loopPoint).eventually (gt_mem_nhds (by
        fin_cases hk <;> norm_num [loopPoint_eq])))
  have e3 : ∀ᶠ c in 𝓝 loopPoint, ∀ k ∈ ({0, 1, 2, 4} : Finset (Fin 5)), 0 < loopSide c k (c 1) :=
    (eventually_all_finset _).2 fun k hk => hat k 1 (by
      fin_cases hk <;>
        norm_num [loopSide_eq, loopPoint_eq, leftOf_apply, planeCross])
  have e4 : ∀ᶠ c in 𝓝 loopPoint, |(c 1).1| < 9 / 10 ∧ |(c 1).2| < 9 / 10 :=
    (((continuous_apply (1 : Fin 7)).fst.abs.tendsto loopPoint).eventually (gt_mem_nhds (by
        norm_num [loopPoint_eq]))).and
      (((continuous_apply (1 : Fin 7)).snd.abs.tendsto loopPoint).eventually (gt_mem_nhds (by
        norm_num [loopPoint_eq])))
  have e5 : ∀ᶠ c in 𝓝 loopPoint, loopSide c 4 (c 2) < loopSide c 4 (c 3) :=
    ((hc 4 (fun c => c 2) (continuous_apply 2)).tendsto loopPoint).eventually_lt
      ((hc 4 (fun c => c 3) (continuous_apply 3)).tendsto loopPoint) (by
        norm_num [loopSide_eq, loopPoint_eq, leftOf_apply, planeCross])
  filter_upwards [e1, e2, e4, e3, e5,
    hat 1 2 (by norm_num [loopSide_eq, loopPoint_eq, leftOf_apply, planeCross]),
    hat 2 2 (by norm_num [loopSide_eq, loopPoint_eq, leftOf_apply, planeCross]),
    hat' 4 2 (by norm_num [loopSide_eq, loopPoint_eq, leftOf_apply, planeCross]),
    hat 2 3 (by norm_num [loopSide_eq, loopPoint_eq, leftOf_apply, planeCross]),
    hat 3 3 (by norm_num [loopSide_eq, loopPoint_eq, leftOf_apply, planeCross]),
    hat 0 4 (by norm_num [loopSide_eq, loopPoint_eq, leftOf_apply, planeCross]),
    hat 3 4 (by norm_num [loopSide_eq, loopPoint_eq, leftOf_apply, planeCross]),
    hat 4 4 (by norm_num [loopSide_eq, loopPoint_eq, leftOf_apply, planeCross]),
    hat 0 5 (by norm_num [loopSide_eq, loopPoint_eq, leftOf_apply, planeCross]),
    hat 1 5 (by norm_num [loopSide_eq, loopPoint_eq, leftOf_apply, planeCross]),
    hat' 3 5 (by norm_num [loopSide_eq, loopPoint_eq, leftOf_apply, planeCross]),
    hfix 0 (-9 / 10, 9 / 10) (by
      norm_num [loopSide_eq, loopPoint_eq, leftOf_apply, planeCross]),
    hfix 0 (9 / 10, 9 / 10) (by
      norm_num [loopSide_eq, loopPoint_eq, leftOf_apply, planeCross]),
    hfix 1 (-9 / 10, 9 / 10) (by
      norm_num [loopSide_eq, loopPoint_eq, leftOf_apply, planeCross]),
    hfix 1 (-9 / 10, -9 / 10) (by
      norm_num [loopSide_eq, loopPoint_eq, leftOf_apply, planeCross]),
    hfix 2 (-9 / 10, -9 / 10) (by
      norm_num [loopSide_eq, loopPoint_eq, leftOf_apply, planeCross]),
    hfix 2 (9 / 10, -9 / 10) (by
      norm_num [loopSide_eq, loopPoint_eq, leftOf_apply, planeCross]),
    hfix 3 (9 / 10, 9 / 10) (by
      norm_num [loopSide_eq, loopPoint_eq, leftOf_apply, planeCross]),
    hfix 3 (9 / 10, -9 / 10) (by
      norm_num [loopSide_eq, loopPoint_eq, leftOf_apply, planeCross]),
    hfix 4 (9 / 10, 9 / 10) (by
      norm_num [loopSide_eq, loopPoint_eq, leftOf_apply, planeCross]),
    hfix 4 (9 / 10, -43 / 100) (by
      norm_num [loopSide_eq, loopPoint_eq, leftOf_apply, planeCross]),
    hfix 2 (9 / 10, -43 / 100) (by
      norm_num [loopSide_eq, loopPoint_eq, leftOf_apply, planeCross])]
    with c a1 a2 a4 a3 a5 b1 b2 b3 b4 b5 b6 b7 b7' b8 b9 b10 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11
  exact ⟨a1, a2, a4, a3, ⟨b1, b2, b3, b4, b5, b6, b7, b7', b8, b9, b10⟩, a5,
    ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩⟩

/-- The region is closed. -/
theorem isClosed_loopRegion (c : Fin 7 → ℝ × ℝ) : IsClosed (loopRegion c) := by
  have h : ∀ j, IsClosed {p | 0 ≤ loopSide c j p} := fun j =>
    isClosed_le continuous_const (loopSide c j).continuous
  have : loopRegion c = {p | 0 ≤ loopSide c 0 p} ∩ ({p | 0 ≤ loopSide c 1 p} ∩
      ({p | 0 ≤ loopSide c 2 p} ∩ ({p | 0 ≤ loopSide c 3 p} ∪ {p | 0 ≤ loopSide c 4 p}))) := rfl
  rw [this]
  exact (h 0).inter ((h 1).inter ((h 2).inter ((h 3).union (h 4))))

/-- Where the sides are strict the region is a neighbourhood. -/
theorem mem_interior_loopRegion {c : Fin 7 → ℝ × ℝ} {p : ℝ × ℝ} (h0 : 0 < loopSide c 0 p)
    (h1 : 0 < loopSide c 1 p) (h2 : 0 < loopSide c 2 p)
    (h : 0 < loopSide c 3 p ∨ 0 < loopSide c 4 p) : p ∈ interior (loopRegion c) := by
  have hev : ∀ j, 0 < loopSide c j p → ∀ᶠ q in 𝓝 p, 0 < loopSide c j q := fun j hj =>
    (loopSide c j).continuous.continuousAt.eventually (lt_mem_nhds hj)
  refine mem_interior_iff_mem_nhds.2 ?_
  rcases h with h | h
  · filter_upwards [hev 0 h0, hev 1 h1, hev 2 h2, hev 3 h] with q a b d e
    exact ⟨a.le, b.le, d.le, Or.inl e.le⟩
  · filter_upwards [hev 0 h0, hev 1 h1, hev 2 h2, hev 4 h] with q a b d e
    exact ⟨a.le, b.le, d.le, Or.inr e.le⟩

/-- A side is strict on a square where it is strict at the corners. -/
theorem pos_on_square {ℓ : ℝ × ℝ →ᴬ[ℝ] ℝ}
    (h : ∀ i j : Bool, 0 < ℓ (if i then 1 / 20 else -1 / 20, if j then 1 / 20 else -1 / 20))
    {p : ℝ × ℝ} (hp : |p.1| ≤ 1 / 20 ∧ |p.2| ≤ 1 / 20) : 0 < ℓ p := by
  obtain ⟨a, b⟩ := p
  rw [abs_le, abs_le] at hp
  have e : ∀ x, ℓ (x, b) = (1 - (10 * b + 1 / 2)) * ℓ (x, -1 / 20) +
      (10 * b + 1 / 2) * ℓ (x, 1 / 20) := fun x => by
    rw [← apply_add_smul]
    congr 1
    ext <;> simp <;> ring
  have e' : ℓ (a, b) = (1 - (10 * a + 1 / 2)) * ℓ (-1 / 20, b) +
      (10 * a + 1 / 2) * ℓ (1 / 20, b) := by
    rw [← apply_add_smul]
    congr 1
    ext <;> simp <;> ring
  have pos : ∀ u v t : ℝ, 0 < u → 0 < v → 0 ≤ t → t ≤ 1 → 0 < (1 - t) * u + t * v :=
    fun u v t hu hv h0 h1 => by nlinarith [mul_nonneg h0 hv.le, mul_nonneg (sub_nonneg.2 h1) hu.le]
  rw [e']
  refine pos _ _ _ ?_ ?_ (by linarith) (by linarith) <;> rw [e] <;>
    refine pos _ _ _ ?_ ?_ (by linarith) (by linarith)
  · simpa using h false false
  · simpa using h false true
  · simpa using h true false
  · simpa using h true true

variable {c : Fin 7 → ℝ × ℝ}

/-- The small square is inside. -/
theorem IsLoopShape.square_subset (hc : IsLoopShape c) {p : ℝ × ℝ}
    (hp : |p.1| ≤ 1 / 20 ∧ |p.2| ≤ 1 / 20) :
    (∀ j ∈ ({0, 1, 2, 3} : Finset (Fin 5)), 0 < loopSide c j p) ∧
      p ∈ interior (loopRegion c) := by
  have h : ∀ j ∈ ({0, 1, 2, 3} : Finset (Fin 5)), 0 < loopSide c j p := fun j hj =>
    pos_on_square (fun i i' => hc.square i i' j hj) hp
  exact ⟨h, mem_interior_loopRegion (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide))
    (Or.inl (h 3 (by decide)))⟩

/-- A function negative at the ends of a segment is negative on it. -/
theorem neg_of_ends {ℓ : ℝ × ℝ →ᴬ[ℝ] ℝ} {a b q : ℝ × ℝ} (ha : ℓ a < 0) (hb : ℓ b < 0)
    (hq : q ∈ segment ℝ a b) : ℓ q < 0 := by
  rw [segment_eq_image'] at hq
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hq
  rw [apply_add_smul]
  rcases hs0.eq_or_lt with rfl | hs
  · simpa using ha
  · nlinarith [mul_neg_of_pos_of_neg hs hb, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs1) ha.le]

/-- The region lies in the large square. -/
theorem IsLoopShape.abs_lt (hc : IsLoopShape c) {p : ℝ × ℝ} (hp : p ∈ loopRegion c) :
    |p.1| < 9 / 10 ∧ |p.2| < 9 / 10 := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := hc.outside
  obtain ⟨h0, h1, h2, h34⟩ := hp
  have hsq := (hc.square_subset (p := 0) (by norm_num)).1
  -- a convex part of the region with `p` and an inner point of the square
  obtain ⟨j, hj, hjp, o, ho, hoj⟩ : ∃ j : Fin 5, (j = 3 ∨ j = 4) ∧ 0 ≤ loopSide c j p ∧
      ∃ o : ℝ × ℝ, (|o.1| < 9 / 10 ∧ |o.2| < 9 / 10) ∧
        ∀ k ∈ ({0, 1, 2, j} : Finset (Fin 5)), 0 ≤ loopSide c k o := by
    rcases h34 with h | h
    · refine ⟨3, Or.inl rfl, h, 0, by norm_num, fun k hk => ?_⟩
      fin_cases hk
      all_goals exact (hsq _ (by decide)).le
    · exact ⟨4, Or.inr rfl, h, c 1, hc.first, fun k hk => (hc.inner k hk).le⟩
  by_contra hcon
  -- where the way to `p` leaves the large square
  have hN : 9 / 10 ≤ max |p.1| |p.2| := by
    rw [not_and_or, not_lt, not_lt] at hcon
    exact le_max_iff.2 hcon
  obtain ⟨t, ht, hq⟩ := intermediate_value_Icc zero_le_one
    (f := fun t : ℝ => max |(o + t • (p - o)).1| |(o + t • (p - o)).2|) (by fun_prop)
    (show (9 / 10 : ℝ) ∈ Icc _ _ from ⟨by simpa using ⟨ho.1.le, ho.2.le⟩, by simpa using hN⟩)
  simp only at hq
  set q := o + t • (p - o) with hqdef
  have hge : ∀ k ∈ ({0, 1, 2, j} : Finset (Fin 5)), 0 ≤ loopSide c k p → 0 ≤ loopSide c k q :=
    fun k hk hkp => by
      rw [hqdef, apply_add_smul]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (hoj k hk)) (mul_nonneg ht.1 hkp)
  have g0 := hge 0 (by simp) h0
  have g1 := hge 1 (by simp) h1
  have g2 := hge 2 (by simp) h2
  have gj := hge j (by simp) hjp
  obtain ⟨x, y⟩ := q
  have hx : |x| ≤ 9 / 10 := hq ▸ le_max_left _ _
  have hy : |y| ≤ 9 / 10 := hq ▸ le_max_right _ _
  rw [abs_le] at hx hy
  have hh : ∀ a b : ℝ, a ≤ y → y ≤ b → ∀ z : ℝ, (z, y) ∈ segment ℝ (z, a) (z, b) :=
    fun a b ha hb z => Prod.image_mk_segment_right (𝕜 := ℝ) z a b ▸
      mem_image_of_mem _ (segment_eq_Icc (ha.trans hb) ▸ ⟨ha, hb⟩)
  have hw : ∀ a b : ℝ, a ≤ x → x ≤ b → ∀ z : ℝ, (x, z) ∈ segment ℝ (a, z) (b, z) :=
    fun a b ha hb z => Prod.image_mk_segment_left (𝕜 := ℝ) a b z ▸
      mem_image_of_mem _ (segment_eq_Icc (ha.trans hb) ▸ ⟨ha, hb⟩)
  rcases max_choice |x| |y| with h | h <;> rw [h] at hq <;>
    rcases eq_or_eq_neg_of_abs_eq hq with e | e
  · subst e
    rcases hj with rfl | rfl
    · exact gj.not_gt (neg_of_ends o8 o7 (hh _ _ (by linarith) hy.2 _))
    · rcases le_total (-43 / 100) y with hy' | hy'
      · exact gj.not_gt (neg_of_ends o10 o9 (hh _ _ hy' hy.2 _))
      · exact g2.not_gt (neg_of_ends o6 o11 (hh _ _ (by linarith) hy' _))
  · obtain rfl : x = -9 / 10 := by linarith
    exact g1.not_gt (neg_of_ends o4 o3 (hh _ _ (by linarith) hy.2 _))
  · subst e
    exact g0.not_gt (neg_of_ends o1 o2 (hw _ _ (by linarith) hx.2 _))
  · obtain rfl : y = -9 / 10 := by linarith
    exact g2.not_gt (neg_of_ends o5 o6 (hw _ _ (by linarith) hx.2 _))

/-- A function that is positive at one end of a segment and not negative at the other is positive
between them. -/
theorem pos_of_ends {ℓ : ℝ × ℝ →ᴬ[ℝ] ℝ} {a b : ℝ × ℝ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (ha : 0 ≤ ℓ a) (hb : 0 ≤ ℓ b) (h : 0 < ℓ a ∨ 0 < ℓ b) : 0 < ℓ (a + t • (b - a)) := by
  rw [apply_add_smul]
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 ht.2) h) (mul_nonneg ht.1.le hb)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2.le) ha) (mul_pos ht.1 h)

/-- Where three sides are strict, the others decide membership. -/
theorem eventually_mem_loopRegion_iff {p : ℝ × ℝ} (h0 : 0 < loopSide c 0 p)
    (h1 : 0 < loopSide c 1 p) (h2 : 0 < loopSide c 2 p) :
    ∀ᶠ r in 𝓝 p, r ∈ loopRegion c ↔ 0 ≤ loopSide c 3 r ∨ 0 ≤ loopSide c 4 r := by
  have hev : ∀ j, 0 < loopSide c j p → ∀ᶠ r in 𝓝 p, 0 < loopSide c j r := fun j hj =>
    (loopSide c j).continuous.continuousAt.eventually (lt_mem_nhds hj)
  filter_upwards [hev 0 h0, hev 1 h1, hev 2 h2] with r a b d
  exact ⟨fun h => h.2.2.2, fun h => ⟨a.le, b.le, d.le, h⟩⟩

/-- The first segment and the first corner are inside. -/
theorem IsLoopShape.mem_interior_first (hc : IsLoopShape c) {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ (c 0) (c 1)) : p ∈ interior (loopRegion c) := by
  obtain ⟨h0, -⟩ := hc.square_subset
    (p := c 0) ⟨(hc.foot 0 (by decide)).1.le, (hc.foot 0 (by decide)).2.le⟩
  have i0 := hc.inner 0 (by decide)
  have i1 := hc.inner 1 (by decide)
  have i2 := hc.inner 2 (by decide)
  have i4 := hc.inner 4 (by decide)
  have i3 : loopSide c 3 (c 1) = 0 := by
    rw [(loopSide_eq c).2.2.2.1]
    simpa using leftOf_self (c 1) (c 2) 0
  rw [segment_eq_image'] at hp
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hp
  simp only
  rcases ht0.eq_or_lt with rfl | ht0
  · simp only [zero_smul, add_zero]
    exact mem_interior_loopRegion (h0 0 (by decide)) (h0 1 (by decide)) (h0 2 (by decide))
      (Or.inl (h0 3 (by decide)))
  rcases ht1.eq_or_lt with rfl | ht1
  · simp only [one_smul, add_sub_cancel]
    exact mem_interior_loopRegion i0 i1 i2 (Or.inr i4)
  have pos : ∀ j, 0 < loopSide c j (c 0) → 0 ≤ loopSide c j (c 1) →
      0 < loopSide c j (c 0 + t • (c 1 - c 0)) := fun j a b =>
    pos_of_ends ⟨ht0, ht1⟩ a.le b (Or.inl a)
  exact mem_interior_loopRegion (pos 0 (h0 0 (by decide)) i0.le) (pos 1 (h0 1 (by decide)) i1.le)
    (pos 2 (h0 2 (by decide)) i2.le) (Or.inl (pos 3 (h0 3 (by decide)) i3.ge))

/-- Each further segment is either inside at a point, or at the crossing, or has the region on
its left. -/
theorem IsLoopShape.border (hc : IsLoopShape c) {k : Fin 6} (hk : k ≠ 0) {p : ℝ × ℝ}
    (hp : p ∈ openSegment ℝ (c k.castSucc) (c k.succ)) :
    p ∈ loopRegion c ∧ (p ∈ interior (loopRegion c) ∨
      ((k = 1 ∨ k = 5) ∧ loopSide c 3 p = 0 ∧ loopSide c 4 p = 0 ∧
        0 < loopSide c 0 p ∧ 0 < loopSide c 1 p ∧ 0 < loopSide c 2 p) ∨
      ∀ᶠ r in 𝓝 p, r ∈ loopRegion c ↔ 0 ≤ leftOf (c k.castSucc) (c k.succ) r) := by
  obtain ⟨h12, h22, h42, h23, h33, h04, h34, h44, h05, h15, h35⟩ := hc.corner
  obtain ⟨e0, e1, e2, e3, e4⟩ := loopSide_eq c
  have z : ∀ (a b : ℝ × ℝ), leftOf a b a = 0 ∧ leftOf a b b = 0 := fun a b =>
    ⟨by simpa using leftOf_self a b 0, by simpa using leftOf_self a b 1⟩
  have z02 : loopSide c 0 (c 2) = 0 := e0 ▸ (z _ _).1
  have z03 : loopSide c 0 (c 3) = 0 := e0 ▸ (z _ _).2
  have z13 : loopSide c 1 (c 3) = 0 := e1 ▸ (z _ _).1
  have z14 : loopSide c 1 (c 4) = 0 := e1 ▸ (z _ _).2
  have z24 : loopSide c 2 (c 4) = 0 := e2 ▸ (z _ _).1
  have z25 : loopSide c 2 (c 5) = 0 := e2 ▸ (z _ _).2
  have z32 : loopSide c 3 (c 2) = 0 := e3 ▸ (z _ _).2
  have h6 := (hc.square_subset
    (p := c 6) ⟨(hc.foot 6 (by decide)).1.le, (hc.foot 6 (by decide)).2.le⟩).1
  rw [openSegment_eq_image'] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  set q := c k.castSucc + t • (c k.succ - c k.castSucc)
  have hself : leftOf (c k.castSucc) (c k.succ) q = 0 := leftOf_self _ _ _
  have hev : ∀ j, 0 < loopSide c j q → ∀ᶠ r in 𝓝 q, 0 < loopSide c j r := fun j hj =>
    (loopSide c j).continuous.continuousAt.eventually (lt_mem_nhds hj)
  have hev' : ∀ j, loopSide c j q < 0 → ∀ᶠ r in 𝓝 q, loopSide c j r < 0 := fun j hj =>
    (loopSide c j).continuous.continuousAt.eventually (gt_mem_nhds hj)
  fin_cases k
  · exact absurd rfl hk
  · have p0 : 0 < loopSide c 0 q :=
      pos_of_ends ht (hc.inner 0 (by decide)).le z02.ge (Or.inl (hc.inner 0 (by decide)))
    have p1 : 0 < loopSide c 1 q := pos_of_ends ht (hc.inner 1 (by decide)).le h12.le (Or.inr h12)
    have p2 : 0 < loopSide c 2 q := pos_of_ends ht (hc.inner 2 (by decide)).le h22.le (Or.inr h22)
    have p3 : loopSide c 3 q = 0 := e3 ▸ hself
    refine ⟨⟨p0.le, p1.le, p2.le, Or.inl p3.ge⟩, ?_⟩
    rcases lt_trichotomy (loopSide c 4 q) 0 with h | h | h
    · refine Or.inr (Or.inr ?_)
      filter_upwards [eventually_mem_loopRegion_iff p0 p1 p2, hev' 4 h] with r hr hn
      rw [hr, e3]
      exact or_iff_left hn.not_ge
    · exact Or.inr (Or.inl ⟨Or.inl rfl, p3, h, p0, p1, p2⟩)
    · exact Or.inl (mem_interior_loopRegion p0 p1 p2 (Or.inr h))
  · have p1 : 0 < loopSide c 1 q := pos_of_ends ht h12.le z13.ge (Or.inl h12)
    have p2 : 0 < loopSide c 2 q := pos_of_ends ht h22.le h23.le (Or.inl h22)
    have p3 : 0 < loopSide c 3 q := pos_of_ends ht z32.ge h33.le (Or.inr h33)
    refine ⟨⟨(e0 ▸ hself).ge, p1.le, p2.le, Or.inl p3.le⟩, Or.inr (Or.inr ?_)⟩
    filter_upwards [hev 1 p1, hev 2 p2, hev 3 p3] with r a b d
    exact ⟨fun h => e0 ▸ h.1, fun h => ⟨e0.symm ▸ h, a.le, b.le, Or.inl d.le⟩⟩
  · have p0 : 0 < loopSide c 0 q := pos_of_ends ht z03.ge h04.le (Or.inr h04)
    have p2 : 0 < loopSide c 2 q := pos_of_ends ht h23.le z24.ge (Or.inl h23)
    have p3 : 0 < loopSide c 3 q := pos_of_ends ht h33.le h34.le (Or.inl h33)
    refine ⟨⟨p0.le, (e1 ▸ hself).ge, p2.le, Or.inl p3.le⟩, Or.inr (Or.inr ?_)⟩
    filter_upwards [hev 0 p0, hev 2 p2, hev 3 p3] with r a b d
    exact ⟨fun h => e1 ▸ h.2.1, fun h => ⟨a.le, e1.symm ▸ h, b.le, Or.inl d.le⟩⟩
  · have p0 : 0 < loopSide c 0 q := pos_of_ends ht h04.le h05.le (Or.inl h04)
    have p1 : 0 < loopSide c 1 q := pos_of_ends ht z14.ge h15.le (Or.inr h15)
    have p4 : 0 < loopSide c 4 q :=
      pos_of_ends ht h44.le (e4 ▸ (z _ _).1).ge (Or.inl h44)
    refine ⟨⟨p0.le, p1.le, (e2 ▸ hself).ge, Or.inr p4.le⟩, Or.inr (Or.inr ?_)⟩
    filter_upwards [hev 0 p0, hev 1 p1, hev 4 p4] with r a b d
    exact ⟨fun h => e2 ▸ h.2.2.1, fun h => ⟨a.le, b.le, e2.symm ▸ h, Or.inr d.le⟩⟩
  · have p0 : 0 < loopSide c 0 q :=
      pos_of_ends ht h05.le (h6 0 (by decide)).le (Or.inl h05)
    have p1 : 0 < loopSide c 1 q :=
      pos_of_ends ht h15.le (h6 1 (by decide)).le (Or.inl h15)
    have p2 : 0 < loopSide c 2 q :=
      pos_of_ends ht z25.ge (h6 2 (by decide)).le (Or.inr (h6 2 (by decide)))
    have p4 : loopSide c 4 q = 0 := e4 ▸ hself
    refine ⟨⟨p0.le, p1.le, p2.le, Or.inr p4.ge⟩, ?_⟩
    rcases lt_trichotomy (loopSide c 3 q) 0 with h | h | h
    · refine Or.inr (Or.inr ?_)
      filter_upwards [eventually_mem_loopRegion_iff p0 p1 p2, hev' 3 h] with r hr hn
      rw [hr, e4]
      exact or_iff_right hn.not_ge
    · exact Or.inr (Or.inl ⟨Or.inr rfl, h, p4, p0, p1, p2⟩)
    · exact Or.inl (mem_interior_loopRegion p0 p1 p2 (Or.inl h))

/-- At each corner the region is the part left of both segments there. -/
theorem IsLoopShape.corners (hc : IsLoopShape c) {k : Fin 7}
    (hk : k ∈ ({2, 3, 4, 5} : Finset (Fin 7))) :
    ∀ᶠ r in 𝓝 (c k), r ∈ loopRegion c ↔
      0 ≤ leftOf (c (k - 1)) (c k) r ∧ 0 ≤ leftOf (c k) (c (k + 1)) r := by
  obtain ⟨h12, h22, h42, h23, h33, h04, h34, h44, h05, h15, h35⟩ := hc.corner
  obtain ⟨e0, e1, e2, e3, e4⟩ := loopSide_eq c
  have hev : ∀ j p, 0 < loopSide c j p → ∀ᶠ r in 𝓝 p, 0 < loopSide c j r := fun j p hj =>
    (loopSide c j).continuous.continuousAt.eventually (lt_mem_nhds hj)
  have hev' : ∀ j p, loopSide c j p < 0 → ∀ᶠ r in 𝓝 p, loopSide c j r < 0 := fun j p hj =>
    (loopSide c j).continuous.continuousAt.eventually (gt_mem_nhds hj)
  fin_cases hk
  · change ∀ᶠ r in 𝓝 (c 2), r ∈ loopRegion c ↔ 0 ≤ leftOf (c 1) (c 2) r ∧ 0 ≤ leftOf (c 2) (c 3) r
    rw [← e0, ← e3]
    filter_upwards [hev 1 _ h12, hev 2 _ h22, hev' 4 _ h42] with r a b d
    exact ⟨fun h => ⟨h.2.2.2.resolve_right d.not_ge, h.1⟩,
      fun h => ⟨h.2, a.le, b.le, Or.inl h.1⟩⟩
  · change ∀ᶠ r in 𝓝 (c 3), r ∈ loopRegion c ↔ 0 ≤ leftOf (c 2) (c 3) r ∧ 0 ≤ leftOf (c 3) (c 4) r
    rw [← e0, ← e1]
    filter_upwards [hev 2 _ h23, hev 3 _ h33] with r a b
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, a.le, Or.inl b.le⟩⟩
  · change ∀ᶠ r in 𝓝 (c 4), r ∈ loopRegion c ↔ 0 ≤ leftOf (c 3) (c 4) r ∧ 0 ≤ leftOf (c 4) (c 5) r
    rw [← e1, ← e2]
    filter_upwards [hev 0 _ h04, hev 3 _ h34] with r a b
    exact ⟨fun h => ⟨h.2.1, h.2.2.1⟩, fun h => ⟨a.le, h.1, h.2, Or.inl b.le⟩⟩
  · change ∀ᶠ r in 𝓝 (c 5), r ∈ loopRegion c ↔ 0 ≤ leftOf (c 4) (c 5) r ∧ 0 ≤ leftOf (c 5) (c 6) r
    rw [← e2, ← e4]
    filter_upwards [hev 0 _ h05, hev 1 _ h15, hev' 3 _ h35] with r a b d
    exact ⟨fun h => ⟨h.2.2.1, h.2.2.2.resolve_left d.not_ge⟩,
      fun h => ⟨a.le, b.le, h.1, Or.inr h.2⟩⟩

/-- The region is a compact polyhedron. -/
theorem IsLoopShape.isCompactPolyhedron (hc : IsLoopShape c) :
    IsCompactPolyhedron (loopRegion c) := by
  classical
  have hset : loopRegion c = Canon.halfSpaceInter {loopSide c 0, loopSide c 1, loopSide c 2,
      loopSide c 3} ∪ Canon.halfSpaceInter {loopSide c 0, loopSide c 1, loopSide c 2,
      loopSide c 4} := by
    ext r
    simp only [loopRegion, Canon.halfSpaceInter, mem_union, mem_ofPred_eq, Finset.forall_mem_insert,
      Finset.mem_singleton, forall_eq]
    tauto
  have hb : Bornology.IsBounded (loopRegion c) :=
    (Metric.isBounded_Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1)).subset fun r hr => by
      obtain ⟨a, b⟩ := hc.abs_lt hr
      rw [_root_.abs_lt] at a b
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rw [hset] at hb ⊢
  exact isCompactPolyhedron_union
    (isCompactPolyhedron_halfSpaceInter _ (hb.subset subset_union_left))
    (isCompactPolyhedron_halfSpaceInter _ (hb.subset subset_union_right))

/-- A point of a line by its parameter. -/
theorem exists_param {a b p : ℝ × ℝ} (hab : a ≠ b) (h : leftOf a b p = 0) :
    ∃ t : ℝ, p = a + t • (b - a) := by
  rw [leftOf_apply] at h
  obtain ⟨t, ht⟩ := exists_smul_of_planeCross_eq_zero (sub_ne_zero.2 hab.symm) h
  exact ⟨t, by rw [← ht, add_sub_cancel]⟩

/-- The border of the region lies on the loop. -/
theorem IsLoopShape.mem_segment_of_notMem_interior (hc : IsLoopShape c) {p : ℝ × ℝ}
    (hp : p ∈ loopRegion c) (hp' : p ∉ interior (loopRegion c)) :
    ∃ k : Fin 6, k ≠ 0 ∧ p ∈ segment ℝ (c k.castSucc) (c k.succ) := by
  obtain ⟨h12, h22, h42, h23, h33, h04, h34, h44, h05, h15, h35⟩ := hc.corner
  obtain ⟨e0, e1, e2, e3, e4⟩ := loopSide_eq c
  have z : ∀ (a b : ℝ × ℝ), leftOf a b a = 0 ∧ leftOf a b b = 0 := fun a b =>
    ⟨by simpa using leftOf_self a b 0, by simpa using leftOf_self a b 1⟩
  have ne : ∀ {a b : ℝ × ℝ} {ℓ : ℝ × ℝ →ᴬ[ℝ] ℝ}, ℓ a ≠ ℓ b → a ≠ b := fun h e => h (e ▸ rfl)
  obtain ⟨q0, q1, q2, q34⟩ := hp
  have seg : ∀ k : Fin 6, k ≠ 0 → ∀ t : ℝ, p = c k.castSucc + t • (c k.succ - c k.castSucc) →
      0 ≤ t → t ≤ 1 → ∃ k : Fin 6, k ≠ 0 ∧ p ∈ segment ℝ (c k.castSucc) (c k.succ) :=
    fun k hk t ht t0 t1 => ⟨k, hk, by
      rw [segment_eq_image']
      exact ⟨t, ⟨t0, t1⟩, ht.symm⟩⟩
  rcases q0.eq_or_lt with z0 | p0
  · obtain ⟨t, rfl⟩ := exists_param (ne (ℓ := loopSide c 1)
      (by rw [show loopSide c 1 (c 3) = 0 from e1 ▸ (z _ _).1]; exact h12.ne'))
      (e0 ▸ z0.symm : leftOf (c 2) (c 3) p = 0)
    have a := q1
    rw [apply_add_smul, show loopSide c 1 (c 3) = 0 from e1 ▸ (z _ _).1] at a
    refine seg 2 (by decide) t rfl ?_ (by nlinarith)
    rcases q34 with b | b <;> rw [apply_add_smul] at b
    · rw [show loopSide c 3 (c 2) = 0 from e3 ▸ (z _ _).2] at b
      nlinarith
    · nlinarith [mul_pos (neg_pos.2 h42) (sub_pos.2 hc.slope), hc.slope]
  rcases q1.eq_or_lt with z1 | p1
  · obtain ⟨t, rfl⟩ := exists_param (ne (ℓ := loopSide c 0)
      (by rw [show loopSide c 0 (c 3) = 0 from e0 ▸ (z _ _).2]; exact h04.ne))
      (e1 ▸ z1.symm : leftOf (c 3) (c 4) p = 0)
    rw [apply_add_smul, show loopSide c 0 (c 3) = 0 from e0 ▸ (z _ _).2] at q0
    rw [apply_add_smul, show loopSide c 2 (c 4) = 0 from e2 ▸ (z _ _).1] at q2
    exact seg 3 (by decide) t rfl (by nlinarith) (by nlinarith)
  rcases q2.eq_or_lt with z2 | p2
  · obtain ⟨t, rfl⟩ := exists_param (ne (ℓ := loopSide c 1)
      (by rw [show loopSide c 1 (c 4) = 0 from e1 ▸ (z _ _).2]; exact h15.ne))
      (e2 ▸ z2.symm : leftOf (c 4) (c 5) p = 0)
    have a := q1
    rw [apply_add_smul, show loopSide c 1 (c 4) = 0 from e1 ▸ (z _ _).2] at a
    refine seg 4 (by decide) t rfl (by nlinarith) ?_
    rcases q34 with b | b <;> rw [apply_add_smul] at b
    · nlinarith
    · rw [show loopSide c 4 (c 5) = 0 from e4 ▸ (z _ _).1] at b
      nlinarith
  have hle : loopSide c 3 p ≤ 0 ∧ loopSide c 4 p ≤ 0 := by
    by_contra hcon
    rw [not_and_or, not_le, not_le] at hcon
    exact hp' (mem_interior_loopRegion p0 p1 p2 hcon)
  rcases q34 with b | b
  · obtain ⟨t, rfl⟩ := exists_param (ne (ℓ := loopSide c 4)
      (ne_of_gt (h42.trans (hc.inner 4 (by decide)))))
      (e3 ▸ le_antisymm hle.1 b : leftOf (c 1) (c 2) p = 0)
    rw [apply_add_smul, show loopSide c 0 (c 2) = 0 from e0 ▸ (z _ _).1] at p0
    have d := hle.2
    rw [apply_add_smul] at d
    exact seg 1 (by decide) t rfl
      (by nlinarith [hc.inner 4 (by decide)]) (by nlinarith [hc.inner 0 (by decide)])
  · obtain ⟨hsq, -⟩ := hc.square_subset
      (p := c 6) ⟨(hc.foot 6 (by decide)).1.le, (hc.foot 6 (by decide)).2.le⟩
    obtain ⟨t, rfl⟩ := exists_param (ne (ℓ := loopSide c 3) (h35.trans (hsq 3 (by decide))).ne)
      (e4 ▸ le_antisymm hle.2 b : leftOf (c 5) (c 6) p = 0)
    rw [apply_add_smul, show loopSide c 2 (c 5) = 0 from e2 ▸ (z _ _).2] at p2
    have d := hle.1
    rw [apply_add_smul] at d
    exact seg 5 (by decide) t rfl
      (pos_of_mul_pos_left (by simpa using p2) (hsq 2 (by decide)).le).le (le_of_not_gt fun h => by
        linarith [mul_pos_of_neg_of_neg (sub_neg.2 h) h35,
          mul_pos (one_pos.trans h) (hsq 3 (by decide))])

end HandleCalculus.Shadow

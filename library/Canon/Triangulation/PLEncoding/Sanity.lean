/-
Tests for encodings of piecewise linear homeomorphisms.
-/
import Canon.Triangulation.PLEncoding
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tests for `PLEncoding.IsRationalSubdivision` and `PLEncoding.IsEncodingOf`

* Values of points.  A triangle is subdivided by itself, and by two triangles over any rational
  point of an edge.
* An example of a piecewise linear, not linear, homeomorphism and its encoding; the encoding
  determines the homeomorphism.
* Non-examples: too few simplices, overlapping simplices, a point listed twice, numerators of the
  wrong number, numerators that are all zero, an undefined point.
* The condition that every simplex lies in one of the complex follows from the other ones.
-/

namespace PLEncoding.Sanity

open AbstractSimplicialComplex Manifold3 Set

/-- The triangle on the labels `0, 1, 2`. -/
abbrev triangle : ℕ × List (List ℕ) := (2, [[0, 1, 2]])

/-- The three corners, and a point of the edge opposite the label `0`. -/
abbrev splitPoints (a b : ℕ) : List (List ℕ) := [[1, 0, 0], [0, 1, 0], [0, 0, 1], [0, a, b]]

/-- The two halves of the triangle. -/
abbrev splitList : List (List ℕ) := [[0, 1, 3], [0, 3, 2]]

/-! ### Values -/

/-- The numerators are divided by their sum. -/
theorem ratPoint_values :
    ratPoint 2 [0, 2, 1] = ![0, 2 / 3, 1 / 3] ∧ ratPoint 2 [5, 0, 0] = ![1, 0, 0] := by
  constructor <;> funext i <;> fin_cases i <;> norm_num [ratPoint]

/-- The corners. -/
theorem point_split (a b : ℕ) :
    point 2 (splitPoints a b) 0 = ![1, 0, 0] ∧ point 2 (splitPoints a b) 1 = ![0, 1, 0] ∧
      point 2 (splitPoints a b) 2 = ![0, 0, 1] ∧
      point 2 (splitPoints a b) 3 = ![0, (a : ℝ) / (a + b), (b : ℝ) / (a + b)] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp [point, ratPoint]

/-- A point of the triangle. -/
theorem mem_triangle {x : Fin 3 → ℝ} :
    x ∈ tetrahedraSpace triangle ↔ x ∈ stdSimplex ℝ (Fin 3) := by
  simp only [tetrahedraSpace, List.mem_singleton, mem_iUnion, exists_prop, exists_eq_left]
  refine ⟨fun h => h.1, fun h => ⟨h, fun i hi => absurd ?_ hi⟩⟩
  revert i
  decide

/-! ### Subdivisions -/

/-- Coordinates of a combination of three corners of the first half. -/
theorem combination_left {α β : ℝ} {s : Finset (Fin 3 → ℝ)}
    (hs : (s : Set (Fin 3 → ℝ)) ⊆ {![1, 0, 0], ![0, 1, 0], ![0, α, β]}) {x : Fin 3 → ℝ}
    (hx : x ∈ convexHull ℝ (s : Set (Fin 3 → ℝ))) :
    ∃ u v w : ℝ, x = ![u, v + w * α, w * β] ∧ u + v + w = 1 ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧
      (![1, 0, 0] ∉ s → u = 0) ∧ (![0, 1, 0] ∉ s → v = 0) ∧ (![0, α, β] ∉ s → w = 0) := by
  classical
  obtain ⟨f, hf, hsum, rfl⟩ := Finset.mem_convexHull'.1 hx
  let g : (Fin 3 → ℝ) → ℝ := fun y => if y ∈ s then f y else 0
  have hg : ∀ y, 0 ≤ g y := fun y => by
    simp only [g]
    split_ifs with h
    · exact hf y h
    · exact le_rfl
  have hne : (![1, 0, 0] : Fin 3 → ℝ) ≠ ![0, 1, 0] ∧ (![1, 0, 0] : Fin 3 → ℝ) ≠ ![0, α, β] :=
    ⟨fun h => by simpa using congrFun h 0, fun h => by simpa using congrFun h 0⟩
  have h23 : (![0, 1, 0] : Fin 3 → ℝ) = ![0, α, β] ∨ (![0, 1, 0] : Fin 3 → ℝ) ≠ ![0, α, β] :=
    em _
  have hsub : s ⊆ ({![1, 0, 0], ![0, 1, 0], ![0, α, β]} : Finset (Fin 3 → ℝ)) := fun y hy => by
    simpa using hs hy
  have key : ∀ {A : Type} [AddCommMonoid A] (φ : (Fin 3 → ℝ) → A),
      (∀ y, y ∉ s → φ y = 0) → ∑ y ∈ s, φ y =
        ∑ y ∈ ({![1, 0, 0], ![0, 1, 0], ![0, α, β]} : Finset (Fin 3 → ℝ)), φ y :=
    fun φ hφ => Finset.sum_subset hsub fun y _ hy => hφ y hy
  have e1 : ∑ y ∈ s, f y = ∑ y ∈ s, g y := Finset.sum_congr rfl fun y hy => by simp [g, hy]
  have e2 : ∑ y ∈ s, f y • y = ∑ y ∈ s, g y • y := Finset.sum_congr rfl fun y hy => by simp [g, hy]
  rw [e1, key g fun y hy => by simp [g, hy]] at hsum
  rw [e2, key (fun y => g y • y) fun y hy => by simp [g, hy]]
  rcases h23 with h23 | h23
  · refine ⟨g ![1, 0, 0], g ![0, 1, 0], 0, ?_, ?_, hg _, hg _, le_rfl,
      fun h => by simp [g, h], fun h => by simp [g, h], fun _ => rfl⟩
    · rw [← h23, Finset.pair_eq_singleton, Finset.sum_pair hne.1]
      funext i
      fin_cases i <;> simp
    · rw [← h23, Finset.pair_eq_singleton, Finset.sum_pair hne.1] at hsum
      linarith
  · refine ⟨g ![1, 0, 0], g ![0, 1, 0], g ![0, α, β], ?_, ?_, hg _, hg _, hg _,
      fun h => by simp [g, h], fun h => by simp [g, h], fun h => by simp [g, h]⟩
    · rw [Finset.sum_insert (by simp [hne.1, hne.2]), Finset.sum_pair h23]
      funext i
      fin_cases i <;> simp
    · rw [Finset.sum_insert (by simp [hne.1, hne.2]), Finset.sum_pair h23] at hsum
      linarith

/-- The linear map exchanging the last two coordinates. -/
def swap : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.funLeft ℝ ℝ (Equiv.swap 1 2)

/-- The value of the exchange. -/
theorem swap_apply (a b c : ℝ) : swap ![a, b, c] = ![a, c, b] := by
  funext i
  fin_cases i <;> simp [swap, LinearMap.funLeft, Equiv.swap_apply_def]

/-- Coordinates of a combination of three corners of the second half. -/
theorem combination_right {α β : ℝ} {s : Finset (Fin 3 → ℝ)}
    (hs : (s : Set (Fin 3 → ℝ)) ⊆ {![1, 0, 0], ![0, α, β], ![0, 0, 1]}) {x : Fin 3 → ℝ}
    (hx : x ∈ convexHull ℝ (s : Set (Fin 3 → ℝ))) :
    ∃ u v w : ℝ, x = ![u, w * α, v + w * β] ∧ u + v + w = 1 ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧
      (![1, 0, 0] ∉ s → u = 0) ∧ (![0, 0, 1] ∉ s → v = 0) ∧ (![0, α, β] ∉ s → w = 0) := by
  classical
  have hinv : ∀ y, swap (swap y) = y := fun y => funext fun i => by
    simp [swap, LinearMap.funLeft]
  have hx' : swap x ∈ convexHull ℝ ((s.image swap : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) := by
    rw [Finset.coe_image, ← LinearMap.image_convexHull]
    exact mem_image_of_mem _ hx
  have hs' : ((s.image swap : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) ⊆
      {![1, 0, 0], ![0, 1, 0], ![0, β, α]} := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    rcases hs hz with rfl | rfl | rfl <;> simp [swap_apply]
  obtain ⟨u, v, w, he, hsum, hu, hv, hw, h1, h2, h3⟩ := combination_left hs' hx'
  refine ⟨u, v, w, ?_, hsum, hu, hv, hw, fun h => h1 ?_, fun h => h2 ?_, fun h => h3 ?_⟩
  · rw [← hinv x, he, swap_apply]
  all_goals
    intro hc
    obtain ⟨z, hz, hzy⟩ := Finset.mem_image.1 hc
    have := congrArg swap hzy
    rw [hinv, swap_apply] at this
    exact h (this ▸ hz)

/-- The halves meet in their common faces only. -/
theorem inter_halves {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {s t : Finset (Fin 3 → ℝ)}
    (hs : (s : Set (Fin 3 → ℝ)) ⊆ {![1, 0, 0], ![0, 1, 0], ![0, α, β]})
    (ht : (t : Set (Fin 3 → ℝ)) ⊆ {![1, 0, 0], ![0, α, β], ![0, 0, 1]}) :
    convexHull ℝ (s : Set (Fin 3 → ℝ)) ∩ convexHull ℝ (t : Set (Fin 3 → ℝ)) ⊆
      convexHull ℝ ((s : Set (Fin 3 → ℝ)) ∩ t) := by
  classical
  rintro x ⟨hxs, hxt⟩
  obtain ⟨u, v, w, rfl, hsum, hu, hv, hw, hs1, -, hs3⟩ := combination_left hs hxs
  obtain ⟨u', v', w', he, hsum', -, hv', -, ht1, -, ht3⟩ := combination_right ht hxt
  have e0 : u = u' := by simpa using congrFun he 0
  have e1 : v + w * α = w' * α := by simpa using congrFun he 1
  have e2 : w * β = v' + w' * β := by simpa using congrFun he 2
  have hd : v = (w' - w) * α := by linarith [sub_mul w' w α]
  have hd' : v' = -((w' - w) * β) := by linarith [sub_mul w' w β]
  have hww : w = w' := by nlinarith
  have hv0 : v = 0 := by
    subst hww
    linarith
  subst hww e0 hv0
  rw [← Finset.coe_inter]
  by_cases h1 : u = 0
  · subst h1
    have hw1 : w = 1 := by linarith
    subst hw1
    have hm : (![0, α, β] : Fin 3 → ℝ) ∈ s ∩ t := Finset.mem_inter.2
      ⟨by_contra fun h => one_ne_zero (hs3 h), by_contra fun h => one_ne_zero (ht3 h)⟩
    simpa using subset_convexHull ℝ _ (Finset.mem_coe.2 hm)
  · have hA : (![1, 0, 0] : Fin 3 → ℝ) ∈ ((s ∩ t : Finset _) : Set (Fin 3 → ℝ)) :=
      Finset.mem_inter.2 ⟨by_contra fun h => h1 (hs1 h), by_contra fun h => h1 (ht1 h)⟩
    by_cases h2 : w = 0
    · subst h2
      have hu1 : u = 1 := by linarith
      subst hu1
      simpa using subset_convexHull ℝ _ hA
    · have hB : (![0, α, β] : Fin 3 → ℝ) ∈ ((s ∩ t : Finset _) : Set (Fin 3 → ℝ)) :=
        Finset.mem_inter.2 ⟨by_contra fun h => h2 (hs3 h), by_contra fun h => h2 (ht3 h)⟩
      have := (convex_convexHull ℝ _) (subset_convexHull ℝ _ hA) (subset_convexHull ℝ _ hB)
        hu hw (by linarith)
      convert this using 1
      funext i
      fin_cases i <;> simp

/-- Three independent vectors, as a finite set, are affinely independent. -/
theorem affineIndependent_three {p q r : Fin 3 → ℝ} (h : LinearIndependent ℝ ![p, q, r])
    {s : Finset (Fin 3 → ℝ)} (hs : (s : Set (Fin 3 → ℝ)) ⊆ {p, q, r}) :
    AffineIndependent ℝ ((↑) : s → Fin 3 → ℝ) := by
  have hr : LinearIndepOn ℝ id (range ![p, q, r]) := h.linearIndepOn_id
  have hs' : (s : Set (Fin 3 → ℝ)) ⊆ range ![p, q, r] := fun y hy => by
    rcases hs hy with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  exact (hr.mono hs').affineIndependent

/-- The halves of the triangle over a point with positive numerators. -/
theorem isRationalSubdivision_split {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    IsRationalSubdivision triangle (splitPoints a b) splitList := by
  classical
  obtain ⟨p0, p1, p2, p3⟩ := point_split a b
  have hab : (0 : ℝ) < (a : ℝ) + b := by positivity
  let α : ℝ := (a : ℝ) / (a + b)
  let β : ℝ := (b : ℝ) / (a + b)
  have hα : 0 < α := by positivity
  have hβ : 0 < β := by positivity
  have hαβ : α + β = 1 := by simp only [α, β]; field_simp
  have hA : point 2 (splitPoints a b) '' {j | j ∈ [0, 1, 3]} =
      {![1, 0, 0], ![0, 1, 0], ![0, α, β]} := by
    have : {j : ℕ | j ∈ [0, 1, 3]} = {0, 1, 3} := by ext; simp
    rw [this, image_insert_eq, image_insert_eq, image_singleton, p0, p1, p3]
  have hB : point 2 (splitPoints a b) '' {j | j ∈ [0, 3, 2]} =
      {![1, 0, 0], ![0, α, β], ![0, 0, 1]} := by
    have : {j : ℕ | j ∈ [0, 3, 2]} = {0, 3, 2} := by ext; simp
    rw [this, image_insert_eq, image_insert_eq, image_singleton, p0, p2, p3]
  have hiA : LinearIndependent ℝ ![![1, 0, 0], ![0, 1, 0], ![0, α, β]] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    have h2 := congrFun hg 2
    simp [Fin.sum_univ_three] at h0 h1 h2
    have hg2 : g 2 = 0 := h2.resolve_right hβ.ne'
    rw [hg2, zero_mul, add_zero] at h1
    intro i
    fin_cases i
    exacts [h0, h1, hg2]
  have hiB : LinearIndependent ℝ ![![1, 0, 0], ![0, α, β], ![0, 0, 1]] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    have h2 := congrFun hg 2
    simp [Fin.sum_univ_three] at h0 h1 h2
    have hg1 : g 1 = 0 := h1.resolve_right hα.ne'
    rw [hg1, zero_mul, zero_add] at h2
    intro i
    fin_cases i
    exacts [h0, hg1, h2]
  refine ⟨fun p hp => ?_, fun l hl j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp at hj ⊢ <;> omega, ?_,
    { faces := {s | s.Nonempty ∧ ∃ l ∈ splitList,
        (s : Set (Fin 3 → ℝ)) ⊆ point 2 (splitPoints a b) '' {j | j ∈ l}}
      isRelLowerSet_faces := fun {s} hs =>
        ⟨hs.1, fun t hts ht => ⟨ht, hs.2.imp fun l hl => ⟨hl.1, (Finset.coe_subset.2 hts).trans hl.2⟩⟩⟩
      indep := fun {s} hs => by
        obtain ⟨-, l, hl, hsl⟩ := hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact affineIndependent_three hiA (hA ▸ hsl)
        · exact affineIndependent_three hiB (hB ▸ hsl)
      inter_subset_convexHull := fun {s t} hs ht => by
        obtain ⟨-, l, hl, hsl⟩ := hs
        obtain ⟨-, l', hl', htl⟩ := ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hl'
        have same : ∀ {p q r : Fin 3 → ℝ}, LinearIndependent ℝ ![p, q, r] →
            (s : Set (Fin 3 → ℝ)) ⊆ {p, q, r} → (t : Set (Fin 3 → ℝ)) ⊆ {p, q, r} →
            convexHull ℝ (s : Set (Fin 3 → ℝ)) ∩ convexHull ℝ t ⊆ convexHull ℝ (↑s ∩ ↑t) := by
          intro p q r hi h h'
          have := affineIndependent_three hi (s := ({p, q, r} : Finset _)) (by simp)
          exact (this.convexHull_inter (t₁ := s) (t₂ := t) (fun y hy => by simpa using h hy)
            fun y hy => by simpa using h' hy).ge
        rcases hl with rfl | rfl <;> rcases hl' with rfl | rfl
        · exact same hiA (hA ▸ hsl) (hA ▸ htl)
        · exact inter_halves hα hβ (hA ▸ hsl) (hB ▸ htl)
        · rw [inter_comm, inter_comm (s : Set (Fin 3 → ℝ))]
          exact inter_halves hα hβ (hA ▸ htl) (hB ▸ hsl)
        · exact same hiB (hB ▸ hsl) (hB ▸ htl) },
    fun s => Iff.rfl, ?_, fun s hs => ⟨[0, 1, 2], by simp, ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> (simp; try omega)
  · intro i hi j hj hij
    obtain ⟨l, hl, hi⟩ := hi
    obtain ⟨l', hl', hj⟩ := hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hl'
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      rcases hl with rfl | rfl <;> simp at hi <;> omega
    have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
      rcases hl' with rfl | rfl <;> simp at hj <;> omega
    have h0 := congrFun hij 0
    have h1 := congrFun hij 1
    have h2 := congrFun hij 2
    rcases hi4 with rfl | rfl | rfl | rfl <;> rcases hj4 with rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | (simp only [p0, p1, p2, p3] at h0 h1 h2
         simp at h0 h1 h2 <;> linarith [div_pos (Nat.cast_pos.2 ha) hab, div_pos (Nat.cast_pos.2 hb) hab])
  · ext x
    rw [Geometry.SimplicialComplex.mem_space_iff, mem_triangle]
    constructor
    · rintro ⟨s, ⟨-, l, hl, hsl⟩, hx⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · obtain ⟨u, v, w, rfl, hsum, hu, hv, hw, -⟩ := combination_left (hA ▸ hsl) hx
        refine ⟨fun i => ?_, ?_⟩
        · fin_cases i <;> simp <;> positivity
        · simp [Fin.sum_univ_three]
          have : w * (α + β) = w := by rw [hαβ, mul_one]
          linarith [mul_add w α β]
      · obtain ⟨u, v, w, rfl, hsum, hu, hv, hw, -⟩ := combination_right (hB ▸ hsl) hx
        refine ⟨fun i => ?_, ?_⟩
        · fin_cases i <;> simp <;> positivity
        · simp [Fin.sum_univ_three]
          have : w * (α + β) = w := by rw [hαβ, mul_one]
          linarith [mul_add w α β]
    · rintro ⟨hn, hsum⟩
      rw [Fin.sum_univ_three] at hsum
      have hn0 := hn 0
      have hn1 := hn 1
      have hn2 := hn 2
      by_cases h : x 2 * α ≤ x 1 * β
      · refine ⟨{![1, 0, 0], ![0, 1, 0], ![0, α, β]},
          ⟨Finset.insert_nonempty _ _, [0, 1, 3], by simp, by rw [hA]; simp⟩, ?_⟩
        rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
        refine mem_convexHull_of_exists_fintype (fun i => ![x 0, x 1 - x 2 / β * α, x 2 / β] i)
          ![![1, 0, 0], ![0, 1, 0], ![0, α, β]] (fun i => ?_) ?_ (fun i => ?_) ?_
        · fin_cases i <;> simp
          · exact hn0
          · rw [div_mul_eq_mul_div, div_le_iff₀ hβ]
            linarith
          · positivity
        · simp [Fin.sum_univ_three]
          field_simp
          nlinarith
        · fin_cases i <;> simp
        · funext i
          fin_cases i <;> simp [Fin.sum_univ_three]
          field_simp
      · refine ⟨{![1, 0, 0], ![0, α, β], ![0, 0, 1]},
          ⟨Finset.insert_nonempty _ _, [0, 3, 2], by simp, by rw [hB]; simp⟩, ?_⟩
        rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
        refine mem_convexHull_of_exists_fintype (fun i => ![x 0, x 1 / α, x 2 - x 1 / α * β] i)
          ![![1, 0, 0], ![0, α, β], ![0, 0, 1]] (fun i => ?_) ?_ (fun i => ?_) ?_
        · fin_cases i <;> simp
          · exact hn0
          · positivity
          · rw [div_mul_eq_mul_div, div_le_iff₀ hα]
            linarith
        · simp [Fin.sum_univ_three]
          field_simp
          nlinarith
        · fin_cases i <;> simp
        · funext i
          fin_cases i <;> simp [Fin.sum_univ_three]
          field_simp
  · intro x hx
    refine ⟨?_, fun i hi => absurd ?_ hi⟩
    · obtain ⟨-, l, hl, hsl⟩ := hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · refine convexHull_min ((hA ▸ hsl : (s : Set _) ⊆ _).trans ?_) (convex_stdSimplex ℝ _) hx
        rintro y (rfl | rfl | rfl) <;>
          exact ⟨fun i => by fin_cases i <;> simp <;> positivity,
            by simp [Fin.sum_univ_three, hαβ]⟩
      · refine convexHull_min ((hB ▸ hsl : (s : Set _) ⊆ _).trans ?_) (convex_stdSimplex ℝ _) hx
        rintro y (rfl | rfl | rfl) <;>
          exact ⟨fun i => by fin_cases i <;> simp <;> positivity,
            by simp [Fin.sum_univ_three, hαβ]⟩
    · revert i
      decide

/-- Subdivisions by lists whose point sets have the same nonempty subsets are the same. -/
theorem isRationalSubdivision_congr {c : ℕ × List (List ℕ)} {P P' L L' : List (List ℕ)}
    (h : IsRationalSubdivision c P L) (hP : ∀ a ∈ P', a.length = c.1 + 1 ∧ a.sum ≠ 0)
    (hL : ∀ l ∈ L', ∀ j ∈ l, j < P'.length)
    (hinj : InjOn (point c.1 P') {j | ∃ l ∈ L', j ∈ l})
    (heq : ∀ s : Finset (Fin (c.1 + 1) → ℝ),
      (∃ l ∈ L, (s : Set (Fin (c.1 + 1) → ℝ)) ⊆ point c.1 P '' {j | j ∈ l}) ↔
        ∃ l ∈ L', (s : Set (Fin (c.1 + 1) → ℝ)) ⊆ point c.1 P' '' {j | j ∈ l}) :
    IsRationalSubdivision c P' L' := by
  obtain ⟨-, -, -, K, hK, hspace, hsub⟩ := h
  exact ⟨hP, hL, hinj, K, fun s => (hK s).trans (and_congr_right fun _ => heq s), hspace, hsub⟩

/-- A subdivision by a list with too few simplices is none: the first half alone. -/
theorem not_isRationalSubdivision_half :
    IsRationalSubdivision triangle (splitPoints 1 1) splitList ∧
      ¬ IsRationalSubdivision triangle (splitPoints 1 1) [[0, 1, 3]] := by
  classical
  refine ⟨isRationalSubdivision_split one_pos one_pos, ?_⟩
  rintro ⟨-, -, -, K, hK, hspace, -⟩
  obtain ⟨p0, p1, p2, p3⟩ := point_split 1 1
  have hmem : (![0, 0, 1] : Fin 3 → ℝ) ∈ K.space := by
    rw [hspace, mem_triangle]
    exact ⟨fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_three]⟩
  obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hmem
  obtain ⟨-, l, hl, hsl⟩ := (hK s).1 hs
  rw [List.mem_singleton] at hl
  subst hl
  have hsub : (s : Set (Fin 3 → ℝ)) ⊆ {![1, 0, 0], ![0, 1, 0], ![0, (1 : ℝ) / 2, 1 / 2]} := by
    refine hsl.trans ?_
    rintro _ ⟨j, hj, rfl⟩
    simp only [mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl <;> (simp [p0, p1, p3]; try norm_num)
  obtain ⟨u, v, w, he, hsum, hu, hv, hw, -⟩ := combination_left hsub hx
  have h1 := congrFun he 1
  have h2 := congrFun he 2
  simp at h1 h2
  linarith

/-- Overlapping simplices are no subdivision. -/
theorem not_isRationalSubdivision_overlap :
    ¬ IsRationalSubdivision triangle (splitPoints 1 1) [[0, 1, 2], [0, 1, 3]] := by
  classical
  rintro ⟨-, -, -, K, hK, -, -⟩
  obtain ⟨p0, p1, p2, p3⟩ := point_split 1 1
  have hs : ({point 2 (splitPoints 1 1) 1, point 2 (splitPoints 1 1) 2} : Finset _) ∈ K.faces :=
    (hK _).2 ⟨Finset.insert_nonempty _ _, [0, 1, 2], by simp, by
      simp only [Finset.coe_insert, Finset.coe_singleton, insert_subset_iff, singleton_subset_iff]
      exact ⟨⟨1, by simp, rfl⟩, ⟨2, by simp, rfl⟩⟩⟩
  have ht : ({point 2 (splitPoints 1 1) 3} : Finset _) ∈ K.faces :=
    (hK _).2 ⟨Finset.singleton_nonempty _, [0, 1, 3], by simp, by
      simp only [Finset.coe_singleton, singleton_subset_iff]
      exact ⟨3, by simp, rfl⟩⟩
  have hmid : point 2 (splitPoints 1 1) 3 ∈
      convexHull ℝ ({point 2 (splitPoints 1 1) 1, point 2 (splitPoints 1 1) 2} : Set _) := by
    rw [convexHull_pair]
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [p1, p2, p3]
    funext i
    fin_cases i <;> norm_num
  have h := K.inter_subset_convexHull hs ht
    ⟨by simpa using hmid, subset_convexHull ℝ _ (by simp)⟩
  have hempty : ((({point 2 (splitPoints 1 1) 1, point 2 (splitPoints 1 1) 2} : Finset _) :
      Set (Fin 3 → ℝ)) ∩ (({point 2 (splitPoints 1 1) 3} : Finset _) : Set (Fin 3 → ℝ))) = ∅ := by
    rw [p1, p2, p3]
    ext y
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_inter_iff, mem_insert_iff,
      mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
    rintro (rfl | rfl) e
    · have := congrFun e 2
      simp at this
      norm_num at this
    · have := congrFun e 1
      simp at this
      norm_num at this
  rw [hempty, convexHull_empty] at h
  exact h

/-- A point listed twice, numerators of the wrong number, numerators that are all zero, and a
missing point make no subdivision, though the simplices may be the right ones. -/
theorem not_isRationalSubdivision_data :
    IsRationalSubdivision triangle (splitPoints 1 1) splitList ∧
      ¬ IsRationalSubdivision triangle (splitPoints 1 1 ++ [[0, 1, 1]])
          [[0, 1, 3], [0, 4, 2]] ∧
      ¬ IsRationalSubdivision triangle [[1], [0, 1, 0], [0, 0, 1], [0, 1, 1]] splitList ∧
      ¬ IsRationalSubdivision triangle (splitPoints 1 1 ++ [[0, 0, 0]]) splitList ∧
      ¬ IsRationalSubdivision triangle [[1, 0, 0], [0, 1, 0], [0, 0, 1]] splitList := by
  refine ⟨isRationalSubdivision_split one_pos one_pos, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_⟩
  · exact absurd (h.2.2.1 ⟨[0, 1, 3], by simp, by simp⟩ ⟨[0, 4, 2], by simp, by simp⟩
      (rfl : point 2 (splitPoints 1 1 ++ [[0, 1, 1]]) 3 = point 2 _ 4)) (by norm_num)
  · simpa using (h.1 [1] (by simp)).1
  · exact (h.1 [0, 0, 0] (by simp)).2 rfl
  · exact absurd (h.2.1 [0, 1, 3] (by simp) 3 (by simp)) (by simp)

/-- The condition that each simplex lies in one of the complex follows from the rest: for the
points are nonnegative and a centre of each simplex lies in the space. -/
theorem subset_closedFace_of_space_eq {c : ℕ × List (List ℕ)} {P L : List (List ℕ)}
    (K : Geometry.SimplicialComplex ℝ (Fin (c.1 + 1) → ℝ))
    (hK : ∀ s : Finset (Fin (c.1 + 1) → ℝ), s ∈ K.faces ↔
      s.Nonempty ∧ ∃ l ∈ L, (s : Set (Fin (c.1 + 1) → ℝ)) ⊆ point c.1 P '' {j | j ∈ l})
    (hspace : K.space = tetrahedraSpace c) {s : Finset (Fin (c.1 + 1) → ℝ)} (hs : s ∈ K.faces) :
    ∃ l ∈ c.2, convexHull ℝ (s : Set (Fin (c.1 + 1) → ℝ)) ⊆
      closedFace (Finset.univ.filter fun v : Fin (c.1 + 1) => (v : ℕ) ∈ l) := by
  classical
  obtain ⟨hne, l₀, -, hsl⟩ := (hK s).1 hs
  have hnn : ∀ y ∈ s, ∀ v, 0 ≤ y v := fun y hy v => by
    obtain ⟨j, -, rfl⟩ := hsl hy
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hpos : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
  have hc : (∑ y ∈ s, (1 / (s.card : ℝ)) • y) ∈ tetrahedraSpace c := by
    rw [← hspace]
    refine K.convexHull_subset_space hs ((convex_convexHull ℝ _).sum_mem
      (fun _ _ => by positivity) ?_ fun y hy => subset_convexHull ℝ _ hy)
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp
  simp only [tetrahedraSpace, mem_iUnion] at hc
  obtain ⟨l, hl, -, hz⟩ := hc
  refine ⟨l, hl, fun x hx => ?_⟩
  have hspace' : x ∈ tetrahedraSpace c :=
    (Set.ext_iff.1 hspace x).1 (K.convexHull_subset_space hs hx)
  simp only [tetrahedraSpace, mem_iUnion] at hspace'
  obtain ⟨-, -, hstd, -⟩ := hspace'
  refine ⟨hstd, fun v hv => ?_⟩
  have hyv : ∀ y ∈ s, y v = 0 := fun y hy => by
    have hsum : ∑ z ∈ s, (1 / (s.card : ℝ)) * z v = 0 := by
      simpa [Finset.sum_apply] using hz v hv
    have := (Finset.sum_eq_zero_iff_of_nonneg fun z hz =>
      mul_nonneg (by positivity) (hnn z hz v)).1 hsum y hy
    simpa [hpos.ne'] using this
  obtain ⟨f, -, -, rfl⟩ := Finset.mem_convexHull'.1 hx
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun y hy => by simp [hyv y hy]

/-! ### Encodings -/

/-- An encoding determines the homeomorphism. -/
theorem eq_of_isEncodingOf {c : ℕ × List (List ℕ)}
    {e : List (List ℕ) × List (List ℕ) × List (List ℕ)}
    {f g : tetrahedraSpace c ≃ₜ tetrahedraSpace c} (hf : IsEncodingOf c e f)
    (hg : IsEncodingOf c e g) : f = g := by
  classical
  obtain ⟨⟨-, -, hinj, K, hK, hspace, -⟩, -, hfl⟩ := hf
  refine Homeomorph.ext fun x => Subtype.ext ?_
  have hx : (x : Fin (c.1 + 1) → ℝ) ∈ K.space := (Set.ext_iff.1 hspace _).2 x.2
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨-, l, hl, hsl⟩ := (hK s).1 hs
  obtain ⟨w, hw, hsum, hcomb⟩ := Finset.mem_convexHull'.1 hxs
  let W : ℕ → ℝ := fun j =>
    if j ∈ l ∧ point c.1 e.1 j ∈ s then w (point c.1 e.1 j) else 0
  have hW : ∀ j, 0 ≤ W j := fun j => by
    simp only [W]
    split_ifs with h
    · exact hw _ h.2
    · exact le_rfl
  have him : (l.toFinset.filter fun j => point c.1 e.1 j ∈ s).image (point c.1 e.1) = s := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
    refine ⟨fun ⟨j, hj, h⟩ => h ▸ hj.2, fun hy => ?_⟩
    obtain ⟨j, hj, rfl⟩ := hsl hy
    exact ⟨j, ⟨hj, hy⟩, rfl⟩
  have hinj' : InjOn (point c.1 e.1) ↑(l.toFinset.filter fun j => point c.1 e.1 j ∈ s) :=
    hinj.mono (fun j hj => ⟨l, hl, List.mem_toFinset.1 (Finset.mem_filter.1 hj).1⟩ :
      _ ⊆ {j | ∃ l ∈ e.2.2, j ∈ l})
  have h1 : ∑ j ∈ l.toFinset, W j = 1 := by
    rw [← hsum, ← him, Finset.sum_image hinj', Finset.sum_filter]
    exact Finset.sum_congr rfl fun j hj => by simp [W, List.mem_toFinset.1 hj]
  have h2 : (x : Fin (c.1 + 1) → ℝ) = ∑ j ∈ l.toFinset, W j • point c.1 e.1 j := by
    rw [← hcomb, ← him, Finset.sum_image hinj', Finset.sum_filter]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [W, List.mem_toFinset.1 hj, true_and]
      split_ifs <;> simp
  rw [hfl l hl W hW h1 x h2, hg.2.2 l hl W hW h1 x h2]

/-- The map that moves the midpoint of the edge opposite `0` to the point dividing it `1 : 2`. -/
noncomputable def bendFun (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0, x 1 + min (x 1) (x 2) / 3, x 2 - min (x 1) (x 2) / 3]

/-- Its inverse. -/
noncomputable def unbendFun (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![y 0, y 1 - min (y 1 / 4) (y 2 / 2), y 2 + min (y 1 / 4) (y 2 / 2)]

/-- The bend is continuous. -/
theorem continuous_bendFun : Continuous bendFun :=
  continuous_pi fun i => by fin_cases i <;> simp [bendFun] <;> fun_prop

/-- So is its inverse. -/
theorem continuous_unbendFun : Continuous unbendFun :=
  continuous_pi fun i => by fin_cases i <;> simp [unbendFun] <;> fun_prop

/-- The piecewise linear homeomorphism of the triangle that moves the midpoint. -/
noncomputable def bend : tetrahedraSpace triangle ≃ₜ tetrahedraSpace triangle where
  toFun x := ⟨bendFun x.1, by
    obtain ⟨hn, hs⟩ := mem_triangle.1 x.2
    rw [Fin.sum_univ_three] at hs
    have := hn 1; have := hn 2
    have := min_le_right (x.1 1) (x.1 2)
    have := le_min (hn 1) (hn 2)
    refine mem_triangle.2 ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [bendFun, -inf_le_iff, -le_inf_iff] <;> linarith [hn 0]
    · simp [bendFun, Fin.sum_univ_three]
      linarith⟩
  invFun y := ⟨unbendFun y.1, by
    obtain ⟨hn, hs⟩ := mem_triangle.1 y.2
    rw [Fin.sum_univ_three] at hs
    have := hn 1; have := hn 2
    have := min_le_left (y.1 1 / 4) (y.1 2 / 2)
    have : (0 : ℝ) ≤ min (y.1 1 / 4) (y.1 2 / 2) := le_min (by linarith) (by linarith)
    refine mem_triangle.2 ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [unbendFun, -inf_le_iff, -le_inf_iff] <;> linarith [hn 0]
    · simp [unbendFun, Fin.sum_univ_three]
      linarith⟩
  left_inv x := Subtype.ext <| funext fun i => by
    have key : min ((x.1 1 + min (x.1 1) (x.1 2) / 3) / 4)
        ((x.1 2 - min (x.1 1) (x.1 2) / 3) / 2) = min (x.1 1) (x.1 2) / 3 := by
      rcases le_total (x.1 1) (x.1 2) with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]
        ring
      · rw [min_eq_right h, min_eq_right (by linarith)]
        ring
    fin_cases i <;> simp [bendFun, unbendFun, key]
  right_inv y := Subtype.ext <| funext fun i => by
    have key : min (y.1 1 - min (y.1 1 / 4) (y.1 2 / 2))
        (y.1 2 + min (y.1 1 / 4) (y.1 2 / 2)) / 3 = min (y.1 1 / 4) (y.1 2 / 2) := by
      rcases le_total (y.1 1 / 4) (y.1 2 / 2) with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]
        ring
      · rw [min_eq_right h, min_eq_right (by linarith)]
        ring
    fin_cases i <;> simp [bendFun, unbendFun, key]
  continuous_toFun := by
    exact (continuous_bendFun.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    exact (continuous_unbendFun.comp continuous_subtype_val).subtype_mk _

/-- The two halves over the two points encode a homeomorphism, the bend, and do not encode the
identity. -/
theorem exists_isEncodingOf_bend :
    (∃ f, IsEncodingOf triangle (splitPoints 1 1, splitPoints 2 1, splitList) f) ∧
      ¬ IsEncodingOf triangle (splitPoints 1 1, splitPoints 2 1, splitList) (Homeomorph.refl _) := by
  obtain ⟨a0, a1, a2, a3⟩ := point_split 1 1
  obtain ⟨b0, b1, b2, b3⟩ := point_split 2 1
  have hbend : IsEncodingOf triangle (splitPoints 1 1, splitPoints 2 1, splitList) bend := by
    refine ⟨isRationalSubdivision_split one_pos one_pos,
      isRationalSubdivision_split two_pos one_pos, fun l hl w hw hsum x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    refine Eq.trans (show (bend x : Fin 3 → ℝ) = bendFun x.1 from rfl) ?_
    rw [hx]
    have := hw 0; have := hw 1; have := hw 2; have := hw 3
    rcases hl with rfl | rfl
    · simp [a0, a1, a3, b0, b1, b3, bendFun] at hsum ⊢
      rw [min_eq_right (by linarith)]
      constructor <;> ring
    · simp [a0, a2, a3, b0, b2, b3, bendFun] at hsum ⊢
      rw [min_eq_left (by linarith)]
      constructor <;> ring
  refine ⟨⟨bend, hbend⟩, fun h => ?_⟩
  have he := eq_of_isEncodingOf hbend h
  have hm : (![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) ∈ tetrahedraSpace triangle :=
    mem_triangle.2 ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  have h1 := congrFun (congrArg Subtype.val (congrArg (fun k => k ⟨_, hm⟩) he)) 1
  norm_num [bend, bendFun] at h1
  simp at h1

/-- The identity is encoded by a subdivision paired with itself. -/
theorem isEncodingOf_refl {c : ℕ × List (List ℕ)} {P L : List (List ℕ)}
    (h : IsRationalSubdivision c P L) : IsEncodingOf c (P, P, L) (Homeomorph.refl _) :=
  ⟨h, h, fun _ _ _ _ _ _ hx => hx⟩

end PLEncoding.Sanity

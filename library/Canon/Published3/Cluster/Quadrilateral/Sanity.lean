/-
Tests for the quiver of an `m`-triangulated quadrilateral.
-/
import Canon.Lemmas.Cluster.FrozenRankTwo
import Canon.Published3.Cluster.Quadrilateral

/-!
# Tests for `Canon.Published3.Cluster.Quadrilateral`

The two triangles are glued along the diagonal, the matrix of the quadrilateral is computed from
those of the triangles, and the steps of the flip make up the official mutation sequence.
-/

namespace Published3.Cluster

open _root_.Cluster

/-! ### The vertices -/

/-- Every vertex lies in one of the two triangles. -/
theorem exists_west_or_east : ∀ (m : ℕ) (p : QuadVertex m),
    (∃ q, QuadVertex.west q = p) ∨ ∃ q, QuadVertex.east q = p := by
  intro m p
  have := p.valid
  by_cases h : p.e = 0
  · exact .inl ⟨.of p.n p.s p.w (by omega), by ext <;> simp [QuadVertex.west, h]⟩
  · exact .inr ⟨.of p.s p.n p.e (by omega), by ext <;> simp [QuadVertex.east]; omega⟩

variable {m : ℕ}

/-- Different vertices of the triangle `NSW` are different in the quadrilateral. -/
theorem west_injective : Function.Injective (QuadVertex.west (m := m)) := fun p q h => by
  simp only [QuadVertex.west, QuadVertex.of.injEq] at h
  ext <;> omega

/-- Different vertices of the triangle `SNE` are different in the quadrilateral. -/
theorem east_injective : Function.Injective (QuadVertex.east (m := m)) := fun p q h => by
  simp only [QuadVertex.east, QuadVertex.of.injEq] at h
  ext <;> omega

/-- The triangles `NSW` and `SNE` have just the points of their common side `NS` in common, which
they pass in opposite directions. -/
theorem west_eq_east_iff (p q : TriangleVertex m) :
    QuadVertex.west p = QuadVertex.east q ↔ p.z = 0 ∧ q.z = 0 ∧ p.x = q.y := by
  have := p.valid
  have := q.valid
  simp only [QuadVertex.west, QuadVertex.east, QuadVertex.of.injEq]
  omega

/-- The `4`-triangulated quadrilateral has the `21` vertices of the figure of the source. -/
theorem card_quadVertex_four : Fintype.card (QuadVertex 4) = 21 := by decide +kernel

/-! ### Inner vertices -/

/-- A vertex is frozen if and only if it is on one of the four sides, that is, if its weights at the
two corners of the opposite side vanish. -/
theorem not_isInner_iff (p : QuadVertex m) :
    ¬ p.IsInner ↔ (p.s = 0 ∧ p.w = 0) ∨ (p.n = 0 ∧ p.w = 0) ∨ (p.n = 0 ∧ p.e = 0) ∨
      (p.s = 0 ∧ p.e = 0) := by
  have := p.valid
  unfold QuadVertex.IsInner
  omega

/-- The centre of the triangle `SNE` is inner for `m = 3`, and a point of the side `NE` is not. -/
theorem isInner_three : (QuadVertex.of 1 1 1 0 (by decide) : QuadVertex 3).IsInner ∧
    ¬ (QuadVertex.of 2 1 0 0 (by decide) : QuadVertex 3).IsInner := by
  decide

/-- Nine of the vertices of the `4`-triangulated quadrilateral are inner. -/
theorem card_isInner_four :
    (Finset.univ.filter fun p : QuadVertex 4 => p.IsInner).card = 9 := by
  decide +kernel

/-! ### The matrices -/

/-- A sum over the vertices of two triangles that are glued to one vertex. -/
theorem sum_elim_filter {α β J : Type*} [Fintype α] [Fintype β] [DecidableEq J] (f : α → J)
    (g : β → J) (a : J) (F : α ⊕ β → ℤ) :
    (∑ i with Sum.elim f g i = a, F i) =
      (∑ i with f i = a, F (.inl i)) + ∑ i with g i = a, F (.inr i) := by
  rw [Finset.sum_filter, Fintype.sum_sum_type, Finset.sum_filter, Finset.sum_filter]
  rfl

/-- An entry of the amalgamation is the sum of the entries of the two triangles. -/
theorem quadMatrix_apply (p r : QuadVertex m) :
    quadMatrix m p r =
      (∑ i with QuadVertex.west i = p, ∑ j with QuadVertex.west j = r, triangleMatrix m i j) +
        ∑ i with QuadVertex.east i = p, ∑ j with QuadVertex.east j = r, triangleMatrix m i j := by
  simp [quadMatrix, amalgamate, sum_elim_filter]

/-- In the triangle `NSW`, apart from the diagonal, the matrix is that of the triangle. -/
theorem quadMatrix_west_west {p r : TriangleVertex m} (h : p.z ≠ 0 ∨ r.z ≠ 0) :
    quadMatrix m (.west p) (.west r) = triangleMatrix m p r := by
  rw [quadMatrix_apply]
  simp only [west_injective.eq_iff, eq_comm (a := QuadVertex.east _), west_eq_east_iff]
  rcases h with h | h <;> simp [h, Finset.filter_eq']

/-- In the triangle `SNE`, apart from the diagonal, the matrix is that of the triangle. -/
theorem quadMatrix_east_east {p r : TriangleVertex m} (h : p.z ≠ 0 ∨ r.z ≠ 0) :
    quadMatrix m (.east p) (.east r) = triangleMatrix m p r := by
  rw [quadMatrix_apply]
  simp only [east_injective.eq_iff, west_eq_east_iff]
  rcases h with h | h <;> simp [h, Finset.filter_eq']

/-- No arrow crosses the diagonal. -/
theorem quadMatrix_west_east {p r : TriangleVertex m} (hp : p.z ≠ 0) (hr : r.z ≠ 0) :
    quadMatrix m (.west p) (.east r) = 0 := by
  rw [quadMatrix_apply]
  simp only [east_injective.eq_iff, west_injective.eq_iff,
    eq_comm (a := QuadVertex.east _) (b := QuadVertex.west _), west_eq_east_iff]
  simp [hp, hr]

/-- The entries of the matrix of a triangle on its side `AB`. -/
theorem triangleMatrix_side {p r : TriangleVertex m} (hp : p.z = 0) (hr : r.z = 0) :
    triangleMatrix m p r = (if p.x + 1 = r.x then 1 else 0) - if r.x + 1 = p.x then 1 else 0 := by
  have h {p r : TriangleVertex m} (hp : p.z = 0) (hr : r.z = 0) :
      triangleArrow p r = if r.x + 1 = p.x then 1 else 0 := by
    have := p.valid
    have := r.valid
    unfold triangleArrow
    by_cases h : r.x + 1 = p.x
    · rw [if_pos (.inl ⟨h, by omega, by omega⟩), if_pos (.inr (.inr ⟨hp, hr⟩)), if_pos h]
    · rw [if_neg (by omega), if_neg h]
  rw [triangleMatrix_apply, h hr hp, h hp hr]

/-- The dashed arrows along the diagonal cancel. -/
theorem quadMatrix_diagonal {p r : TriangleVertex m} (hp : p.z = 0) (hr : r.z = 0) :
    quadMatrix m (.west p) (.west r) = 0 := by
  have hv (q : TriangleVertex m) : q.y + q.x + q.z = m ∧ q.y < m ∧ q.x < m ∧ q.z < m := by
    have := q.valid
    omega
  have h {q : TriangleVertex m} (hq : q.z = 0) (i : TriangleVertex m) :
      QuadVertex.east i = QuadVertex.west q ↔ i = .of q.y q.x q.z (hv q) := by
    have := q.valid
    have := i.valid
    rw [eq_comm, west_eq_east_iff, TriangleVertex.ext_iff]
    simp only
    omega
  have := p.valid
  have := r.valid
  rw [quadMatrix_apply]
  simp only [west_injective.eq_iff, h hp, h hr, Finset.filter_eq', Finset.mem_univ, if_true,
    Finset.sum_singleton]
  rw [triangleMatrix_side hp hr,
    triangleMatrix_side (p := .of p.y p.x p.z (hv p)) (r := .of r.y r.x r.z (hv r)) hp hr]
  dsimp only
  split_ifs <;> omega

/-- The matrix is skew-symmetric. -/
theorem quadMatrix_skew (p r : QuadVertex m) : quadMatrix m p r = -quadMatrix m r p := by
  have h (f : TriangleVertex m → QuadVertex m) :
      (∑ i with f i = p, ∑ j with f j = r, triangleMatrix m i j) =
        -∑ i with f i = r, ∑ j with f j = p, triangleMatrix m i j := by
    simp only [triangleMatrix_apply, ← Finset.sum_neg_distrib, neg_sub]
    exact Finset.sum_comm
  rw [quadMatrix_apply, quadMatrix_apply, h, h]
  ring

/-- The exchange matrix is skew-symmetric. -/
theorem quadExchange_skew (p r : QuadVertex m) : quadExchange m p r = -quadExchange m r p := by
  simp only [quadExchange, Matrix.of_apply, quadMatrix_skew r p, Int.cast_neg, neg_div]

/-- A step inside a triangle counts twice. -/
theorem even_triangleMatrix {p r : TriangleVertex m}
    (h : ¬ ((p.x = 0 ∧ r.x = 0) ∨ (p.y = 0 ∧ r.y = 0) ∨ (p.z = 0 ∧ r.z = 0))) :
    Even (triangleMatrix m p r) := by
  have h' : ¬ ((r.x = 0 ∧ p.x = 0) ∨ (r.y = 0 ∧ p.y = 0) ∨ (r.z = 0 ∧ p.z = 0)) := by tauto
  rw [triangleMatrix_apply, triangleArrow, triangleArrow, if_neg h, if_neg h']
  split_ifs <;> decide

/-- The entries of the exchange matrix at an inner vertex are integers. -/
theorem exists_quadExchange_eq {p : QuadVertex m} (hp : p.IsInner) (r : QuadVertex m) :
    ∃ k : ℤ, quadExchange m p r = k := by
  suffices h : Even (quadMatrix m r p) by
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by simp [quadExchange, hk]⟩
  have hp' := hp
  unfold QuadVertex.IsInner at hp'
  by_cases h : (p.e = 0 ∧ p.w = 0) ∧ r.e = 0 ∧ r.w = 0
  · have h₁ : QuadVertex.west (.of p.n p.s 0 (by have := p.valid; omega)) = p := by
      ext <;> simp [QuadVertex.west, h]
    have h₂ : QuadVertex.west (.of r.n r.s 0 (by have := r.valid; omega)) = r := by
      ext <;> simp [QuadVertex.west, h]
    have h₃ := quadMatrix_diagonal (m := m) (p := .of r.n r.s 0 (by have := r.valid; omega))
      (r := .of p.n p.s 0 (by have := p.valid; omega)) rfl rfl
    rw [h₁, h₂] at h₃
    rw [h₃]
    exact Even.zero
  · rw [quadMatrix_apply, even_iff_two_dvd]
    refine dvd_add (Finset.dvd_sum fun i hi => Finset.dvd_sum fun j hj => ?_)
      (Finset.dvd_sum fun i hi => Finset.dvd_sum fun j hj => ?_) <;>
    · rw [Finset.mem_filter] at hi hj
      obtain ⟨-, rfl⟩ := hi
      obtain ⟨-, rfl⟩ := hj
      simp only [QuadVertex.west, QuadVertex.east, true_and, and_true] at h hp'
      exact even_iff_two_dvd.1 (even_triangleMatrix (by omega))

/-- For `m = 2` the quiver has the centre of the diagonal and the centres of the sides as vertices,
with two arrows to the centre and two from it; these are the entries for `NW` and `NE`. -/
theorem quadMatrix_two : quadMatrix 2 (.of 1 0 0 1 (by decide)) (.of 1 0 1 0 (by decide)) = 2 ∧
    quadMatrix 2 (.of 1 1 0 0 (by decide)) (.of 1 0 1 0 (by decide)) = -2 := by
  decide +kernel

/-- For `m = 2` there is an arrow from the centre of the diagonal to that of `NW`. -/
theorem quadExchange_two :
    quadExchange 2 (.of 1 0 1 0 (by decide)) (.of 1 0 0 1 (by decide)) = 1 := by
  simp only [quadExchange, Matrix.of_apply, quadMatrix_two.1]
  norm_num

/-- For `m = 3` there is a dashed arrow between the two vertices of the side `WN`, clockwise. -/
theorem quadExchange_three :
    quadExchange 3 (.of 1 0 0 2 (by decide)) (.of 2 0 0 1 (by decide)) = 1 / 2 := by
  have h : quadMatrix 3 (.of 2 0 0 1 (by decide)) (.of 1 0 0 2 (by decide)) = 1 := by
    decide +kernel
  simp only [quadExchange, Matrix.of_apply, h, Int.cast_one]

/-! ### Seeds -/

/-- The matrix of the quadrilateral is the exchange matrix of a seed of Fock and Goncharov, whose
frozen vertices are those on the sides. -/
theorem exists_seed_quadExchange : ∃ s : ClusterEnsemble.Seed (QuadVertex m),
    s.frozen = {p | ¬ p.IsInner} ∧ s.ε = quadExchange m ∧ ∀ p, s.d p = 1 := by
  refine ⟨{ frozen := {p | ¬ p.IsInner}
            ε := quadExchange m
            ε_int := fun p r h => ?_
            d := fun _ => 1
            d_pos := fun _ => one_pos
            gcd_d := fun ⟨p⟩ => Int.eq_one_of_dvd_one
              (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd)
              (Finset.gcd_dvd (f := fun _ => (1 : ℤ)) (Finset.mem_univ p))
            skew := fun p r => by simpa using quadExchange_skew p r }, rfl, rfl, fun _ => rfl⟩
  by_cases hp : p.IsInner
  · exact exists_quadExchange_eq hp r
  · obtain ⟨n, hn⟩ := exists_quadExchange_eq (not_not.1 fun hr => h ⟨hp, hr⟩) p
    exact ⟨-n, by rw [quadExchange_skew, hn, Int.cast_neg]⟩

/-- The standard basis of the free abelian group on the vertices is the basis of a seed of the
quiver. -/
theorem exists_isQuadSeed (m : ℕ) : ∃ s : ClusterEnsemble.LatticeSeed (QuadVertex m) (_ → ℤ),
    s.basis = Pi.basisFun ℤ _ ∧ IsQuadSeed s := by
  obtain ⟨t, ht, hε, hd⟩ := exists_seed_quadExchange (m := m)
  exact ⟨t.toLatticeSeed, rfl, ht, hd,
    (Matrix.ext (ClusterEnsemble.toSeed_toLatticeSeed_ε t)).trans hε⟩

/-- For `m = 2` the vector of the centre has the product `1` with that of the midpoint of `NW`. -/
theorem form_of_isQuadSeed {L : Type*} [AddCommGroup L]
    {s : ClusterEnsemble.LatticeSeed (QuadVertex 2) L} (hs : IsQuadSeed s) :
    s.form (s.basis (.of 1 0 1 0 (by decide))) (s.basis (.of 1 0 0 1 (by decide))) = 1 := by
  have h := congrFun₂ hs.2.2 (.of 1 0 1 0 (by decide)) (.of 1 0 0 1 (by decide))
  rw [quadExchange_two] at h
  simpa [ClusterEnsemble.LatticeSeed.toSeed, hs.2.1] using h

/-- For `m = 3` the two frozen vectors of the side `WN` have the product `1 / 2`. -/
theorem form_side_of_isQuadSeed {L : Type*} [AddCommGroup L]
    {s : ClusterEnsemble.LatticeSeed (QuadVertex 3) L} (hs : IsQuadSeed s) :
    s.form (s.basis (.of 1 0 0 2 (by decide))) (s.basis (.of 2 0 0 1 (by decide))) = 1 / 2 := by
  have h := congrFun₂ hs.2.2 (.of 1 0 0 2 (by decide)) (.of 2 0 0 1 (by decide))
  rw [quadExchange_three] at h
  simpa [ClusterEnsemble.LatticeSeed.toSeed, hs.2.1] using h

/-- A seed whose form vanishes is not a seed of the quiver. -/
theorem not_isQuadSeed {L : Type*} [AddCommGroup L]
    {s : ClusterEnsemble.LatticeSeed (QuadVertex 2) L} (h : s.form = 0) : ¬ IsQuadSeed s :=
  fun hs => by simpa [h] using form_of_isQuadSeed hs

/-! ### Steps of a flip -/

/-- The vertex `p` is a centre of a square of the step `i` if and only if `i` is one of the numbers
`d + 1, d + 3, …` for its distance `d` from the diagonal, as many as its smaller weight at `N` and
`S`. -/
theorem mem_flipStep_iff (i : ℕ) (p : QuadVertex m) :
    p ∈ flipStep m i ↔ ∃ t, p.e + p.w + 2 * t + 1 = i ∧ t < p.n ∧ t < p.s := by
  have := p.valid
  constructor
  · rintro ⟨k, a, b, hk, rfl⟩
    have := k.isLt
    have := a.isLt
    have := b.isLt
    unfold Flip.squareCentre
    split_ifs with h
    · refine ⟨a, ?_⟩
      simp only [QuadVertex.west]
      omega
    · refine ⟨k - a, ?_⟩
      simp only [QuadVertex.east]
      omega
  · rintro ⟨t, hi, hn, hs⟩
    rcases Nat.eq_zero_or_pos p.e with h | h
    · refine ⟨⟨i - 1, by omega⟩, ⟨t, by simp only; omega⟩, ⟨p.n - t - 1, by simp only; omega⟩,
        by simp only; omega, ?_⟩
      rw [Flip.squareCentre, dif_pos (by simp only; omega)]
      ext <;> simp only [QuadVertex.west] <;> omega
    · refine ⟨⟨i - 1, by omega⟩, ⟨p.e + t, by simp only; omega⟩, ⟨p.n - t - 1, by simp only; omega⟩,
        by simp only; omega, ?_⟩
      rw [Flip.squareCentre, dif_neg (by simp only; omega)]
      ext <;> simp only [QuadVertex.east] <;> omega

/-- For `m = 3` the first step mutates at the two points of the diagonal. -/
theorem mem_flipStep_three : (QuadVertex.of 2 0 1 0 (by decide) : QuadVertex 3) ∈ flipStep 3 1 :=
  (mem_flipStep_iff 1 _).2 ⟨0, rfl, by decide, by decide⟩

/-- The steps together mutate at the vertices of the official sequence of the flip. -/
theorem mem_mutations_iff (p : QuadVertex m) :
    p ∈ Flip.mutations QuadVertex.west QuadVertex.east ↔ ∃ i, p ∈ flipStep m i := by
  simp only [Flip.mutations, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, flipStep,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, a, b, h⟩
    exact ⟨_, k, a, b, rfl, h⟩
  · rintro ⟨-, k, a, b, -, h⟩
    exact ⟨k, a, b, h⟩

/-- The flip mutates at every inner vertex, and only at those. -/
theorem exists_mem_flipStep_iff (p : QuadVertex m) : (∃ i, p ∈ flipStep m i) ↔ p.IsInner := by
  simp only [mem_flipStep_iff]
  constructor
  · rintro ⟨i, t, -, hn, hs⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨hn, hs⟩
    exact ⟨_, 0, rfl, hn, hs⟩

/-- The first step consists of the inner vertices on the old diagonal. -/
theorem flipStep_one : flipStep m 1 = {p | p.IsInner ∧ p.e = 0 ∧ p.w = 0} := by
  ext p
  rw [mem_flipStep_iff]
  constructor
  · rintro ⟨t, hi, hn, hs⟩
    exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  · rintro ⟨⟨hn, hs⟩, he, hw⟩
    exact ⟨0, by omega, hn, hs⟩

/-- The last step consists of the inner vertices on the new diagonal. -/
theorem flipStep_last (hm : 1 < m) : flipStep m (m - 1) = {p | p.IsInner ∧ p.n = p.s} := by
  ext p
  have := p.valid
  rw [mem_flipStep_iff]
  constructor
  · rintro ⟨t, hi, hn, hs⟩
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · rintro ⟨⟨hn, hs⟩, h⟩
    exact ⟨p.n - 1, by omega, by omega, by omega⟩

end Published3.Cluster

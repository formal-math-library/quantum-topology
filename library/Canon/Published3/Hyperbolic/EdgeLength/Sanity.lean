/-
Tests of the edge lengths of a truncated tetrahedron.
-/
import Canon.Geometry.Hyperbolic.TruncatedTetrahedron.Volume.Sanity
import Canon.Lemmas.SharedLemmasB.UpperHalfSpaceIsometries
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Edges
import Canon.Published3.Hyperbolic.EdgeLength

/-!
# Tests of edge lengths

* The hyperbolic cosine of the length is given by the two vertices on the line of the edge.
* The length is positive unless the two faces are tangent.
* Values: the six edges of the regular truncated tetrahedron with the dihedral angles
  `arccos (41 / 59)` have the length `arcosh (41 / 23)`, those of the regular ideal octahedron have
  the length `0`.
-/

namespace Published3.TruncatedTetrahedron

open Real UpperHalfSpace UpperHalfSpace.TruncatedTetrahedron

/-- The hyperbolic cosine of the distance is the pairing of the vectors. -/
theorem cosh_hyperbolicDist (p q : UpperHalfSpace) :
    cosh (hyperbolicDist p q) = minkowskiPairing (toMinkowski p) (toMinkowski q) := by
  rw [← SharedLemmasB.HalfSpaceIsometries.dist_toCoord, cosh_dist_toCoord]

/-- The pairing of two points of a segment between two polar lines is at most that of its ends. -/
theorem pairing_le {r s C a b c d : ℝ} (hr : 0 < r) (hs : 0 < s) (hC : r * s < C)
    (h1 : 2 * C * a * b - r ^ 2 * a ^ 2 - s ^ 2 * b ^ 2 = 1)
    (h2 : 2 * C * c * d - r ^ 2 * c ^ 2 - s ^ 2 * d ^ 2 = 1)
    (ha : 0 ≤ C * b - r ^ 2 * a) (hb : 0 ≤ C * a - s ^ 2 * b) (hc : 0 ≤ C * d - r ^ 2 * c)
    (hd : 0 ≤ C * c - s ^ 2 * d) :
    C * (a * d + b * c) - r ^ 2 * a * c - s ^ 2 * b * d ≤ C / (r * s) := by
  have hrs : 0 < r * s := mul_pos hr hs
  have hC0 : 0 < C := hrs.trans hC
  set D := C ^ 2 - r ^ 2 * s ^ 2 with hD
  have hD0 : 0 < D := by
    rw [hD, show C ^ 2 - r ^ 2 * s ^ 2 = (C - r * s) * (C + r * s) by ring]
    exact mul_pos (sub_pos.2 hC) (by positivity)
  set x := C * b - r ^ 2 * a with hx
  set y := C * a - s ^ 2 * b with hy
  set z := C * d - r ^ 2 * c with hz
  set w := C * c - s ^ 2 * d with hw
  have e1 : s ^ 2 * x ^ 2 + 2 * C * x * y + r ^ 2 * y ^ 2 = D := by
    rw [hD, hx, hy]; linear_combination (C ^ 2 - r ^ 2 * s ^ 2) * h1
  have e2 : s ^ 2 * z ^ 2 + 2 * C * z * w + r ^ 2 * w ^ 2 = D := by
    rw [hD, hz, hw]; linear_combination (C ^ 2 - r ^ 2 * s ^ 2) * h2
  have n1 : 0 ≤ 2 * C * x * y := by positivity
  have n2 : 0 ≤ 2 * C * z * w := by positivity
  have n3 (t u : ℝ) : 0 ≤ t ^ 2 * u ^ 2 := by positivity
  have key (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h1 : s ^ 2 * u ^ 2 ≤ D) (h2 : r ^ 2 * v ^ 2 ≤ D) :
      r * s * (u * v) ≤ D := by
    refine le_of_sq_le_sq ?_ hD0.le
    calc (r * s * (u * v)) ^ 2 = (s ^ 2 * u ^ 2) * (r ^ 2 * v ^ 2) := by ring
      _ ≤ D * D := mul_le_mul h1 h2 (by positivity) hD0.le
      _ = D ^ 2 := by ring
  have k1 := key x w ha hd (by linarith [n3 r y]) (by linarith [n3 s z])
  have k2 := key z y hc hb (by linarith [n3 r w]) (by linarith [n3 s x])
  have h0 : 0 ≤ r * s * (x * w) := by positivity
  have h0' : 0 ≤ r * s * (z * y) := by positivity
  have e3 : x * w - z * y = -D * (a * d - b * c) := by rw [hx, hw, hz, hy, hD]; ring
  have k3 : (r * s) ^ 2 * (a * d - b * c) ^ 2 ≤ 1 := by
    have h : (r * s * (x * w) - r * s * (z * y)) ^ 2 ≤ D ^ 2 :=
      sq_le_sq' (by linarith) (by linarith)
    have h' : (r * s * (x * w) - r * s * (z * y)) ^ 2 =
        D ^ 2 * ((r * s) ^ 2 * (a * d - b * c) ^ 2) := by
      rw [← mul_sub, e3]; ring
    rw [h'] at h
    exact le_of_mul_le_mul_left (h.trans_eq (mul_one _).symm) (by positivity : 0 < D ^ 2)
  refine le_of_sq_le_sq ?_ (by positivity)
  have e4 : (C * (a * d + b * c) - r ^ 2 * a * c - s ^ 2 * b * d) ^ 2 =
      1 + D * (a * d - b * c) ^ 2 := by
    rw [hD]
    linear_combination (2 * C * c * d - r ^ 2 * c ^ 2 - s ^ 2 * d ^ 2) * h1 + h2
  rw [e4, div_pow, le_div_iff₀ (by positivity)]
  calc (1 + D * (a * d - b * c) ^ 2) * (r * s) ^ 2
      = (r * s) ^ 2 + D * ((r * s) ^ 2 * (a * d - b * c) ^ 2) := by ring
    _ ≤ (r * s) ^ 2 + D * 1 := by gcongr
    _ = C ^ 2 := by rw [hD]; ring

variable (T : UpperHalfSpace.TruncatedTetrahedron)

/-- The distance is not negative. -/
theorem hyperbolicDist_nonneg (p q : UpperHalfSpace) : 0 ≤ hyperbolicDist p q :=
  SharedLemmasB.HalfSpaceIsometries.dist_toCoord p q ▸ dist_nonneg

/-- The hyperbolic cosine of the length in terms of the scaled vertices. -/
theorem cosh_edgeLength_dualVertex (e : Equiv.Perm (Fin 4)) :
    cosh (edgeLength T (e 0) (e 1)) =
      minkowskiPairing (T.dualVertex (e 2)) (T.dualVertex (e 3)) /
        (√(-minkowskiPairing (T.dualVertex (e 2)) (T.dualVertex (e 2))) *
          √(-minkowskiPairing (T.dualVertex (e 3)) (T.dualVertex (e 3)))) := by
  have hne : (e 2 : Fin 4) ≠ e 3 := e.injective.ne (by decide)
  set v := T.dualVertex
  set A := minkowskiPairing (v (e 2)) (v (e 2)) with hA
  set B := minkowskiPairing (v (e 3)) (v (e 3)) with hB
  set C := minkowskiPairing (v (e 2)) (v (e 3)) with hC
  have hA0 : A < 0 := T.minkowskiPairing_dualVertex_self_neg _
  have hB0 : B < 0 := T.minkowskiPairing_dualVertex_self_neg _
  have hCb := T.dualVertex_pairing_bounds hne
  have hC0 : 0 < C := hCb.1
  set r := √(-A) with hr
  set s := √(-B) with hs
  have hr0 : 0 < r := Real.sqrt_pos.2 (neg_pos.2 hA0)
  have hs0 : 0 < s := Real.sqrt_pos.2 (neg_pos.2 hB0)
  have hrA : r ^ 2 = -A := Real.sq_sqrt (neg_nonneg.2 hA0.le)
  have hsB : s ^ 2 = -B := Real.sq_sqrt (neg_nonneg.2 hB0.le)
  have hrs : r * s ≤ C := by
    refine le_of_sq_le_sq ?_ hC0.le
    rw [mul_pow, hrA, hsB, neg_mul_neg]
    exact hCb.2
  have hpair (a b c d : ℝ) : minkowskiPairing (a • v (e 2) + b • v (e 3))
      (c • v (e 2) + d • v (e 3)) = C * (a * d + b * c) - r ^ 2 * a * c - s ^ 2 * b * d := by
    rw [hrA, hsB]
    simp only [hA, hB, hC, minkowskiPairing, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hv2 (a b : ℝ) : minkowskiPairing (a • v (e 2) + b • v (e 3)) (v (e 2)) =
      C * b - r ^ 2 * a := by
    have h := hpair a b 1 0
    simp only [one_smul, zero_smul, add_zero] at h
    rw [h]; ring
  have hv3 (a b : ℝ) : minkowskiPairing (a • v (e 2) + b • v (e 3)) (v (e 3)) =
      C * a - s ^ 2 * b := by
    have h := hpair a b 0 1
    simp only [one_smul, zero_smul, zero_add] at h
    rw [h]; ring
  -- the points of the edge
  have hedge (x : UpperHalfSpace) (hx : x ∈ T.edge (e 0) (e 1)) : ∃ a b : ℝ,
      toMinkowski x = a • v (e 2) + b • v (e 3) ∧
        2 * C * a * b - r ^ 2 * a ^ 2 - s ^ 2 * b ^ 2 = 1 ∧
          0 ≤ C * b - r ^ 2 * a ∧ 0 ≤ C * a - s ^ 2 * b := by
    obtain ⟨⟨hx, h0⟩, -, h1⟩ := hx
    rw [T.toSet_eq, Set.mem_ofPred_eq] at hx
    set a := minkowskiPairing (toMinkowski x) (T.unitNormal (e 2))
    set b := minkowskiPairing (toMinkowski x) (T.unitNormal (e 3))
    have hX : toMinkowski x = a • v (e 2) + b • v (e 3) := by
      conv_lhs => rw [← T.sum_pairing_smul_dualVertex (toMinkowski x)]
      rw [← Equiv.sum_comp e, Fin.sum_univ_four]
      simp [unitNormal, minkowskiPairing_smul_right, h0, h1, v, a, b]
    refine ⟨a, b, hX, ?_, hv2 a b ▸ hX ▸ (hx (e 2)).2, hv3 a b ▸ hX ▸ (hx (e 3)).2⟩
    have h := hpair a b a b
    rw [← hX, toMinkowski_self] at h
    linear_combination -h
  rcases hrs.eq_or_lt with heq | hlt
  · have hempty : T.edge (e 0) (e 1) = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨a, b, -, h, -⟩ := hedge x hx
      rw [← heq] at h
      nlinarith [sq_nonneg (r * a - s * b)]
    rw [← heq, div_self (mul_pos hr0 hs0).ne', edgeLength, hempty]
    simp
  -- the ends of the edge
  have hex (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
      (h : 2 * C * a * b - r ^ 2 * a ^ 2 - s ^ 2 * b ^ 2 = 1) (h2 : 0 ≤ C * b - r ^ 2 * a)
      (h3 : 0 ≤ C * a - s ^ 2 * b) :
      ∃ x ∈ T.edge (e 0) (e 1), toMinkowski x = a • v (e 2) + b • v (e 3) := by
    have hXX := hpair a b a b
    rw [show C * (a * b + b * a) - r ^ 2 * a * a - s ^ 2 * b * b = 1 by linear_combination h] at hXX
    have hX0 : 0 < (a • v (e 2) + b • v (e 3)) 0 := by
      refine (minkowskiPairing_pos_iff T.axis_self_pos (hXX.symm ▸ one_pos) T.axis_zero_pos).1 ?_
      rw [minkowskiPairing_add_right, minkowskiPairing_smul_right, minkowskiPairing_smul_right]
      have := T.axis_dualVertex_pos (e 2); have := T.axis_dualVertex_pos (e 3)
      positivity
    obtain ⟨x, hx⟩ := exists_toMinkowski_eq hXX hX0
    have hn (i : Fin 4) : minkowskiPairing (toMinkowski x) (T.unitNormal i) =
        a * (if e 2 = i then 1 else 0) + b * (if e 3 = i then 1 else 0) := by
      rw [hx, minkowskiPairing_add_left, minkowskiPairing_smul_left, minkowskiPairing_smul_left,
        T.minkowskiPairing_dualVertex_unitNormal, T.minkowskiPairing_dualVertex_unitNormal]
    have hmem : x ∈ T.toSet := by
      rw [T.toSet_eq, Set.mem_ofPred_eq]
      refine fun i => ⟨by rw [hn]; split_ifs <;> positivity, ?_⟩
      rw [hx]
      by_cases i2 : i = e 2
      · rwa [i2, hv2]
      by_cases i3 : i = e 3
      · rwa [i3, hv3]
      have := (T.dualVertex_pairing_bounds (Ne.symm i2)).1
      have := (T.dualVertex_pairing_bounds (Ne.symm i3)).1
      rw [minkowskiPairing_add_left, minkowskiPairing_smul_left, minkowskiPairing_smul_left]
      positivity
    have hzero (i : Fin 4) (i2 : e 2 ≠ i) (i3 : e 3 ≠ i) :
        minkowskiPairing (toMinkowski x) (T.normal i) = 0 := by
      have h := hn i
      rw [if_neg i2, if_neg i3, unitNormal, minkowskiPairing_smul_right] at h
      simpa [(T.sqrt_neg_normal_pos i).ne'] using h
    exact ⟨x, ⟨⟨hmem, hzero _ (e.injective.ne (by decide)) (e.injective.ne (by decide))⟩, hmem,
      hzero _ (e.injective.ne (by decide)) (e.injective.ne (by decide))⟩, hx⟩
  have hD0 : 0 < C ^ 2 - r ^ 2 * s ^ 2 := by
    rw [show C ^ 2 - r ^ 2 * s ^ 2 = (C - r * s) * (C + r * s) by ring]
    exact mul_pos (sub_pos.2 hlt) (by positivity)
  set m := √(C ^ 2 - r ^ 2 * s ^ 2) with hm
  have hm0 : 0 < m := Real.sqrt_pos.2 hD0
  have hm2 : m ^ 2 = C ^ 2 - r ^ 2 * s ^ 2 := Real.sq_sqrt hD0.le
  obtain ⟨x, hx, hxe⟩ := hex (C / (r * m)) (r / m) (by positivity) (by positivity)
    (by field_simp; linear_combination -hm2) (by field_simp; simp)
    (by field_simp; nlinarith)
  obtain ⟨y, hy, hye⟩ := hex (s / m) (C / (s * m)) (by positivity) (by positivity)
    (by field_simp; linear_combination -hm2) (by field_simp; nlinarith)
    (by field_simp; simp)
  have hxy : cosh (hyperbolicDist x y) = C / (r * s) := by
    rw [cosh_hyperbolicDist, hxe, hye, hpair]
    field_simp
    linear_combination -hm2
  have hmax : IsGreatest {d | ∃ p ∈ T.edge (e 0) (e 1), ∃ q ∈ T.edge (e 0) (e 1),
      hyperbolicDist p q = d} (hyperbolicDist x y) := by
    refine ⟨⟨x, hx, y, hy, rfl⟩, ?_⟩
    rintro _ ⟨p, hp, q, hq, rfl⟩
    obtain ⟨a, b, hpe, h1, h2, h3⟩ := hedge p hp
    obtain ⟨c, d, hqe, h4, h5, h6⟩ := hedge q hq
    have h := pairing_le hr0 hs0 hlt h1 h4 h2 h3 h5 h6
    rw [← hpair, ← hpe, ← hqe, ← cosh_hyperbolicDist, ← hxy, cosh_le_cosh] at h
    rwa [abs_of_nonneg (hyperbolicDist_nonneg _ _), abs_of_nonneg (hyperbolicDist_nonneg _ _)] at h
  rw [edgeLength, hmax.csSup_eq, hxy]

/-- **The hyperbolic cosine of an edge length** is given by the two vertices outside the ball which
lie on the line of the edge: for the faces `e 0` and `e 1` these are the vertices `e 2` and
`e 3`. -/
theorem cosh_edgeLength (e : Equiv.Perm (Fin 4)) :
    cosh (edgeLength T (e 0) (e 1)) = minkowskiPairing (T.vertex (e 2)) (T.vertex (e 3)) /
      √(minkowskiPairing (T.vertex (e 2)) (T.vertex (e 2)) *
        minkowskiPairing (T.vertex (e 3)) (T.vertex (e 3))) := by
  have h (t : Fin 4) : T.vertex t =
      minkowskiPairing (T.vertex t) (T.unitNormal t) • T.dualVertex t := by
    rw [dualVertex, smul_inv_smul₀ (T.vertex_unitNormal_pos t).ne']
  have h2 := T.vertex_unitNormal_pos (e 2)
  have h3 := T.vertex_unitNormal_pos (e 3)
  set κ := minkowskiPairing (T.vertex (e 2)) (T.unitNormal (e 2))
  set μ := minkowskiPairing (T.vertex (e 3)) (T.unitNormal (e 3))
  have h4 := T.minkowskiPairing_dualVertex_self_neg (e 2)
  have h5 := T.minkowskiPairing_dualVertex_self_neg (e 3)
  rw [cosh_edgeLength_dualVertex, h (e 2), h (e 3)]
  simp only [minkowskiPairing_smul_left, minkowskiPairing_smul_right]
  set A := minkowskiPairing (T.dualVertex (e 2)) (T.dualVertex (e 2))
  set B := minkowskiPairing (T.dualVertex (e 3)) (T.dualVertex (e 3))
  rw [show κ * (κ * A) * (μ * (μ * B)) = (κ * μ) ^ 2 * (-A * -B) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos h2 h3).le, Real.sqrt_mul (neg_pos.2 h4).le]
  change _ = μ * (κ * _) / _
  rw [← mul_assoc, mul_comm μ κ, mul_div_mul_left _ _ (mul_pos h2 h3).ne']

/-- Lengths are not negative. -/
theorem edgeLength_nonneg (i j : Fin 4) : 0 ≤ edgeLength T i j :=
  Real.sSup_nonneg <| by
    rintro _ ⟨p, -, q, -, rfl⟩
    exact hyperbolicDist_nonneg p q

/-- An edge has a positive length exactly if it has a point in hyperbolic space. -/
theorem edgeLength_pos_iff {i j : Fin 4} (hij : i ≠ j) :
    0 < edgeLength T i j ↔ (T.edge i j).Nonempty := by
  constructor
  · intro h
    by_contra he
    rw [edgeLength, Set.not_nonempty_iff_eq_empty.1 he] at h
    simp at h
  · intro h
    obtain ⟨k, hik, hjk⟩ : ∃ k, i ≠ k ∧ j ≠ k := by
      clear h hij
      revert i j
      decide
    obtain ⟨e, rfl, rfl, -⟩ := exists_perm_apply_zero_one_two hij hik hjk
    rw [edge_nonempty_iff_normalGram T hij] at h
    have hne : (e 2 : Fin 4) ≠ e 3 := e.injective.ne (by decide)
    have hA := neg_pos.2 (T.minkowskiPairing_dualVertex_self_neg (e 2))
    have hB := neg_pos.2 (T.minkowskiPairing_dualVertex_self_neg (e 3))
    have hC := (T.dualVertex_pairing_bounds hne).1
    have h1 := T.one_sub_normalGram_sq e ▸ sub_pos.2 h
    have h2 := sub_pos.1 (pos_of_mul_pos_right h1 (neg_pos.2 T.det_normalGram_neg).le)
    refine lt_of_le_of_ne (edgeLength_nonneg T _ _) fun h0 => ?_
    have h3 := cosh_edgeLength_dualVertex T e
    rw [← h0, cosh_zero, eq_comm, ← Real.sqrt_mul hA.le, div_eq_one_iff_eq
      (Real.sqrt_pos.2 (mul_pos hA hB)).ne', neg_mul_neg] at h3
    rw [h3, Real.sq_sqrt (neg_mul_neg (_ : ℝ) _ ▸ (mul_pos hA hB).le)] at h2
    exact h2.false

/-- The edges of a regular truncated tetrahedron. -/
theorem cosh_edgeLength_cube {a : ℝ} (h0 : 1 / 3 < a ^ 2) (hp : 0 < a) (h1 : a ≤ 1) {i j : Fin 4}
    (hij : i ≠ j) :
    cosh (edgeLength (TruncatedTetrahedronSanity.cube a h0 hp h1) i j) =
      (1 + a ^ 2) / (3 * a ^ 2 - 1) := by
  obtain ⟨k, hik, hjk⟩ : ∃ k, i ≠ k ∧ j ≠ k := by
    clear h0 h1 hp
    revert i j
    decide
  obtain ⟨e, rfl, rfl, -⟩ := exists_perm_apply_zero_one_two hij hik hjk
  have hpair (s t : Fin 4) :
      minkowskiPairing ((TruncatedTetrahedronSanity.cube a h0 hp h1).vertex s)
        ((TruncatedTetrahedronSanity.cube a h0 hp h1).vertex t) =
          1 - a ^ 2 * if s = t then 3 else -1 := by
    rw [← TruncatedTetrahedronSanity.signs_dot]
    simp [TruncatedTetrahedronSanity.cube, minkowskiPairing]
    ring
  have h : 0 < 3 * a ^ 2 - 1 := by linarith
  rw [cosh_edgeLength, hpair, hpair, hpair, if_pos rfl, if_pos rfl,
    if_neg (e.injective.ne (by decide)),
    show (1 - a ^ 2 * 3) * (1 - a ^ 2 * 3) = (3 * a ^ 2 - 1) ^ 2 by ring, Real.sqrt_sq h.le]
  ring

/-- The edges of the regular truncated tetrahedron with the dihedral angles `arccos (41 / 59)`. -/
theorem edgeLength_compactExample {i j : Fin 4} (hij : i ≠ j) :
    edgeLength TruncatedTetrahedronSanity.compactExample i j = arcosh (41 / 23) := by
  have h := cosh_edgeLength_cube (a := 4 / 5) (by norm_num) (by norm_num) (by norm_num) hij
  rw [← arcosh_cosh (edgeLength_nonneg _ i j), TruncatedTetrahedronSanity.compactExample, h]
  norm_num

/-- The edges of the regular ideal octahedron, which lie at infinity. -/
theorem edgeLength_ideal {i j : Fin 4} (hij : i ≠ j) :
    edgeLength TruncatedTetrahedronSanity.ideal i j = 0 := by
  have h := cosh_edgeLength_cube (a := 1) (by norm_num) one_pos le_rfl hij
  rw [← arcosh_cosh (edgeLength_nonneg _ i j), TruncatedTetrahedronSanity.ideal, h]
  norm_num

end Published3.TruncatedTetrahedron

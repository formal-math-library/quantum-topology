import Canon.Published2.Farey.Edge
import Canon.Lemmas.FareySet.FareyTriangulation

/-!
# Tests for the edges and triangles of the Farey tessellation

The edges are the images of the edge from `∞` to `0` under the modular group. The point at infinity
is joined exactly to the integers, and the two ends of an edge are joined to their mediant. Edges
do not cross, and two cusps that are not joined are separated by an edge.

The modular group permutes the triangles, and the rotation of order three of the first triangle
turns the numbering of the vertices. The triangles are exactly the triples of cusps that are joined
pairwise, and each is given by two opposite matrices.
-/

namespace Published2.FareyEdgeTests

open Published2.Farey FareySet.Modular
open scoped MatrixGroups

/-- The modular group permutes the edges. -/
theorem isEdge_smul_iff (g : SL(2, ℤ)) (x y : Cusp) : IsEdge (g • x) (g • y) ↔ IsEdge x y := by
  rw [IsEdge, IsEdge, abs_det_vec_smul]

/-- The edges are the images of the edge from `∞` to `0` under the modular group. -/
theorem isEdge_iff_exists_smul (x y : Cusp) :
    IsEdge x y ↔ ∃ g : SL(2, ℤ), g • infty = x ∧ g • ofRat 0 = y := by
  refine ⟨exists_smul_infty_zero, ?_⟩
  rintro ⟨g, rfl, rfl⟩
  rw [isEdge_smul_iff]
  simp [IsEdge, vec_infty, vec_ofRat, det]

/-- The point at infinity is joined to the integers and to no other rational number. -/
theorem isEdge_infty_iff (r : ℚ) : IsEdge infty (ofRat r) ↔ r.den = 1 := by
  simp [IsEdge, vec_infty, vec_ofRat, det]

/-- The two ends `p / q` and `r / s` of an edge are joined to their mediant
`(p + r) / (q + s)`. -/
theorem isEdge_mediant {p q r s : ℤ} (h : p * s - q * r = 1) :
    IsEdge (ofVec (p, q)) (ofVec (r, s)) ∧ IsEdge (ofVec (p, q)) (ofVec (p + r, q + s)) ∧
      IsEdge (ofVec (p + r, q + s)) (ofVec (r, s)) := by
  have h1 : IsCoprime p q := ⟨s, -r, by linear_combination h⟩
  have h2 : IsCoprime r s := ⟨-q, p, by linear_combination h⟩
  have h3 : IsCoprime (p + r) (q + s) := ⟨s, -r, by linear_combination h⟩
  simp only [IsEdge]
  rw [abs_det_vec_ofVec h1 h2, abs_det_vec_ofVec h1 h3, abs_det_vec_ofVec h3 h2]
  have e1 : det (p, q) (r, s) = 1 := by simp only [det]; linear_combination h
  have e2 : det (p, q) (p + r, q + s) = 1 := by simp only [det]; linear_combination h
  have e3 : det (p + r, q + s) (r, s) = 1 := by simp only [det]; linear_combination h
  rw [e1, e2, e3]
  exact ⟨abs_one, abs_one, abs_one⟩

/-- The numbers `1 / 3` and `1 / 2` are joined, while `0` and `2 / 5` are not. -/
theorem isEdge_third_half_and_not : IsEdge (ofRat (1 / 3)) (ofRat (1 / 2)) ∧
    ¬ IsEdge (ofRat 0) (ofRat (2 / 5)) := by
  constructor <;> norm_num [IsEdge, vec_ofRat, det]

/-- Two edges do not cross. -/
theorem not_linked {a b c d : Cusp} (h1 : IsEdge a b) (h2 : IsEdge c d) :
    ¬ (sbtw a c b ∧ sbtw b d a) :=
  fun h => not_linked_of_abs_det_eq_one h1 h2 h.1 h.2

/-- Two different cusps that are not joined are separated by an edge. -/
theorem exists_linked {a b : Cusp} (hab : a ≠ b) (h : ¬ IsEdge a b) :
    ∃ c d : Cusp, IsEdge c d ∧ sbtw a c b ∧ sbtw b d a :=
  exists_linked_abs_det_eq_one hab h

/-- The first triangle has the vertices `∞`, `0` and `1`. -/
theorem triangleVertex_one :
    triangleVertex 1 0 = infty ∧ triangleVertex 1 1 = ofRat 0 ∧ triangleVertex 1 2 = ofRat 1 := by
  simp [triangleVertex]

/-- The modular group permutes the triangles. -/
theorem triangleVertex_mul (g h : SL(2, ℤ)) (k : Fin 3) :
    triangleVertex (g * h) k = g • triangleVertex h k :=
  mul_smul g h _

/-- The rotation of order three of the first triangle, `z ↦ 1 / (1 - z)`. -/
def turn : SL(2, ℤ) :=
  ⟨!![0, 1; -1, 1], by simp [Matrix.det_fin_two]⟩

/-- The rotation carries `∞` to `0`, `0` to `1` and `1` to `∞`. -/
theorem turn_smul : turn • infty = ofRat 0 ∧ turn • ofRat 0 = ofRat 1 ∧ turn • ofRat 1 = infty := by
  refine ⟨?_, ?_, ?_⟩
  · rw [smul_def, vec_infty]
    simp [act, turn, ofVec]
  · rw [smul_def, vec_ofRat]
    simp [act, turn, ofVec]
  · rw [smul_def, vec_ofRat]
    simp [act, turn, ofVec]

/-- The vertices of the triangle of `g` are the images of `∞` under the products of `g` with the
powers of the rotation. -/
theorem triangleVertex_eq_pow (g : SL(2, ℤ)) (k : Fin 3) :
    triangleVertex g k = (g * turn ^ (k : ℕ)) • infty := by
  obtain ⟨h0, h1, -⟩ := turn_smul
  fin_cases k
  · simp [triangleVertex]
  · simp [triangleVertex, mul_smul, h0]
  · simp [triangleVertex, mul_smul, pow_two, h0, h1]

/-- Multiplication by the rotation changes only the numbering of the vertices. -/
theorem triangleVertex_mul_turn (g : SL(2, ℤ)) (k : Fin 3) :
    triangleVertex (g * turn) k = triangleVertex g (k + 1) := by
  obtain ⟨h0, h1, h2⟩ := turn_smul
  fin_cases k <;> simp [triangleVertex, mul_smul, h0, h1, h2]

/-- The vertices of a triangle are joined by edges. -/
theorem isEdge_triangleVertex (g : SL(2, ℤ)) (k : Fin 3) :
    IsEdge (triangleVertex g k) (triangleVertex g (k + 1)) := by
  rw [triangleVertex, triangleVertex, isEdge_smul_iff]
  fin_cases k <;> simp [IsEdge, vec_infty, vec_ofRat, det]

/-- The vertices of a triangle are in counterclockwise order. -/
theorem sbtw_triangleVertex (g : SL(2, ℤ)) :
    sbtw (triangleVertex g 0) (triangleVertex g 1) (triangleVertex g 2) := by
  rw [triangleVertex, triangleVertex, triangleVertex, sbtw_smul_iff, sbtw_iff_det]
  simp [vec_infty, vec_ofRat, det]

/-- Three cusps in counterclockwise order that are joined pairwise are the vertices of a triangle,
and the element of the modular group is unique up to its sign. -/
theorem exists_triangleVertex {a b c : Cusp} (h : sbtw a b c) (hab : IsEdge a b)
    (hbc : IsEdge b c) (hca : IsEdge c a) :
    ∃ g : SL(2, ℤ), ∀ g' : SL(2, ℤ),
      (triangleVertex g' 0 = a ∧ triangleVertex g' 1 = b ∧ triangleVertex g' 2 = c) ↔
        g' = g ∨ g' = -g := by
  obtain ⟨g, rfl, rfl⟩ := (isEdge_iff_exists_smul a b).1 hab
  obtain ⟨x, rfl⟩ : ∃ x, g • x = c := ⟨g⁻¹ • c, smul_inv_smul g c⟩
  rw [isEdge_smul_iff] at hbc hca
  rw [sbtw_smul_iff] at h
  have hx : x = ofRat 1 := by
    induction x using cusp_cases with
    | hp => exact absurd hca (by simp [IsEdge, det_self])
    | hv r =>
      rw [sbtw_iff_det] at h
      simp only [IsEdge, vec_infty, vec_ofRat, det, Rat.num_zero, Rat.den_zero, mul_zero, mul_one,
        zero_mul, one_mul, zero_sub, sub_zero, abs_neg, Nat.cast_one, Nat.abs_cast] at h hbc hca
      have h1 : r.num = 1 := by
        rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).1 hbc with h1 | h1
        · exact h1
        · rw [h1, hca] at h
          norm_num at h
      exact congrArg ofRat (Rat.ext h1 (by exact_mod_cast hca))
  subst hx
  refine ⟨g, fun g' => ⟨fun ⟨h0, h1, _⟩ => ?_, ?_⟩⟩
  · have h0' : (g⁻¹ * g') • infty = infty := by
      rw [mul_smul, show g' • infty = g • infty from h0, inv_smul_smul]
    have h1' : (g⁻¹ * g') • ofRat 0 = ofRat 0 := by
      rw [mul_smul, show g' • ofRat 0 = g • ofRat 0 from h1, inv_smul_smul]
    obtain ⟨hd, h01, h10⟩ := eq_one_or_eq_neg_one_of_smul_eq _ (ofRat_ne_infty 0).symm h0' h1'
    rcases hd with ⟨h00, h11⟩ | ⟨h00, h11⟩
    · exact Or.inl (inv_mul_eq_one.1 (eq_one_of_apply h00 h01 h10 h11)).symm
    · have key (u : SL(2, ℤ)) (h00 : u 0 0 = -1) (h01 : u 0 1 = 0) (h10 : u 1 0 = 0)
          (h11 : u 1 1 = -1) : -u = 1 :=
        eq_one_of_apply (by simp [h00]) (by simp [h01]) (by simp [h10]) (by simp [h11])
      have hg := key _ h00 h01 h10 h11
      rw [← mul_neg, inv_mul_eq_one] at hg
      exact Or.inr (by rw [hg, neg_neg])
  · rintro (rfl | rfl)
    · exact ⟨rfl, rfl, rfl⟩
    · have hneg (x : Cusp) : (-g) • x = g • x := by
        rw [smul_def, smul_def, show act (-g) (vec x) = -act g (vec x) by
          ext <;> simp [act] <;> ring, ofVec_neg]
      exact ⟨hneg _, hneg _, hneg _⟩

end Published2.FareyEdgeTests

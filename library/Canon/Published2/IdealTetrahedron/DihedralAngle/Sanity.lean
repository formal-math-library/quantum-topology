/-
Tests for the faces, the edge invariants and the dihedral angles of ideal tetrahedra.
-/
import Canon.Geometry.Hyperbolic.TetrahedronShape.Sanity
import Canon.Geometry.Tetrahedron
import Canon.Lemmas.Links2.IdealTetrahedron
import Canon.Published2.IdealTetrahedron.DihedralAngle

/-!
# Tests for the faces, the edge invariants and the dihedral angles of ideal tetrahedra

The examples are the tetrahedron with the vertices `∞`, `0`, `1`, `z`, which has the edge invariants
`z`, `1 / (1 - z)` and `(z - 1) / z`, and the regular ideal tetrahedron, whose dihedral angles are
`π / 3`.
-/

namespace Published2.IdealTetrahedron.Sanity

open Hyperbolic
open scoped MatrixGroups OnePoint

/-! ### The edge invariants and the dihedral angles -/

/-- Link and values. In the tetrahedron with the vertices `∞`, `0`, `1`, `z` the edge invariants are
the three numbers `z`, `1 / (1 - z)`, `1 - 1 / z`, and opposite edges have the same one. -/
theorem edgeInvariant_eq_edgeParameters {z : ℂ} (hz : 0 < z.im) {a b : Fin 4} (hab : a ≠ b) :
    edgeInvariant ![∞, (0 : ℂ), (1 : ℂ), z] a b = _root_.UpperHalfSpace.edgeParameters z
      (![![0, 0, 1, 2], ![0, 0, 2, 1], ![1, 2, 0, 0], ![2, 1, 0, 0]] a b) :=
  edgeInvariant_infty_zero_one hz hab

/-- Characterisation. If an isometry carries the ends of an edge to `∞` and `0`, a third vertex to
`1` and the fourth one to a number with positive imaginary part, this number is the edge
invariant. -/
theorem edgeInvariant_eq_of_moebius {v : Fin 4 → OnePoint ℂ} (ρ : Equiv.Perm (Fin 4))
    {g : SL(2, ℂ)} {z : ℂ} (hz : 0 < z.im)
    (h : (fun i => moebiusAtInfinity g (v (ρ i))) = ![∞, (0 : ℂ), (1 : ℂ), z]) :
    edgeInvariant v (ρ 3) (ρ 2) = z ∧ edgeInvariant v (ρ 2) (ρ 3) = z := by
  have hv : Function.Injective v := by
    have h' := injective_vertices hz.ne'
    rw [← h] at h'
    have h2 : Function.Injective (v ∘ ρ) := fun i j e => h' (congrArg (moebiusAtInfinity g) e)
    exact (ρ.injective_comp v).1 h2
  have hs : Hyperbolic.shapeParameter (v ∘ ρ) = z := by
    rw [← shapeParameter_smul g]
    exact (congrArg Hyperbolic.shapeParameter h).trans (shapeParameter_infty_zero_one z)
  constructor
  · rw [edgeInvariant_eq hv ρ (by rwa [hs]), hs]
  · obtain ⟨σ, h0, h1, h2, h3⟩ : ∃ σ : Equiv.Perm (Fin 4),
        σ 0 = ρ 1 ∧ σ 1 = ρ 0 ∧ σ 2 = ρ 3 ∧ σ 3 = ρ 2 :=
      ⟨ρ * (Equiv.swap 0 1 * Equiv.swap 2 3), rfl, rfl, rfl, rfl⟩
    have hσ : Hyperbolic.shapeParameter (v ∘ σ) = z := by
      rw [← hs]
      simp only [Hyperbolic.shapeParameter, Function.comp_apply, h0, h1, h2, h3]
      ring
    rw [← h2, ← h3, edgeInvariant_eq hv σ (by rwa [hσ]), hσ]

/-- Existence. For each edge there is such an isometry. -/
theorem exists_moebius_edgeInvariant {v : Fin 4 → OnePoint ℂ}
    (h : IsIdealTetrahedron (idealSimplex v)) {a b : Fin 4} (hab : a ≠ b) :
    ∃ (ρ : Equiv.Perm (Fin 4)) (g : SL(2, ℂ)), ρ 3 = a ∧ ρ 2 = b ∧ 0 < (edgeInvariant v a b).im ∧
      (fun i => moebiusAtInfinity g (v (ρ i))) = ![∞, (0 : ℂ), (1 : ℂ), edgeInvariant v a b] := by
  obtain ⟨hv, hs⟩ := (isIdealTetrahedron_iff_im_ne_zero v).1 h
  obtain ⟨ρ, rfl, rfl, hρ⟩ := exists_perm hv hs hab
  have hv' := hv.comp ρ.injective
  obtain ⟨g, hg⟩ := exists_moebius_eq_infty_zero_one (v ∘ ρ) (hv'.ne (by decide))
    (hv'.ne (by decide)) (hv'.ne (by decide)) (hv'.ne (by decide))
  refine ⟨ρ, g, rfl, rfl, im_edgeInvariant_pos hv hs hab, ?_⟩
  rw [edgeInvariant_eq hv ρ hρ]
  exact hg

/-- Property. Isometries preserve the edge invariants. -/
theorem edgeInvariant_moebius {v : Fin 4 → OnePoint ℂ} (h : IsIdealTetrahedron (idealSimplex v))
    (g : SL(2, ℂ)) {a b : Fin 4} (hab : a ≠ b) :
    edgeInvariant (fun i => moebiusAtInfinity g (v i)) a b = edgeInvariant v a b := by
  obtain ⟨hv, hs⟩ := (isIdealTetrahedron_iff_im_ne_zero _).1 h
  obtain ⟨ρ, rfl, rfl, hρ⟩ := exists_perm hv hs hab
  have e : Hyperbolic.shapeParameter ((fun i => moebiusAtInfinity g (v i)) ∘ ρ) =
      Hyperbolic.shapeParameter (v ∘ ρ) := shapeParameter_smul g (v ∘ ρ)
  rw [edgeInvariant_eq hv ρ hρ, ← e]
  exact edgeInvariant_eq ((MulAction.injective _).comp hv) ρ
    (hρ.trans_eq (congrArg Complex.im e).symm)

/-- Link. The dihedral angles at the vertex `∞` are the angles of the triangle under the
tetrahedron. -/
theorem dihedralAngle_eq_angle {z : ℂ} (hz : 0 < z.im) :
    dihedralAngle ![∞, (0 : ℂ), (1 : ℂ), z] 2 3 = EuclideanGeometry.angle 1 0 z ∧
      dihedralAngle ![∞, (0 : ℂ), (1 : ℂ), z] 1 3 = EuclideanGeometry.angle z 1 0 ∧
      dihedralAngle ![∞, (0 : ℂ), (1 : ℂ), z] 1 2 = EuclideanGeometry.angle 0 z 1 := by
  obtain ⟨e1, e2, e3, e4⟩ :=
    _root_.UpperHalfSpace.ShapeSanity.dihedral_angles_eq_arg_shapeParameter hz
  have hz1 : 1 - z ≠ 0 := fun h => by simp [← sub_eq_zero.1 h] at hz
  have e5 := (_root_.UpperHalfSpace.ShapeSanity.shapeParameter_three_labels z).2.2
  simp only [dihedralAngle, edgeInvariant_eq_edgeParameters hz (show (2 : Fin 4) ≠ 3 by decide),
    edgeInvariant_eq_edgeParameters hz (show (1 : Fin 4) ≠ 3 by decide),
    edgeInvariant_eq_edgeParameters hz (show (1 : Fin 4) ≠ 2 by decide)]
  refine ⟨(e1.trans e2).symm, ?_, (e3.trans e4).symm⟩
  rw [← _root_.UpperHalfSpace.ShapeSanity.arg_shapeParameter_eq_dihedral_angle, e5]
  · rfl
  · rw [e5, one_div, Complex.inv_im]
    simpa using div_pos hz (Complex.normSq_pos.2 hz1)

/-- Link. The faces that meet in the edge from `∞` to `0` lie in half-planes of the upper half-space
that are bounded by a vertical line, and the dihedral angle is the Euclidean one of these
half-planes. -/
theorem dihedralAngle_eq_dihedralAngle {z : ℂ} (hz : 0 < z.im) :
    dihedralAngle ![∞, (0 : ℂ), (1 : ℂ), z] 2 3 =
      Tetrahedron.dihedralAngle (Submodule.span ℝ {(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))})
        !₂[1, 0, 0] !₂[z.re, z.im, 0] := by
  have h (x y : ℝ) : (Submodule.span ℝ {(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))})ᗮ.starProjection
      !₂[x, y, 0] = !₂[x, y, 0] := by
    rw [Submodule.starProjection_eq_self_iff, Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [PiLp.inner_apply, Fin.sum_univ_three]
  rw [(dihedralAngle_eq_angle hz).1, Tetrahedron.dihedralAngle, h, h, EuclideanGeometry.angle,
    InnerProductGeometry.angle, InnerProductGeometry.angle]
  simp [PiLp.inner_apply, Fin.sum_univ_three, EuclideanSpace.norm_eq,
    Complex.norm_eq_sqrt_sq_add_sq]

/-- The third vertex of the regular ideal tetrahedron has a positive imaginary part. -/
theorem im_omega_pos : 0 < (⟨1 / 2, √3 / 2⟩ : ℂ).im := by positivity

/-- Value. All edge invariants of the regular ideal tetrahedron are `(1 + √3 i) / 2`. -/
theorem edgeInvariant_regular {a b : Fin 4} (hab : a ≠ b) :
    edgeInvariant ![∞, (0 : ℂ), (1 : ℂ), (⟨1 / 2, √3 / 2⟩ : ℂ)] a b = ⟨1 / 2, √3 / 2⟩ :=
  (edgeInvariant_eq_edgeParameters im_omega_pos hab).trans (edgeParameters_omega _)

/-- Value. All dihedral angles of the regular ideal tetrahedron are `π / 3`. -/
theorem dihedralAngle_regular {a b : Fin 4} (hab : a ≠ b) :
    dihedralAngle ![∞, (0 : ℂ), (1 : ℂ), (⟨1 / 2, √3 / 2⟩ : ℂ)] a b = Real.pi / 3 :=
  (congrArg _ (edgeInvariant_regular hab)).trans arg_omega

/-! ### The faces -/

/-- Link. The faces of an ideal tetrahedron are ideal triangles, with the three other vertices. -/
theorem face_eq {v : Fin 4 → OnePoint ℂ} (hv : Function.Injective v) :
    face v 3 = idealSimplex ![v 0, v 1, v 2, v 2] ∧ ∀ a, IsIdealTriangle (face v a) := by
  have key : ∀ v : Fin 4 → OnePoint ℂ, face v 3 = idealSimplex ![v 0, v 1, v 2, v 2] := by
    intro v
    ext p
    constructor
    · rintro ⟨c, hc, h3, h⟩
      exact ⟨c, hc, by rw [h]; simp [Fin.sum_univ_four, h3]⟩
    · rintro ⟨c, hc, h⟩
      refine ⟨![c 0, c 1, c 2 + c 3, 0], fun i => ?_, rfl, ?_⟩
      · fin_cases i
        exacts [hc 0, hc 1, add_nonneg (hc 2) (hc 3), le_rfl]
      · rw [h]
        simp [Fin.sum_univ_four, add_smul, add_assoc]
  refine ⟨key v, fun a => ?_⟩
  have hv' := hv.comp (Equiv.swap 3 a).injective
  rw [Checks.BonahonLiu.isIdealTriangle_iff]
  refine ⟨_, _, _, hv'.ne (show (0 : Fin 4) ≠ 1 by decide), hv'.ne (show (1 : Fin 4) ≠ 2 by decide),
    hv'.ne (show (0 : Fin 4) ≠ 2 by decide), ?_⟩
  rw [← Equiv.swap_apply_left 3 a, ← face_comp_equiv, Equiv.swap_apply_left]
  exact key _

end Published2.IdealTetrahedron.Sanity

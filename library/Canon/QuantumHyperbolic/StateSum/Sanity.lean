/-
Tests of the quantum hyperbolic state sum.
-/
import Canon.QuantumHyperbolic.StateSum
import Canon.QuantumHyperbolic.MatrixDilogarithm.Sanity
import Canon.Lemmas.SpineCalculus.Dilogarithm.Homogeneous
import Canon.Lemmas.SpineCalculus.MoveVec
import Canon.Lemmas.SpineCalculus.DoubledSphereOrientation
import Canon.Lemmas.SpineCalculus.Pentachoron.Charged
import Canon.Lemmas.SpineCalculus.QHExamples.RadialSimplex
import Canon.Lemmas.SingularHomology.EuclideanDegree
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.QuantumHyperbolic.SphereOrientation
import Canon.Lemmas.SpineCalculus.Dilogarithm.RootTwist
import Canon.Lemmas.StatementNotions.QuantumHyperbolic.Determinations

/-!
# Tests of the state sum

The numerators of an idealization sum to zero and are `1 : 3 : -4` for the points `0, 1, 2, 3`.
On the doubled tetrahedron the two tetrahedra have opposite signs, exchanging two vertices of the
branching changes the sign, and the state sum of the 3-sphere is `1 / N²`, with and without
charge on the first edge.  On the boundary of the 4-simplex, with five vertices and ten faces, the
tetrahedra alternate in sign and the state sum has norm `1 / N²` again, and another charge on
the same triangulation multiplies it by `exp (-2πi / N)`.
The identity preserves an orientation and the mirror reverses it.
Any other `2N`-th roots on the edges give the state sum times an `N`-th root of unity, and a change
of a single root of a single tetrahedron changes it by more than a phase.  Where no modulus is `-1`
the roots are common determinations.
Composites and inverses of orientation-preserving homeomorphisms preserve orientation, and a linear
map of `ℝ³` does exactly if its determinant is positive.
The orientation of the sphere is tested by radial projections of bases of `ℝ⁴`: positive ones at
the south pole and negative ones at the north pole.  It is the standard orientation of the smooth
sphere, read in local homology.
-/

noncomputable section Tests

open scoped Classical Manifold
open AlgebraicTopology Set TuraevViro

namespace QuantumHyperbolic.StateSumTest

open SpineCalculus SpineCalculus.DoubledSphere

variable {W : Type} [TopologicalSpace W] {L : Set W} {w₀ : W}
  {ρ : FundamentalGroup W w₀ →* PSL2}

/-- The modulus `w₀ = -p₁ / p₂` of the idealization is the source's cross-ratio
`(u₂ - u₁) u₃ / (u₂ (u₃ - u₁))`. -/
theorem modulus_zero (T : DTriangulation W L ρ) (t : T.tri.Tet) :
    -numerator T t 1 / numerator T t 2 = (T.idealPoint t 2 - T.idealPoint t 1) * T.idealPoint t 3 /
      (T.idealPoint t 2 * (T.idealPoint t 3 - T.idealPoint t 1)) := by
  simp [numerator, neg_div_neg_eq]

theorem idealPoint_branched (x₀ : S3) (π : Equiv.Perm (Fin 4)) (t : Bool) (k : Fin 4) :
    (branched x₀ π).idealPoint t k = ((π.symm k : ℕ) : ℂ) - ((π.symm 0 : ℕ) : ℂ) := by
  obtain ⟨c, hc, e⟩ := exists_moveVec_cocycle t (π.symm 0) (π.symm k)
  change imageOfZero (cocycle t (π.symm 0) (π.symm k)) = _
  simp [imageOfZero, e, hc]

/-- The idealization with points `0, 1, 2, 3` has the numerators `1, 3, -4`, no common factor. -/
theorem numerator_dTriangulation (x₀ : S3) (t : Bool) :
    numerator (dTriangulation x₀) t = ![1, 3, -4] := by
  have h := idealPoint_branched x₀ 1 t
  funext i
  fin_cases i <;> simp [numerator, h, Equiv.Perm.one_def] <;> norm_num

/-- In the other order `0, 2, 1, 3` the numerators are `4, -3, -1`. -/
theorem numerator_branched (x₀ : S3) (t : Bool) :
    numerator (branched x₀ (Equiv.swap 1 2)) t = ![4, -3, -1] := by
  have h := idealPoint_branched x₀ (Equiv.swap 1 2) t
  funext i
  fin_cases i <;> simp [numerator, h, Equiv.swap_apply_def] <;> norm_num

/-- The turned roots are roots of the numerators, and the charged tetrahedron of `t` carries these,
the index of `t` and the charges at the edges from its branching. -/
theorem chargedTetrahedron_apply (T : DTriangulation W L ρ) (μ : TopManifold.ROrientation ℤ 3 W)
    (N : ℕ) [NeZero N] (t : T.tri.Tet) :
    ((T.chargedTetrahedron μ t).index = 1 ↔ IsPositive T μ t) ∧
      (∀ i, (T.roots N μ t).turn (T.turn N μ t) i ^ N = numerator T t i) ∧
      (T.chargedTetrahedron μ t).edgeCharge 2 = T.charge t (T.orderedEdge t 0 2 (by decide)) :=
  ⟨T.index_chargedTetrahedron_eq_one_iff μ t, (T.roots N μ t).turn_pow _, rfl⟩

/-- Two numerators are equal only if a modulus is `-1`. -/
theorem numerator_injective (T : DTriangulation W L ρ) (t : T.tri.Tet)
    (h : ∀ j, T.modulus t j ≠ -1) : Function.Injective (numerator T t) := fun i j hij => by
  have key : ∀ i j : Fin 3, i = j ∨ ∃ k, i = k + 1 ∧ j = k + 2 ∨ j = k + 1 ∧ i = k + 2 := by decide
  refine (key i j).resolve_right fun ⟨k, hk⟩ => h k ?_
  have e : numerator T t (k + 1) = numerator T t (k + 2) := by
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hij, hij.symm]
  rw [DTriangulation.modulus, e, neg_div, div_self (numerator_apply_ne_zero T t _)]

/-- Where no modulus is `-1`, the roots `p' i` are common determinations and need no turn. -/
theorem turn_eq_one (T : DTriangulation W L ρ) (N : ℕ) [NeZero N]
    (μ : TopManifold.ROrientation ℤ 3 W) (t : T.tri.Tet) (h : ∀ j, T.modulus t j ≠ -1) :
    (T.roots N μ t).root = numeratorRoot T N t ∧ T.turn N μ t = 1 := by
  have hr : (T.roots N μ t).root = numeratorRoot T N t :=
    funext ((numerator_injective T t h).extend_apply (numeratorRoot T N t) (· ^ (N : ℂ)⁻¹))
  refine ⟨hr, funext fun i => Subtype.ext <| Units.ext ?_⟩
  rw [DTriangulation.turn, rootsOfUnity.val_mkOfPowEq_coe, hr]
  exact div_self fun h0 => numerator_apply_ne_zero T t i <| by
    rw [← numeratorRoot_pow_eq T N t i, h0, zero_pow (NeZero.ne N)]

/-- The state sum with determinations `q` and flattenings `u` in place of its own. -/
def stateSumAt (T : DTriangulation W L ρ) {N : ℕ} [NeZero N] {μ : TopManifold.ROrientation ℤ 3 W}
    (q : ∀ t, (T.chargedTetrahedron μ t).Roots N)
    (u : T.tri.Tet → Fin 3 → rootsOfUnity N ℂ := 1) : ℂ :=
  ((N : ℂ) ^ Nat.card T.tri.Vertex)⁻¹ * ∑ σ : T.tri.Face → ZMod N, ∏ t : T.tri.Tet,
    symDilog N (T.chargedTetrahedron μ t) (q t) (σ (T.oppositeFace t 3)) (σ (T.oppositeFace t 1))
      (σ (T.oppositeFace t 2)) (σ (T.oppositeFace t 0)) (u t)

/-- If no modulus is `-1`, the state sum is that of the symmetrised quantum dilogarithms at common
determinations. -/
theorem stateSum_eq_of_modulus_ne (T : DTriangulation W L ρ) (N : ℕ) [NeZero N]
    (μ : TopManifold.ROrientation ℤ 3 W) (h : ∀ t j, T.modulus t j ≠ -1) :
    stateSum T N μ = stateSumAt T (T.roots N μ) := by
  simp only [stateSum, stateSumAt, fun t => (turn_eq_one T N μ t (h t)).2, Pi.one_apply]

/-- The element `(1, 3; 1, 4)` sends `0` to `3 / 4`, whatever its lift. -/
theorem imageOfZero_mk : imageOfZero (QuotientGroup.mk
    (⟨!![1, 3; 1, 4], by norm_num [Matrix.det_fin_two]⟩ :
      Matrix.SpecialLinearGroup (Fin 2) ℂ)) = 3 / 4 := by
  obtain ⟨c, hc, e⟩ := exists_moveVec_mk
    (⟨!![1, 3; 1, 4], by norm_num [Matrix.det_fin_two]⟩ : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    ![0, 1]
  rw [imageOfZero, e]
  simp [mul_div_mul_left, hc]

/-- With the branching `1, 0, 2, 3` the edges `v₀v₁`, `v₁v₂`, `v₀v₂` of the sphere are `10`, `02`,
`12` and have the charges `0, 1, 0`. -/
theorem edgeCharge_branched (x₀ : S3) (μ : TopManifold.ROrientation ℤ 3 S3) (t : Bool) :
    ((branched x₀ (Equiv.swap 0 1)).chargedTetrahedron μ t).edgeCharge = ![0, 1, 0] := by
  funext j
  fin_cases j <;> cases t <;> rfl

/-- The square of a bracket of the sphere is the squared distance of the two points, the lifts
being unique up to sign. -/
theorem bracket_branched_sq (x₀ : S3) (π : Equiv.Perm (Fin 4)) (t : Bool) (j k : Fin 4) :
    (branched x₀ π).bracket t j k ^ 2 = (((π.symm j : ℕ) : ℂ) - ((π.symm k : ℕ) : ℂ)) ^ 2 := by
  have key : ∀ b : Fin 4, ∃ r : ℂ, r ^ 2 = 1 ∧ moveVec (cocycle t (π.symm 0) b) ![0, 1] =
      r • ![((b : ℕ) : ℂ) - ((π.symm 0 : ℕ) : ℂ), 1] := fun b => by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center _)
      ((shift (π.symm 0))⁻¹ * shift b)
    obtain ⟨r, hr, hr'⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 h.2
    refine ⟨r, by simpa using hr, ?_⟩
    change moveVec (QuotientGroup.mk ((shift (π.symm 0))⁻¹ * shift b)) ![0, 1] = _
    simp only [moveVec, hh, Matrix.SpecialLinearGroup.coe_mul, ← hr', Matrix.scalar_apply,
      ← Matrix.smul_one_eq_diagonal, mul_smul_comm, mul_one, Matrix.smul_mulVec]
    rw [Matrix.SpecialLinearGroup.coe_inv]
    congr 1
    ext i
    fin_cases i <;>
      simp [shift, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, sub_eq_add_neg]
  obtain ⟨c, hc, e⟩ := key (π.symm j)
  obtain ⟨d, hd, e'⟩ := key (π.symm k)
  change det2 (moveVec (cocycle t (π.symm 0) (π.symm j)) ![0, 1])
    (moveVec (cocycle t (π.symm 0) (π.symm k)) ![0, 1]) ^ 2 = _
  rw [e, e']
  simp [det2]
  linear_combination (((π.symm j : ℕ) : ℂ) - ((π.symm k : ℕ) : ℂ)) ^ 2 * (d ^ 2 * hc + hd)

/-- The roots are chosen in common through the edges: where the edges `v₀v₁`, `v₂v₃` have length
one, the root of `p₀`, times that of the common denominator, squares to `1`. -/
theorem numeratorRoot_branched_sq (x₀ : S3) (π : Equiv.Perm (Fin 4))
    (hπ : π = 1 ∨ π = Equiv.swap 2 3) (t : Bool) :
    (numeratorRoot (branched x₀ π) 3 t 0 * (branched x₀ π).denominator t ^ ((3 : ℕ) : ℂ)⁻¹) ^ 2 =
      1 := by
  have hD : (branched x₀ π).denominator t ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => (branched x₀ π).ne_infty t k
  have hb : (branched x₀ π).bracket t 0 1 ^ 2 = 1 := by
    rw [bracket_branched_sq]
    rcases hπ with rfl | rfl <;> simp [Equiv.swap_apply_def, Equiv.Perm.one_def]
  have hc : (branched x₀ π).bracket t 2 3 ^ 2 = 1 := by
    rw [bracket_branched_sq]
    rcases hπ with rfl | rfl <;> simp [Equiv.Perm.one_def] <;> norm_num
  have hp : numerator (branched x₀ π) t 0 = 1 ∨ numerator (branched x₀ π) t 0 = -1 := by
    rcases hπ with rfl | rfl <;>
      simp [numerator, idealPoint_branched, Equiv.swap_apply_def, Equiv.Perm.one_def] <;>
      norm_num
  have hD2 : (branched x₀ π).denominator t ^ 2 = 1 := by
    simp only [DTriangulation.denominator]
    rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun k _ => ?_
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center _)
      ((shift (π.symm 0))⁻¹ * shift (π.symm k))
    obtain ⟨r, hr, hr'⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 h.2
    change moveVec (QuotientGroup.mk ((shift (π.symm 0))⁻¹ * shift (π.symm k))) ![0, 1] 1 ^ 2 = 1
    simp only [moveVec, hh, Matrix.SpecialLinearGroup.coe_mul, ← hr', Matrix.scalar_apply,
      ← Matrix.smul_one_eq_diagonal, mul_smul_comm, mul_one, Matrix.smul_mulVec]
    rw [Matrix.SpecialLinearGroup.coe_inv]
    simpa [shift, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct] using hr
  have h3 : numerator (branched x₀ π) t 0 * (branched x₀ π).denominator t = 1 ∨
      numerator (branched x₀ π) t 0 * (branched x₀ π).denominator t = -1 := by
    rcases sq_eq_one_iff.1 hD2 with h | h <;> rcases hp with h' | h' <;> simp [h, h']
  simp only [numeratorRoot]
  rw [div_mul_cancel₀ _ (by simp [Complex.cpow_eq_zero_iff, hD])]
  simp only [Matrix.cons_val_zero, rootOfFactors, hb, hc, Complex.one_cpow, one_mul, one_pow]
  rcases h3 with h | h
  · simp [h]
  · rw [h, if_neg (by norm_num), if_pos (by norm_num)]
    norm_num

/-- For the branching `v₀, v₁, v₂, v₃ = 1, 2, 0, 3` of the sphere, a three-cycle, the face opposite
to each of these is the face with the number of that vertex. -/
theorem oppositeFace_branched (x₀ : S3) (t : Bool) :
    (fun k => ((branched x₀ ((Equiv.swap 0 1).trans (Equiv.swap 1 2))).oppositeFace t k : Fin 4)) =
      ![(1 : Fin 4), 2, 0, 3] := by
  funext k
  fin_cases k <;> rfl

/-- The squared bracket of the edge from `v j` to `v k` is the squared upper right entry of the
value of the cocycle on it, whatever the vertex `v 0`. -/
theorem bracket_sq_eq (T : DTriangulation W L ρ) (t : T.tri.Tet) (j k : Fin 4) :
    T.bracket t j k ^ 2 =
      det2 ![0, 1] (moveVec (T.z t (T.vertex t j) (T.vertex t k)) ![0, 1]) ^ 2 := by
  obtain ⟨ε, hε, h⟩ := moveVec_mul (T.z t (T.vertex t 0) (T.vertex t j))
    (T.z t (T.vertex t j) (T.vertex t k)) ![0, 1]
  rw [T.isCocycle.1] at h
  rw [DTriangulation.bracket, h,
    ← one_smul ℂ (moveVec (T.z t (T.vertex t 0) (T.vertex t j)) ![0, 1]),
    det2_smul_smul, det2_moveVec, one_mul, mul_pow, hε, one_mul]

/-- An edge of a glued face has one squared bracket, read from either tetrahedron. -/
theorem bracket_sq_glued (T : DTriangulation W L ρ) (f : T.tri.Face) (j k : Fin 4)
    (hj : T.vertex (T.tri.side (f, false)).1 j ≠ (T.tri.side (f, false)).2)
    (hk : T.vertex (T.tri.side (f, false)).1 k ≠ (T.tri.side (f, false)).2) :
    let u := (T.tri.side (f, true)).1
    let g := fun i => T.rank u (T.tri.perm f (T.vertex (T.tri.side (f, false)).1 i))
    T.bracket u (g j) (g k) ^ 2 =
      T.bracket (T.tri.side (f, false)).1 j k ^ 2 := by
  intro u g
  rw [bracket_sq_eq, bracket_sq_eq]
  simp only [u, g, DTriangulation.vertex, Equiv.symm_apply_apply]
  exact congrArg (fun g => det2 ![0, 1] (moveVec g ![0, 1]) ^ 2) (T.isCocycle.2 f _ _ hj hk)

/-- Each of the three roots, times that of the common denominator, is up to sign the product of
the principal `2N`-th roots of the squared brackets of its two opposite edges. -/
theorem numeratorRoot_sq (T : DTriangulation W L ρ) {N : ℕ} [NeZero N] (hN : Odd N) (t : T.tri.Tet)
    (i : Fin 3) :
    (numeratorRoot T N t i * T.denominator t ^ (N : ℂ)⁻¹) ^ 2 =
      (((![T.bracket t 0 1, T.bracket t 1 2, T.bracket t 0 2] i) ^ 2) ^ ((1 : ℂ) / (2 * N)) *
        ((![T.bracket t 2 3, T.bracket t 0 3, T.bracket t 1 3] i) ^ 2) ^ ((1 : ℂ) / (2 * N))) ^
          2 := by
  have hD : T.denominator t ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => T.ne_infty t k
  rw [Dilogarithm.numeratorRoot_eq_quadRoot_div T hN t,
    div_mul_cancel₀ _ (by simp [Complex.cpow_eq_zero_iff, hD])]
  fin_cases i <;>
    simp [Dilogarithm.quadRoot, mul_pow, Dilogarithm.edgeRoot_sq, DTriangulation.bracket]

/-- Where the factors give a root it is taken, though it is not principal: `(-8) ^ (1 / 3)` is
`-2` for the factors `8, 1`. -/
theorem rootOfFactors_three : rootOfFactors 3 (-8) 8 1 = -2 := by
  have hr : ((8 : ℂ) ^ 2) ^ ((1 : ℂ) / (2 * (3 : ℕ))) = 2 := by
    rw [show ((8 : ℂ) ^ 2) = ((64 : ℝ) : ℂ) by norm_num,
      show ((1 : ℂ) / (2 * (3 : ℕ))) = (((6 : ℕ) : ℝ)⁻¹ : ℝ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num), show (64 : ℝ) = 2 ^ 6 by norm_num,
      Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
    norm_num
  rw [rootOfFactors, hr]
  norm_num

theorem simplex_dTriangulation (x₀ : S3) (t : Bool) :
    (dTriangulation x₀).simplex t = cell t :=
  ContinuousMap.ext fun x =>
    (point_tri t _).trans (congrArg (toSphere t) (stdSimplex.map_id_apply x))

theorem sphereSimplex_eq_frameSimplex : sphereSimplex = frameSimplex :=
  ContinuousMap.ext fun x => (congrArg Knot.stereoInv (affine_frame x)).symm

theorem outward_iff (μ : TopManifold.ROrientation ℤ 3 S3) :
    IsOutwardFirstOrientation μ ↔ AgreesAtSouth μ := by
  rw [IsOutwardFirstOrientation, AgreesAtSouth, sphereSimplex_eq_frameSimplex]

theorem not_outward_iff (μ : TopManifold.ROrientation ℤ 3 S3) :
    ¬ IsOutwardFirstOrientation μ ↔
      relativeHomology.ofSimplex ℤ univ ({south}ᶜ : Set S3) (subset_univ _) 3 sphereSimplex =
        -(μ.toFun south).val := by
  rw [outward_iff, sphereSimplex_eq_frameSimplex]
  exact not_agrees_iff μ

/-- Boundary of the ball, outward normal first: at the south pole four vectors of `ℝ⁴` with
positive determinant, projected to the sphere, give the orientation. -/
theorem outward_iff_radial_south (μ : TopManifold.ROrientation ℤ 3 S3) :
    0 < (Matrix.of fun i j => cone true i j).det ∧
    (∀ x : stdSimplex ℝ (Fin 4), (radial true x : EuclideanSpace ℝ (Fin 4)) =
      ‖∑ i, x.1 i • cone true i‖⁻¹ • ∑ i, x.1 i • cone true i) ∧
    (IsOutwardFirstOrientation μ ↔
      relativeHomology.ofSimplex ℤ univ ({toSphere true stdSimplex.barycenter}ᶜ : Set S3)
          (subset_univ _) 3 (radial true) =
        (μ.toFun (toSphere true stdSimplex.barycenter)).val) := by
  refine ⟨det_cone_true, coe_radial true, ?_⟩
  rw [ofSimplex_radial, outward_iff, AgreesAtSouth]
  have key : ∀ p : S3, p = south →
      (relativeHomology.ofSimplex ℤ univ ({south}ᶜ : Set S3) (subset_univ _) 3 frameSimplex =
          (μ.toFun south).val ↔
        relativeHomology.ofSimplex ℤ univ ({p}ᶜ : Set S3) (subset_univ _) 3 (cell true) =
          (μ.toFun p).val) := by
    rintro p rfl
    rw [ofSimplex_cell_true]
  exact key _ toSphere_true_barycenter

/-- At the north pole four vectors with negative determinant give the other orientation. -/
theorem outward_iff_radial_north (μ : TopManifold.ROrientation ℤ 3 S3) :
    (Matrix.of fun i j => cone false i j).det < 0 ∧
    (∀ x : stdSimplex ℝ (Fin 4), (radial false x : EuclideanSpace ℝ (Fin 4)) =
      ‖∑ i, x.1 i • cone false i‖⁻¹ • ∑ i, x.1 i • cone false i) ∧
    (¬ IsOutwardFirstOrientation μ ↔
      relativeHomology.ofSimplex ℤ univ ({toSphere false stdSimplex.barycenter}ᶜ : Set S3)
          (subset_univ _) 3 (radial false) =
        (μ.toFun (toSphere false stdSimplex.barycenter)).val) := by
  refine ⟨det_cone_false, coe_radial false, ?_⟩
  rw [ofSimplex_radial, outward_iff, cell_false_eq_iff]

/-- At either pole the sign of the four vectors is that of the outward normal followed by the edge
vectors from the first vertex. -/
theorem det_outward_normal_cone (s : Bool) :
    (Matrix.of fun i j =>
      ![!₂[0, 0, 0, sign s], cone s 1 - cone s 0, cone s 2 - cone s 0, cone s 3 - cone s 0]
        i j).det =
      (Matrix.of fun i j => cone s i j).det := by
  rw [det_cone]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, cone, Fin.succAbove]
  ring

/-- The outward-first orientation is the standard orientation `Manifold.sphereOrientation 3` of the
smooth sphere: at every point it is the class of the fundamental cycles of the latter. -/
theorem outward_iff_isFundamentalCycle_sphereOrientation (μ : TopManifold.ROrientation ℤ 3 S3) :
    IsOutwardFirstOrientation μ ↔ ∀ z : singularChain S3 3,
      Manifold.IsFundamentalCycle (Manifold.sphereOrientation 3) z →
        ∀ x : S3, relChainClass ({x}ᶜ : Set S3) 3 z = (μ.toFun x).val :=
  (outward_iff μ).trans (agreesAtSouth_iff_isFundamentalCycle μ)

/-- The first tetrahedron is positive exactly for the outward-first orientation. -/
theorem isPositive_true_iff (x₀ : S3) (μ : TopManifold.ROrientation ℤ 3 S3) :
    IsPositive (dTriangulation x₀) μ true ↔ IsOutwardFirstOrientation μ := by
  have key : ∀ (s : C(stdSimplex ℝ (Fin 4), S3)) (p : S3), p = south →
      relativeHomology.ofSimplex ℤ univ ({south}ᶜ : Set S3) (subset_univ _) 3 s =
        relativeHomology.ofSimplex ℤ univ ({south}ᶜ : Set S3) (subset_univ _) 3 sphereSimplex →
      (relativeHomology.ofSimplex ℤ univ ({p}ᶜ : Set S3) (subset_univ _) 3 s = (μ.toFun p).val ↔
        IsOutwardFirstOrientation μ) := by
    rintro s p rfl h
    rw [h]; rfl
  exact key _ _ (by rw [simplex_dTriangulation]; exact toSphere_true_barycenter)
    (by rw [simplex_dTriangulation, sphereSimplex_eq_frameSimplex]; exact ofSimplex_cell_true)

/-- The other tetrahedron has the opposite sign. -/
theorem isPositive_false_iff (x₀ : S3) (μ : TopManifold.ROrientation ℤ 3 S3) :
    IsPositive (dTriangulation x₀) μ false ↔ ¬ IsOutwardFirstOrientation μ := by
  have key : ∀ s : C(stdSimplex ℝ (Fin 4), S3), s = cell false →
      (relativeHomology.ofSimplex ℤ univ ({s stdSimplex.barycenter}ᶜ : Set S3) (subset_univ _) 3 s =
        (μ.toFun (s stdSimplex.barycenter)).val ↔ ¬ IsOutwardFirstOrientation μ) := by
    rintro s rfl
    rw [outward_iff]
    exact cell_false_eq_iff μ
  exact key _ (simplex_dTriangulation x₀ false)

/-- With the first two vertices of the branching exchanged the sign changes. -/
theorem isPositive_swap_iff (x₀ : S3) (μ : TopManifold.ROrientation ℤ 3 S3) :
    IsPositive (branched x₀ (Equiv.swap 0 1)) μ true ↔ ¬ IsOutwardFirstOrientation μ := by
  have hs : (branched x₀ (Equiv.swap 0 1)).simplex true = (cell true).comp swapVertices :=
    ContinuousMap.ext fun x => point_tri true _
  have key : ∀ (s : C(stdSimplex ℝ (Fin 4), S3)) (p : S3), p = south →
      relativeHomology.ofSimplex ℤ univ ({south}ᶜ : Set S3) (subset_univ _) 3 s =
        -relativeHomology.ofSimplex ℤ univ ({south}ᶜ : Set S3) (subset_univ _) 3 sphereSimplex →
      (relativeHomology.ofSimplex ℤ univ ({p}ᶜ : Set S3) (subset_univ _) 3 s = (μ.toFun p).val ↔
        ¬ IsOutwardFirstOrientation μ) := by
    rintro s p rfl h
    rw [h, not_outward_iff, neg_eq_iff_eq_neg]
  refine key _ _ ?_ (by rw [hs, sphereSimplex_eq_frameSimplex]; exact ofSimplex_cell_true_swap)
  rw [hs]
  exact (congrArg (toSphere true) (map_barycenter _)).trans toSphere_true_barycenter

/-- Of two opposite orientations exactly one is outward first. -/
theorem outward_unique_neg (μ ν : TopManifold.ROrientation ℤ 3 S3)
    (hν : ∀ x, (ν.toFun x).val = -(μ.toFun x).val) :
    IsOutwardFirstOrientation ν ↔ ¬ IsOutwardFirstOrientation μ := by
  rw [not_outward_iff μ, IsOutwardFirstOrientation, hν]

/-- With the first two vertices exchanged the other tetrahedron changes sign too. -/
theorem isPositive_swap_false_iff (x₀ : S3) (μ : TopManifold.ROrientation ℤ 3 S3) :
    IsPositive (branched x₀ (Equiv.swap 0 1)) μ false ↔ IsOutwardFirstOrientation μ := by
  have hs : (branched x₀ (Equiv.swap 0 1)).simplex false = (cell false).comp swapVertices :=
    ContinuousMap.ext fun x => point_tri false _
  have key : ∀ (s : C(stdSimplex ℝ (Fin 4), S3)) (p : S3),
      p = toSphere false stdSimplex.barycenter →
      relativeHomology.ofSimplex ℤ univ ({toSphere false stdSimplex.barycenter}ᶜ : Set S3)
          (subset_univ _) 3 s =
        -relativeHomology.ofSimplex ℤ univ ({toSphere false stdSimplex.barycenter}ᶜ : Set S3)
          (subset_univ _) 3 (cell false) →
      (relativeHomology.ofSimplex ℤ univ ({p}ᶜ : Set S3) (subset_univ _) 3 s = (μ.toFun p).val ↔
        IsOutwardFirstOrientation μ) := by
    rintro s p rfl h
    rw [h]
    obtain ⟨ν, hν⟩ := μ.exists_neg
    rw [neg_eq_iff_eq_neg, ← hν, cell_false_eq_iff, ← outward_iff]
    have h2 := outward_unique_neg μ ν hν
    tauto
  refine key _ _ ?_ (by rw [hs]; exact ofSimplex_cell_false_swap)
  rw [hs]
  exact congrArg (toSphere false) (map_barycenter _)

/-- The sphere has an outward-first orientation and one that is not. -/
theorem exists_isOutwardFirstOrientation :
    (∃ μ : TopManifold.ROrientation ℤ 3 S3, IsOutwardFirstOrientation μ) ∧
      ∃ μ : TopManifold.ROrientation ℤ 3 S3, ¬ IsOutwardFirstOrientation μ := by
  obtain ⟨μ⟩ := nonempty_orientation
  obtain ⟨ν, hν⟩ := μ.exists_neg
  by_cases h : IsOutwardFirstOrientation μ
  · refine ⟨⟨μ, h⟩, ν, (not_outward_iff ν).2 ?_⟩
    rw [hν, neg_neg]; exact h
  · refine ⟨⟨ν, ((not_outward_iff μ).1 h).trans (hν south).symm⟩, μ, h⟩

/-- The outward-first orientation is unique. -/
theorem outward_unique (μ ν : TopManifold.ROrientation ℤ 3 S3) (hμ : IsOutwardFirstOrientation μ)
    (hν : IsOutwardFirstOrientation ν) (x : S3) : (ν.toFun x).val = (μ.toFun x).val := by
  have : PreconnectedSpace S3 := Subtype.preconnectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one).isPreconnected
  exact IsLocallyConsistent.eq_of_eq exists_chart ν.isLocallyConsistent
    μ.isLocallyConsistent (x₀ := south) (hν.symm.trans hμ) x

/-- The identity preserves an orientation, and does not carry it to its negative. -/
theorem isOrientationPreserving_refl (μ : TopManifold.ROrientation ℤ 3 S3) :
    IsOrientationPreserving μ μ (Homeomorph.refl S3) ∧
      ∀ ν : TopManifold.ROrientation ℤ 3 S3, (∀ x, (ν.toFun x).val = -(μ.toFun x).val) →
        ¬ IsOrientationPreserving μ ν (Homeomorph.refl S3) := by
  have h := fun x => homologyAlong.map_eq_of_eq_id ℤ (Homeomorph.refl S3)
    (Homeomorph.refl S3).continuous (Homeomorph.refl S3).injective (fun _ => rfl)
    (fun y => (μ.toFun y).val) x
  exact ⟨h, fun ν hν hp => neg_val_ne μ south
    ((hν south).symm.trans ((hp south).symm.trans (h south)))⟩

/-- The mirror carries an orientation to its negative, not to itself. -/
theorem isOrientationPreserving_mirror (μ : TopManifold.ROrientation ℤ 3 S3) :
    (∀ ν : TopManifold.ROrientation ℤ 3 S3, (∀ x, (ν.toFun x).val = -(μ.toFun x).val) →
      IsOrientationPreserving μ ν mirror) ∧ ¬ IsOrientationPreserving μ μ mirror :=
  ⟨fun _ hν x => (map_mirror μ x).trans (hν _).symm,
    fun hp => neg_val_ne μ (mirror south) ((map_mirror μ south).symm.trans (hp south))⟩

universe u

/-- A composite of orientation-preserving homeomorphisms preserves orientation. -/
theorem isOrientationPreserving_trans {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {μ : TopManifold.ROrientation ℤ 3 X} {ν : TopManifold.ROrientation ℤ 3 Y}
    {o : TopManifold.ROrientation ℤ 3 Z} {f : X ≃ₜ Y} {g : Y ≃ₜ Z}
    (hf : IsOrientationPreserving μ ν f) (hg : IsOrientationPreserving ν o g) :
    IsOrientationPreserving μ o (f.trans g) := fun x => by
  have h := homologyAlong.map_map ℤ f f.continuous f.injective g g.continuous g.injective x 3
    (μ.toFun x).val
  rw [hf x, hg (f x)] at h
  exact h.symm

/-- So does the inverse of one. -/
theorem isOrientationPreserving_symm {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {μ : TopManifold.ROrientation ℤ 3 X} {ν : TopManifold.ROrientation ℤ 3 Y} {f : X ≃ₜ Y}
    (hf : IsOrientationPreserving μ ν f) : IsOrientationPreserving ν μ f.symm := fun y => by
  obtain ⟨x, rfl⟩ := f.surjective y
  have h := homologyAlong.map_map ℤ f f.continuous f.injective f.symm f.symm.continuous
    f.symm.injective x 3 (μ.toFun x).val
  rw [hf x] at h
  exact h.trans (homologyAlong.map_eq_of_eq_id ℤ _ _ _ (fun z => f.symm_apply_apply z)
    (fun z => (μ.toFun z).val) x)

/-- The space `ℝ³` has an orientation. -/
theorem nonempty_rOrientation_space : Nonempty (TopManifold.ROrientation ℤ 3 (Fin 3 → ℝ)) := by
  have h := (Manifold.isOrientableB_iff_nonempty_rOrientation (I := 𝓘(ℝ, Fin 3 → ℝ))
    (M := Fin 3 → ℝ)).1 ⟨Manifold.Orientation.ofModel 𝓘(ℝ, Fin 3 → ℝ)
      (Module.finBasis ℝ (Fin 3 → ℝ)).orientation⟩
  rwa [Module.finrank_fin_fun] at h

open Matrix in
/-- The criterion of the differentiable theory: an invertible linear map of `ℝ³` preserves an
orientation exactly if its determinant is positive. -/
theorem isOrientationPreserving_mulVec_iff (μ : TopManifold.ROrientation ℤ 3 (Fin 3 → ℝ))
    (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.det ≠ 0) (h : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ))
    (hh : ∀ x, h x = A *ᵥ x) : IsOrientationPreserving μ μ h ↔ 0 < A.det := by
  have h0 : h 0 = 0 := by rw [hh]; simp
  have hm : MapsTo (⟨h, h.continuous⟩ : C(Fin 3 → ℝ, Fin 3 → ℝ)) ({0}ᶜ : Set (Fin 3 → ℝ))
      ({0}ᶜ : Set (Fin 3 → ℝ)) := relativeHomology.mapsTo_mulVec hA fun x => hh x
  have key : ∀ (y : Fin 3 → ℝ) (_ : y = 0)
      (hm' : MapsTo (⟨h, h.continuous⟩ : C(Fin 3 → ℝ, Fin 3 → ℝ)) ({0}ᶜ : Set (Fin 3 → ℝ))
        ({y}ᶜ : Set (Fin 3 → ℝ))),
      (relativeHomology.map ℤ (⟨h, h.continuous⟩ : C(Fin 3 → ℝ, Fin 3 → ℝ))
          (subset_univ ({0}ᶜ : Set (Fin 3 → ℝ))) (subset_univ ({y}ᶜ : Set (Fin 3 → ℝ)))
          (mapsTo_univ _ _) hm' 3).hom (μ.toFun 0).val =
        if 0 < A.det then (μ.toFun y).val else -(μ.toFun y).val := by
    rintro y rfl hm'
    split_ifs with hd
    · rw [relativeHomology.map_mulVec_of_det_pos ℤ hd (fun x => hh x) hm' 3]; rfl
    · have := relativeHomology.map_mulVec_of_det_neg ℤ (lt_of_le_of_ne (not_lt.1 hd) hA)
        (fun x => hh x) hm'
      rw [Fintype.card_fin] at this
      rw [this]; rfl
  constructor
  · intro hp
    by_contra hd
    have := (hp 0).symm.trans (key (h 0) h0 _)
    rw [if_neg hd] at this
    exact TopManifold.LocalOrientation.neg_val_ne
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toHomeomorph.toOpenPartialHomeomorph (mem_univ _)
      (μ.toFun (h 0)) this.symm
  · intro hd
    have hoe := h.isOpenEmbedding
    have hc : IsLocallyConsistent ℤ 3 fun x => (μ.toFun x).val := μ.isLocallyConsistent
    obtain ⟨κ, hκ⟩ : ∃ κ : ∀ y : Fin 3 → ℝ, homologyAlong ℤ ({y} : Set (Fin 3 → ℝ)) 3,
        ∀ w, (homologyAlong.map ℤ h h.continuous h.injective w 3).hom (μ.toFun w).val =
          κ (h w) := by
      obtain ⟨κ, hκ⟩ := homologyAlong.exists_map_eq (R := ℤ) h.symm h.symm.isOpenEmbedding
        fun x => (μ.toFun x).val
      refine ⟨κ, fun w => ?_⟩
      apply (homologyAlong.bijective_map ℤ h.symm h.symm.isOpenEmbedding (h w) 3).1
      rw [hκ, homologyAlong.map_map]
      exact homologyAlong.map_eq_of_eq_id ℤ _ _ _ h.symm_apply_apply (fun z => (μ.toFun z).val) w
    have hκc := hc.of_map_eq_of_surjective h hoe h.surjective hκ
    have h00 : κ (h 0) = (μ.toFun (h 0)).val :=
      (hκ 0).symm.trans ((key (h 0) h0 _).trans (if_pos hd))
    intro x
    rw [hκ x]
    exact IsLocallyConsistent.eq_of_eq (E := Fin 3 → ℝ)
      (fun y => ⟨OpenPartialHomeomorph.refl _, mem_univ y⟩) hκc hc h00 (h x)

/-- The four faces are the four vertices opposite to them, and so there are four states. -/
theorem sum_states {N : ℕ} [NeZero N] (f : ZMod N → ZMod N → ZMod N → ZMod N → ℂ) :
    ∑ σ : Fin 4 → ZMod N, f (σ 3) (σ 1) (σ 2) (σ 0) = ∑ α, ∑ β, ∑ γ, ∑ δ, f α β γ δ := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun σ => (((σ 3, σ 1), σ 2), σ 0)
      invFun := fun p => ![p.2, p.1.1.2, p.1.2, p.1.1.1]
      left_inv := fun σ => funext fun i => by fin_cases i <;> rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

theorem card_vertex : Nat.card DoubledSphere.tri.Vertex = 4 := by
  have e : DoubledSphere.tri.Vertex ≃ Fin 4 :=
    { toFun := Quot.lift (fun x => x.1.2) fun x y ⟨f, _, _, hy⟩ => (congrArg Prod.snd hy).symm
      invFun := fun a => Quot.mk _ ⟨(false, a), id⟩
      left_inv := by
        rintro ⟨⟨t, a⟩, _⟩
        obtain ⟨b, hb⟩ : ∃ b : Fin 4, b ≠ a := exists_ne a
        cases t
        · rfl
        · exact Quot.sound ⟨b, rfl, hb.symm, rfl⟩
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (Nat.card_fin 4)

theorem charge_zero (t : Bool) (a b : Fin 4) (h : ({a, b} : Finset (Fin 4)).card = 2)
    (hab : ({a, b} : Finset (Fin 4)) ≠ {0, 2} ∧ ({a, b} : Finset (Fin 4)) ≠ {1, 3}) :
    charge t ⟨{a, b}, h⟩ = 0 :=
  if_neg (not_or.2 hab)

/-- Of the two tetrahedra one is positive and the other negative; their roots and their first two
charges, `c` and `c'`, are the same. -/
theorem exists_pair (x₀ : S3) (π : Equiv.Perm (Fin 4)) (μ : TopManifold.ROrientation ℤ 3 S3)
    (N : ℕ) [NeZero N] (c c' : ℤ)
    (h : IsPositive (branched x₀ π) μ true ↔ ¬ IsPositive (branched x₀ π) μ false)
    (hc : ∀ t, ((branched x₀ π).chargedTetrahedron μ t).edgeCharge 0 = c ∧
      ((branched x₀ π).chargedTetrahedron μ t).edgeCharge 1 = c') :
    ∃ (D D' : ChargedTetrahedron) (r : D.Roots N) (r' : D'.Roots N)
      (u u' : Fin 3 → rootsOfUnity N ℂ),
      D.index = 1 ∧ D'.index ≠ 1 ∧ r'.turn u' = r.turn u ∧
      (D.edgeCharge 0 = c ∧ D.edgeCharge 1 = c') ∧ (D'.edgeCharge 0 = c ∧ D'.edgeCharge 1 = c') ∧
      ∀ α β γ δ, symDilog N ((branched x₀ π).chargedTetrahedron μ true)
          ((branched x₀ π).roots N μ true) α β γ δ ((branched x₀ π).turn N μ true) *
          symDilog N ((branched x₀ π).chargedTetrahedron μ false)
          ((branched x₀ π).roots N μ false) α β γ δ ((branched x₀ π).turn N μ false) =
        symDilog N D r α β γ δ u * symDilog N D' r' α β γ δ u' := by
  have hpos : ∀ t, IsPositive (branched x₀ π) μ t →
      ((branched x₀ π).chargedTetrahedron μ t).index = 1 := fun t =>
    ((branched x₀ π).index_chargedTetrahedron_eq_one_iff μ t).2
  have hneg : ∀ t, ¬ IsPositive (branched x₀ π) μ t →
      ((branched x₀ π).chargedTetrahedron μ t).index ≠ 1 := fun t hn e =>
    hn (((branched x₀ π).index_chargedTetrahedron_eq_one_iff μ t).1 e)
  have hroot : ((branched x₀ π).roots N μ false).turn ((branched x₀ π).turn N μ false) =
      ((branched x₀ π).roots N μ true).turn ((branched x₀ π).turn N μ true) := by
    refine ((branched x₀ π).turn_roots N μ false).trans
      (Eq.trans ?_ ((branched x₀ π).turn_roots N μ true).symm)
    rfl
  by_cases hp : IsPositive (branched x₀ π) μ true
  · exact ⟨_, _, _, _, _, _, hpos true hp, hneg false (h.1 hp), hroot, hc true, hc false,
      fun _ _ _ _ => rfl⟩
  · exact ⟨_, _, _, _, _, _, hpos false (not_not.1 fun hf => hp (h.2 hf)), hneg true hp, hroot.symm,
      hc false, hc true, fun _ _ _ _ => mul_comm _ _⟩

/-- A product over the two tetrahedra. -/
theorem prod_tet {_ : Fintype DoubledSphere.tri.Tet} (g : DoubledSphere.tri.Tet → ℂ) :
    ∏ t, g t = g true * g false := by
  rw [show (∏ t : DoubledSphere.tri.Tet, g t) = ∏ t : Bool, g t from
    Finset.prod_congr (Finset.ext fun x => ⟨fun _ => Finset.mem_univ (α := Bool) x,
      fun _ => Finset.mem_univ (α := DoubledSphere.tri.Tet) x⟩) fun _ _ => rfl]
  exact Fintype.prod_bool g

/-- A sum over the states of the four faces. -/
theorem sum_congr_states {N : ℕ} [NeZero N] {_ : Fintype (DoubledSphere.tri.Face → ZMod N)}
    (F : (DoubledSphere.tri.Face → ZMod N) → ℂ) (G : (Fin 4 → ZMod N) → ℂ) (h : ∀ σ, F σ = G σ) :
    ∑ σ, F σ = ∑ σ : Fin 4 → ZMod N, G σ :=
  Finset.sum_congr (Finset.ext fun x => ⟨fun _ => Finset.mem_univ (α := Fin 4 → ZMod N) x,
    fun _ => Finset.mem_univ (α := DoubledSphere.tri.Face → ZMod N) x⟩) fun σ _ => h σ

/-- The state sum of the sphere is `N² / N⁴`: the two tetrahedra contract to the trace of the
identity of an `N²`-dimensional space. -/
theorem stateSum_dTriangulation (x₀ : S3) (μ : TopManifold.ROrientation ℤ 3 S3) (N : ℕ) [NeZero N]
    (hN : Odd N) : stateSum (dTriangulation x₀) N μ = 1 / (N : ℂ) ^ 2 := by
  classical
  set T := dTriangulation x₀
  have hch : ∀ t, (T.chargedTetrahedron μ t).edgeCharge 0 = 0 ∧
      (T.chargedTetrahedron μ t).edgeCharge 1 = 0 := fun t => by
    constructor
    · change charge t (T.orderedEdge t 0 1 (by decide)) = 0
      exact charge_zero t 0 1 (by decide) (by decide)
    · change charge t (T.orderedEdge t 1 2 (by decide)) = 0
      exact charge_zero t 1 2 (by decide) (by decide)
  obtain ⟨D, D', r, r', u, u', hp, hp', hr, ⟨h0, h1⟩, ⟨h0', h1'⟩, hprod⟩ := exists_pair x₀ 1 μ N 0 0
    (by rw [isPositive_true_iff, isPositive_false_iff, not_not]) hch
  have hsum : ∀ α β : ZMod N,
      ∑ γ, ∑ δ, symDilog N D r α β γ δ u * symDilog N D' r' α β γ δ u' = 1 := fun α β => by
    simpa using MatrixDilogarithmTest.symDilog_mul_symDilog_neg N D D' r r' u u' hN hp hp' hr
      (by rw [h0', h0, neg_zero]) (by rw [h1', h1, neg_zero]) α β α β
  have hval : ∀ σ : T.tri.Face → ZMod N, (∏ t : T.tri.Tet,
      symDilog N (T.chargedTetrahedron μ t) (T.roots N μ t)
        (σ (T.oppositeFace t 3)) (σ (T.oppositeFace t 1)) (σ (T.oppositeFace t 2))
        (σ (T.oppositeFace t 0)) (T.turn N μ t)) =
      symDilog N D r ((σ : Fin 4 → ZMod N) (3 : Fin 4)) ((σ : Fin 4 → ZMod N) (1 : Fin 4))
          ((σ : Fin 4 → ZMod N) (2 : Fin 4)) ((σ : Fin 4 → ZMod N) (0 : Fin 4)) u *
        symDilog N D' r' ((σ : Fin 4 → ZMod N) (3 : Fin 4))
          ((σ : Fin 4 → ZMod N) (1 : Fin 4)) ((σ : Fin 4 → ZMod N) (2 : Fin 4))
          ((σ : Fin 4 → ZMod N) (0 : Fin 4)) u' := fun σ =>
    (prod_tet _).trans (hprod _ _ _ _)
  rw [show stateSum T N μ = ((N : ℂ) ^ 4)⁻¹ * ∑ σ : Fin 4 → ZMod N,
      symDilog N D r (σ 3) (σ 1) (σ 2) (σ 0) u * symDilog N D' r' (σ 3) (σ 1) (σ 2) (σ 0) u' from
      congrArg₂ (· * ·) (congrArg (fun n : ℕ => ((N : ℂ) ^ n)⁻¹) card_vertex)
        (sum_congr_states _ _ hval),
    sum_states fun α β γ δ => symDilog N D r α β γ δ u * symDilog N D' r' α β γ δ u']
  simp only [hsum, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  field_simp

/-- Equal charges `0, 1` on both tetrahedra: the sum over `γ` cancels the prefactors. -/
theorem sum_symDilog_charged_mul (N : ℕ) [NeZero N] (hN : Odd N) (D D' : ChargedTetrahedron)
    (r : D.Roots N) (r' : D'.Roots N) (e e' : Fin 3 → rootsOfUnity N ℂ)
    (hp : D.index = 1) (hp' : D'.index ≠ 1) (hr : r'.turn e' = r.turn e)
    (hd : D.edgeCharge 0 = 0 ∧ D.edgeCharge 1 = 1) (hd' : D'.edgeCharge 0 = 0 ∧ D'.edgeCharge 1 = 1)
    (α δ : ZMod N) :
    ∑ γ, ∑ β, symDilog N D r α β γ δ e * symDilog N D' r' α β γ δ e' = 1 := by
  obtain ⟨q, hqe⟩ : ∃ q, r.turn e = q := ⟨_, rfl⟩
  have hq : q 0 ^ N + q 1 ^ N + q 2 ^ N = 0 := hqe ▸ Dilogarithm.turn_pow_sum r e
  have hne : ∀ i, q i ≠ 0 := hqe ▸ r.turn_ne_zero e
  have h0 := hne 0
  have h1 := hne 1
  have h2 := hne 2
  set s : ZMod N := ((N / 2 + 1 : ℕ) : ZMod N) with hs
  have h2s : s + s = 1 := by
    rw [hs, ← Nat.cast_add, show N / 2 + 1 + (N / 2 + 1) = N + 1 by
      have := Nat.odd_iff.1 hN; omega, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  set x := q 1
  set y := q 0
  set z := -(q 2)
  have hz : z ≠ 0 := neg_ne_zero.2 h2
  have hc : x ^ N + y ^ N = z ^ N := by
    rw [hN.neg_pow]; linear_combination hq
  set u := x / z with hu0
  have hu1 : u ^ N ≠ 1 := MatrixDilogarithmTest.ratio_ne_one N hc h0 hz
  have hu : u ≠ 0 := div_ne_zero h1 hz
  set f : ℂ := (-x / q 2)⁻¹ ^ (N / 2)
  have hf0 : -x / q 2 = u := by
    simp only [hu0, z]; rw [div_neg, neg_div]
  have hH : dilogH N (z / x) ≠ 0 := MatrixDilogarithmTest.dilogH_ne_zero N (div_ne_zero hz h1)
    fun h => hu1 (by rw [hu0, ← inv_div, inv_pow, h, inv_one])
  set B : ℂ := (∑ k ∈ Finset.range N, u ^ k) / N
  have hterm : ∀ γ, ∑ β, symDilog N D r α β γ δ e * symDilog N D' r' α β γ δ e' =
      f * f * B * (1 - u) *
        (ZMod.stdAddChar (γ - α) * (1 - u * ZMod.stdAddChar (γ - α))⁻¹) := fun γ => by
    have hsn : (ZMod.stdAddChar (s * (γ - α)) : ℂ) * ZMod.stdAddChar (s * (γ - α)) =
        ZMod.stdAddChar (γ - α) := by
      rw [← AddChar.map_add_eq_mul, ← add_mul, h2s, one_mul]
    rw [Finset.sum_eq_single (γ + δ)]
    · simp only [symDilog, hp, hp', hr, hqe, hd.1, hd.2, hd'.1, hd'.2, if_true,
        if_false, matrixDilog, matrixDilogInv, Int.cast_one, mul_one,
        Int.cast_zero, mul_zero, sub_zero, add_zero, zpow_zero, zpow_neg, zpow_one, ← hs]
      have hω := MatrixDilogarithmTest.omega_ne_zero N hc h0 hz (γ - α)
      have hω' := MatrixDilogarithmTest.omega_shift N hc h0 hz (γ - α)
      have hω'' := MatrixDilogarithmTest.omega_ne_zero N (MatrixDilogarithmTest.curve_shift N hc)
        h0 hz (γ - α)
      have hun := MatrixDilogarithmTest.one_sub_ne_zero N hu1 (γ - α)
      set a := α * δ + s * α ^ 2
      rw [show -(α * δ) - s * α ^ 2 = -a by simp only [a]; ring, AddChar.map_neg_eq_inv]
      have hchi := MatrixDilogarithmTest.chi_ne_zero N a
      change f * ZMod.stdAddChar (s * (γ - α)) * (dilogH N (z / x) * ZMod.stdAddChar a *
        omega N x y z (γ - α)) * (f * ZMod.stdAddChar (s * (γ - α)) *
        (B / dilogH N (z / x) * (ZMod.stdAddChar a)⁻¹ /
          omega N (x / ZMod.stdAddChar (1 : ZMod N)) y z (γ - α))) = _
      have hratio : omega N x y z (γ - α) / omega N (x / ZMod.stdAddChar (1 : ZMod N)) y z (γ - α) =
          (1 - u) * (1 - u * ZMod.stdAddChar (γ - α))⁻¹ := by
        rw [← div_eq_mul_inv, div_eq_div_iff hω'' hun, ← hω', mul_comm]
      calc _ = f * f * (ZMod.stdAddChar (s * (γ - α)) * ZMod.stdAddChar (s * (γ - α))) * B *
          (omega N x y z (γ - α) /
            omega N (x / ZMod.stdAddChar (1 : ZMod N)) y z (γ - α)) := by
            field_simp
        _ = _ := by rw [hratio, hsn]; ring
    · intro β _ hβ
      simp [symDilog, matrixDilog, hp, hd.1, Ne.symm hβ]
    · intro h; simp at h
  simp only [hterm, ← Finset.mul_sum]
  have hchi : ∀ n : ZMod N, (ZMod.stdAddChar n : ℂ) * (1 - u * ZMod.stdAddChar n)⁻¹ =
      ((1 - u * ZMod.stdAddChar n)⁻¹ - 1) / u := fun n => by
    have := MatrixDilogarithmTest.one_sub_ne_zero N hu1 n
    rw [eq_div_iff hu]
    linear_combination mul_inv_cancel₀ this * (-1)
  have hshift := Equiv.sum_comp (Equiv.subRight α)
    fun n : ZMod N => (ZMod.stdAddChar n : ℂ) * (1 - u * ZMod.stdAddChar n)⁻¹
  simp only [Equiv.subRight_apply] at hshift
  rw [hshift]
  simp only [hchi, ← Finset.sum_div, Finset.sum_sub_distrib,
    MatrixDilogarithmTest.sum_inv_one_sub N hu1, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, mul_one]
  have hf : f * f * u ^ (N - 1) = 1 := by
    simp only [f, hf0]
    rw [← pow_add, show N / 2 + N / 2 = N - 1 by have := Nat.odd_iff.1 hN; omega, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ hu)]
  have hG := geom_sum_mul_neg u N
  have hsub : (1 : ℂ) - u ^ N ≠ 0 := sub_ne_zero.2 (Ne.symm hu1)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hpow : u ^ N = u * u ^ (N - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne N))]
  calc _ = f * f * ((∑ k ∈ Finset.range N, u ^ k) * (1 - u)) / (1 - u ^ N) * (u ^ N / u) := by
        simp only [B]
        field_simp
        ring
    _ = 1 := by
        rw [hG, mul_div_assoc, div_self hsub, mul_one, hpow, mul_div_cancel_left₀ _ hu, hf]

/-- With the branching `1, 0, 2, 3`, which puts the charge `1` on the second edge of both
tetrahedra, the state sum of the sphere is the same. -/
theorem stateSum_branched (x₀ : S3) (μ : TopManifold.ROrientation ℤ 3 S3) (N : ℕ) [NeZero N]
    (hN : Odd N) : stateSum (branched x₀ (Equiv.swap 0 1)) N μ = 1 / (N : ℂ) ^ 2 := by
  classical
  set T := branched x₀ (Equiv.swap 0 1)
  obtain ⟨D, D', r, r', u, u', hp, hp', hr, hc, hc', hprod⟩ :=
    exists_pair x₀ (Equiv.swap 0 1) μ N 0 1
    (by rw [isPositive_swap_iff, isPositive_swap_false_iff])
    fun t => by
      constructor
      · change charge t (T.orderedEdge t 0 1 (by decide)) = 0
        exact charge_zero t 1 0 (by decide) (by decide)
      · change charge t (T.orderedEdge t 1 2 (by decide)) = 1
        exact if_pos (Or.inl rfl)
  have hsum := sum_symDilog_charged_mul N hN D D' r r' u u' hp hp' hr hc hc'
  have hval : ∀ σ : T.tri.Face → ZMod N, (∏ t : T.tri.Tet,
      symDilog N (T.chargedTetrahedron μ t) (T.roots N μ t)
        (σ (T.oppositeFace t 3)) (σ (T.oppositeFace t 1)) (σ (T.oppositeFace t 2))
        (σ (T.oppositeFace t 0)) (T.turn N μ t)) =
      symDilog N D r ((σ : Fin 4 → ZMod N) (3 : Fin 4)) ((σ : Fin 4 → ZMod N) (0 : Fin 4))
          ((σ : Fin 4 → ZMod N) (2 : Fin 4)) ((σ : Fin 4 → ZMod N) (1 : Fin 4)) u *
        symDilog N D' r' ((σ : Fin 4 → ZMod N) (3 : Fin 4))
          ((σ : Fin 4 → ZMod N) (0 : Fin 4)) ((σ : Fin 4 → ZMod N) (2 : Fin 4))
          ((σ : Fin 4 → ZMod N) (1 : Fin 4)) u' := fun σ =>
    (prod_tet _).trans (hprod _ _ _ _)
  rw [show stateSum T N μ = ((N : ℂ) ^ 4)⁻¹ * ∑ σ : Fin 4 → ZMod N,
      symDilog N D r (σ 3) (σ 0) (σ 2) (σ 1) u * symDilog N D' r' (σ 3) (σ 0) (σ 2) (σ 1) u' from
      congrArg₂ (· * ·) (congrArg (fun n : ℕ => ((N : ℂ) ^ n)⁻¹) card_vertex)
        (sum_congr_states _ _ hval),
    sum_states fun α γ β δ => symDilog N D r α δ β γ u * symDilog N D' r' α δ β γ u']
  have key : ∀ α : ZMod N,
      ∑ γ, ∑ β, ∑ δ, symDilog N D r α δ β γ u * symDilog N D' r' α δ β γ u' = N := fun α => by
    rw [show (∑ γ, ∑ β, ∑ δ, symDilog N D r α δ β γ u * symDilog N D' r' α δ β γ u') =
      ∑ _γ : ZMod N, (1 : ℂ) from Finset.sum_congr rfl fun γ _ => hsum α γ]
    simp [ZMod.card]
  simp only [key, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  field_simp

/-- For `N = 1` there is one state, every factor is `1`, and so is the value of every charged
D-triangulation. -/
theorem stateSum_one (T : DTriangulation W L ρ) (μ : TopManifold.ROrientation ℤ 3 W) :
    stateSum T 1 μ = 1 := by
  classical
  have hz : (default : ZMod 1) = 0 := Subsingleton.elim _ _
  simp [stateSum, symDilog, matrixDilog, matrixDilogInv, omega, dilogH, dilogG, hz]

/-- The tetrahedra of the boundary of the 4-simplex, each omitting one of `0, …, 4` and branched
by the order of the others, alternate in sign. -/
theorem isPositive_pentachoron_iff (x₀ : S3) (μ : TopManifold.ROrientation ℤ 3 S3) (i : Fin 5) :
    IsPositive (Pentachoron.dTriangulation x₀) μ i ↔
      (Even i.1 ↔ ¬ IsOutwardFirstOrientation μ) := by
  rw [outward_iff]
  exact Pentachoron.isPositive_iff x₀ μ i

/-- On the boundary of the 4-simplex, with five vertices, ten faces and the pentagon as link, the
normalised state sum is `1 / N²` up to an `N`-th root of unity. -/
theorem stateSum_pentachoron (x₀ : S3) (μ : TopManifold.ROrientation ℤ 3 S3)
    (hμ : ¬ IsOutwardFirstOrientation μ) (N : ℕ) [NeZero N] (hN : Odd N) :
    Nat.card Pentachoron.tri.Vertex = 5 ∧ ∃ ξ : ℂ, ξ ^ N = 1 ∧
      stateSum (Pentachoron.dTriangulation x₀) N μ = ξ / (N : ℂ) ^ 2 := by
  refine ⟨Pentachoron.card_vertex, Pentachoron.exists_stateSum_eq x₀ μ (fun i => ?_) N hN⟩
  have key : ∀ j : Fin 5, Even j.1 ↔ j = 0 ∨ j = 2 ∨ j = 4 := by decide
  rw [isPositive_pentachoron_iff x₀ μ i]
  exact ⟨fun h => (key i).1 (h.2 hμ), fun h => iff_of_true ((key i).2 h) hμ⟩

/-- The state sum sees the charge: the second charge on the same triangulation multiplies the
value, which is not zero, by `exp (-2πi / N)` exactly. -/
theorem stateSum_pentachoron_charged (x₀ : S3) (μ : TopManifold.ROrientation ℤ 3 S3)
    (hμ : ¬ IsOutwardFirstOrientation μ) (N : ℕ) [NeZero N] (hN : Odd N) :
    stateSum (Pentachoron.dTriangulation x₀) N μ ≠ 0 ∧
      stateSum (Pentachoron.chargedTriangulation x₀) N μ =
        ZMod.stdAddChar (-1 : ZMod N) * stateSum (Pentachoron.dTriangulation x₀) N μ := by
  obtain ⟨-, ξ, hξ, e⟩ := stateSum_pentachoron x₀ μ hμ N hN
  have key : ∀ j : Fin 5, Even j.1 ↔ j = 0 ∨ j = 2 ∨ j = 4 := by decide
  refine ⟨?_, Pentachoron.stateSum_chargedTriangulation x₀ μ (fun i => ?_) N hN⟩
  · rw [e]
    refine div_ne_zero (fun h0 => ?_) (pow_ne_zero 2 (Nat.cast_ne_zero.2 (NeZero.ne N)))
    simp [h0, NeZero.ne N] at hξ
  · rw [isPositive_pentachoron_iff x₀ μ i]
    exact ⟨fun h => (key i).1 (h.2 hμ), fun h => iff_of_true ((key i).2 h) hμ⟩

/-- The products over the pairs of opposite edges `v₀v₁`, `v₁v₂`, `v₀v₂` of `t` of numbers on the
edges. -/
def oppositeProduct (T : DTriangulation W L ρ) (r : T.tri.Edge → ℂ) (t : T.tri.Tet) : Fin 3 → ℂ :=
  ![r (T.tri.edge t (T.orderedEdge t 0 1 (by decide))) *
      r (T.tri.edge t (T.orderedEdge t 2 3 (by decide))),
    r (T.tri.edge t (T.orderedEdge t 1 2 (by decide))) *
      r (T.tri.edge t (T.orderedEdge t 0 3 (by decide))),
    r (T.tri.edge t (T.orderedEdge t 0 2 (by decide))) *
      r (T.tri.edge t (T.orderedEdge t 1 3 (by decide)))]

/-- The principal `2N`-th roots of the squared brackets are numbers on the edges of the
triangulation, and the chosen roots are, up to sign and one factor in each tetrahedron, their
products on opposite edges. -/
theorem numeratorRoot_common (T : DTriangulation W L ρ) {N : ℕ} [NeZero N] (hN : Odd N) :
    ∃ r : T.tri.Edge → ℂ,
      (∀ t j k (h : j ≠ k), r (T.tri.edge t (T.orderedEdge t j k h)) ^ (2 * N) =
        T.bracket t j k ^ 2) ∧
      ∀ t, ∃ c : ℂ, ∀ i, numeratorRoot T N t i ^ 2 = c * oppositeProduct T r t i ^ 2 := by
  classical
  let B : T.tri.Tet → Fin 4 → Fin 4 → ℂ := fun t a b =>
    det2 ![0, 1] (moveVec (T.z t a b) ![0, 1]) ^ 2
  have hB0 : ∀ t a, B t a a = 0 := fun t a => by
    obtain ⟨ε, -, e⟩ := moveVec_one ![0, 1]
    have h : T.z t a a = 1 := mul_eq_left.1 (T.isCocycle.1 t a a a)
    simp only [B, h, e]
    simp [det2]
  have hBs : ∀ t a b, B t b a = B t a b := fun t a b => by
    have h : T.z t b a = (T.z t a b)⁻¹ := eq_inv_of_mul_eq_one_left
      ((T.isCocycle.1 t b a b).trans (mul_eq_left.1 (T.isCocycle.1 t b b b)))
    simp only [B, h]
    exact sq_det2_moveVec_inv _ _ _
  let G : T.tri.Tet × TetEdge → ℂ := fun x => (∑ a ∈ x.2.1, ∑ b ∈ x.2.1, B x.1 a b) / 2
  have hG : ∀ x y, T.tri.EdgeStep x y → G x = G y := by
    rintro ⟨u, s⟩ ⟨u', s'⟩ ⟨f, h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    subst h1 h3
    simp only [G, h4, Finset.sum_image (fun a _ b _ h => (T.tri.perm f).injective h)]
    refine congrArg (· / 2) (Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_)
    exact congrArg (fun g => det2 ![0, 1] (moveVec g ![0, 1]) ^ 2)
      (T.isCocycle.2 f a b (fun e => h2 (e ▸ ha)) (fun e => h2 (e ▸ hb))).symm
  let r : T.tri.Edge → ℂ := fun E => (Quot.lift G hG E) ^ ((1 : ℂ) / (2 * N))
  have hr : ∀ t j k (h : j ≠ k), r (T.tri.edge t (T.orderedEdge t j k h)) =
      (T.bracket t j k ^ 2) ^ ((1 : ℂ) / (2 * N)) := fun t j k h => by
    refine congrArg (· ^ ((1 : ℂ) / (2 * N))) ?_
    have hne : T.vertex t j ≠ T.vertex t k := (T.rank t).symm.injective.ne h
    rw [bracket_sq_eq]
    change (∑ a ∈ {T.vertex t j, T.vertex t k}, ∑ b ∈ {T.vertex t j, T.vertex t k}, B t a b) / 2 =
      B t (T.vertex t j) (T.vertex t k)
    rw [Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne, hB0, hB0, hBs]
    ring
  refine ⟨r, fun t j k h => ?_, fun t => ⟨((T.denominator t ^ (N : ℂ)⁻¹) ^ 2)⁻¹, fun i => ?_⟩⟩
  · rw [hr, show ((1 : ℂ) / (2 * N)) = ((2 * N : ℕ) : ℂ)⁻¹ by push_cast; simp,
      Complex.cpow_nat_inv_pow _ (mul_ne_zero two_ne_zero (NeZero.ne N))]
  · have hd : T.denominator t ^ (N : ℂ)⁻¹ ≠ 0 := Complex.cpow_ne_zero_iff.2
      (Or.inl (Finset.prod_ne_zero_iff.2 fun k _ => T.ne_infty t k))
    rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero 2 hd), ← mul_pow,
      mul_comm (T.denominator t ^ (N : ℂ)⁻¹), numeratorRoot_sq T hN t i]
    fin_cases i <;> simp [oppositeProduct, hr]

/-- The determinations are harmless: with any other `2N`-th roots of the squared brackets on the
edges, any factor in each tetrahedron and any signs for which the powers have sum zero, the state
sum is multiplied by an `N`-th root of unity. -/
theorem stateSum_other_roots (hW : TopManifold.IsClosedManifold 3 W) (T : DTriangulation W L ρ)
    {N : ℕ} [NeZero N] (hN : Odd N)
    (μ : TopManifold.ROrientation ℤ 3 W) (r : T.tri.Edge → ℂ)
    (hr : ∀ t j k (h : j ≠ k), r (T.tri.edge t (T.orderedEdge t j k h)) ^ (2 * N) =
      T.bracket t j k ^ 2)
    (q : ∀ t, (T.chargedTetrahedron μ t).Roots N) (u : T.tri.Tet → Fin 3 → rootsOfUnity N ℂ)
    (hq : ∀ t, ∃ c : ℂ, ∀ i, (q t).turn (u t) i ^ 2 = c * oppositeProduct T r t i ^ 2) :
    ∃ ξ : ℂ, ξ ^ N = 1 ∧ stateSumAt T q u = ξ * stateSum T N μ :=
  StatementNotions.QuantumHyperbolic.exists_root_mul_stateSum T hW hN μ r hr q u hq

open Dilogarithm in
/-- Two tetrahedra of opposite signs and no charge contract to `u N²`, not `N²`, when the root of
`p₀` of the positive one is turned by `ζ⁻¹`. -/
theorem sum_symDilog_turned (N : ℕ) [NeZero N] (hN : Odd N) (D D' : ChargedTetrahedron)
    (q : D.Roots N) (q' : D'.Roots N) (e₁ e e' : Fin 3 → rootsOfUnity N ℂ)
    (hp : D.index = 1) (hp' : D'.index ≠ 1) (hr : q'.turn e' = q.turn e)
    (hq : q.turn e₁ = ![ZMod.stdAddChar (-1 : ZMod N) * q.turn e 0, q.turn e 1, q.turn e 2])
    (hd : D.edgeCharge 0 = 0 ∧ D.edgeCharge 1 = 0) (hd' : D'.edgeCharge 0 = 0 ∧ D'.edgeCharge 1 = 0)
    (hN3 : 1 < N) :
    ∑ α, ∑ β, ∑ γ, ∑ δ, symDilog N D q α β γ δ e₁ * symDilog N D' q' α β γ δ e' =
      (N : ℂ) ^ 2 * (-(q.turn e 1) / q.turn e 2) := by
  set u := -(q.turn e 1) / q.turn e 2 with hu0
  set v := -(q.turn e 0) / q.turn e 2 with hv0
  have hne := q.turn_ne_zero e
  have hc : u ^ N + v ^ N = 1 := curve_of_roots hN (turn_pow_sum q e) (hne 2)
  have hv : v ≠ 0 := div_ne_zero (neg_ne_zero.2 (hne 0)) (hne 2)
  have hu : u ^ N ≠ 1 := pow_ne_one hc hv
  have hH : dilogH N u⁻¹ ≠ 0 := dilogH_ne_zero
    (inv_ne_zero (div_ne_zero (neg_ne_zero.2 (hne 1)) (hne 2)))
    (by rw [inv_pow, Ne, inv_eq_one]; exact hu)
  have h1u : (1 : ℂ) - u ≠ 0 := by simpa using one_sub_ne_zero hu (0 : ZMod N)
  clear_value u v
  have hterm : ∀ α β γ δ, symDilog N D q α β γ δ e₁ * symDilog N D' q' α β γ δ e' =
      if γ + δ = β then
        geomMean N u * (1 - u) * (chi N (-(γ - α)) * (1 - u * chi N (γ - α))⁻¹) else 0 := by
    intro α β γ δ
    rw [symDilog_eq, symDilog_eq, hq, hr, hd.1, hd.2, hd'.1, hd'.2,
      dilogEntry_twist_zero hN, dilogEntry_pos_eq hp, dilogEntry_neg_eq hp']
    simp only [orient, hp, if_true]
    split_ifs with h
    · have hs := omega_shift_mul hc hv (γ - α)
      have hw := omega_ne_zero (curve_shift hc) hv (γ - α)
      have hd1 := one_sub_ne_zero hu (γ - α)
      simp only [chargeScalar, Int.cast_zero, mul_zero, zero_mul, zero_add, sub_zero, add_zero,
        neg_zero, zpow_zero, one_pow, one_mul, neg_mul, zero_sub]
      simp only [← hu0, ← hv0]
      set H := dilogH N u⁻¹
      have hχ := congrArg (chi N) (show α * δ + half N * α ^ 2 +
        (-(α * δ) - half N * α ^ 2) = (0 : ZMod N) by ring)
      rw [AddChar.map_add_eq_mul, AddChar.map_zero_eq_one] at hχ
      field_simp
      linear_combination geomMean N u * omega N u v 1 (γ - α) * (1 - u * chi N (γ - α)) *
        chi N (-(γ - α)) * hχ - geomMean N u * chi N (-(γ - α)) * hs
    · rw [mul_zero]
  have hsum : ∑ d : ZMod N, chi N (-d) * (1 - u * chi N d)⁻¹ * (1 - u ^ N) = N * u := by
    have he : ∀ d : ZMod N, chi N (-d) * (1 - u * chi N d)⁻¹ * (1 - u ^ N) =
        ∑ j ∈ Finset.range N, u ^ j * chi N (d * ((j : ℕ) - 1)) := fun d => by
      have h := mul_neg_geom_sum (u * chi N d) N
      rw [mul_pow u, chi_pow_card, mul_one] at h
      rw [← h, mul_assoc, inv_mul_cancel_left₀ (one_sub_ne_zero hu d), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_left_comm,
        ← AddChar.map_add_eq_mul]
      congr 2
      ring
    simp only [he]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N)]
    rw [Finset.sum_eq_single 1 (fun j hj hj1 => ?_) fun h => absurd (Finset.mem_range.2 hN3) h]
    · simp [ZMod.card, mul_comm]
    · rw [if_neg fun h => hj1 ?_]
      · simp
      · rw [sub_eq_zero, show (1 : ZMod N) = ((1 : ℕ) : ZMod N) by simp,
          ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (Finset.mem_range.1 hj),
          Nat.mod_eq_of_lt hN3] at h
        exact h
  have hinner : ∀ α, ∑ β, ∑ γ, ∑ δ, symDilog N D q α β γ δ e₁ * symDilog N D' q' α β γ δ e' =
      N * (geomMean N u * (1 - u) * ∑ d : ZMod N, chi N (-d) * (1 - u * chi N d)⁻¹) := by
    intro α
    simp only [hterm]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight α) _ _ fun γ => ?_
    rw [Finset.sum_comm]
    simp [Finset.card_univ, ZMod.card]
  simp only [hinner, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hg : geomMean N u * (1 - u) = (1 - u ^ N) / N := by
    rw [geomMean, div_mul_eq_mul_div, geom_sum_mul_neg]
  rw [hg]
  rw [← Finset.sum_mul] at hsum
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  generalize ∑ i : ZMod N, chi N (-i) * (1 - u * chi N i)⁻¹ = S at hsum ⊢
  field_simp
  linear_combination hsum

/-- The roots of one tetrahedron alone may not be changed: turning one root of one of the two
tetrahedra of the sphere changes the state sum by more than a sign and a root of unity. -/
theorem stateSum_one_root_changed (x₀ : S3) (μ : TopManifold.ROrientation ℤ 3 S3) (N : ℕ)
    [NeZero N] (hN : Odd N) (hN3 : 1 < N) :
    ∃ u : (dTriangulation x₀).tri.Tet → Fin 3 → rootsOfUnity N ℂ,
      stateSumAt (dTriangulation x₀) ((dTriangulation x₀).roots N μ) u ^ (2 * N) ≠
        stateSum (dTriangulation x₀) N μ ^ (2 * N) := by
  classical
  set T := dTriangulation x₀
  have hch : ∀ t, (T.chargedTetrahedron μ t).edgeCharge 0 = 0 ∧
      (T.chargedTetrahedron μ t).edgeCharge 1 = 0 := fun t => by
    constructor
    · change charge t (T.orderedEdge t 0 1 (by decide)) = 0
      exact charge_zero t 0 1 (by decide) (by decide)
    · change charge t (T.orderedEdge t 1 2 (by decide)) = 0
      exact charge_zero t 1 2 (by decide) (by decide)
  let ζ : rootsOfUnity N ℂ := rootsOfUnity.mkOfPowEq (ZMod.stdAddChar (-1 : ZMod N))
    (Dilogarithm.chi_pow_card _)
  let u : T.tri.Tet → Fin 3 → rootsOfUnity N ℂ := fun t =>
    if IsPositive T μ t then ![ζ * T.turn N μ t 0, T.turn N μ t 1, T.turn N μ t 2]
    else T.turn N μ t
  have hneg : ∀ t, ¬ IsPositive T μ t → (T.roots N μ t).turn (u t) = numeratorRoot T N t :=
    fun t ht => by simp only [u, if_neg ht, T.turn_roots]
  have hpos : ∀ t, IsPositive T μ t → (T.roots N μ t).turn (u t) =
      ![ZMod.stdAddChar (-1 : ZMod N) * (T.roots N μ t).turn (T.turn N μ t) 0,
        (T.roots N μ t).turn (T.turn N μ t) 1, (T.roots N μ t).turn (T.turn N μ t) 2] :=
    fun t ht => funext fun i => by
      simp only [u, if_pos ht]
      fin_cases i <;> simp [ChargedTetrahedron.Roots.turn, ζ, mul_assoc]
  have hu : ∀ t, (-(numeratorRoot T N t 1) / numeratorRoot T N t 2) ^ N = 3 / 4 := fun t => by
    rw [div_pow, hN.neg_pow, numeratorRoot_pow_eq, numeratorRoot_pow_eq,
      show numerator T t = _ from numerator_dTriangulation x₀ t]
    simp
  have hroot : ∀ a b, numeratorRoot T N a = numeratorRoot T N b := fun a b => by
    cases a <;> cases b <;> rfl
  have key : ∀ a b : Bool, a ≠ b → IsPositive T μ a → ¬ IsPositive T μ b →
      stateSumAt T (T.roots N μ) u =
        (-(numeratorRoot T N a 1) / numeratorRoot T N a 2) / (N : ℂ) ^ 2 := by
    intro a b hab ha hb
    have ha' : (T.roots N μ a).turn (T.turn N μ a) = numeratorRoot T N a := T.turn_roots N μ a
    have hpair : ∀ g : T.tri.Tet → ℂ, g a * g b = g true * g false := fun g => by
      cases a <;> cases b <;> first | exact absurd rfl hab | rfl | exact mul_comm _ _
    rw [show stateSumAt T (T.roots N μ) u = ((N : ℂ) ^ 4)⁻¹ * ∑ σ : Fin 4 → ZMod N,
          symDilog N (T.chargedTetrahedron μ a) (T.roots N μ a) (σ 3) (σ 1) (σ 2) (σ 0) (u a) *
            symDilog N (T.chargedTetrahedron μ b) (T.roots N μ b) (σ 3) (σ 1) (σ 2) (σ 0) (u b) from
        congrArg₂ (· * ·) (congrArg (fun n : ℕ => ((N : ℂ) ^ n)⁻¹) card_vertex)
          (sum_congr_states _ _ fun σ => (prod_tet _).trans (hpair fun t =>
            symDilog N (T.chargedTetrahedron μ t) (T.roots N μ t) (σ (T.oppositeFace t 3))
              (σ (T.oppositeFace t 1)) (σ (T.oppositeFace t 2)) (σ (T.oppositeFace t 0))
              (u t)).symm),
      sum_states fun α β γ δ =>
        symDilog N (T.chargedTetrahedron μ a) (T.roots N μ a) α β γ δ (u a) *
          symDilog N (T.chargedTetrahedron μ b) (T.roots N μ b) α β γ δ (u b),
      sum_symDilog_turned N hN _ _ (T.roots N μ a) (T.roots N μ b) (u a) (T.turn N μ a) (u b)
        ((T.index_chargedTetrahedron_eq_one_iff μ a).2 ha)
        (fun h => hb ((T.index_chargedTetrahedron_eq_one_iff μ b).1 h))
        ((hneg b hb).trans ((hroot b a).trans (T.turn_roots N μ a).symm)) (hpos a ha)
        (hch a) (hch b) hN3, ha']
    have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    field_simp
  refine ⟨u, ?_⟩
  have hswap : IsPositive T μ true ↔ ¬ IsPositive T μ false := by
    have h1 := isPositive_true_iff x₀ μ
    have h2 := isPositive_false_iff x₀ μ
    exact h1.trans (by rw [h2, not_not])
  have hfin : ∀ z : ℂ, z ^ N = 3 / 4 → (z / (N : ℂ) ^ 2) ^ (2 * N) ≠
      (1 / (N : ℂ) ^ 2) ^ (2 * N) := fun z hz h => by
    rw [div_pow, div_pow, one_pow, div_left_inj' (pow_ne_zero _ (pow_ne_zero 2
      (Nat.cast_ne_zero.2 (NeZero.ne N)))), mul_comm, pow_mul, hz] at h
    norm_num at h
  rw [stateSum_dTriangulation x₀ μ N hN]
  by_cases hp : IsPositive T μ true
  · rw [key true false (by decide) hp (hswap.1 hp)]
    exact hfin _ (hu true)
  · rw [key false true (by decide) (not_not.1 fun h => hp (hswap.2 h)) hp]
    exact hfin _ (hu false)

end QuantumHyperbolic.StateSumTest

end Tests

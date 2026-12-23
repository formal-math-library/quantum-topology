import Canon.Lemmas.Manifold.CylinderHomeomorph
import Canon.Lemmas.Triangulation.OrderedCylinder
import Canon.Models.FurtherNotions.InducedOrientation
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section

universe u

namespace OrderedTriangulation.InducedOrientationSanity

open Set Manifold OrderedTriangulation
open scoped Manifold ContDiff

variable {M : Type u} [TopologicalSpace M] {T : OrderedTriangulation M}

/-- The affine parametrisation of a simplex sends `0` to its first vertex `v₀`. -/
theorem affineChart_zero {k : ℕ} (σ : T.Simplex k) :
    σ.affineChart 0 = T.vertex (σ.1 0) := by
  simp only [Simplex.affineChart, PiLp.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]

/-- The affine parametrisation of a simplex sends the `i`-th unit vector to the vertex
`v_{i+1}`. -/
theorem affineChart_single {k : ℕ} (σ : T.Simplex k) (i : Fin k) :
    σ.affineChart (EuclideanSpace.single i 1) = T.vertex (σ.1 i.succ) := by
  simp only [Simplex.affineChart, PiLp.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, add_sub_cancel]

/-- On the polyhedron, the map of a simplex into `M` is the triangulation's homeomorphism. -/
theorem toSpace_of_mem {k : ℕ} (σ : T.Simplex k) (t : EuclideanSpace ℝ (Fin k))
    (h : σ.affineChart t ∈ T.complex.space) :
    σ.toSpace t = T.homeo ⟨σ.affineChart t, h⟩ := by
  rw [Simplex.toSpace, dif_pos h]

variable {W : Type u} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
  [IsManifold ((𝓡 2).prod (𝓡∂ 1)) 1 W]

/-- The barycentre `(1/4, 1/4, 1/4)` of the open standard 3-simplex. -/
theorem barycentre_mem :
    (∀ i, 0 < (WithLp.toLp 2 fun _ : Fin 3 => (1 / 4 : ℝ) : EuclideanSpace ℝ (Fin 3)) i) ∧
      ∑ i, (WithLp.toLp 2 fun _ : Fin 3 => (1 / 4 : ℝ) : EuclideanSpace ℝ (Fin 3)) i < 1 := by
  refine ⟨fun i => ?_, ?_⟩
  · norm_num
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num

/-- An ordered triangulation carries at most one orientation induced by a given orientation of
the manifold: the orientation-reversed one is never induced as well (when there is a
tetrahedron). -/
theorem isInducedOrientation_unique {T : OrderedTriangulation W} {o o' : T.Orientation}
    {oW : TangentOrientation ((𝓡 2).prod (𝓡∂ 1)) W 3} (h : T.IsInducedOrientation o oW)
    (h' : T.IsInducedOrientation o' oW) : o = o' :=
  (existsUnique_isInducedOrientation T oW).unique h h'

/-- Every ordered triangulation of an oriented 3-manifold has an induced orientation, whether or
not its homeomorphism has derivatives. -/
theorem exists_isInducedOrientation (T : OrderedTriangulation W)
    (oW : TangentOrientation ((𝓡 2).prod (𝓡∂ 1)) W 3) : ∃ o, T.IsInducedOrientation o oW :=
  (existsUnique_isInducedOrientation T oW).exists

/-- Where the map of a tetrahedron has an invertible derivative, at one point inside, the sign is
`+1` exactly when the images of the edges from the first vertex form a positive frame. -/
theorem sign_eq_one_iff_of_mfderiv {T : OrderedTriangulation W} {o : T.Orientation}
    {oW : TangentOrientation ((𝓡 2).prod (𝓡∂ 1)) W 3} (h : T.IsInducedOrientation o oW)
    (σ : T.Simplex 3) {t : EuclideanSpace ℝ (Fin 3)} (h0 : ∀ i, 0 < t i) (h1 : ∑ i, t i < 1)
    {b : Module.Basis (Fin 3) ℝ (TangentSpace ((𝓡 2).prod (𝓡∂ 1)) (σ.toSpace t))}
    (hb : ∀ i, b i = mfderiv (𝓡 3) ((𝓡 2).prod (𝓡∂ 1)) σ.toSpace t (EuclideanSpace.single i 1)) :
    o.sign σ = 1 ↔ b.orientation = oW.toFun (σ.toSpace t) := by
  have ht := mem_openTetrahedron_iff.2 ⟨h0, h1⟩
  have hop := isOrientationPreservingAt_of_mfderiv ht hb
  constructor
  · intro hs
    by_contra hne
    have := h.sign_eq ht hop (s := -1) (iff_of_false hne (by decide))
    rw [hs] at this
    exact absurd this (by decide)
  · exact fun hor => h.sign_eq ht hop (iff_of_true hor rfl)

/-- Reversing the orientation of the manifold reverses all the signs. -/
theorem isInducedOrientation_neg_iff {T : OrderedTriangulation W} {o o' : T.Orientation}
    (hn : ∀ σ, o'.sign σ = -o.sign σ) (oW : TangentOrientation ((𝓡 2).prod (𝓡∂ 1)) W 3) :
    T.IsInducedOrientation o' oW.neg ↔ T.IsInducedOrientation o oW := by
  refine forall_congr' fun σ => forall_congr' fun t => forall_congr' fun _ => forall_congr' fun _ =>
    exists_congr fun b => and_congr_right fun _ => ?_
  have h1 : b.orientation = oW.neg.toFun (σ.toSpace t) ↔
      ¬ b.orientation = oW.toFun (σ.toSpace t) := by
    constructor
    · exact fun h h' => Module.Ray.ne_neg_self _ (h'.symm.trans h)
    · exact fun h => (neg_neg b.orientation).symm.trans (congrArg Neg.neg
        ((b.orientation_eq_or_eq_neg (oW.toFun (σ.toSpace t))).resolve_left fun e => h e.symm).symm)
  rw [h1, hn]
  rcases Int.units_eq_one_or (o.sign σ) with h | h <;> rw [h] <;> simp

/-- The derivative of the map of a tetrahedron need not be invertible: a triangulation is only a
homeomorphism.  On the cylinder over the 2-sphere some triangulation has a tetrahedron and a point
inside it where the images of the edges are no basis of the tangent space. -/
theorem exists_simplex_not_basis_mfderiv :
    ∃ (T : OrderedTriangulation (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Icc (0 : ℝ) 1)) (σ : T.Simplex 3) (t : EuclideanSpace ℝ (Fin 3)),
      (∀ i, 0 < t i) ∧ ∑ i, t i < 1 ∧
        ¬ ∃ b : Module.Basis (Fin 3) ℝ (TangentSpace ((𝓡 2).prod (𝓡∂ 1)) (σ.toSpace t)),
          ∀ i, b i = mfderiv (𝓡 3) ((𝓡 2).prod (𝓡∂ 1)) σ.toSpace t
            (EuclideanSpace.single i 1) := by
  obtain ⟨T, ⟨σ⟩⟩ := exists_simplex_sphere_prod_unitInterval
  let t : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ => 1 / 4
  obtain ⟨φ, hφ⟩ := exists_homeomorph_prod_not_basis_mfderiv (I := 𝓡 2) σ.toSpace t
    fun i => EuclideanSpace.single i (1 : ℝ)
  let T' : OrderedTriangulation (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Icc (0 : ℝ) 1) := { T with homeo := T.homeo.trans φ }
  have h : Simplex.toSpace (T := T') σ = φ ∘ σ.toSpace := funext fun u => by
    by_cases hu : σ.affineChart u ∈ T.complex.space
    · have h₁ : σ.toSpace u = T.homeo ⟨_, hu⟩ := dif_pos hu
      rw [Function.comp_apply, h₁]
      exact dif_pos hu
    · have h₁ : σ.toSpace u = T.homeo ⟨T.vertex (σ.1 0), _⟩ := dif_neg hu
      rw [Function.comp_apply, h₁]
      exact dif_neg hu
  refine ⟨T', σ, t, fun i => ?_, ?_, ?_⟩
  · simp [t]
  · simp only [t, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · rw [h]
    exact hφ

end OrderedTriangulation.InducedOrientationSanity

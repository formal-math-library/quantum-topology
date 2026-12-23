/-
Tests for irreducible 3-manifolds, incompressible and boundary-incompressible surfaces,
sufficiently large 3-manifolds and Haken manifolds.
-/
import Canon.Topology.ThreeManifold.Haken
import Canon.Lemmas.Manifold.ExistsClosedBall
import Canon.Lemmas.Manifold3.BoundaryParallelDisc
import Canon.Lemmas.Manifold3.ComponentIncompressible
import Canon.Lemmas.Manifold3.CompressibleAnnulus
import Canon.Lemmas.Manifold3.ExcludedSurfaces
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.IrreducibleCharted
import Canon.Lemmas.Manifold3.SphereBicollar
import Canon.Lemmas.Manifold3.SurfaceComponents
import Canon.Lemmas.Manifold3.SurfaceCounterexamples
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.Manifold3.Transport
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.SubmanifoldBoundary
import Canon.Manifold.ModelChangeEuclidean
import Canon.Manifold3.Haken
import Canon.Manifold3.Irreducible.Sanity
import Canon.Manifold3.Models.StandardSurfaces
import Canon.Manifold3.Models.TorusBundles
import Canon.Manifold3.Models.TorusSphereSum
import Canon.Manifold3.Models.TorusTorusSum

/-!
# Tests for irreducible 3-manifolds, incompressible surfaces and Haken manifolds

## Irreducible 3-manifolds

* Examples: the 3-sphere, Euclidean 3-space, the solid torus and the 3-torus are irreducible.
  The product `S¹ × S²` is not.
* Every nonempty 3-manifold contains a sphere of the kind tested: a small round sphere in a
  chart has a bicollar.
* In a smooth 3-manifold a smoothly embedded 2-sphere in the interior has a bicollar, so the
  source's notion is implied: if the manifold is irreducible every such sphere bounds a ball.
* The ball of the definition may be given as a subset: it is enough that some embedded closed
  ball has the given sphere as its boundary sphere.  The notion agrees with
  `Manifold3.IsIrreducible`, which is stated for subsets of a space, and it is invariant under
  homeomorphisms.

## Boundary-incompressible surfaces

* Examples: every surface without boundary, every surface in a 3-manifold without boundary,
  every disc, in particular the meridian disc of the solid torus, and the strip `[0, 1] × ℝ`
  across the slab `[0, 1] × ℝ²`.
* The closed half-plane without the origin is not boundary-incompressible in the closed
  half-space: an arc that joins the two halves of its boundary line moves into the boundary
  plane.
* The end points have to stay in the boundary: the arc across the strip moves into the boundary
  of the slab when its end points are set free.
* The notion does not depend on the parametrisation of the surface nor on the atlases; for the
  inclusion of a subset of a Hausdorff 3-manifold it is `Manifold3.IsBoundaryIncompressible`.

## Incompressible surfaces

* Examples: the torus `S¹ × S¹ × {1}` of the 3-torus, and the empty surface.
* Surfaces that are not incompressible, each failing one condition: the sphere `{1} × S²` of
  `S¹ × S²`, a torus together with a sphere, a disc in the boundary of the half-space, a flat disc in Euclidean 3-space, whose
  boundary is not in the boundary, the boundary torus of the solid torus, which a meridian disc
  compresses, and a constant map.
* The condition on curves in the source's form: a curve that bounds a disc meeting the surface
  only in the curve bounds a disc in the surface.
* The notion does not depend on the parametrisation of the surface nor on the atlases; for the
  inclusion of a subset it is a condition on the subset, and for a closed nonempty subset of a
  Hausdorff second countable 3-manifold, connected or not, it is `Manifold3.IsIncompressible`.

## Sufficiently large 3-manifolds and Haken manifolds

* Examples: the 3-torus is sufficiently large and is a Haken manifold, the surface being the
  torus `S¹ × S¹ × {1}`; so is the solid torus, a 3-manifold with boundary, the surface being a
  meridian disc.
* A 3-manifold is a Haken manifold if and only if it is connected, compact and sufficiently
  large.  The two notions agree with `Manifold3.IsSufficientlyLarge` and `Manifold3.IsHaken`,
  which are stated for spaces and leave out, the first orientability and irreducibility, the
  second connectedness.
* Manifolds that fail one condition: `S¹ × S¹ × ℝ` is not compact; the torus bundle of a
  reflection is not orientable; `S¹ × S²` and the disjoint union of the 3-torus and `S¹ × S²`
  are not irreducible; the disjoint union of two 3-tori is not connected; the empty 3-manifold
  contains no surface.
* Surfaces that are not admitted, each failing one condition: the sphere `{1} × S²` of
  `S¹ × S²`, the middle disc of the cylinder `D² × [0, 1]`, which can be pushed into the
  boundary, a one-sided torus in the torus bundle of a reflection, the middle annulus of a
  thickened annulus, which is not boundary-incompressible, a plane of `ℝ³`, which is not
  compact, and the empty surface.
* The atlas chosen on the surface plays no role, the boundary of the surface is its part in the
  boundary of the 3-manifold, and the surface has no interior point in the 3-manifold.
-/

namespace HakenSanity

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

/-! ### Irreducible 3-manifolds -/

section Irreducible

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]

/-- Irreducibility in the form used for subsets of spaces: every sphere with an open bicollar
`S² × ℝ → M` is the boundary sphere of an embedded closed ball whose interior is open. -/
theorem isIrreducibleThreeManifold_iff_isIrreducible :
    IsIrreducibleThreeManifold M ↔ Manifold3.IsIrreducible M :=
  Manifold3.isIrreducible_iff_forall_sphere_extends.symm

/-- The ball need not be parametrised: a 3-manifold is irreducible if and only if for every
bicollared embedded sphere there is an embedded closed ball whose boundary sphere is the given
sphere, as a set. -/
theorem isIrreducibleThreeManifold_iff_exists_image_sphere_eq :
    IsIrreducibleThreeManifold M ↔
      ∀ e : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, M), IsEmbedding e →
        (∃ C : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (-1 : ℝ) 1, M),
          IsEmbedding C ∧ ∀ x, C (x, ⟨0, by norm_num, by norm_num⟩) = e x) →
        ∃ B : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M, IsEmbedding B ∧
          B '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = range e := by
  constructor
  · intro h e he hC
    obtain ⟨B, hB, hBe⟩ := h e he hC
    refine ⟨B, hB, ?_⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, mem_sphere_zero_iff_norm.2 hx⟩, (hBe _).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨inclusion sphere_subset_closedBall x, norm_eq_of_mem_sphere x, hBe x⟩
  · intro h e he hC
    obtain ⟨B, hB, hBe⟩ := h e he hC
    obtain ⟨B', hB', -, hB'e⟩ := hB.exists_extension_of_image_sphere_eq he hBe
    exact ⟨⟨B', hB'.continuous⟩, hB', hB'e⟩

/-- Irreducibility is a property of the underlying space: a homeomorphism, whatever the atlases,
carries an irreducible 3-manifold to an irreducible 3-manifold. -/
theorem isIrreducibleThreeManifold_of_homeomorph (φ : M ≃ₜ N)
    (h : IsIrreducibleThreeManifold M) : IsIrreducibleThreeManifold N := by
  intro e he ⟨C, hC, hCe⟩
  obtain ⟨B, hB, hBe⟩ := h ⟨φ.symm ∘ e, φ.symm.continuous.comp e.continuous⟩
    (φ.symm.isEmbedding.comp he)
    ⟨⟨φ.symm ∘ C, φ.symm.continuous.comp C.continuous⟩, φ.symm.isEmbedding.comp hC,
      fun x => congrArg φ.symm (hCe x)⟩
  refine ⟨⟨φ ∘ B, φ.continuous.comp B.continuous⟩, φ.isEmbedding.comp hB, fun x => ?_⟩
  have := congrArg φ (hBe x)
  simpa using this

/-- The source's spheres are among those tested: a smoothly embedded 2-sphere in the interior of
a smooth 3-manifold has a bicollar. -/
theorem exists_bicollar_of_isSmoothEmbedding_sphere [T2Space M]
    [IsManifold (𝓡∂ 3) ∞ M]
    (e : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, M))
    (he : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ e)
    (hint : ∀ x, e x ∈ (𝓡∂ 3).interior M) :
    ∃ C : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (-1 : ℝ) 1, M),
      IsEmbedding C ∧ ∀ x, C (x, ⟨0, by norm_num, by norm_num⟩) = e x :=
  Manifold3.exists_bicollar_of_isSmoothEmbedding he hint

/-- The source's notion: in a smooth irreducible 3-manifold every smoothly embedded 2-sphere in
the interior is the boundary of an embedded closed 3-ball. -/
theorem exists_ball_of_isSmoothEmbedding_sphere [T2Space M]
    [IsManifold (𝓡∂ 3) ∞ M]
    (h : IsIrreducibleThreeManifold M) {f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M}
    (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ f)
    (hint : ∀ x, f x ∈ (𝓡∂ 3).interior M) :
    ∃ B : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M, IsEmbedding B ∧
      B '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = range f :=
  isIrreducibleThreeManifold_iff_exists_image_sphere_eq.1 h ⟨f, hf.contMDiff.continuous⟩
    hf.isEmbedding (Manifold3.exists_bicollar_of_isSmoothEmbedding hf hint)

/-- In a smooth 3-manifold without boundary every smoothly embedded 2-sphere qualifies: if the
manifold is irreducible, each is the boundary of an embedded closed 3-ball. -/
theorem exists_ball_of_isSmoothEmbedding_sphere_of_boundary_eq_empty [T2Space M]
    [IsManifold (𝓡∂ 3) ∞ M]
    (h : IsIrreducibleThreeManifold M) (h0 : (𝓡∂ 3).boundary M = ∅)
    {f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M}
    (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ f) :
    ∃ B : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M, IsEmbedding B ∧
      B '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = range f :=
  exists_ball_of_isSmoothEmbedding_sphere h hf fun x => by
    rw [← ModelWithCorners.compl_boundary, h0, compl_empty]
    exact mem_univ _

/-- The empty 3-manifold is irreducible: it contains no sphere. -/
theorem isIrreducibleThreeManifold_of_isEmpty [IsEmpty M] : IsIrreducibleThreeManifold M :=
  fun e _ _ => (IsEmpty.false (e ⟨EuclideanSpace.single 0 1, by simp⟩)).elim

/-- Example: the 3-sphere is irreducible (Alexander's theorem). -/
theorem isIrreducibleThreeManifold_threeSphere :
    IsIrreducibleThreeManifold Manifold3.ThreeSphere :=
  isIrreducibleThreeManifold_iff_isIrreducible.2 Manifold3.ThreeSphere.isIrreducible

/-- Example: Euclidean 3-space is irreducible (Alexander's theorem). -/
theorem isIrreducibleThreeManifold_euclideanThreeSpace :
    IsIrreducibleThreeManifold Manifold3.EuclideanThreeSpace :=
  isIrreducibleThreeManifold_iff_isIrreducible.2 Manifold3.EuclideanThreeSpace.isIrreducible

/-- Example with boundary: the solid torus `S¹ × D²` is irreducible. -/
theorem isIrreducibleThreeManifold_solidTorus :
    IsIrreducibleThreeManifold Manifold3.SolidTorus :=
  isIrreducibleThreeManifold_iff_isIrreducible.2 Manifold3.SolidTorus.isIrreducible

/-- Example: the 3-torus is irreducible. -/
theorem isIrreducibleThreeManifold_threeTorus :
    IsIrreducibleThreeManifold Manifold3.ThreeTorus :=
  isIrreducibleThreeManifold_iff_isIrreducible.2 Manifold3.ThreeTorus.isIrreducible

/-- The product `S¹ × S²` is not irreducible: the sphere `{1} × S²` is bicollared and bounds no
ball. -/
theorem not_isIrreducibleThreeManifold_circleSphere :
    ¬ IsIrreducibleThreeManifold Manifold3.CircleSphere := fun h =>
  Manifold3.CircleSphere.not_isIrreducible (isIrreducibleThreeManifold_iff_isIrreducible.1 h)

/-- The open half-space `x₀ > 0` without the point `(1, 0, 0)` is not irreducible: a small round
sphere about the missing point bounds no ball. -/
theorem not_isIrreducibleThreeManifold_puncturedOpenHalfSpace :
    ¬ IsIrreducibleThreeManifold
      (⟨{x | 0 < x.1 0} ∩ {x | x.1 ≠ EuclideanSpace.single 0 1},
        (isOpen_lt continuous_const (by fun_prop)).inter
          (isOpen_ne_fun continuous_subtype_val continuous_const)⟩ :
        TopologicalSpace.Opens (EuclideanHalfSpace 3)) := by
  intro h
  set U : TopologicalSpace.Opens (EuclideanHalfSpace 3) :=
    ⟨{x | 0 < x.1 0} ∩ {x | x.1 ≠ EuclideanSpace.single 0 1}, _⟩
  have hpt : ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 →
      (!₂[Real.exp (v 0), v 1, v 2] : EuclideanSpace ℝ (Fin 3)) ≠ EuclideanSpace.single 0 1 := fun v hv he => by
    refine hv (PiLp.ext fun i => ?_)
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w i) he
    fin_cases i <;> simpa using h0
  have hlog : ∀ y : U,
      (!₂[Real.log (y.1.1 0), y.1.1 1, y.1.1 2] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun y he => by
    have hy : 0 < y.1.1 0 := y.2.1
    refine y.2.2 (PiLp.ext fun i => ?_)
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w i) he
    fin_cases i
    · simpa using Real.eq_one_of_pos_of_log_eq_zero hy (by simpa using h0)
    · simpa using h0
    · simpa using h0
  let e : U ≃ₜ {v : EuclideanSpace ℝ (Fin 3) // v ≠ 0} :=
    { toFun := fun y => ⟨_, hlog y⟩
      invFun := fun v => ⟨⟨!₂[Real.exp (v.1 0), v.1 1, v.1 2], by
          simpa using (Real.exp_pos (v.1 0)).le⟩,
        ⟨by simpa using Real.exp_pos (v.1 0), hpt v.1 v.2⟩⟩
      left_inv := fun y => Subtype.ext (Subtype.ext (PiLp.ext fun i => by
        have hy : 0 < y.1.1 0 := y.2.1
        fin_cases i <;> simp [Real.exp_log hy]))
      right_inv := fun v => Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have h0 : Continuous fun y : U => Real.log (y.1.1 0) :=
          Continuous.log (by fun_prop) fun y => ne_of_gt y.2.1
        fun_prop
      continuous_invFun := by fun_prop }
  exact Manifold3.not_isIrreducible_punctured
    ((isIrreducibleThreeManifold_iff_isIrreducible.1 h).of_homeomorph e)

/-- The shell `(x, t) ↦ (1/2 + t/4) x` between the spheres of radius `1/4` and `3/4` in the
closed unit ball of `ℝ³`. -/
def shell : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (-1 : ℝ) 1,
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun p := ⟨(1 / 2 + (p.2 : ℝ) / 4) • (p.1 : EuclideanSpace ℝ (Fin 3)), by
    have h1 := p.2.2.1
    have h2 := p.2.2.2
    rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere p.1, mul_one, Real.norm_eq_abs,
      abs_le]
    constructor <;> linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

/-- The shell map is a topological embedding: the radius `1/2 + t/4` is positive and recovers
`t`, and the direction recovers the point of the sphere. -/
theorem isEmbedding_shell : IsEmbedding shell := by
  refine (shell.continuous.isClosedEmbedding fun p q h => ?_).isEmbedding
  have h' : (1 / 2 + (p.2 : ℝ) / 4) • (p.1 : EuclideanSpace ℝ (Fin 3)) =
      (1 / 2 + (q.2 : ℝ) / 4) • (q.1 : EuclideanSpace ℝ (Fin 3)) := congrArg Subtype.val h
  have hp : 0 < 1 / 2 + (p.2 : ℝ) / 4 := by linarith [p.2.2.1]
  have hq : 0 < 1 / 2 + (q.2 : ℝ) / 4 := by linarith [q.2.2.1]
  have hn := congrArg norm h'
  rw [norm_smul, norm_smul, norm_eq_of_mem_sphere p.1, norm_eq_of_mem_sphere q.1, mul_one,
    mul_one, Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le] at hn
  rw [hn] at h'
  refine Prod.ext (Subtype.ext (smul_right_injective _ hq.ne' h')) (Subtype.ext ?_)
  linarith

/-- The definition is not empty of content: every nonempty 3-manifold contains an embedded
2-sphere with a bicollar, a small round sphere in a chart. -/
theorem exists_isEmbedding_sphere_bicollar [Nonempty M] :
    ∃ e : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, M), IsEmbedding e ∧
      ∃ C : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (-1 : ℝ) 1, M),
        IsEmbedding C ∧ ∀ x, C (x, ⟨0, by norm_num, by norm_num⟩) = e x := by
  obtain ⟨B, hB⟩ := Manifold.exists_isEmbedding_closedBall (n := 3) (M := M)
  have hi : IsEmbedding fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (x, (⟨0, by norm_num, by norm_num⟩ : Icc (-1 : ℝ) 1)) :=
    isEmbedding_prodMkLeft _
  exact ⟨(B.comp shell).comp ⟨_, hi.continuous⟩, (hB.comp isEmbedding_shell).comp hi,
    B.comp shell, hB.comp isEmbedding_shell, fun x => rfl⟩

/-- Not every nonempty 3-manifold is irreducible.  A nonempty 3-manifold contains embedded
balls, so the ball of the definition has to be bounded by the given sphere. -/
theorem exists_nonempty_not_isIrreducibleThreeManifold :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M),
      Nonempty M ∧ ¬ IsIrreducibleThreeManifold M :=
  ⟨Manifold3.CircleSphere, inferInstance, inferInstance,
    Manifold3.CircleSphere.connectedSpace.toNonempty, not_isIrreducibleThreeManifold_circleSphere⟩

end Irreducible

/-! ### Boundary-incompressible surfaces -/

section BoundaryIncompressible

variable {F F' M N : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [TopologicalSpace F'] [ChartedSpace (EuclideanHalfSpace 2) F']
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]

/-- The boundary of a manifold is carried to the boundary by every homeomorphism, whatever the
atlases: it is the set of boundary points of the underlying space. -/
theorem mem_boundary_iff_of_homeomorph {n : ℕ} [NeZero n] {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace n) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace n) Y] (e : X ≃ₜ Y) (x : X) :
    x ∈ (𝓡∂ n).boundary X ↔ e x ∈ (𝓡∂ n).boundary Y := by
  rw [← TopManifold.boundary_eq_modelBoundary, ← TopManifold.boundary_eq_modelBoundary,
    ← TopManifold.preimage_boundary e]
  rfl

/-- A surface without boundary is boundary-incompressible: it has no arc with end points on its
boundary. -/
theorem isBoundaryIncompressibleSurface_of_boundary_eq_empty (f : C(F, M))
    (h : (𝓡∂ 2).boundary F = ∅) : IsBoundaryIncompressibleSurface f :=
  fun α _ h0 _ _ => absurd h0 (by rw [h]; exact notMem_empty _)

/-- In a 3-manifold without boundary every surface is boundary-incompressible: no arc moves into
the boundary. -/
theorem isBoundaryIncompressibleSurface_of_boundary_eq_empty_right (f : C(F, M))
    (h : (𝓡∂ 3).boundary M = ∅) : IsBoundaryIncompressibleSurface f := by
  rintro α - - - ⟨H, -, h1, -⟩
  exact absurd (h1 0) (by rw [h]; exact notMem_empty _)

/-- A disc is boundary-incompressible in every 3-manifold and for every map: an arc of the
closed unit disc with end points on the unit circle moves, with fixed end points, onto an arc of
the circle. -/
theorem isBoundaryIncompressibleSurface_of_homeomorph_closedBall (f : C(F, M))
    (e : F ≃ₜ closedBall (0 : ℂ) 1) : IsBoundaryIncompressibleSurface f := by
  intro α _ h0 h1 _
  have hF : ∀ x : F, x ∈ (𝓡∂ 2).boundary F ↔ ‖(e x : ℂ)‖ = 1 := fun x => by
    rw [← TopManifold.boundary_eq_modelBoundary, ← TopManifold.preimage_boundary e,
      TopManifold.boundary_complexClosedBall]
    rfl
  have ha : (e (α 0) : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 ((hF _).1 h0)
  have hb : (e (α 1) : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 ((hF _).1 h1)
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; norm_num
  obtain ⟨γ, hγ⟩ := (isPathConnected_sphere hrank (0 : ℂ) zero_le_one).joinedIn _ ha _ hb
  have hγn : ∀ s, ‖γ s‖ = 1 := fun s => mem_sphere_zero_iff_norm.1 (hγ s)
  have hmem : ∀ p : unitInterval × unitInterval,
      (1 - (p.1 : ℝ)) • (e (α p.2) : ℂ) + (p.1 : ℝ) • γ p.2 ∈ closedBall (0 : ℂ) 1 := fun p =>
    (convex_closedBall (0 : ℂ) 1) (e (α p.2)).2
      (mem_closedBall_zero_iff.2 (hγn p.2).le) (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)
  let G : C(unitInterval × unitInterval, F) :=
    ⟨fun p => e.symm ⟨_, hmem p⟩, e.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)⟩
  have hG : ∀ p, (e (G p) : ℂ) = (1 - (p.1 : ℝ)) • (e (α p.2) : ℂ) + (p.1 : ℝ) • γ p.2 :=
    fun p => by simp [G]
  refine ⟨G, fun s => ?_, fun s => ?_, fun t => ⟨?_, ?_⟩⟩
  · apply e.injective
    apply Subtype.ext
    rw [hG]
    simp
  · rw [hF, hG]
    simpa using hγn s
  · rw [hF, hG]
    have h : (1 - (t : ℝ)) • (e (α 0) : ℂ) + (t : ℝ) • γ 0 = e (α 0) := by
      rw [γ.source, ← add_smul, sub_add_cancel, one_smul]
    rw [h]
    exact (hF _).1 h0
  · rw [hF, hG]
    have h : (1 - (t : ℝ)) • (e (α 1) : ℂ) + (t : ℝ) • γ 1 = e (α 1) := by
      rw [γ.target, ← add_smul, sub_add_cancel, one_smul]
    rw [h]
    exact (hF _).1 h1

/-- Example: the meridian disc `{1} × D²` of the solid torus `S¹ × D²` is
boundary-incompressible. -/
theorem isBoundaryIncompressibleSurface_meridianDisc :
    IsBoundaryIncompressibleSurface
      (⟨Manifold3.SolidTorus.meridianDisc, Manifold3.SolidTorus.contMDiff_meridianDisc.continuous⟩ :
        C(Manifold.ClosedBall 2, Manifold3.SolidTorus)) :=
  isBoundaryIncompressibleSurface_of_homeomorph_closedBall _ Manifold3.SolidTorus.complexDisc.symm

/-- Boundary-incompressibility does not depend on the parametrisation of the surface, nor on the
atlas of its domain: composing with a homeomorphism of surfaces preserves it. -/
theorem isBoundaryIncompressibleSurface_comp_homeomorph {f : C(F, M)}
    (h : IsBoundaryIncompressibleSurface f) (e : F' ≃ₜ F) :
    IsBoundaryIncompressibleSurface (f.comp ⟨e, e.continuous⟩) := by
  intro α hα h0 h1 ⟨H, hH0, hH1, hHt⟩
  obtain ⟨G, hG0, hG1, hGt⟩ := h ((⟨e, e.continuous⟩ : C(F', F)).comp α)
    (e.injective.comp hα) ((mem_boundary_iff_of_homeomorph e _).1 h0)
    ((mem_boundary_iff_of_homeomorph e _).1 h1) ⟨H, hH0, hH1, hHt⟩
  refine ⟨(⟨e.symm, e.symm.continuous⟩ : C(F, F')).comp G, fun s => ?_, fun s => ?_,
    fun t => ⟨?_, ?_⟩⟩
  · simp [hG0]
  · exact (mem_boundary_iff_of_homeomorph e _).2 (by simpa using hG1 s)
  · exact (mem_boundary_iff_of_homeomorph e _).2 (by simpa using (hGt t).1)
  · exact (mem_boundary_iff_of_homeomorph e _).2 (by simpa using (hGt t).2)

theorem isBoundaryIncompressibleSurface_comp_homeomorph_iff {f : C(F, M)} (e : F' ≃ₜ F) :
    IsBoundaryIncompressibleSurface (f.comp ⟨e, e.continuous⟩) ↔
      IsBoundaryIncompressibleSurface f := by
  refine ⟨fun h => ?_, fun h => isBoundaryIncompressibleSurface_comp_homeomorph h e⟩
  have h' := isBoundaryIncompressibleSurface_comp_homeomorph h e.symm
  have hf : (f.comp ⟨e, e.continuous⟩).comp ⟨e.symm, e.symm.continuous⟩ = f := by
    ext x
    simp
  rwa [hf] at h'

/-- Boundary-incompressibility is preserved by homeomorphisms of the 3-manifold, whatever the
atlases. -/
theorem isBoundaryIncompressibleSurface_homeomorph_comp {f : C(F, M)}
    (h : IsBoundaryIncompressibleSurface f) (φ : M ≃ₜ N) :
    IsBoundaryIncompressibleSurface ((⟨φ, φ.continuous⟩ : C(M, N)).comp f) := by
  intro α hα h0 h1 ⟨H, hH0, hH1, hHt⟩
  refine h α hα h0 h1 ⟨(⟨φ.symm, φ.symm.continuous⟩ : C(N, M)).comp H, fun s => ?_, fun s => ?_,
    fun t => ⟨?_, ?_⟩⟩
  · simp [hH0]
  · exact (mem_boundary_iff_of_homeomorph φ _).2 (by simpa using hH1 s)
  · exact (mem_boundary_iff_of_homeomorph φ _).2 (by simpa using (hHt t).1)
  · exact (mem_boundary_iff_of_homeomorph φ _).2 (by simpa using (hHt t).2)

theorem isBoundaryIncompressibleSurface_homeomorph_comp_iff {f : C(F, M)} (φ : M ≃ₜ N) :
    IsBoundaryIncompressibleSurface ((⟨φ, φ.continuous⟩ : C(M, N)).comp f) ↔
      IsBoundaryIncompressibleSurface f := by
  refine ⟨fun h => ?_, fun h => isBoundaryIncompressibleSurface_homeomorph_comp h φ⟩
  have h' := isBoundaryIncompressibleSurface_homeomorph_comp h φ.symm
  have hf : (⟨φ.symm, φ.symm.continuous⟩ : C(N, M)).comp
      ((⟨φ, φ.continuous⟩ : C(M, N)).comp f) = f := by
    ext x
    simp
  rwa [hf] at h'

/-- For the inclusion of a subset of a Hausdorff 3-manifold, whatever the atlas of the subset,
the notion is `Manifold3.IsBoundaryIncompressible`, which is stated for subsets of a space with
the boundary points of `TopManifold.boundary`. -/
theorem isBoundaryIncompressibleSurface_subtypeVal_iff [T2Space M] {S : Set M}
    [ChartedSpace (EuclideanHalfSpace 2) S] :
    IsBoundaryIncompressibleSurface (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) ↔
      Manifold3.IsBoundaryIncompressible S := by
  have hemb : ∀ α : C(unitInterval, S), Function.Injective α ↔ IsEmbedding α := fun α =>
    ⟨fun h => (α.continuous.isClosedEmbedding h).isEmbedding, fun h => h.injective⟩
  have h2 : TopManifold.boundary 2 S = (𝓡∂ 2).boundary S := TopManifold.boundary_eq_modelBoundary
  have h3 : TopManifold.boundary 3 M = (𝓡∂ 3).boundary M := TopManifold.boundary_eq_modelBoundary
  constructor
  · intro h α hα h0 h1 ⟨H, hH0, hH1, hHe⟩
    rw [h2] at h0 h1
    rw [h3] at hH1 hHe
    obtain ⟨G, hG0, hG1, hGe⟩ := h α ((hemb α).2 hα) h0 h1
      ⟨H.comp ⟨Prod.swap, continuous_swap⟩, fun s => hH0 s, fun s => hH1 s, fun t => hHe t⟩
    rw [h2]
    exact ⟨G.comp ⟨Prod.swap, continuous_swap⟩, fun t => hG0 t, fun t => hG1 t, fun s => hGe s⟩
  · intro h α hα h0 h1 ⟨H, hH0, hH1, hHe⟩
    rw [← h2] at h0 h1
    rw [← h3] at hH1 hHe
    obtain ⟨G, hG0, hG1, hGe⟩ := h α ((hemb α).1 hα) h0 h1
      ⟨H.comp ⟨Prod.swap, continuous_swap⟩, fun s => hH0 s, fun s => hH1 s, fun t => hHe t⟩
    rw [h2] at hG1 hGe
    exact ⟨G.comp ⟨Prod.swap, continuous_swap⟩, fun t => hG0 t, fun t => hG1 t, fun s => hGe s⟩

end BoundaryIncompressible

/-! #### The punctured half-plane -/

/-- The closed half-plane with the origin removed, as a surface: an open subset of the closed
half-plane.  Its boundary, the boundary line without the origin, has two components. -/
def puncturedHalfPlane : TopologicalSpace.Opens (EuclideanHalfSpace 2) :=
  ⟨{x | x.1 ≠ 0}, isOpen_ne_fun continuous_subtype_val continuous_const⟩

/-- The boundary of the punctured half-plane is its part on the boundary line `x₀ = 0`. -/
theorem mem_boundary_puncturedHalfPlane_iff (x : puncturedHalfPlane) :
    x ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ x.1.1 0 = 0 := by
  have h : TopManifold.boundary 2 puncturedHalfPlane =
      Subtype.val ⁻¹' TopManifold.boundary 2 (EuclideanHalfSpace 2) :=
    TopManifold.boundary_subtype_of_isOpen puncturedHalfPlane.2
  rw [← TopManifold.boundary_eq_modelBoundary, h, TopManifold.boundary_halfSpace]
  rfl

/-- The boundary of the closed half-space is the plane `x₀ = 0`. -/
theorem mem_boundary_halfSpace_iff (y : EuclideanHalfSpace 3) :
    y ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) ↔ y.1 0 = 0 := by
  rw [← TopManifold.boundary_eq_modelBoundary, TopManifold.boundary_halfSpace]
  rfl

/-- The closed half-plane as the part `x₂ = 0` of the closed half-space. -/
def halfPlaneInHalfSpace : C(EuclideanHalfSpace 2, EuclideanHalfSpace 3) where
  toFun x := ⟨!₂[x.1 0, x.1 1, 0], by simpa using x.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop

theorem isEmbedding_halfPlaneInHalfSpace : IsEmbedding halfPlaneInHalfSpace := by
  have hg : Continuous fun y : EuclideanHalfSpace 3 =>
      (⟨!₂[y.1 0, y.1 1], by simpa using y.2⟩ : EuclideanHalfSpace 2) := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop
  refine Function.LeftInverse.isEmbedding (f := fun y : EuclideanHalfSpace 3 =>
      (⟨!₂[y.1 0, y.1 1], by simpa using y.2⟩ : EuclideanHalfSpace 2)) (fun x => ?_) hg
    halfPlaneInHalfSpace.continuous
  apply Subtype.ext
  ext i
  fin_cases i <;> rfl


/-- The punctured half-plane as a surface in the closed half-space. -/
def puncturedHalfPlaneInHalfSpace : C(puncturedHalfPlane, EuclideanHalfSpace 3) :=
  halfPlaneInHalfSpace.comp ⟨Subtype.val, continuous_subtype_val⟩

theorem isEmbedding_puncturedHalfPlaneInHalfSpace : IsEmbedding puncturedHalfPlaneInHalfSpace :=
  isEmbedding_halfPlaneInHalfSpace.comp IsEmbedding.subtypeVal

theorem puncturedHalfPlaneInHalfSpace_mem_boundary (x : puncturedHalfPlane)
    (hx : x ∈ (𝓡∂ 2).boundary puncturedHalfPlane) :
    puncturedHalfPlaneInHalfSpace x ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) := by
  rw [mem_boundary_halfSpace_iff]
  exact (mem_boundary_puncturedHalfPlane_iff x).1 hx

/-- An arc of the punctured half-plane that joins the two halves of its boundary line. -/
def crossingArc : C(unitInterval, puncturedHalfPlane) where
  toFun s := ⟨⟨!₂[(s : ℝ) * (1 - s), 2 * s - 1], by
      simpa using mul_nonneg s.2.1 (sub_nonneg.2 s.2.2)⟩, by
    intro h
    have h0 : (s : ℝ) * (1 - s) = 0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : 2 * (s : ℝ) - 1 = 0 := congrFun (congrArg WithLp.ofLp h) 1
    have h2 : (s : ℝ) = 1 / 2 := by linarith
    rw [h2] at h0
    norm_num at h0⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _) _
    fin_cases i <;> simp <;> fun_prop

/-- The punctured half-plane is not boundary-incompressible in the closed half-space: the arc
`crossingArc` moves into the boundary plane, through the origin, but in the surface it joins two
different components of the boundary. -/
theorem not_isBoundaryIncompressibleSurface_puncturedHalfPlane :
    ¬ IsBoundaryIncompressibleSurface puncturedHalfPlaneInHalfSpace := by
  intro h
  have hα0 : crossingArc 0 ∈ (𝓡∂ 2).boundary puncturedHalfPlane := by
    rw [mem_boundary_puncturedHalfPlane_iff]; simp [crossingArc]
  have hα1 : crossingArc 1 ∈ (𝓡∂ 2).boundary puncturedHalfPlane := by
    rw [mem_boundary_puncturedHalfPlane_iff]; simp [crossingArc]
  have hinj : Function.Injective crossingArc := by
    intro s t hst
    have h1 := congrFun (congrArg WithLp.ofLp (congrArg Subtype.val (congrArg Subtype.val hst))) 1
    simp [crossingArc] at h1
    exact Subtype.ext h1
  let H : C(unitInterval × unitInterval, EuclideanHalfSpace 3) :=
    ⟨fun p => ⟨!₂[(1 - (p.1 : ℝ)) * ((p.2 : ℝ) * (1 - p.2)), 2 * p.2 - 1, 0], by
      simpa using mul_nonneg (sub_nonneg.2 p.1.2.2) (mul_nonneg p.2.2.1 (sub_nonneg.2 p.2.2.2))⟩, by
      refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
      fin_cases i <;> simp <;> fun_prop⟩
  have hH : ∃ H : C(unitInterval × unitInterval, EuclideanHalfSpace 3),
      (∀ s, H (0, s) = puncturedHalfPlaneInHalfSpace (crossingArc s)) ∧
      (∀ s, H (1, s) ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3)) ∧
      ∀ t, H (t, 0) ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) ∧
        H (t, 1) ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) := by
    refine ⟨H, fun s => ?_, fun s => ?_, fun t => ⟨?_, ?_⟩⟩
    · apply Subtype.ext
      ext i
      fin_cases i <;> simp [H, puncturedHalfPlaneInHalfSpace, halfPlaneInHalfSpace, crossingArc]
    · rw [mem_boundary_halfSpace_iff]; simp [H]
    · rw [mem_boundary_halfSpace_iff]; simp [H]
    · rw [mem_boundary_halfSpace_iff]; simp [H]
  obtain ⟨G, hG0, hG1, hGt⟩ := h crossingArc hinj hα0 hα1 hH
  -- the second coordinate is nonzero on the boundary and changes sign along `G (1, ·)`
  let φ : puncturedHalfPlane → ℝ := fun x => x.1.1 1
  have hφ : Continuous φ := by fun_prop
  have hne : ∀ x ∈ (𝓡∂ 2).boundary puncturedHalfPlane, φ x ≠ 0 := by
    intro x hx h1
    rw [mem_boundary_puncturedHalfPlane_iff] at hx
    apply x.2
    ext i
    fin_cases i
    · exact hx
    · exact h1
  have key : ∀ γ : unitInterval → puncturedHalfPlane, Continuous γ →
      (∀ t, γ t ∈ (𝓡∂ 2).boundary puncturedHalfPlane) → φ (γ 0) < 0 → φ (γ 1) < 0 := by
    intro γ hγ hb h0
    by_contra h1
    obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 (hφ.comp hγ)
      (show (0 : ℝ) ∈ Icc ((φ ∘ γ) 0) ((φ ∘ γ) 1) from ⟨h0.le, not_lt.1 h1⟩)
    exact hne _ (hb t) ht
  have key' : ∀ γ : unitInterval → puncturedHalfPlane, Continuous γ →
      (∀ t, γ t ∈ (𝓡∂ 2).boundary puncturedHalfPlane) → 0 < φ (γ 0) → 0 < φ (γ 1) := by
    intro γ hγ hb h0
    by_contra h1
    obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) 0 (hφ.comp hγ)
      (show (0 : ℝ) ∈ Icc ((φ ∘ γ) 1) ((φ ∘ γ) 0) from ⟨not_lt.1 h1, h0.le⟩)
    exact hne _ (hb t) ht
  have h00 : φ (G (1, 0)) < 0 :=
    key (fun t => G (t, 0)) (by fun_prop) (fun t => (hGt t).1) (by
      rw [hG0]; simp [φ, crossingArc])
  have h11 : 0 < φ (G (1, 1)) :=
    key' (fun t => G (t, 1)) (by fun_prop) (fun t => (hGt t).2) (by
      rw [hG0]; simp [φ, crossingArc])
  exact absurd (key (fun s => G (1, s)) (by fun_prop) hG1 h00) (not_lt.2 h11.le)

/-- A surface need not be boundary-incompressible: the punctured half-plane is embedded in the
closed half-space, with its boundary in the boundary, and it is not boundary-incompressible. -/
theorem exists_isEmbedding_not_isBoundaryIncompressibleSurface :
    ∃ (F M : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F)
      (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M) (f : C(F, M)),
      IsEmbedding f ∧ (∀ x ∈ (𝓡∂ 2).boundary F, f x ∈ (𝓡∂ 3).boundary M) ∧
        ¬ IsBoundaryIncompressibleSurface f :=
  ⟨puncturedHalfPlane, EuclideanHalfSpace 3, inferInstance, inferInstance, inferInstance,
    inferInstance, puncturedHalfPlaneInHalfSpace, isEmbedding_puncturedHalfPlaneInHalfSpace,
    puncturedHalfPlaneInHalfSpace_mem_boundary,
    not_isBoundaryIncompressibleSurface_puncturedHalfPlane⟩

/-! #### A strip across a slab -/

/-- A continuous function on `[0, 1]` that takes only the values `0` and `1` is constant. -/
theorem eq_of_forall_eq_zero_or_eq_one {γ : unitInterval → unitInterval} (hγ : Continuous γ)
    (h : ∀ t, γ t = 0 ∨ γ t = 1) (a b : unitInterval) : γ a = γ b := by
  have hc : Continuous fun t => (γ t : ℝ) := continuous_subtype_val.comp hγ
  have key : ∀ a b : unitInterval, γ a = 0 → γ b = 1 → False := by
    intro a b ha hb
    obtain ⟨t, ht⟩ := intermediate_value_univ a b hc
      (show (1 / 2 : ℝ) ∈ Icc ((γ a : ℝ)) (γ b) by rw [ha, hb]; norm_num)
    have ht' : (γ t : ℝ) = 1 / 2 := ht
    rcases h t with h0 | h1
    · rw [h0] at ht'; norm_num at ht'
    · rw [h1] at ht'; norm_num at ht'
  rcases h a with ha | ha <;> rcases h b with hb | hb
  · rw [ha, hb]
  · exact (key a b ha hb).elim
  · exact (key b a hb ha).elim
  · rw [ha, hb]

/-- The strip `[0, 1] × ℝ`, a surface whose boundary consists of the two lines `{0} × ℝ` and
`{1} × ℝ`. -/
abbrev Strip : Type := Manifold.ProdOverHalfSpace 1 (unitInterval × EuclideanSpace ℝ (Fin 1))

/-- The slab `[0, 1] × ℝ²`, a 3-manifold whose boundary consists of the two planes `{0} × ℝ²`
and `{1} × ℝ²`. -/
abbrev Slab : Type := Manifold.ProdOverHalfSpace 2 (unitInterval × EuclideanSpace ℝ (Fin 2))

/-- The point `(s, y)` of the strip. -/
def Strip.mk (s : unitInterval) (y : ℝ) : Strip :=
  Manifold.ModelChange.equiv _ _ _ (s, !₂[y])

/-- The coordinate of the strip in `[0, 1]`. -/
def Strip.height : C(Strip, unitInterval) :=
  ⟨fun p => ((Manifold.ModelChange.equiv _ _ _).symm p).1, continuous_fst⟩

/-- The coordinate of the strip in `ℝ`. -/
def Strip.coord : C(Strip, ℝ) :=
  ⟨fun p => ((Manifold.ModelChange.equiv _ _ _).symm p).2 0,
    (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)⟩

theorem Strip.continuous_mk : Continuous fun p : unitInterval × ℝ => Strip.mk p.1 p.2 := by
  change Continuous fun p : unitInterval × ℝ => (p.1, !₂[p.2])
  refine continuous_fst.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  fin_cases i
  simpa using continuous_snd

theorem Strip.height_mk (s : unitInterval) (y : ℝ) : Strip.height (Strip.mk s y) = s := rfl

theorem Strip.mk_height_coord (p : Strip) : Strip.mk (Strip.height p) (Strip.coord p) = p := by
  change (((Manifold.ModelChange.equiv _ _ _).symm p).1,
    !₂[((Manifold.ModelChange.equiv _ _ _).symm p).2 0]) = (Manifold.ModelChange.equiv _ _ _).symm p
  refine Prod.ext rfl ?_
  ext i
  fin_cases i
  rfl

/-- The boundary of the strip `[0, 1] × ℝ` consists of the points over the end points of
`[0, 1]`. -/
theorem Strip.mem_boundary_iff (p : Strip) :
    p ∈ (𝓡∂ 2).boundary Strip ↔ Strip.height p = 0 ∨ Strip.height p = 1 := by
  rw [← TopManifold.boundary_eq_modelBoundary]
  have h := TopManifold.mem_boundary_prod_iff (k := 1) (m := 1)
    (y := ((Manifold.ModelChange.equiv _ _ _).symm p).1)
    (x := ((Manifold.ModelChange.equiv _ _ _).symm p).2)
    ⟨chartAt (EuclideanHalfSpace 1) _, mem_chart_source _ _⟩
    ⟨OpenPartialHomeomorph.refl _, mem_univ _⟩
  rw [TopManifold.boundary_unitInterval] at h
  exact h

/-- The coordinate of the slab in `[0, 1]`. -/
def Slab.height : C(Slab, unitInterval) :=
  ⟨fun p => ((Manifold.ModelChange.equiv _ _ _).symm p).1, continuous_fst⟩

/-- The boundary of the slab `[0, 1] × ℝ²` consists of the points over the end points of
`[0, 1]`. -/
theorem Slab.mem_boundary_iff (p : Slab) :
    p ∈ (𝓡∂ 3).boundary Slab ↔ Slab.height p = 0 ∨ Slab.height p = 1 := by
  rw [← TopManifold.boundary_eq_modelBoundary]
  have h := TopManifold.mem_boundary_prod_iff (k := 1) (m := 2)
    (y := ((Manifold.ModelChange.equiv _ _ _).symm p).1)
    (x := ((Manifold.ModelChange.equiv _ _ _).symm p).2)
    ⟨chartAt (EuclideanHalfSpace 1) _, mem_chart_source _ _⟩
    ⟨OpenPartialHomeomorph.refl _, mem_univ _⟩
  rw [TopManifold.boundary_unitInterval] at h
  exact h

/-- The strip `[0, 1] × ℝ × {0}` across the slab `[0, 1] × ℝ²`. -/
def stripInSlab : C(Strip, Slab) where
  toFun p := Manifold.ModelChange.equiv _ _ _ (Strip.height p, !₂[Strip.coord p, 0])
  continuous_toFun := by
    change Continuous fun p : Strip => (Strip.height p, !₂[Strip.coord p, 0])
    refine Strip.height.continuous.prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    fin_cases i
    · simpa using Strip.coord.continuous
    · simpa using continuous_const

theorem height_stripInSlab (p : Strip) : Slab.height (stripInSlab p) = Strip.height p := rfl

/-- The strip is embedded in the slab. -/
theorem isEmbedding_stripInSlab : IsEmbedding stripInSlab := by
  have hg : Continuous fun q : Slab => Strip.mk (Slab.height q)
      (((Manifold.ModelChange.equiv _ _ _).symm q).2 0) :=
    Strip.continuous_mk.comp (Slab.height.continuous.prodMk
      ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))
  exact Function.LeftInverse.isEmbedding (fun p => Strip.mk_height_coord p) hg
    stripInSlab.continuous

/-- The boundary of the strip lies in the boundary of the slab. -/
theorem stripInSlab_mem_boundary (p : Strip) (hp : p ∈ (𝓡∂ 2).boundary Strip) :
    stripInSlab p ∈ (𝓡∂ 3).boundary Slab :=
  (Slab.mem_boundary_iff _).2 ((Strip.mem_boundary_iff p).1 hp)

/-- The arc `[0, 1] × {0}` across the strip. -/
def Strip.crossingArc : C(unitInterval, Strip) :=
  ⟨fun s => Strip.mk s 0, Strip.continuous_mk.comp (continuous_id.prodMk continuous_const)⟩

/-- Example: the strip `[0, 1] × ℝ × {0}` across the slab `[0, 1] × ℝ²` is
boundary-incompressible.  An arc with both end points on the same boundary line moves into
that line; an arc that joins the two boundary lines cannot be moved into the boundary of the
slab with its end points in the boundary, which has two components. -/
theorem isBoundaryIncompressibleSurface_stripInSlab :
    IsBoundaryIncompressibleSurface stripInSlab := by
  intro α _ h0 h1 ⟨H, hH0, hH1, hHt⟩
  rw [Strip.mem_boundary_iff] at h0 h1
  have hconst : Strip.height (α 0) = Strip.height (α 1) := by
    have e0 : Slab.height (H (0, 0)) = Slab.height (H (1, 0)) :=
      eq_of_forall_eq_zero_or_eq_one (γ := fun t => Slab.height (H (t, 0))) (by fun_prop)
        (fun t => (Slab.mem_boundary_iff _).1 (hHt t).1) 0 1
    have e1 : Slab.height (H (0, 1)) = Slab.height (H (1, 1)) :=
      eq_of_forall_eq_zero_or_eq_one (γ := fun t => Slab.height (H (t, 1))) (by fun_prop)
        (fun t => (Slab.mem_boundary_iff _).1 (hHt t).2) 0 1
    have e2 : Slab.height (H (1, 0)) = Slab.height (H (1, 1)) :=
      eq_of_forall_eq_zero_or_eq_one (γ := fun s => Slab.height (H (1, s))) (by fun_prop)
        (fun s => (Slab.mem_boundary_iff _).1 (hH1 s)) 0 1
    rw [hH0, height_stripInSlab] at e0 e1
    rw [e0, e1, e2]
  have hmem : ∀ p : unitInterval × unitInterval,
      (1 - (p.1 : ℝ)) * (Strip.height (α p.2) : ℝ) + (p.1 : ℝ) * (Strip.height (α 0) : ℝ) ∈
        Icc (0 : ℝ) 1 := fun p =>
    (convex_Icc (0 : ℝ) 1) (Strip.height (α p.2)).2 (Strip.height (α 0)).2
      (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)
  let G : C(unitInterval × unitInterval, Strip) :=
    ⟨fun p => Strip.mk ⟨_, hmem p⟩ (Strip.coord (α p.2)),
      Strip.continuous_mk.comp ((Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop))⟩
  have hG : ∀ p, (Strip.height (G p) : ℝ) =
      (1 - (p.1 : ℝ)) * (Strip.height (α p.2) : ℝ) + (p.1 : ℝ) * (Strip.height (α 0) : ℝ) :=
    fun p => rfl
  refine ⟨G, fun s => ?_, fun s => ?_, fun t => ⟨?_, ?_⟩⟩
  · rw [← Strip.mk_height_coord (α s)]
    change Strip.mk _ _ = _
    congr 1
    apply Subtype.ext
    simp
  · rw [Strip.mem_boundary_iff]
    have : Strip.height (G (1, s)) = Strip.height (α 0) := Subtype.ext (by rw [hG]; simp)
    rw [this]
    exact h0
  · rw [Strip.mem_boundary_iff]
    have : Strip.height (G (t, 0)) = Strip.height (α 0) := Subtype.ext (by rw [hG]; ring)
    rw [this]
    exact h0
  · rw [Strip.mem_boundary_iff]
    have : Strip.height (G (t, 1)) = Strip.height (α 0) :=
      Subtype.ext (by rw [hG, ← hconst]; ring)
    rw [this]
    exact h0

/-- The end points matter.  The arc across the strip moves into the boundary of the slab when
its end points are free to leave the boundary, and the strip is boundary-incompressible,
although the arc cannot be moved into the boundary of the strip with its end points in the
boundary. -/
theorem exists_isBoundaryIncompressibleSurface_free_homotopy :
    ∃ (F M : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F)
      (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M) (f : C(F, M))
      (α : C(unitInterval, F)),
      IsBoundaryIncompressibleSurface f ∧ Function.Injective α ∧
        α 0 ∈ (𝓡∂ 2).boundary F ∧ α 1 ∈ (𝓡∂ 2).boundary F ∧
        (∃ H : C(unitInterval × unitInterval, M), (∀ s, H (0, s) = f (α s)) ∧
          ∀ s, H (1, s) ∈ (𝓡∂ 3).boundary M) ∧
        ¬ ∃ G : C(unitInterval × unitInterval, F), (∀ s, G (0, s) = α s) ∧
          (∀ s, G (1, s) ∈ (𝓡∂ 2).boundary F) ∧
          ∀ t, G (t, 0) ∈ (𝓡∂ 2).boundary F ∧ G (t, 1) ∈ (𝓡∂ 2).boundary F := by
  refine ⟨Strip, Slab, inferInstance, inferInstance, inferInstance, inferInstance, stripInSlab,
    Strip.crossingArc, isBoundaryIncompressibleSurface_stripInSlab, fun s t hst => ?_,
    (Strip.mem_boundary_iff _).2 (Or.inl rfl), (Strip.mem_boundary_iff _).2 (Or.inr rfl),
    ?_, ?_⟩
  · exact congrArg Strip.height hst
  · have hmem : ∀ p : unitInterval × unitInterval,
        (1 - (p.1 : ℝ)) * (p.2 : ℝ) ∈ Icc (0 : ℝ) 1 := fun p =>
      ⟨mul_nonneg (sub_nonneg.2 p.1.2.2) p.2.2.1,
        mul_le_one₀ (sub_le_self 1 p.1.2.1) p.2.2.1 p.2.2.2⟩
    refine ⟨⟨fun p => stripInSlab (Strip.mk ⟨_, hmem p⟩ 0), stripInSlab.continuous.comp
      (Strip.continuous_mk.comp ((Continuous.subtype_mk (by fun_prop) _).prodMk
        continuous_const))⟩, fun s => ?_, fun s => ?_⟩
    · change stripInSlab (Strip.mk _ 0) = stripInSlab (Strip.mk s 0)
      congr 2
      apply Subtype.ext
      simp
    · refine (Slab.mem_boundary_iff _).2 (Or.inl (Subtype.ext ?_))
      change (1 - ((1 : unitInterval) : ℝ)) * (s : ℝ) = 0
      simp
  · rintro ⟨G, hG0, hG1, hGt⟩
    have e0 : Strip.height (G (0, 0)) = Strip.height (G (1, 0)) :=
      eq_of_forall_eq_zero_or_eq_one (γ := fun t => Strip.height (G (t, 0))) (by fun_prop)
        (fun t => (Strip.mem_boundary_iff _).1 (hGt t).1) 0 1
    have e1 : Strip.height (G (0, 1)) = Strip.height (G (1, 1)) :=
      eq_of_forall_eq_zero_or_eq_one (γ := fun t => Strip.height (G (t, 1))) (by fun_prop)
        (fun t => (Strip.mem_boundary_iff _).1 (hGt t).2) 0 1
    have e2 : Strip.height (G (1, 0)) = Strip.height (G (1, 1)) :=
      eq_of_forall_eq_zero_or_eq_one (γ := fun s => Strip.height (G (1, s))) (by fun_prop)
        (fun s => (Strip.mem_boundary_iff _).1 (hG1 s)) 0 1
    rw [hG0] at e0 e1
    have : (0 : unitInterval) = 1 := by
      have h01 := e0.trans (e2.trans e1.symm)
      exact h01
    exact zero_ne_one this

/-! ### Incompressible surfaces -/

section LoopIncompressible

variable {F F' M N : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [TopologicalSpace F'] [ChartedSpace (EuclideanHalfSpace 2) F']
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]

/-- The source's form of the condition on curves.  Let `f` be an incompressible surface and `d`
an embedded closed disc of `M` that meets the surface exactly along its boundary circle.  Then
that circle is the boundary circle of an embedded closed disc of the surface. -/
theorem exists_disc_of_isLoopIncompressibleSurface {f : C(F, M)}
    (h : IsLoopIncompressibleSurface f)
    {d : closedBall (0 : ℂ) 1 → M} (hd : IsEmbedding d)
    (hdf : d ⁻¹' range f = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) :
    ∃ g : closedBall (0 : ℂ) 1 → F, IsEmbedding g ∧
      (f ∘ g) '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} =
        d '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
  obtain ⟨g, hg, hgd⟩ := h.bounds_disc d hd hdf
  let φ : F ≃ₜ range f := h.isEmbedding.toHomeomorph
  have hφ : ∀ y : range f, f (φ.symm y) = y := fun y => by
    have := congrArg Subtype.val (φ.apply_symm_apply y)
    exact this
  refine ⟨φ.symm ∘ g, φ.symm.isEmbedding.comp hg, ?_⟩
  have hcomp : f ∘ (φ.symm ∘ g) = Subtype.val ∘ g := funext fun z => hφ (g z)
  rw [hcomp, image_comp, hgd, Subtype.image_preimage_coe, inter_eq_right]
  rintro _ ⟨z, hz, rfl⟩
  have : z ∈ d ⁻¹' range f := by rw [hdf]; exact hz
  exact this

/-- Incompressibility does not depend on the parametrisation of the surface, nor on the atlas of
its domain: composing with a homeomorphism of surfaces preserves it. -/
theorem isLoopIncompressibleSurface_comp_homeomorph {f : C(F, M)}
    (h : IsLoopIncompressibleSurface f) (e : F' ≃ₜ F) :
    IsLoopIncompressibleSurface (f.comp ⟨e, e.continuous⟩) where
  isEmbedding := h.isEmbedding.comp e.isEmbedding
  map_boundary x hx := h.map_boundary (e x) ((mem_boundary_iff_of_homeomorph e x).1 hx)
  not_sphere x :=
    ⟨fun g => (h.not_sphere (e x)).false
      ((Manifold3.connectedComponentHomeomorph e x).symm.trans g)⟩
  not_projectivePlane x hq :=
    h.not_projectivePlane (e x)
      ((Surface.exists_antipodal_quotient_congr (Manifold3.connectedComponentHomeomorph e x)).1 hq)
  not_pushed_into_boundary x := by
    rintro ⟨g⟩ ⟨H, hH0, hHe, hH1, hHb⟩
    let k := Manifold3.connectedComponentHomeomorph e x
    have hk : ∀ y, e (k.symm y) = y := fun y => by
      conv_rhs => rw [← k.apply_symm_apply y]
      rfl
    refine h.not_pushed_into_boundary (e x) ⟨k.symm.trans g⟩
      ⟨H.comp ⟨fun p => (k.symm p.1, p.2), by fun_prop⟩, fun y => ?_, fun t => ?_, fun y => ?_,
        fun y hy t => ?_⟩
    · exact (hH0 (k.symm y)).trans (congrArg f (hk y))
    · exact (hHe t).comp k.symm.isEmbedding
    · exact hH1 _
    · exact hHb _ ((mem_boundary_iff_of_homeomorph e _).2 (by rwa [hk])) t
  bounds_disc := by
    have hr : range (f.comp ⟨e, e.continuous⟩) = range f :=
      e.surjective.range_comp f
    rw [hr]
    exact h.bounds_disc

theorem isLoopIncompressibleSurface_comp_homeomorph_iff {f : C(F, M)} (e : F' ≃ₜ F) :
    IsLoopIncompressibleSurface (f.comp ⟨e, e.continuous⟩) ↔ IsLoopIncompressibleSurface f := by
  refine ⟨fun h => ?_, fun h => isLoopIncompressibleSurface_comp_homeomorph h e⟩
  have h' := isLoopIncompressibleSurface_comp_homeomorph h e.symm
  have hf : (f.comp ⟨e, e.continuous⟩).comp ⟨e.symm, e.symm.continuous⟩ = f := by
    ext x
    simp
  rwa [hf] at h'

/-- Incompressibility is preserved by homeomorphisms of the 3-manifold, whatever the atlases. -/
theorem isLoopIncompressibleSurface_homeomorph_comp {f : C(F, M)}
    (h : IsLoopIncompressibleSurface f) (φ : M ≃ₜ N) :
    IsLoopIncompressibleSurface ((⟨φ, φ.continuous⟩ : C(M, N)).comp f) where
  isEmbedding := φ.isEmbedding.comp h.isEmbedding
  map_boundary x hx := (mem_boundary_iff_of_homeomorph φ _).1 (h.map_boundary x hx)
  not_sphere := h.not_sphere
  not_projectivePlane := h.not_projectivePlane
  not_pushed_into_boundary x := by
    rintro hd ⟨H, hH0, hHe, hH1, hHb⟩
    refine h.not_pushed_into_boundary x hd
      ⟨(⟨φ.symm, φ.symm.continuous⟩ : C(N, M)).comp H, fun x => ?_, fun t => ?_, fun x => ?_,
        fun x hx t => ?_⟩
    · simp [hH0]
    · exact φ.symm.isEmbedding.comp (hHe t)
    · exact (mem_boundary_iff_of_homeomorph φ _).2 (by simpa using hH1 x)
    · exact (mem_boundary_iff_of_homeomorph φ _).2 (by simpa using hHb x hx t)
  bounds_disc := by
    have hr : range ((⟨φ, φ.continuous⟩ : C(M, N)).comp f) = φ '' range f := range_comp φ f
    rw [hr]
    exact (Manifold3.Transport.isLoopIncompressible_image_iff φ).2 h.bounds_disc

theorem isLoopIncompressibleSurface_homeomorph_comp_iff {f : C(F, M)} (φ : M ≃ₜ N) :
    IsLoopIncompressibleSurface ((⟨φ, φ.continuous⟩ : C(M, N)).comp f) ↔
      IsLoopIncompressibleSurface f := by
  refine ⟨fun h => ?_, fun h => isLoopIncompressibleSurface_homeomorph_comp h φ⟩
  have h' := isLoopIncompressibleSurface_homeomorph_comp h φ.symm
  have hf : (⟨φ.symm, φ.symm.continuous⟩ : C(N, M)).comp
      ((⟨φ, φ.continuous⟩ : C(M, N)).comp f) = f := by
    ext x
    simp
  rwa [hf] at h'

/-- For a subset `S` of `M`, incompressibility of the inclusion is a property of the subset: the
atlas chosen on `S` plays no role.  The boundaries are those of the underlying spaces
(`TopManifold.boundary`), and the conditions are: the boundary of `S` lies in the boundary of
`M`; no component of `S` is a 2-sphere, a projective plane, or a disc that moves into the
boundary of `M` through embeddings keeping its boundary in the boundary of `M`
(`Manifold3.IsIsotopicIntoBoundary`); and `S` satisfies the loop condition
`Manifold3.IsLoopIncompressible`. -/
theorem isLoopIncompressibleSurface_subtypeVal_iff {S : Set M}
    [ChartedSpace (EuclideanHalfSpace 2) S] :
    IsLoopIncompressibleSurface (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) ↔
      (∀ x : S, x ∈ TopManifold.boundary 2 S → (x : M) ∈ TopManifold.boundary 3 M) ∧
      (∀ x ∈ S, ¬ Nonempty
        (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      (∀ x ∈ S, ¬ Surface.IsProjectivePlane (connectedComponentIn S x)) ∧
      (∀ x ∈ S, ¬ (Nonempty (connectedComponentIn S x ≃ₜ closedBall (0 : ℂ) 1) ∧
        Manifold3.IsIsotopicIntoBoundary (connectedComponentIn S x))) ∧
      Manifold3.IsLoopIncompressible S := by
  have hr : range (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) = S := Subtype.range_coe
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x hx hs => ?_, fun x hx hp => ?_, ?_, ?_⟩
    · rw [TopManifold.boundary_eq_modelBoundary] at hx ⊢
      exact h.map_boundary x hx
    · obtain ⟨g⟩ := hs
      exact (h.not_sphere ⟨x, hx⟩).false
        ((Manifold3.connectedComponentSubtypeHomeomorph ⟨x, hx⟩).trans g)
    · exact h.not_projectivePlane ⟨x, hx⟩ ((Surface.exists_antipodal_quotient_congr
        (Manifold3.connectedComponentSubtypeHomeomorph ⟨x, hx⟩)).2 hp)
    · rintro x hx ⟨⟨g⟩, H, hH, hHe, hH0, hH1, hHb⟩
      let k := Manifold3.connectedComponentSubtypeHomeomorph (⟨x, hx⟩ : S)
      refine h.not_pushed_into_boundary ⟨x, hx⟩ ⟨k.trans g⟩
        ⟨⟨fun p => H (k p.1, p.2), hH.comp (by fun_prop)⟩, fun y => hH0 (k y),
          fun t => (hHe t).comp k.isEmbedding, fun y => ?_, fun y hy t => ?_⟩
      · rw [← TopManifold.boundary_eq_modelBoundary]
        exact hH1 _
      · rw [← TopManifold.boundary_eq_modelBoundary] at hy ⊢
        exact hHb _ ((Manifold3.mem_boundary_connectedComponentIn_iff ⟨x, hx⟩ (k y)).2 hy) t
    · have := h.bounds_disc
      rwa [hr] at this
  · rintro ⟨hb, hs, hp, hd, hl⟩
    refine ⟨IsEmbedding.subtypeVal, fun x hx => ?_, fun x => ⟨fun g => hs x x.2
      ⟨(Manifold3.connectedComponentSubtypeHomeomorph x).symm.trans g⟩⟩, fun x hq => hp x x.2
      ((Surface.exists_antipodal_quotient_congr
        (Manifold3.connectedComponentSubtypeHomeomorph x)).1 hq), ?_, ?_⟩
    · rw [← TopManifold.boundary_eq_modelBoundary] at hx ⊢
      exact hb x hx
    · rintro x ⟨g⟩ ⟨H, hH0, hHe, hH1, hHb⟩
      let k := Manifold3.connectedComponentSubtypeHomeomorph x
      refine hd x x.2 ⟨⟨k.symm.trans g⟩, fun p => H (k.symm p.1, p.2),
        H.continuous.comp (by fun_prop), fun t => (hHe t).comp k.symm.isEmbedding,
        fun c => ?_, fun c => ?_, fun c hc t => ?_⟩
      · refine (hH0 (k.symm c)).trans ?_
        exact congrArg Subtype.val (Manifold3.coe_connectedComponentSubtypeHomeomorph_symm x c)
      · rw [TopManifold.boundary_eq_modelBoundary]
        exact hH1 _
      · rw [TopManifold.boundary_eq_modelBoundary]
        refine hHb _ ?_ t
        rw [← TopManifold.boundary_eq_modelBoundary,
          Manifold3.coe_connectedComponentSubtypeHomeomorph_symm]
        exact (Manifold3.mem_boundary_connectedComponentIn_iff x c).1 hc
    · rw [hr]
      exact hl

/-- For the inclusion of a closed nonempty subset of a Hausdorff second countable 3-manifold,
with any number of components and whatever the atlas of the subset, the notion is
`Manifold3.IsIncompressible`, which is stated for subsets of a space. -/
theorem isLoopIncompressibleSurface_subtypeVal_iff_isIncompressible [T2Space M]
    [SecondCountableTopology M] {S : Set M} [ChartedSpace (EuclideanHalfSpace 2) S] :
    IsLoopIncompressibleSurface (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) ∧ IsClosed S ∧
      S.Nonempty ↔ Manifold3.IsIncompressible S := by
  rw [Manifold3.isIncompressible_iff, isLoopIncompressibleSurface_subtypeVal_iff]
  constructor
  · rintro ⟨⟨hb, h⟩, hcl, hne⟩
    exact ⟨⟨TopManifold.IsTopologicalManifold.of_chartedSpace,
      TopManifold.IsTopologicalManifold.of_chartedSpace, hb, hcl⟩, hne, h⟩
  · rintro ⟨⟨-, -, hb, hcl⟩, hne, h⟩
    exact ⟨⟨hb, h⟩, hcl, hne⟩

end LoopIncompressible

section LoopModels

variable {M : Type*} [TopologicalSpace M]

/-- Every embedded closed disc satisfies the condition on curves: a simple closed curve of a disc
bounds a disc in it. -/
theorem isLoopIncompressible_range_of_homeomorph_closedBall {X : Type*} [TopologicalSpace X]
    {f : X → M} (hf : IsEmbedding f) (e : X ≃ₜ closedBall (0 : ℂ) 1) :
    Manifold3.IsLoopIncompressible (range f) := by
  have hc : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have hr : ContractibleSpace (range f) := (hf.toHomeomorph.symm.trans e).contractibleSpace
  exact Manifold3.isLoopContractible_of_contractibleSpace.isLoopIncompressible_of_disc
    ⟨hf.toHomeomorph.symm.trans e⟩

/-- A set with at most one point satisfies the condition on curves: no embedded disc meets it
along its boundary circle. -/
theorem isLoopIncompressible_of_subsingleton {S : Set M} (hS : S.Subsingleton) :
    Manifold3.IsLoopIncompressible S := by
  intro d hd hdS
  have h1 : (⟨1, by simp⟩ : closedBall (0 : ℂ) 1) ∈ d ⁻¹' S := by rw [hdS]; simp
  have h2 : (⟨-1, by simp⟩ : closedBall (0 : ℂ) 1) ∈ d ⁻¹' S := by rw [hdS]; simp
  have h3 := congrArg Subtype.val (hd.injective (hS h1 h2))
  norm_num at h3

/-- The empty surface is incompressible. -/
theorem isLoopIncompressibleSurface_of_isEmpty {F M : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsEmpty F] (f : C(F, M)) :
    IsLoopIncompressibleSurface f where
  isEmbedding := .of_subsingleton f
  map_boundary x := isEmptyElim x
  not_sphere x := isEmptyElim x
  not_projectivePlane x := isEmptyElim x
  not_pushed_into_boundary x := isEmptyElim x
  bounds_disc := isLoopIncompressible_of_subsingleton fun _ ⟨x, _⟩ => isEmptyElim x

/-! #### An incompressible torus -/

/-- The torus `S¹ × S¹ × {1}` of the 3-torus `S¹ × S¹ × S¹`, as a parametrised surface. -/
def torusInThreeTorus : C(Manifold.TorusOverHalfSpace, Manifold3.ThreeTorus) :=
  ⟨fun p => Manifold3.ThreeTorus.toProd.symm (Manifold.TorusOverHalfSpace.ofProd.symm p, 1),
    Manifold3.ThreeTorus.toProd.symm.continuous.comp
      (Manifold.TorusOverHalfSpace.ofProd.symm.continuous.prodMk continuous_const)⟩

theorem isEmbedding_torusInThreeTorus : IsEmbedding torusInThreeTorus :=
  Manifold3.ThreeTorus.toProd.symm.isEmbedding.comp ((isEmbedding_prodMkLeft (1 : Circle)).comp
    Manifold.TorusOverHalfSpace.ofProd.toHomeomorph.symm.isEmbedding)

theorem range_torusInThreeTorus : range torusInThreeTorus = Manifold3.ThreeTorus.slice := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    change (Manifold3.ThreeTorus.toProd (Manifold3.ThreeTorus.toProd.symm (_, 1))).2 = 1
    rw [Homeomorph.apply_symm_apply]
  · intro hp
    refine ⟨Manifold.TorusOverHalfSpace.ofProd (Manifold3.ThreeTorus.toProd p).1, ?_⟩
    change Manifold3.ThreeTorus.toProd.symm (Manifold.TorusOverHalfSpace.ofProd.symm
      (Manifold.TorusOverHalfSpace.ofProd _), 1) = p
    rw [Diffeomorph.symm_apply_apply, ← show (Manifold3.ThreeTorus.toProd p).2 = 1 from hp,
      Prod.mk.eta, Homeomorph.symm_apply_apply]

/-- The torus is connected: its component of any point is a torus. -/
def torusComponent (x : Manifold.TorusOverHalfSpace) :
    connectedComponent x ≃ₜ Circle × Circle :=
  haveI : PreconnectedSpace Manifold.TorusOverHalfSpace :=
    (Manifold.TorusOverHalfSpace.ofProd.toHomeomorph.surjective.connectedSpace
      Manifold.TorusOverHalfSpace.ofProd.toHomeomorph.continuous).toPreconnectedSpace
  (Manifold3.connectedComponentSelfHomeomorph x).trans
    Manifold.TorusOverHalfSpace.ofProd.toHomeomorph.symm

/-- Example: the torus `S¹ × S¹ × {1}` of the 3-torus is incompressible. -/
theorem isLoopIncompressibleSurface_torusInThreeTorus :
    IsLoopIncompressibleSurface torusInThreeTorus where
  isEmbedding := isEmbedding_torusInThreeTorus
  map_boundary x hx := by
    rw [Manifold.TorusOverHalfSpace.boundary_eq_empty] at hx
    exact hx.elim
  not_sphere x := ⟨fun g => Manifold3.not_nonempty_homeomorph_sphere_of_homeomorph_torus
    ⟨torusComponent x⟩ ⟨g⟩⟩
  not_projectivePlane x :=
    Surface.not_exists_antipodal_quotient_of_homeomorph_prod_circle ⟨torusComponent x⟩
  not_pushed_into_boundary x hd :=
    (Manifold3.not_nonempty_homeomorph_closedBall_of_homeomorph_torus ⟨torusComponent x⟩ hd).elim
  bounds_disc := by
    rw [range_torusInThreeTorus]
    exact Manifold3.ThreeTorus.isLoopIncompressible_slice

/-! #### A sphere -/

/-- The 2-sphere, charted over the half-plane: a closed surface. -/
abbrev SphereOverHalfSpace : Type :=
  Manifold.OverHalfSpace 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The identity map from the 2-sphere charted over the half-plane to the unit sphere of
`ℝ³`. -/
def SphereOverHalfSpace.toSphere :
    SphereOverHalfSpace ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (Manifold.OverHalfSpace.diffeomorph 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    ∞).toHomeomorph.symm

/-- The sphere `{1} × S²` of `S¹ × S²`, as a parametrised surface. -/
def sphereInCircleSphere : C(SphereOverHalfSpace, Manifold3.CircleSphere) :=
  ⟨fun x => Manifold3.CircleSphere.toProd.symm (1, SphereOverHalfSpace.toSphere x),
    Manifold3.CircleSphere.toProd.symm.continuous.comp
      (continuous_const.prodMk SphereOverHalfSpace.toSphere.continuous)⟩

theorem isEmbedding_sphereInCircleSphere : IsEmbedding sphereInCircleSphere :=
  Manifold3.CircleSphere.toProd.symm.isEmbedding.comp
    ((isEmbedding_prodMkRight (1 : Circle)).comp SphereOverHalfSpace.toSphere.isEmbedding)

theorem range_sphereInCircleSphere :
    range sphereInCircleSphere = Manifold3.CircleSphere.slice := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    change (Manifold3.CircleSphere.toProd (Manifold3.CircleSphere.toProd.symm (1, _))).1 = 1
    rw [Homeomorph.apply_symm_apply]
  · intro hp
    refine ⟨SphereOverHalfSpace.toSphere.symm (Manifold3.CircleSphere.toProd p).2, ?_⟩
    change Manifold3.CircleSphere.toProd.symm
      (1, SphereOverHalfSpace.toSphere (SphereOverHalfSpace.toSphere.symm _)) = p
    rw [Homeomorph.apply_symm_apply, ← show (Manifold3.CircleSphere.toProd p).1 = 1 from hp,
      Prod.mk.eta, Homeomorph.symm_apply_apply]

/-- The sphere `{1} × S²` of `S¹ × S²` is embedded, it has no boundary, and every simple closed
curve on it bounds a disc on it; but a 2-sphere is not an incompressible surface. -/
theorem not_isLoopIncompressibleSurface_sphereInCircleSphere :
    IsEmbedding sphereInCircleSphere ∧ (𝓡∂ 2).boundary SphereOverHalfSpace = ∅ ∧
      Manifold3.IsLoopIncompressible (range sphereInCircleSphere) ∧
      ¬ IsLoopIncompressibleSurface sphereInCircleSphere := by
  refine ⟨isEmbedding_sphereInCircleSphere, ModelWithCorners.Boundaryless.boundary_eq_empty, ?_,
    fun h => ?_⟩
  swap
  · have := Manifold3.connectedSpace_sphere_two
    have : ConnectedSpace SphereOverHalfSpace :=
      SphereOverHalfSpace.toSphere.symm.surjective.connectedSpace
        SphereOverHalfSpace.toSphere.symm.continuous
    obtain ⟨x⟩ : Nonempty SphereOverHalfSpace := inferInstance
    exact (h.not_sphere x).false
      ((Manifold3.connectedComponentSelfHomeomorph x).trans SphereOverHalfSpace.toSphere)
  rw [range_sphereInCircleSphere]
  exact Manifold3.CircleSphere.isLoopIncompressible_slice

/-- The exclusion of the 2-sphere is needed: there is an embedded closed surface, a 2-sphere,
that satisfies the condition on curves and is not incompressible. -/
theorem exists_sphere_not_isLoopIncompressibleSurface :
    ∃ (F M : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F)
      (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M) (f : C(F, M)),
      IsEmbedding f ∧ (𝓡∂ 2).boundary F = ∅ ∧
        Nonempty (F ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        Manifold3.IsLoopIncompressible (range f) ∧ ¬ IsLoopIncompressibleSurface f :=
  ⟨SphereOverHalfSpace, Manifold3.CircleSphere, inferInstance, inferInstance, inferInstance,
    inferInstance, sphereInCircleSphere, not_isLoopIncompressibleSurface_sphereInCircleSphere.1,
    not_isLoopIncompressibleSurface_sphereInCircleSphere.2.1, ⟨SphereOverHalfSpace.toSphere⟩,
    not_isLoopIncompressibleSurface_sphereInCircleSphere.2.2.1,
    not_isLoopIncompressibleSurface_sphereInCircleSphere.2.2.2⟩

/-! #### A surface with a sphere among its components -/

/-- The excluded surfaces are excluded as components: there is an embedded surface, the torus
slice of a 3-torus together with the sphere slice of `S² × S¹`, that satisfies the condition on
curves and is not connected, so that it is itself none of the excluded surfaces, and that is not
incompressible because one of its components is a 2-sphere. -/
theorem exists_sphereComponent_not_isLoopIncompressibleSurface :
    ∃ (F M : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F)
      (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M) (f : C(F, M)),
      IsEmbedding f ∧ (∀ x ∈ (𝓡∂ 2).boundary F, f x ∈ (𝓡∂ 3).boundary M) ∧
        ¬ PreconnectedSpace F ∧
        (∃ x : F, Nonempty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
        Manifold3.IsLoopIncompressible (range f) ∧ ¬ IsLoopIncompressibleSurface f := by
  let X := (Circle × Circle) ⊕ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let S : Set (X × Circle) := univ ×ˢ {1}
  have hX := Manifold3.exists_chart_sum (X := Circle × Circle)
    (Y := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) Manifold3.exists_chart_torus_plane
    Manifold3.exists_chart_sphere_plane
  have hM : TopManifold.IsTopologicalManifold 3 (X × Circle) :=
    TopManifold.isTopologicalManifold_prod_circle hX
  have hS := Manifold3.IsSurfaceIn.of_isProperSubmanifold hM
    (Manifold3.isProperSubmanifold_slice hX 1)
  obtain ⟨-, -, ⟨instM⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1 hM
  obtain ⟨-, -, ⟨instS⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1 hS.2.1
  have hl : Manifold3.IsLoopIncompressible S :=
    Manifold3.Slice.isLoopIncompressible_sum_prod_singleton _ _ 1 (fun _ h => h.boundsDisk_torus)
      fun _ h => h.isSimpleClosedCurve.boundsDisk_sphere
  have := Manifold3.connectedSpace_sphere_two
  obtain ⟨v⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := inferInstance
  have hv : ((Sum.inr v, 1) : X × Circle) ∈ S := ⟨mem_univ _, rfl⟩
  have hc : Nonempty (connectedComponentIn S (Sum.inr v, 1) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    rw [Manifold3.Slice.connectedComponentIn_univ_prod_singleton, Manifold3.connectedComponent_inr]
    exact ⟨(Manifold3.Slice.prodSingletonHomeomorph _ 1 _).trans Manifold3.rangeInrHomeomorph⟩
  refine ⟨S, X × Circle, inferInstance, instS, inferInstance, instM,
    ⟨Subtype.val, continuous_subtype_val⟩, IsEmbedding.subtypeVal, fun x hx => ?_, fun h => ?_,
    ⟨⟨_, hv⟩, hc.map fun g => (Manifold3.connectedComponentSubtypeHomeomorph ⟨_, hv⟩).trans g⟩,
    ?_, fun h => ?_⟩
  · rw [← TopManifold.boundary_eq_modelBoundary] at hx ⊢
    exact hS.2.2.1 x hx
  · exact Manifold3.Slice.not_isConnected_sum_prod_singleton (Circle × Circle)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 1
      ⟨⟨_, hv⟩, isPreconnected_iff_preconnectedSpace.2 h⟩
  · rw [show range (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X × Circle)) = S from
      Subtype.range_coe]
    exact hl
  · exact (isLoopIncompressibleSurface_subtypeVal_iff.1 h).2.1 _ hv hc

/-! #### Discs -/

/-- The plane `x₀ = 0` of `ℝ³`, parametrised by `ℝ²`. -/
def planeInSpace (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) := !₂[0, v 0, v 1]

theorem isEmbedding_planeInSpace : IsEmbedding planeInSpace := by
  have hc : Continuous planeInSpace := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hg : Continuous fun y : EuclideanSpace ℝ (Fin 3) => (!₂[y 1, y 2] : EuclideanSpace ℝ (Fin 2)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  refine Function.LeftInverse.isEmbedding (fun v => ?_) hg hc
  ext i
  fin_cases i <;> rfl

theorem planeInSpace_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : planeInSpace v 0 = 0 := rfl

/-- A closed disc in the boundary plane of the closed half-space. -/
def discInBoundary : C(Manifold.ClosedBall 2, EuclideanHalfSpace 3) :=
  ⟨fun x => ⟨planeInSpace x.val, (planeInSpace_apply_zero _).ge⟩,
    Continuous.subtype_mk
      (isEmbedding_planeInSpace.continuous.comp Manifold.ClosedBall.continuous_val)
      fun _ => (planeInSpace_apply_zero _).ge⟩

theorem isEmbedding_discInBoundary : IsEmbedding discInBoundary :=
  IsEmbedding.of_comp discInBoundary.continuous continuous_subtype_val
    (isEmbedding_planeInSpace.comp Manifold.ClosedBall.isEmbedding_val)

theorem discInBoundary_mem_boundary (x : Manifold.ClosedBall 2) :
    discInBoundary x ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) :=
  (mem_boundary_halfSpace_iff _).2 (planeInSpace_apply_zero _)

/-- A closed disc in the boundary of the 3-manifold is embedded, its boundary lies in the
boundary, and every simple closed curve on it bounds a disc on it; but it is not an
incompressible surface: it need not be pushed to lie in the boundary. -/
theorem not_isLoopIncompressibleSurface_discInBoundary :
    IsEmbedding discInBoundary ∧
      (∀ x, discInBoundary x ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3)) ∧
      Manifold3.IsLoopIncompressible (range discInBoundary) ∧
      ¬ IsLoopIncompressibleSurface discInBoundary := by
  refine ⟨isEmbedding_discInBoundary, discInBoundary_mem_boundary,
    isLoopIncompressible_range_of_homeomorph_closedBall isEmbedding_discInBoundary
      Manifold3.SolidTorus.complexDisc.symm, fun h => ?_⟩
  have : ConnectedSpace (closedBall (0 : ℂ) 1) :=
    isConnected_iff_connectedSpace.1
      ((convex_closedBall (0 : ℂ) 1).isConnected (nonempty_closedBall.2 zero_le_one))
  have : ConnectedSpace (Manifold.ClosedBall 2) :=
    Manifold3.SolidTorus.complexDisc.surjective.connectedSpace
      Manifold3.SolidTorus.complexDisc.continuous
  let x₀ := Manifold3.SolidTorus.complexDisc ⟨0, by simp⟩
  let k := Manifold3.connectedComponentSelfHomeomorph x₀
  exact h.not_pushed_into_boundary x₀ ⟨k.trans Manifold3.SolidTorus.complexDisc.symm⟩
    ⟨discInBoundary.comp ⟨fun p => p.1.1, by fun_prop⟩, fun x => rfl,
      fun t => isEmbedding_discInBoundary.comp IsEmbedding.subtypeVal,
      fun x => discInBoundary_mem_boundary x.1,
      fun x _ t => discInBoundary_mem_boundary x.1⟩

/-- The exclusion of the discs that can be pushed into the boundary is needed: there is an
embedded disc, lying in the boundary of the 3-manifold, that satisfies the condition on curves
and is not incompressible. -/
theorem exists_disc_not_isLoopIncompressibleSurface :
    ∃ (F M : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F)
      (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M) (f : C(F, M)),
      IsEmbedding f ∧ (∀ x, f x ∈ (𝓡∂ 3).boundary M) ∧ Nonempty (F ≃ₜ closedBall (0 : ℂ) 1) ∧
        Manifold3.IsLoopIncompressible (range f) ∧ ¬ IsLoopIncompressibleSurface f :=
  ⟨Manifold.ClosedBall 2, EuclideanHalfSpace 3, inferInstance, inferInstance, inferInstance,
    inferInstance, discInBoundary, not_isLoopIncompressibleSurface_discInBoundary.1,
    not_isLoopIncompressibleSurface_discInBoundary.2.1, ⟨Manifold3.SolidTorus.complexDisc.symm⟩,
    not_isLoopIncompressibleSurface_discInBoundary.2.2.1,
    not_isLoopIncompressibleSurface_discInBoundary.2.2.2⟩

/-- A flat closed disc in Euclidean 3-space. -/
def flatDisc : C(Manifold.ClosedBall 2, Manifold3.EuclideanThreeSpace) :=
  ⟨fun x => Manifold3.EuclideanThreeSpace.ofEuclidean (planeInSpace x.val),
    Manifold3.EuclideanThreeSpace.ofEuclidean.continuous.comp
      (isEmbedding_planeInSpace.continuous.comp Manifold.ClosedBall.continuous_val)⟩

theorem isEmbedding_flatDisc : IsEmbedding flatDisc :=
  Manifold3.EuclideanThreeSpace.ofEuclidean.toHomeomorph.isEmbedding.comp
    (isEmbedding_planeInSpace.comp Manifold.ClosedBall.isEmbedding_val)

/-- The boundary of the surface has to lie in the boundary of the 3-manifold: a flat closed disc
in Euclidean 3-space is embedded and satisfies the condition on curves, and it cannot be pushed
into the boundary, which is empty; but it is not an incompressible surface. -/
theorem exists_disc_boundary_eq_empty_not_isLoopIncompressibleSurface :
    ∃ (F M : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F)
      (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M) (f : C(F, M)),
      IsEmbedding f ∧ Nonempty (F ≃ₜ closedBall (0 : ℂ) 1) ∧ (𝓡∂ 3).boundary M = ∅ ∧
        Manifold3.IsLoopIncompressible (range f) ∧ ¬ IsLoopIncompressibleSurface f := by
  have h0 : (𝓡∂ 3).boundary Manifold3.EuclideanThreeSpace = ∅ :=
    ModelWithCorners.Boundaryless.boundary_eq_empty
  refine ⟨Manifold.ClosedBall 2, Manifold3.EuclideanThreeSpace, inferInstance, inferInstance,
    inferInstance, inferInstance, flatDisc, isEmbedding_flatDisc,
    ⟨Manifold3.SolidTorus.complexDisc.symm⟩, h0,
    isLoopIncompressible_range_of_homeomorph_closedBall isEmbedding_flatDisc
      Manifold3.SolidTorus.complexDisc.symm, fun h => ?_⟩
  have hx : Manifold.ClosedBall.mk (EuclideanSpace.single 0 1) (by simp) ∈
      (𝓡∂ 2).boundary (Manifold.ClosedBall 2) := by
    rw [Manifold.ClosedBall.boundary_eq]
    simp [Manifold.ClosedBall.val_mk]
  have := h.map_boundary _ hx
  rw [h0] at this
  exact this

/-! #### A compressible torus -/

/-- The boundary torus of the solid torus `S¹ × D²`, as a parametrised surface. -/
def boundaryTorus : C(Manifold.TorusOverHalfSpace, Manifold3.SolidTorus) :=
  ⟨fun p => Manifold3.SolidTorus.toComplexModel.symm
      (⟨((Manifold.TorusOverHalfSpace.ofProd.symm p).1 : ℂ),
          mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩,
        (Manifold.TorusOverHalfSpace.ofProd.symm p).2),
    Manifold3.SolidTorus.toComplexModel.symm.continuous.comp
      ((Continuous.subtype_mk (continuous_subtype_val.comp (continuous_fst.comp
        Manifold.TorusOverHalfSpace.ofProd.symm.continuous)) _).prodMk
        (continuous_snd.comp Manifold.TorusOverHalfSpace.ofProd.symm.continuous))⟩

theorem isEmbedding_boundaryTorus : IsEmbedding boundaryTorus := by
  have h1 : IsEmbedding fun a : Circle =>
      (⟨(a : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ : closedBall (0 : ℂ) 1) :=
    IsEmbedding.subtypeVal.codRestrict _ _
  exact Manifold3.SolidTorus.toComplexModel.symm.isEmbedding.comp
    ((h1.prodMap IsEmbedding.id).comp
      Manifold.TorusOverHalfSpace.ofProd.toHomeomorph.symm.isEmbedding)

theorem range_boundaryTorus :
    range boundaryTorus = (𝓡∂ 3).boundary Manifold3.SolidTorus := by
  rw [← Manifold3.SolidTorus.toComplexModel_symm_image_boundary]
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨(⟨_, _⟩, _), Circle.norm_coe _, rfl⟩
  · rintro ⟨⟨z, b⟩, hz, rfl⟩
    have hz' : ‖(z : ℂ)‖ = 1 := hz
    refine ⟨Manifold.TorusOverHalfSpace.ofProd
      (⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz'⟩, b), ?_⟩
    refine congrArg Manifold3.SolidTorus.toComplexModel.symm (Prod.ext (Subtype.ext ?_) ?_)
    · simp
    · simp

/-- The condition on curves is needed: the boundary torus of the solid torus is an embedded
closed surface, a torus, and it is not incompressible: the boundary of a meridian disc bounds no
disc on it. -/
theorem exists_torus_not_isLoopIncompressibleSurface :
    ∃ (F M : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F)
      (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M) (f : C(F, M)),
      IsEmbedding f ∧ (𝓡∂ 2).boundary F = ∅ ∧ Nonempty (F ≃ₜ Circle × Circle) ∧
        ¬ IsLoopIncompressibleSurface f := by
  refine ⟨Manifold.TorusOverHalfSpace, Manifold3.SolidTorus, inferInstance, inferInstance,
    inferInstance, inferInstance, boundaryTorus, isEmbedding_boundaryTorus,
    Manifold.TorusOverHalfSpace.boundary_eq_empty,
    ⟨Manifold.TorusOverHalfSpace.ofProd.toHomeomorph.symm⟩, fun h => ?_⟩
  have := h.bounds_disc
  rw [range_boundaryTorus] at this
  exact Manifold3.SolidTorus.not_isLoopIncompressible_manifoldBoundary this

/-! #### A map that is not an embedding -/

/-- The closed half-plane is not compact. -/
theorem not_compactSpace_halfPlane : ¬ CompactSpace (EuclideanHalfSpace 2) := by
  intro h
  have hc : Continuous fun x : EuclideanHalfSpace 2 => x.1 1 := by fun_prop
  have hs : Function.Surjective fun x : EuclideanHalfSpace 2 => x.1 1 := fun r =>
    ⟨⟨!₂[0, r], by simp⟩, by simp⟩
  have : CompactSpace ℝ := hs.compactSpace hc
  exact noncompact_univ ℝ isCompact_univ

/-- The map has to be an embedding: the constant map of the closed half-plane to a boundary
point of the closed half-space carries the boundary into the boundary, its image satisfies the
condition on curves and its domain is not compact, so that it is none of the excluded surfaces;
but it is not an incompressible surface. -/
theorem exists_not_isEmbedding_not_isLoopIncompressibleSurface :
    ∃ (F M : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F)
      (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M) (f : C(F, M)),
      (∀ x ∈ (𝓡∂ 2).boundary F, f x ∈ (𝓡∂ 3).boundary M) ∧ ¬ CompactSpace F ∧
        PreconnectedSpace F ∧
        Manifold3.IsLoopIncompressible (range f) ∧ ¬ IsLoopIncompressibleSurface f := by
  let p : EuclideanHalfSpace 3 := ⟨0, by simp⟩
  refine ⟨EuclideanHalfSpace 2, EuclideanHalfSpace 3, inferInstance, inferInstance,
    inferInstance, inferInstance, ContinuousMap.const _ p, fun x _ => ?_,
    not_compactSpace_halfPlane, inferInstance, isLoopIncompressible_of_subsingleton ?_,
    fun h => ?_⟩
  · rw [mem_boundary_halfSpace_iff]
    rfl
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rfl
  · have h1 : (⟨!₂[0, 0], by simp⟩ : EuclideanHalfSpace 2) = ⟨!₂[0, 1], by simp⟩ :=
      h.isEmbedding.injective rfl
    have h2 := congrFun (congrArg WithLp.ofLp (congrArg Subtype.val h1)) 1
    simp at h2

end LoopModels

/-! ### Sufficiently large 3-manifolds and Haken manifolds -/

section Haken

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- The surfaces of the definition are not empty. -/
theorem nonempty_of_isWitness {S : Set M} (h : IsSufficientlyLargeThreeManifold.IsWitness S) :
    S.Nonempty :=
  h.2.1.nonempty

/-- The surfaces of the definition are properly embedded: with any atlas, the boundary of the
surface is its part in the boundary of the 3-manifold. -/
theorem mem_boundary_iff_of_isWitness {S : Set M}
    (h : IsSufficientlyLargeThreeManifold.IsWitness S) [ChartedSpace (EuclideanHalfSpace 2) S]
    (x : S) : x ∈ (𝓡∂ 2).boundary S ↔ (x : M) ∈ (𝓡∂ 3).boundary M := by
  rw [← TopManifold.boundary_eq_modelBoundary, ← TopManifold.boundary_eq_modelBoundary]
  exact h.2.2.1.mem_boundary_subtype_iff x

/-- The atlas of the surface plays no role: a subset is a surface of the definition if and only
if it is compact, connected, properly embedded and two-sided, it has an atlas of charts in the
closed half-plane, and its inclusion is incompressible and boundary-incompressible for every
such atlas. -/
theorem isWitness_iff_forall_chartedSpace {S : Set M} :
    IsSufficientlyLargeThreeManifold.IsWitness S ↔
      IsCompact S ∧ IsConnected S ∧ TopManifold.IsProperSubmanifold 3 2 S ∧
        Manifold3.IsTwoSided S ∧ Nonempty (ChartedSpace (EuclideanHalfSpace 2) S) ∧
        ∀ _ : ChartedSpace (EuclideanHalfSpace 2) S,
          IsLoopIncompressibleSurface (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) ∧
            IsBoundaryIncompressibleSurface (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) := by
  constructor
  · rintro ⟨hc, hconn, hp, ht, c₀, hl, hb⟩
    refine ⟨hc, hconn, hp, ht, ⟨c₀⟩, fun c => ⟨?_, ?_⟩⟩
    · exact @isLoopIncompressibleSurface_comp_homeomorph S S M _ c₀ _ c _ _ _ hl
        (Homeomorph.refl S)
    · exact @isBoundaryIncompressibleSurface_comp_homeomorph S S M _ c₀ _ c _ _ _ hb
        (Homeomorph.refl S)
  · rintro ⟨hc, hconn, hp, ht, ⟨c⟩, h⟩
    exact ⟨hc, hconn, hp, ht, c, h c⟩

/-- In a Hausdorff second countable 3-manifold a properly embedded surface has an atlas of charts
in the closed half-plane. -/
theorem nonempty_chartedSpace_of_isProperSubmanifold [T2Space M] [SecondCountableTopology M]
    {S : Set M} (hS : TopManifold.IsProperSubmanifold 3 2 S) :
    Nonempty (ChartedSpace (EuclideanHalfSpace 2) S) :=
  (TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1
    (hS.isTopologicalManifold TopManifold.IsTopologicalManifold.of_chartedSpace)).2.2

/-- In a 3-manifold without boundary, a surface that is incompressible as a subset
(`Manifold3.IsIncompressible`) has an atlas for which its inclusion is incompressible and
boundary-incompressible. -/
theorem exists_chartedSpace_of_isIncompressible {S : Set M} (h0 : TopManifold.boundary 3 M = ∅)
    (hi : Manifold3.IsIncompressible S) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 2) S,
      IsLoopIncompressibleSurface (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) ∧
        IsBoundaryIncompressibleSurface (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) := by
  obtain ⟨⟨-, hS, hb, -⟩, -, hs, hpp, hd, hl⟩ := Manifold3.isIncompressible_iff.1 hi
  obtain ⟨-, -, ⟨inst⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1 hS
  exact ⟨inst, isLoopIncompressibleSurface_subtypeVal_iff.2 ⟨hb, hs, hpp, hd, hl⟩,
    isBoundaryIncompressibleSurface_of_boundary_eq_empty_right _
      (TopManifold.boundary_eq_modelBoundary.symm.trans h0)⟩

/-- In a 3-manifold without boundary, a compact, connected, two-sided, properly embedded surface that is
incompressible as a subset (`Manifold3.IsIncompressible`) is a surface of the definition. -/
theorem isWitness_of_isIncompressible {S : Set M} (h0 : TopManifold.boundary 3 M = ∅)
    (hc : IsCompact S) (hconn : IsConnected S) (hp : TopManifold.IsProperSubmanifold 3 2 S)
    (ht : Manifold3.IsTwoSided S) (hi : Manifold3.IsIncompressible S) :
    IsSufficientlyLargeThreeManifold.IsWitness S :=
  ⟨hc, hconn, hp, ht, exists_chartedSpace_of_isIncompressible h0 hi⟩

/-- A 3-manifold is a Haken manifold if and only if it is connected, compact and sufficiently
large. -/
theorem isHakenManifold_iff [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡∂ 3) 1 M] :
    IsHakenManifold M ↔
      ConnectedSpace M ∧ CompactSpace M ∧ IsSufficientlyLargeThreeManifold M :=
  ⟨fun h => ⟨h.connectedSpace, h.compactSpace, h.isOrientable, h.isIrreducible,
    h.exists_isWitness⟩, fun h => ⟨h.1, h.2.1, h.2.2.isOrientable, h.2.2.isIrreducible,
    h.2.2.exists_isWitness⟩⟩

/-- In a Hausdorff second countable 3-manifold the surfaces of the definition are those of
`Manifold3.IsSufficientlyLarge.IsWitness`, which is stated for subsets of a space. -/
theorem isWitness_iff_isSufficientlyLarge_isWitness [T2Space M] [SecondCountableTopology M]
    {S : Set M} :
    IsSufficientlyLargeThreeManifold.IsWitness S ↔ Manifold3.IsSufficientlyLarge.IsWitness S := by
  constructor
  · rintro ⟨hc, hconn, hp, ht, inst, hl, hb⟩
    exact ⟨hc, hconn, hp, ht,
      isLoopIncompressibleSurface_subtypeVal_iff_isIncompressible.1
        ⟨hl, hc.isClosed, hconn.nonempty⟩,
      isBoundaryIncompressibleSurface_subtypeVal_iff.1 hb⟩
  · rintro ⟨hc, hconn, hp, ht, hi, hb⟩
    obtain ⟨inst⟩ := nonempty_chartedSpace_of_isProperSubmanifold hp
    exact ⟨hc, hconn, hp, ht, inst,
      (isLoopIncompressibleSurface_subtypeVal_iff_isIncompressible.2 hi).1,
      isBoundaryIncompressibleSurface_subtypeVal_iff.2 hb⟩

/-- A 3-manifold is sufficiently large if and only if it is orientable, irreducible and
sufficiently large in the sense of `Manifold3.IsSufficientlyLarge`, which does not ask for the
first two. -/
theorem isSufficientlyLargeThreeManifold_iff_isSufficientlyLarge [T2Space M]
    [SecondCountableTopology M] [IsManifold (𝓡∂ 3) 1 M] :
    IsSufficientlyLargeThreeManifold M ↔
      Manifold.IsOrientableB (𝓡∂ 3) M ∧ Manifold3.IsIrreducible M ∧
        Manifold3.IsSufficientlyLarge M :=
  ⟨fun h => ⟨h.isOrientable, isIrreducibleThreeManifold_iff_isIrreducible.1 h.isIrreducible,
    h.exists_isWitness.imp fun _ => isWitness_iff_isSufficientlyLarge_isWitness.1⟩,
    fun h => ⟨h.1, isIrreducibleThreeManifold_iff_isIrreducible.2 h.2.1,
      h.2.2.imp fun _ => isWitness_iff_isSufficientlyLarge_isWitness.2⟩⟩

/-- A 3-manifold is a Haken manifold if and only if it is connected and a Haken manifold in the
sense of `Manifold3.IsHaken`, which does not ask for connectedness. -/
theorem isHakenManifold_iff_isHaken [T2Space M] [SecondCountableTopology M]
    [IsManifold (𝓡∂ 3) 1 M] : IsHakenManifold M ↔ ConnectedSpace M ∧ Manifold3.IsHaken M := by
  rw [isHakenManifold_iff, isSufficientlyLargeThreeManifold_iff_isSufficientlyLarge]
  exact ⟨fun ⟨hc, hk, ho, hi, hs⟩ => ⟨hc, hk, ho, hi, hs⟩,
    fun ⟨hc, hk, ho, hi, hs⟩ => ⟨hc, hk, ho, hi, hs⟩⟩

/-! #### The 3-torus -/

/-- The torus `S¹ × S¹ × {1}` of the 3-torus is a surface of the definition: a compact,
connected, two-sided, properly embedded torus that is incompressible and
boundary-incompressible. -/
theorem isWitness_threeTorus_slice :
    IsSufficientlyLargeThreeManifold.IsWitness Manifold3.ThreeTorus.slice :=
  isWitness_of_isIncompressible
    (TopManifold.boundary_eq_modelBoundary.trans Manifold3.ThreeTorus.boundary_eq_empty)
    Manifold3.ThreeTorus.isCompact_slice Manifold3.ThreeTorus.isConnected_slice
        Manifold3.ThreeTorus.isProperSubmanifold_slice
    Manifold3.ThreeTorus.isTwoSided_slice Manifold3.ThreeTorus.isIncompressible_slice

/-- A surface of the definition has no interior point in the 3-manifold: it is 2-dimensional. -/
theorem interior_eq_empty_of_isWitness {S : Set M}
    (h : IsSufficientlyLargeThreeManifold.IsWitness S) : interior S = ∅ :=
  h.2.2.1.interior_eq_empty (by norm_num)

/-- The surface of the definition is 2-dimensional: the torus slice is a surface of the
definition in the connected 3-torus, and it is not the whole 3-torus. -/
theorem exists_connectedSpace_isWitness_ne_univ :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (S : Set M), ConnectedSpace M ∧ IsSufficientlyLargeThreeManifold.IsWitness S ∧ S ≠ univ := by
  refine ⟨Manifold3.ThreeTorus, inferInstance, inferInstance, Manifold3.ThreeTorus.slice,
    Manifold3.ThreeTorus.connectedSpace, isWitness_threeTorus_slice, fun h => ?_⟩
  have hmem : Manifold3.ThreeTorus.mk 1 1 (-1) ∈ Manifold3.ThreeTorus.slice := h ▸ mem_univ _
  have h1 : (-1 : Circle) = 1 := hmem
  have h2 := congrArg (fun z : Circle => (z : ℂ)) h1
  norm_num at h2

/-- Example: the 3-torus is sufficiently large. -/
theorem isSufficientlyLargeThreeManifold_threeTorus :
    IsSufficientlyLargeThreeManifold Manifold3.ThreeTorus :=
  ⟨Manifold3.ThreeTorus.isOrientable, isIrreducibleThreeManifold_threeTorus,
    _, isWitness_threeTorus_slice⟩

/-- Example: the 3-torus is a Haken manifold. -/
theorem isHakenManifold_threeTorus : IsHakenManifold Manifold3.ThreeTorus :=
  isHakenManifold_iff.2 ⟨Manifold3.ThreeTorus.connectedSpace, Manifold3.ThreeTorus.compactSpace,
    isSufficientlyLargeThreeManifold_threeTorus⟩

/-! #### The solid torus -/

/-- The meridian disc of the solid torus `S¹ × D²` is a surface of the definition, with boundary:
a compact, connected, two-sided, properly embedded disc that cannot be pushed into the boundary
torus, and that is incompressible and boundary-incompressible. -/
theorem isWitness_solidTorus_meridianDisc :
    IsSufficientlyLargeThreeManifold.IsWitness (range Manifold3.SolidTorus.meridianDisc) :=
  isWitness_iff_isSufficientlyLarge_isWitness.2
    ⟨Manifold3.SolidTorus.isCompact_range_meridianDisc,
      Manifold3.SolidTorus.isConnected_range_meridianDisc,
      Manifold3.SolidTorus.isProperSubmanifold_range_meridianDisc,
      Manifold3.SolidTorus.isTwoSided_range_meridianDisc,
      Manifold3.SolidTorus.isIncompressible_range_meridianDisc,
      Manifold3.SolidTorus.isBoundaryIncompressible_range_meridianDisc⟩

/-- Example with boundary: the solid torus is sufficiently large. -/
theorem isSufficientlyLargeThreeManifold_solidTorus :
    IsSufficientlyLargeThreeManifold Manifold3.SolidTorus :=
  ⟨Manifold3.SolidTorus.isOrientable, isIrreducibleThreeManifold_solidTorus,
    _, isWitness_solidTorus_meridianDisc⟩

/-- Example with boundary: the solid torus is a Haken manifold. -/
theorem isHakenManifold_solidTorus : IsHakenManifold Manifold3.SolidTorus :=
  isHakenManifold_iff.2 ⟨Manifold3.SolidTorus.connectedSpace, Manifold3.SolidTorus.compactSpace,
    isSufficientlyLargeThreeManifold_solidTorus⟩

/-! #### Manifolds that fail one condition -/

/-- The product `S¹ × S²` is compact, connected and orientable, but it is not irreducible: it is
neither sufficiently large nor a Haken manifold. -/
theorem not_isHakenManifold_circleSphere :
    ConnectedSpace Manifold3.CircleSphere ∧ CompactSpace Manifold3.CircleSphere ∧
      Manifold.IsOrientableB (𝓡∂ 3) Manifold3.CircleSphere ∧
      ¬ IsSufficientlyLargeThreeManifold Manifold3.CircleSphere ∧
      ¬ IsHakenManifold Manifold3.CircleSphere :=
  ⟨Manifold3.CircleSphere.connectedSpace, Manifold3.CircleSphere.compactSpace,
    Manifold3.CircleSphere.isOrientable,
    fun h => not_isIrreducibleThreeManifold_circleSphere h.isIrreducible,
    fun h => not_isIrreducibleThreeManifold_circleSphere h.isIrreducible⟩

/-- The open manifold `S¹ × S¹ × ℝ` is connected and sufficiently large, but it is not compact,
so it is not a Haken manifold. -/
theorem not_isHakenManifold_torusLine :
    ConnectedSpace Manifold3.TorusLine ∧ IsSufficientlyLargeThreeManifold Manifold3.TorusLine ∧
      ¬ IsHakenManifold Manifold3.TorusLine :=
  ⟨Manifold3.TorusLine.connectedSpace,
    ⟨Manifold3.TorusLine.isOrientable,
      isIrreducibleThreeManifold_iff_isIrreducible.2 Manifold3.TorusLine.isIrreducible,
      _, isWitness_of_isIncompressible Manifold3.TorusLine.topBoundary_eq_empty
        Manifold3.TorusLine.isCompact_slice Manifold3.TorusLine.isConnected_slice
        Manifold3.TorusLine.isProperSubmanifold_slice
        Manifold3.TorusLine.isTwoSided_slice Manifold3.TorusLine.isIncompressible_slice⟩,
    fun h => Manifold3.TorusLine.not_compactSpace h.compactSpace⟩

/-- The torus bundle over the circle with monodromy the reflection `(a, b) ↦ (a, b⁻¹)` is
connected, compact and irreducible and contains a surface of the definition, but it is not
orientable: it is neither sufficiently large nor a Haken manifold. -/
theorem not_isHakenManifold_reflectionTorusBundle :
    ConnectedSpace Manifold3.ReflectionTorusBundle ∧
      CompactSpace Manifold3.ReflectionTorusBundle ∧
      IsIrreducibleThreeManifold Manifold3.ReflectionTorusBundle ∧
      (∃ S : Set Manifold3.ReflectionTorusBundle,
        IsSufficientlyLargeThreeManifold.IsWitness S) ∧
      ¬ IsSufficientlyLargeThreeManifold Manifold3.ReflectionTorusBundle ∧
      ¬ IsHakenManifold Manifold3.ReflectionTorusBundle :=
  ⟨Manifold3.ReflectionTorusBundle.connectedSpace, Manifold3.ReflectionTorusBundle.compactSpace,
    isIrreducibleThreeManifold_iff_isIrreducible.2 Manifold3.ReflectionTorusBundle.isIrreducible,
    ⟨_, isWitness_of_isIncompressible Manifold3.ReflectionTorusBundle.topBoundary_eq_empty
      Manifold3.ReflectionTorusBundle.isCompact_fibre
      Manifold3.ReflectionTorusBundle.isConnected_fibre
      Manifold3.ReflectionTorusBundle.isProperSubmanifold_fibre
      Manifold3.ReflectionTorusBundle.isTwoSided_fibre
      Manifold3.ReflectionTorusBundle.isIncompressible_fibre⟩,
    fun h => Manifold3.ReflectionTorusBundle.not_isOrientable h.isOrientable,
    fun h => Manifold3.ReflectionTorusBundle.not_isOrientable h.isOrientable⟩

/-- The disjoint union of the 3-torus and `S¹ × S²` is compact and orientable and contains a
surface of the definition, but it is not irreducible: it is not sufficiently large. -/
theorem not_isSufficientlyLargeThreeManifold_torusSphereSum :
    CompactSpace Manifold3.TorusSphereSum ∧
      Manifold.IsOrientableB (𝓡∂ 3) Manifold3.TorusSphereSum ∧
      (∃ S : Set Manifold3.TorusSphereSum, IsSufficientlyLargeThreeManifold.IsWitness S) ∧
      ¬ IsSufficientlyLargeThreeManifold Manifold3.TorusSphereSum :=
  ⟨Manifold3.TorusSphereSum.compactSpace, Manifold3.TorusSphereSum.isOrientable,
    ⟨_, isWitness_of_isIncompressible Manifold3.TorusSphereSum.boundary_eq_empty
      Manifold3.TorusSphereSum.isCompact_slice Manifold3.TorusSphereSum.isConnected_slice
        Manifold3.TorusSphereSum.isProperSubmanifold_slice
      Manifold3.TorusSphereSum.isTwoSided_slice Manifold3.TorusSphereSum.isIncompressible_slice⟩,
    fun h => Manifold3.TorusSphereSum.not_isIrreducible
      (isIrreducibleThreeManifold_iff_isIrreducible.1 h.isIrreducible)⟩

/-- The disjoint union of two 3-tori is compact and sufficiently large, but it is not connected,
so it is not a Haken manifold. -/
theorem not_isHakenManifold_torusTorusSum :
    CompactSpace Manifold3.TorusTorusSum ∧
      IsSufficientlyLargeThreeManifold Manifold3.TorusTorusSum ∧
      ¬ IsHakenManifold Manifold3.TorusTorusSum :=
  ⟨Manifold3.TorusTorusSum.compactSpace,
    ⟨Manifold3.TorusTorusSum.isOrientable,
      isIrreducibleThreeManifold_iff_isIrreducible.2 Manifold3.TorusTorusSum.isIrreducible,
      _, isWitness_of_isIncompressible Manifold3.TorusTorusSum.boundary_eq_empty
        Manifold3.TorusTorusSum.isCompact_slice Manifold3.TorusTorusSum.isConnected_slice
        Manifold3.TorusTorusSum.isProperSubmanifold_slice
        Manifold3.TorusTorusSum.isTwoSided_slice Manifold3.TorusTorusSum.isIncompressible_slice⟩,
    fun h => Manifold3.TorusTorusSum.not_connectedSpace h.connectedSpace⟩

/-- Euclidean 3-space is not compact, so it is not a Haken manifold. -/
theorem not_isHakenManifold_euclideanThreeSpace :
    ¬ IsHakenManifold Manifold3.EuclideanThreeSpace := fun h =>
  Manifold3.EuclideanThreeSpace.not_compactSpace h.compactSpace

/-- The empty 3-manifold is not sufficiently large: it contains no surface. -/
theorem not_isSufficientlyLargeThreeManifold_of_isEmpty [IsEmpty M] [T2Space M]
    [SecondCountableTopology M] [IsManifold (𝓡∂ 3) 1 M] :
    ¬ IsSufficientlyLargeThreeManifold M := fun h => by
  obtain ⟨S, hS⟩ := h.exists_isWitness
  obtain ⟨x, -⟩ := nonempty_of_isWitness hS
  exact IsEmpty.false x

/-- A Haken manifold has to be compact. -/
theorem exists_connectedSpace_not_isHakenManifold :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : T2Space M) (_ : SecondCountableTopology M) (_ : IsManifold (𝓡∂ 3) 1 M),
      ConnectedSpace M ∧ IsSufficientlyLargeThreeManifold M ∧ ¬ IsHakenManifold M :=
  ⟨Manifold3.TorusLine, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, not_isHakenManifold_torusLine⟩

/-- A Haken manifold has to be connected. -/
theorem exists_compactSpace_not_isHakenManifold :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : T2Space M) (_ : SecondCountableTopology M) (_ : IsManifold (𝓡∂ 3) 1 M),
      CompactSpace M ∧ IsSufficientlyLargeThreeManifold M ∧ ¬ IsHakenManifold M :=
  ⟨Manifold3.TorusTorusSum, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, not_isHakenManifold_torusTorusSum⟩

/-- A sufficiently large 3-manifold and a Haken manifold have to be orientable. -/
theorem exists_not_isOrientable_not_isHakenManifold :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : T2Space M) (_ : SecondCountableTopology M) (_ : IsManifold (𝓡∂ 3) 1 M),
      ConnectedSpace M ∧ CompactSpace M ∧ IsIrreducibleThreeManifold M ∧
        (∃ S : Set M, IsSufficientlyLargeThreeManifold.IsWitness S) ∧
        ¬ IsSufficientlyLargeThreeManifold M ∧ ¬ IsHakenManifold M :=
  ⟨Manifold3.ReflectionTorusBundle, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, not_isHakenManifold_reflectionTorusBundle⟩

/-- A sufficiently large 3-manifold has to be irreducible. -/
theorem exists_not_isIrreducible_not_isSufficientlyLargeThreeManifold :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : T2Space M) (_ : SecondCountableTopology M) (_ : IsManifold (𝓡∂ 3) 1 M),
      Manifold.IsOrientableB (𝓡∂ 3) M ∧
        (∃ S : Set M, IsSufficientlyLargeThreeManifold.IsWitness S) ∧
        ¬ IsSufficientlyLargeThreeManifold M :=
  ⟨Manifold3.TorusSphereSum, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, not_isSufficientlyLargeThreeManifold_torusSphereSum.2⟩

/-- A sufficiently large 3-manifold has to contain a surface: the empty 3-manifold is orientable
and irreducible, and it is not sufficiently large. -/
theorem exists_isIrreducible_not_isSufficientlyLargeThreeManifold :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : T2Space M) (_ : SecondCountableTopology M) (_ : IsManifold (𝓡∂ 3) 1 M),
      Manifold.IsOrientableB (𝓡∂ 3) M ∧ IsIrreducibleThreeManifold M ∧
        ¬ IsSufficientlyLargeThreeManifold M := by
  let c : ChartedSpace (EuclideanHalfSpace 3) Empty := ChartedSpace.empty _ _
  exact ⟨Empty, inferInstance, c, inferInstance, inferInstance, inferInstance,
    ⟨⟨fun x => x.elim, fun x => x.elim⟩⟩, isIrreducibleThreeManifold_of_isEmpty,
    not_isSufficientlyLargeThreeManifold_of_isEmpty⟩

/-! #### Surfaces that are not admitted -/

/-- The sphere `{1} × S²` of `S¹ × S²` is compact, connected, properly embedded, two-sided and
boundary-incompressible, and every simple closed curve on it bounds a disc on it; but it is a
2-sphere, so it is not a surface of the definition. -/
theorem not_isWitness_circleSphere_slice :
    IsCompact Manifold3.CircleSphere.slice ∧ IsConnected Manifold3.CircleSphere.slice ∧
      TopManifold.IsProperSubmanifold 3 2 Manifold3.CircleSphere.slice ∧
      Manifold3.IsTwoSided Manifold3.CircleSphere.slice ∧
      (∃ _ : ChartedSpace (EuclideanHalfSpace 2) Manifold3.CircleSphere.slice,
        IsBoundaryIncompressibleSurface (⟨Subtype.val, continuous_subtype_val⟩ :
          C(Manifold3.CircleSphere.slice, Manifold3.CircleSphere))) ∧
      ¬ IsSufficientlyLargeThreeManifold.IsWitness Manifold3.CircleSphere.slice := by
  obtain ⟨inst⟩ := nonempty_chartedSpace_of_isProperSubmanifold
    Manifold3.CircleSphere.isProperSubmanifold_slice
  refine ⟨Manifold3.CircleSphere.isCompact_slice, Manifold3.CircleSphere.isConnected_slice,
    Manifold3.CircleSphere.isProperSubmanifold_slice, Manifold3.CircleSphere.isTwoSided_slice,
    ⟨inst, isBoundaryIncompressibleSurface_of_boundary_eq_empty_right _
      Manifold3.CircleSphere.boundary_eq_empty⟩, ?_⟩
  rintro ⟨-, -, -, -, _, hl, -⟩
  obtain ⟨e⟩ := Manifold3.CircleSphere.nonempty_homeomorph_slice
  obtain ⟨hb, hs, -⟩ := isLoopIncompressibleSurface_subtypeVal_iff.1 hl
  obtain ⟨x, hx⟩ := Manifold3.CircleSphere.isConnected_slice.nonempty
  refine hs x hx ⟨?_⟩
  rw [Manifold3.CircleSphere.isConnected_slice.isPreconnected.connectedComponentIn hx]
  exact e

/-- The surface of the definition has to be incompressible. -/
theorem exists_not_isWitness_of_not_isLoopIncompressibleSurface :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (S : Set M), IsCompact S ∧ IsConnected S ∧ TopManifold.IsProperSubmanifold 3 2 S ∧
        Manifold3.IsTwoSided S ∧
        (∃ _ : ChartedSpace (EuclideanHalfSpace 2) S,
          IsBoundaryIncompressibleSurface (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M))) ∧
        ¬ IsSufficientlyLargeThreeManifold.IsWitness S :=
  ⟨Manifold3.CircleSphere, inferInstance, inferInstance, Manifold3.CircleSphere.slice,
    not_isWitness_circleSphere_slice⟩

/-- The torus of the torus bundle of the reflection `(a, b) ↦ (a, b⁻¹)` that the circle `b = 1`
of fixed points sweeps out. -/
def oneSidedTorus : Set Manifold3.ReflectionTorusBundle :=
  Manifold3.OneSidedTorus.carrier Manifold.TorusOverHalfSpace.ofProd.toHomeomorph
    Manifold3.ReflectionTorusBundle.proj

/-- The torus swept out by the circle of fixed points in the torus bundle of the reflection is
compact, connected and properly embedded, and its inclusion is incompressible and
boundary-incompressible; but it is one-sided, so it is not a surface of the definition. -/
theorem not_isWitness_oneSidedTorus :
    IsCompact oneSidedTorus ∧ IsConnected oneSidedTorus ∧
      TopManifold.IsProperSubmanifold 3 2 oneSidedTorus ∧
      (∃ _ : ChartedSpace (EuclideanHalfSpace 2) oneSidedTorus,
        IsLoopIncompressibleSurface (⟨Subtype.val, continuous_subtype_val⟩ :
          C(oneSidedTorus, Manifold3.ReflectionTorusBundle)) ∧
        IsBoundaryIncompressibleSurface (⟨Subtype.val, continuous_subtype_val⟩ :
          C(oneSidedTorus, Manifold3.ReflectionTorusBundle))) ∧
      ¬ IsSufficientlyLargeThreeManifold.IsWitness oneSidedTorus := by
  have hp := Manifold3.ReflectionTorusBundle.isPresentation_proj
  have hφ : ∀ a b : Circle, Manifold.TorusOverHalfSpace.reflection.toHomeomorph
      (Manifold.TorusOverHalfSpace.ofProd.toHomeomorph (a, b)) =
        Manifold.TorusOverHalfSpace.ofProd.toHomeomorph (a, b⁻¹) := fun _ _ => rfl
  exact ⟨Manifold3.OneSidedTorus.isCompact_carrier hp hφ,
    Manifold3.OneSidedTorus.isConnected_carrier hp hφ,
    Manifold3.OneSidedTorus.isProperSubmanifold_carrier hp hφ,
    exists_chartedSpace_of_isIncompressible Manifold3.ReflectionTorusBundle.topBoundary_eq_empty
      (Manifold3.OneSidedTorus.isIncompressible_carrier hp hφ
        Manifold3.ReflectionTorusBundle.isTopologicalManifold),
    fun h => Manifold3.OneSidedTorus.not_isTwoSided_carrier hp hφ h.2.2.2.1⟩

/-- The surface of the definition has to be two-sided. -/
theorem exists_not_isWitness_of_not_isTwoSided :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (S : Set M), IsCompact S ∧ IsConnected S ∧ TopManifold.IsProperSubmanifold 3 2 S ∧
        (∃ _ : ChartedSpace (EuclideanHalfSpace 2) S,
          IsLoopIncompressibleSurface (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) ∧
            IsBoundaryIncompressibleSurface (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M))) ∧
        ¬ IsSufficientlyLargeThreeManifold.IsWitness S :=
  ⟨Manifold3.ReflectionTorusBundle, inferInstance, inferInstance, oneSidedTorus,
    not_isWitness_oneSidedTorus⟩

/-- The empty surface is compact, properly embedded, two-sided, incompressible and
boundary-incompressible; but it is not connected, so it is not a surface of the definition. -/
theorem not_isWitness_empty :
    IsCompact (∅ : Set M) ∧ TopManifold.IsProperSubmanifold 3 2 (∅ : Set M) ∧
      Manifold3.IsTwoSided (∅ : Set M) ∧
      (∃ _ : ChartedSpace (EuclideanHalfSpace 2) (∅ : Set M),
        IsLoopIncompressibleSurface (⟨Subtype.val, continuous_subtype_val⟩ : C((∅ : Set M), M)) ∧
          IsBoundaryIncompressibleSurface
            (⟨Subtype.val, continuous_subtype_val⟩ : C((∅ : Set M), M))) ∧
      ¬ IsSufficientlyLargeThreeManifold.IsWitness (∅ : Set M) := by
  have he : IsEmpty (∅ : Set M) := isEmpty_coe_sort.2 rfl
  let inst : ChartedSpace (EuclideanHalfSpace 2) (∅ : Set M) := ChartedSpace.empty _ _
  refine ⟨isCompact_empty, ⟨by norm_num, isClosed_empty, fun x hx => hx.elim⟩, ?_,
    ⟨inst, isLoopIncompressibleSurface_of_isEmpty _, fun α => isEmptyElim (α 0)⟩,
    fun h => (nonempty_of_isWitness h).ne_empty rfl⟩
  refine ⟨fun p => isEmptyElim p.1, .of_subsingleton _, fun x => isEmptyElim x, ?_, ?_⟩
  · rw [nhdsSet_empty]
    exact Filter.mem_bot
  · rw [range_eq_empty, empty_inter, image_eq_empty]
    exact Set.eq_empty_of_isEmpty _

/-- The surface of the definition has to be connected, and so not empty. -/
theorem exists_not_isWitness_of_not_isConnected :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (S : Set M), IsCompact S ∧ TopManifold.IsProperSubmanifold 3 2 S ∧
        Manifold3.IsTwoSided S ∧
        (∃ _ : ChartedSpace (EuclideanHalfSpace 2) S,
          IsLoopIncompressibleSurface (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) ∧
            IsBoundaryIncompressibleSurface (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M))) ∧
        ¬ IsSufficientlyLargeThreeManifold.IsWitness S :=
  ⟨EuclideanHalfSpace 3, inferInstance, inferInstance, ∅, not_isWitness_empty⟩

/-- The surface of the definition has to be boundary-incompressible.  The middle annulus of the
thickened annulus `(S¹ × [0, 1]) × [0, 1]`, a solid torus, is compact, connected, properly
embedded, two-sided and incompressible; but an arc across it moves into the boundary over the
top, so it is not a surface of the definition. -/
theorem exists_not_isWitness_of_not_isBoundaryIncompressibleSurface :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (S : Set M), IsCompact S ∧ IsConnected S ∧ TopManifold.IsProperSubmanifold 3 2 S ∧
        Manifold3.IsTwoSided S ∧
        (∃ _ : ChartedSpace (EuclideanHalfSpace 2) S,
          IsLoopIncompressibleSurface (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M))) ∧
        ¬ IsSufficientlyLargeThreeManifold.IsWitness S := by
  have hi := Manifold3.CompressibleAnnulus.isIncompressible
  obtain ⟨-, -, ⟨inst⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1 hi.1
  obtain ⟨-, -, ⟨instS⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1 hi.2.1
  exact ⟨(Circle × unitInterval) × unitInterval, inferInstance, inst, _,
    Manifold3.CompressibleAnnulus.isCompact, Manifold3.CompressibleAnnulus.isConnected,
    Manifold3.CompressibleAnnulus.isProperSubmanifold, Manifold3.CompressibleAnnulus.isTwoSided,
    ⟨instS, (isLoopIncompressibleSurface_subtypeVal_iff_isIncompressible.2
      hi).1⟩, fun h =>
    Manifold3.CompressibleAnnulus.not_isBoundaryIncompressible
      (isWitness_iff_isSufficientlyLarge_isWitness.1 h).2.2.2.2.2⟩

/-- The surface of the definition has to be compact.  A plane of `ℝ³` is connected, properly
embedded, two-sided, incompressible and boundary-incompressible; but it is not compact, so it is
not a surface of the definition. -/
theorem exists_not_isWitness_of_not_isCompact :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (S : Set M), IsConnected S ∧ TopManifold.IsProperSubmanifold 3 2 S ∧
        Manifold3.IsTwoSided S ∧
        (∃ _ : ChartedSpace (EuclideanHalfSpace 2) S,
          IsLoopIncompressibleSurface (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) ∧
            IsBoundaryIncompressibleSurface (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M))) ∧
        ¬ IsSufficientlyLargeThreeManifold.IsWitness S := by
  have hi := Manifold3.CoordPlane.isIncompressible
  obtain ⟨-, -, ⟨inst⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1 hi.1
  obtain ⟨-, -, ⟨instS⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1 hi.2.1
  exact ⟨EuclideanSpace ℝ (Fin 3), inferInstance, inst, _, Manifold3.CoordPlane.isConnected,
    Manifold3.CoordPlane.isProperSubmanifold, Manifold3.CoordPlane.isTwoSided,
    ⟨instS, (isLoopIncompressibleSurface_subtypeVal_iff_isIncompressible.2 hi).1,
      isBoundaryIncompressibleSurface_subtypeVal_iff.2
        Manifold3.CoordPlane.isBoundaryIncompressible⟩,
    fun h => Manifold3.CoordPlane.not_isCompact h.1⟩

/-- A disc that can be pushed into the boundary is not admitted.  The middle disc `D² × {1/2}`
of the cylinder `D² × [0, 1]` is compact, connected, properly embedded and two-sided, every
simple closed curve on it bounds a disc on it, and it is boundary-incompressible; but it moves
to the top of the cylinder, so it is not a surface of the definition. -/
theorem exists_disc_not_isWitness :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (S : Set M), IsCompact S ∧ IsConnected S ∧ TopManifold.IsProperSubmanifold 3 2 S ∧
        Manifold3.IsTwoSided S ∧ Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) ∧
        Manifold3.IsLoopIncompressible S ∧
        (∃ _ : ChartedSpace (EuclideanHalfSpace 2) S,
          IsBoundaryIncompressibleSurface (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M))) ∧
        ¬ IsSufficientlyLargeThreeManifold.IsWitness S := by
  have hM : TopManifold.IsTopologicalManifold 3 (closedBall (0 : ℂ) 1 × unitInterval) :=
    TopManifold.isTopologicalManifold_complexClosedBall.prod_one
      TopManifold.isTopologicalManifold_unitInterval
  obtain ⟨-, -, ⟨inst⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1 hM
  obtain ⟨instS⟩ := nonempty_chartedSpace_of_isProperSubmanifold
    Manifold3.BoundaryParallelDisc.isProperSubmanifold
  exact ⟨closedBall (0 : ℂ) 1 × unitInterval, inferInstance, inst, _,
    Manifold3.BoundaryParallelDisc.isCompact, Manifold3.BoundaryParallelDisc.isConnected,
    Manifold3.BoundaryParallelDisc.isProperSubmanifold,
    Manifold3.BoundaryParallelDisc.isTwoSided,
    Manifold3.BoundaryParallelDisc.nonempty_homeomorph_closedBall,
    Manifold3.BoundaryParallelDisc.isLoopIncompressible,
    ⟨instS, isBoundaryIncompressibleSurface_subtypeVal_iff.2
      Manifold3.BoundaryParallelDisc.isBoundaryIncompressible⟩,
    fun h => Manifold3.not_isIncompressible_of_disc_of_isBoundaryParallel
      Manifold3.BoundaryParallelDisc.nonempty_homeomorph_closedBall
      Manifold3.BoundaryParallelDisc.isBoundaryParallel
      (isWitness_iff_isSufficientlyLarge_isWitness.1 h).2.2.2.2.1⟩

end Haken

end

end HakenSanity

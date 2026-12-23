import Canon.Topology.UnitSphereBundle
import Canon.Topology.Models.MobiusBundle
import Canon.Lemmas.Topology.OrthonormalFrameBases
import Canon.Lemmas.Topology.OrthonormalFrameTrivial
import Canon.Lemmas.Topology.PrincipalBundle
import Canon.Lemmas.Topology.VectorBundleSum
import Canon.AlgebraicTopology.TQFT.Extended.CobordismHypothesis

/-!
# Tests for the orthonormal frame bundle and the unit sphere bundle

The bundle of frames, the first component. Its points are the pairs of a point `x` of the base
and a linear isometry from `ℝⁿ` onto the fibre over `x`, the vectors of the frame being the
images of the standard basis; precomposing the isometry with an orthogonal matrix `h` is acting
with `h⁻¹`; the group acts simply transitively on the fibres of the projection, the bundle is
locally the product of the base with `O(n)`, and a map into it is continuous exactly when its
base point and its frame vectors are.

The unit sphere bundle, the second component. The space of unit vectors is closed in the total
space, with the unit sphere of `E x` as fibre over `x`; it misses the zero section, contains
exactly the multiples by `1` and `-1` of each of its points and the normalisation of every
nonzero vector; over a unit vector the fibre splits as the orthogonal complement of the vector
plus its line; the projection is locally trivial with fibre the unit sphere of `ℝⁿ`, and
surjective for positive rank, while for rank zero the space is empty. The space of unit vectors
is the set `Bundle.unitSphereBundle` over which `Bundle.sphereSplitting` is defined.

The induced bundle. The pullback of `E` along the second component is a vector bundle over the
space of unit vectors; in its total space, `frameAndSphereBundle.orthogonalVectors` is the set
of the pairs of a unit vector `⟨x, v⟩` and a vector `w` of `E x` orthogonal to `v`, the space of
the induced bundle. Its fibre over `⟨x, v⟩` is the orthogonal complement of `v`, the subspace
`Bundle.sphereComplement`, of dimension one less than the rank; it contains the zero vector and
not `v` itself. Its projection to the space of unit vectors is continuous and surjective, for a
line bundle injective, and for rank `n + 1` locally trivial with fibre `ℝⁿ`, linearly on the
fibres. Adding `t • v` to `w` is a homeomorphism from the product of the space of the induced
bundle with `ℝ` onto the total space of the pullback. The set is the total space of the vector
subbundle of the definition, and the splitting of the definition is that sum, on each fibre
`Bundle.sphereSplitting`. The space of unit vectors with this bundle and splitting is
universal: every splitting of a pullback of `E` into a bundle of rank `n - 1` and a trivial
line, with the image of `1` of norm one and orthogonal to the bundle, comes from exactly one
map to the space of unit vectors.

Frames and unit vectors. The vectors of a frame are unit vectors, and for rank `n + 1` the map
sending a frame to its first vector is an open quotient map onto the space of unit vectors, over
the base, whose fibres are the orbits of the orthogonal matrices fixing the first vector of the
standard basis. The other vectors of a frame form an orthonormal basis of the fibre of the
induced bundle over the first one, and every orthonormal family of `n` vectors of that fibre
comes from exactly one frame: the frames of `E` are the frames of the induced bundle.

Examples. For the trivial bundle `B × ℝⁿ` the bundle of frames is `B × O(n)`, the rows of the
matrix being the vectors of the frame and the group multiplying on the left, and the unit
sphere bundle is the product of `B` with the unit sphere of `ℝⁿ`, the induced bundle holding
over a vector of the standard basis the other vectors of that basis. For the Möbius bundle over
the circle neither projection has a continuous section, while for the trivial line bundle over
the circle both have one.
-/

namespace VectorBundle

open Bundle

section Frames

variable {B : Type*} [TopologicalSpace B] {n : ℕ} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The points of the total space of the first component are the pairs of a point `x` of the
base and a linear isometry `f` from `ℝⁿ` onto the fibre over `x`: a bijection from these pairs,
over the base, sends `⟨x, f⟩` to the frame whose vectors are the images under `f` of the
vectors of the standard basis. Precomposing `f` with an orthogonal matrix `h` amounts to
acting with `h⁻¹` on the frame: the `j`-th vector becomes the image under `f` of the `j`-th
column of `h`. -/
theorem frameAndSphereBundle.exists_equiv_isometries :
    ∃ e : (Σ x : B, (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E x)) ≃
        (frameAndSphereBundle n E).1.TotalSpace,
      (∀ q, (frameAndSphereBundle n E).1.proj (e q) = q.1) ∧
      (∀ q i, (⟨(e q).proj, (e q).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
        ⟨q.1, q.2 (EuclideanSpace.single i 1)⟩) ∧
      ∀ (h : Matrix.orthogonalGroup (Fin n) ℝ) q j,
        (⟨(h⁻¹ • e q).proj, (h⁻¹ • e q).basis j⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
          ⟨q.1, q.2 (∑ i, (h : Matrix (Fin n) (Fin n) ℝ) i j •
            EuclideanSpace.single i (1 : ℝ))⟩ := by
  have key : ∀ (x : B) (f : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E x) (i : Fin n),
      (OrthonormalBasis.ofRepr f.symm : OrthonormalBasis (Fin n) ℝ (E x)) i =
        f (EuclideanSpace.single i 1) := fun x f i => by
    rw [← OrthonormalBasis.repr_symm_single]
    rfl
  refine ⟨⟨fun q => OrthonormalFrameB.mk q.1 (OrthonormalBasis.ofRepr q.2.symm),
    fun p => ⟨p.proj, p.basis.repr.symm⟩, ?_, ?_⟩, fun _ => rfl, ?_, ?_⟩
  · rintro ⟨x, f⟩
    rfl
  · rintro ⟨x, b⟩
    rfl
  · rintro ⟨x, f⟩ i
    exact congrArg (TotalSpace.mk x) (key x f i)
  · rintro h ⟨x, f⟩ j
    refine congrArg (TotalSpace.mk x) ?_
    change rotateBasis h⁻¹ (OrthonormalBasis.ofRepr f.symm) j = _
    rw [rotateBasis_apply, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, key x f i]
    rfl

/-- Two frames lie over the same point exactly when one orthogonal matrix, and only one, moves
the first to the second: the group acts simply transitively on the fibres of the projection of
the first component. -/
theorem frameAndSphereBundle.fst_proj_eq_iff (p q : (frameAndSphereBundle n E).1.TotalSpace) :
    (frameAndSphereBundle n E).1.proj p = (frameAndSphereBundle n E).1.proj q ↔
      ∃! g : Matrix.orthogonalGroup (Fin n) ℝ, g • p = q := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (frameAndSphereBundle n E).1.isPrincipalBundle.apply_eq_iff.mp h
    exact ⟨g, hg, fun g' hg' => OrthonormalFrameB.smul_left_injective p (hg'.trans hg.symm)⟩
  · rintro ⟨g, hg, -⟩
    exact (frameAndSphereBundle n E).1.isPrincipalBundle.apply_eq_iff.mpr ⟨g, hg⟩

/-- The first component is locally the product of the base with the orthogonal group: every
point of the base lies in the domain of a local trivialisation of its projection with fibre
`O(n)` that carries the action on frames to left multiplication on the second factor. -/
theorem frameAndSphereBundle.fst_exists_trivialization (x₀ : B) :
    ∃ e : Trivialization (Matrix.orthogonalGroup (Fin n) ℝ) (frameAndSphereBundle n E).1.proj,
      x₀ ∈ e.baseSet ∧ ∀ p ∈ e.source, ∀ g : Matrix.orthogonalGroup (Fin n) ℝ,
        g • p ∈ e.source ∧ e (g • p) = ((e p).1, g * (e p).2) :=
  (frameAndSphereBundle n E).1.isPrincipalBundle.exists_leftChart x₀

/-- A map into the total space of the first component is continuous exactly when its base
point and each of its frame vectors, as a point of the total space of `E`, are continuous. -/
theorem frameAndSphereBundle.fst_continuous_iff {Y : Type*} [TopologicalSpace Y]
    (f : Y → (frameAndSphereBundle n E).1.TotalSpace) :
    Continuous f ↔ Continuous (fun y => (frameAndSphereBundle n E).1.proj (f y)) ∧
      ∀ i, Continuous (fun y =>
        (⟨(f y).proj, (f y).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) := by
  have key : Continuous f ↔ Continuous (fun y => ((f y).proj, fun i =>
      (⟨(f y).proj, (f y).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E))) :=
    (OrthonormalFrameB.isInducing_toProd (n := n) (E := E)).continuous_iff
  rw [key]
  constructor
  · intro h
    exact ⟨continuous_fst.comp h, fun i => (continuous_apply i).comp (continuous_snd.comp h)⟩
  · rintro ⟨h₁, h₂⟩
    exact h₁.prodMk (continuous_pi h₂)

end Frames

section Sphere

variable {B : Type*} [TopologicalSpace B] {n : ℕ} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- A point of the total space is a unit vector exactly when the inner product of its vector
with itself is one. -/
theorem frameAndSphereBundle.mem_unitVectors_iff_inner
    (v : TotalSpace (EuclideanSpace ℝ (Fin n)) E) :
    v ∈ frameAndSphereBundle.unitVectors n E ↔ inner ℝ v.2 v.2 = 1 := by
  rw [real_inner_self_eq_norm_sq]
  exact ⟨fun h => by rw [show ‖v.2‖ = 1 from h, one_pow], fun h =>
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h⟩

/-- The unit vectors over a point `x` are the points of the unit sphere of the fibre `E x`. -/
theorem frameAndSphereBundle.mk_mem_unitVectors_iff (x : B) (v : E x) :
    (⟨x, v⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) ∈ frameAndSphereBundle.unitVectors n E ↔
      v ∈ Metric.sphere (0 : E x) 1 := by
  rw [mem_sphere_zero_iff_norm]
  rfl

/-- The zero section does not meet the space of unit vectors. -/
theorem frameAndSphereBundle.zero_notMem_unitVectors (x : B) :
    (⟨x, 0⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) ∉
      frameAndSphereBundle.unitVectors n E := by
  intro h
  have h1 : ‖(0 : E x)‖ = 1 := h
  simp at h1

/-- A multiple of a unit vector is a unit vector exactly for the scalars `1` and `-1`. -/
theorem frameAndSphereBundle.smul_mem_unitVectors_iff
    {v : TotalSpace (EuclideanSpace ℝ (Fin n)) E}
    (hv : v ∈ frameAndSphereBundle.unitVectors n E) (c : ℝ) :
    (⟨v.proj, c • v.2⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) ∈
        frameAndSphereBundle.unitVectors n E ↔ |c| = 1 := by
  have h1 : ‖v.2‖ = 1 := hv
  change ‖c • v.2‖ = 1 ↔ _
  rw [norm_smul, h1, mul_one, Real.norm_eq_abs]

/-- The normalisation of a nonzero vector is a unit vector. -/
theorem frameAndSphereBundle.normalize_mem_unitVectors {x : B} {v : E x} (hv : v ≠ 0) :
    (⟨x, ‖v‖⁻¹ • v⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) ∈
      frameAndSphereBundle.unitVectors n E := by
  change ‖‖v‖⁻¹ • v‖ = 1
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

/-- Over a unit vector `⟨x, v⟩` the fibre `E x` is the sum of the orthogonal complement of `v`
and of the line of `v`: every vector `u` of `E x` is `w + t • v` for exactly one pair of a vector
`w` orthogonal to `v` and a real number `t`. -/
theorem frameAndSphereBundle.existsUnique_add_smul (v : frameAndSphereBundle.unitVectors n E)
    (u : E v.1.proj) :
    ∃! wt : E v.1.proj × ℝ, inner ℝ v.1.2 wt.1 = 0 ∧ wt.1 + wt.2 • v.1.2 = u := by
  have hv : inner ℝ v.1.2 v.1.2 = (1 : ℝ) :=
    (frameAndSphereBundle.mem_unitVectors_iff_inner v.1).1 v.2
  refine ⟨(u - inner ℝ v.1.2 u • v.1.2, inner ℝ v.1.2 u), ⟨?_, ?_⟩, ?_⟩
  · change inner ℝ v.1.2 (u - inner ℝ v.1.2 u • v.1.2) = 0
    rw [inner_sub_right, inner_smul_right, hv, mul_one, sub_self]
  · change u - inner ℝ v.1.2 u • v.1.2 + inner ℝ v.1.2 u • v.1.2 = u
    rw [sub_add_cancel]
  · rintro ⟨w, t⟩ ⟨h1, h2⟩
    change inner ℝ v.1.2 w = 0 at h1
    change w + t • v.1.2 = u at h2
    have ht : inner ℝ v.1.2 u = t := by
      rw [← h2, inner_add_right, inner_smul_right, h1, hv, zero_add, mul_one]
    refine Prod.ext ?_ ht.symm
    change w = u - inner ℝ v.1.2 u • v.1.2
    rw [ht, ← h2, add_sub_cancel_right]

/-- The norm of the fibres is a continuous function on the total space of a vector bundle with
inner product. -/
theorem continuous_norm_totalSpace :
    Continuous (fun v : TotalSpace (EuclideanSpace ℝ (Fin n)) E => ‖v.2‖) := by
  have h : Continuous (fun v : TotalSpace (EuclideanSpace ℝ (Fin n)) E => inner ℝ v.2 v.2) :=
    Continuous.inner_bundle (F := EuclideanSpace ℝ (Fin n)) (E := E)
      (b := fun v : TotalSpace (EuclideanSpace ℝ (Fin n)) E => v.proj)
      (v := fun v => v.2) (w := fun v => v.2) continuous_id continuous_id
  refine (Real.continuous_sqrt.comp h).congr (fun v => ?_)
  simp

/-- The space of unit vectors is closed in the total space. -/
theorem frameAndSphereBundle.isClosed_unitVectors :
    IsClosed (frameAndSphereBundle.unitVectors n E) :=
  isClosed_eq continuous_norm_totalSpace continuous_const

/-- The second component sends a unit vector over `x` to `x`. -/
theorem frameAndSphereBundle.snd_mk (x : B) (v : E x)
    (h : (⟨x, v⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) ∈
      frameAndSphereBundle.unitVectors n E) :
    (frameAndSphereBundle n E).2.1 ⟨⟨x, v⟩, h⟩ = x :=
  rfl

/-- The space of unit vectors is the set `Bundle.unitSphereBundle` of the unit vectors of a
family of inner product spaces, over which `Bundle.sphereSplitting` is defined. -/
theorem frameAndSphereBundle.unitVectors_eq_unitSphereBundle :
    frameAndSphereBundle.unitVectors n E = Bundle.unitSphereBundle n E :=
  rfl

/-- The unit sphere bundle of a bundle of rank `n` is locally trivial with fibre the unit sphere
of `ℝⁿ`: every point of the base lies in the base set of a local trivialisation of the
projection. -/
theorem frameAndSphereBundle.snd_exists_trivialization (x₀ : B) :
    ∃ e : Trivialization (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
      ⇑(frameAndSphereBundle n E).2.1, x₀ ∈ e.baseSet := by
  obtain ⟨U, hU, hx₀, S, hS⟩ := OrthonormalFrameB.exists_continuousOn_frames (n := n) (E := E) x₀
  refine ⟨{
    toFun := fun v => (v.1.proj, ⟨(S v.1.proj).repr v.1.2, by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]; exact v.2⟩)
    invFun := fun q => ⟨⟨q.1, (S q.1).repr.symm q.2.1⟩, by
      change ‖(S q.1).repr.symm q.2.1‖ = 1
      rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.1 q.2.2⟩
    source := (frameAndSphereBundle n E).2.1 ⁻¹' U
    target := U ×ˢ Set.univ
    map_source' := fun v hv => ⟨hv, Set.mem_univ _⟩
    map_target' := fun q hq => hq.1
    left_inv' := fun v _ => Subtype.ext (congrArg (TotalSpace.mk v.1.proj)
      ((S v.1.proj).repr.symm_apply_apply v.1.2))
    right_inv' := fun q _ => Prod.ext rfl (Subtype.ext ((S q.1).repr.apply_symm_apply q.2.1))
    open_source := hU.preimage (frameAndSphereBundle n E).2.1.continuous
    open_target := hU.prod isOpen_univ
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_
    baseSet := U
    open_baseSet := hU
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun _ _ => rfl }, hx₀⟩
  · refine ContinuousOn.prodMk (frameAndSphereBundle n E).2.1.continuous.continuousOn ?_
    refine (Topology.IsInducing.subtypeVal).continuousOn_iff.mpr ?_
    refine (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).isInducing.continuousOn_iff.mpr ?_
    refine continuousOn_pi.mpr (fun i => ?_)
    have h := ContinuousOn.inner_bundle (F := EuclideanSpace ℝ (Fin n)) (E := E)
      (b := fun v : frameAndSphereBundle.unitVectors n E => v.1.proj)
      (v := fun v => S v.1.proj i) (w := fun v => v.1.2)
      (s := (frameAndSphereBundle n E).2.1 ⁻¹' U)
      ((hS i).comp (frameAndSphereBundle n E).2.1.continuous.continuousOn (fun v hv => hv))
      continuous_subtype_val.continuousOn
    refine h.congr (fun v _ => ?_)
    exact OrthonormalBasis.repr_apply_apply _ _ _
  · refine (Topology.IsInducing.subtypeVal).continuousOn_iff.mpr ?_
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    have h := continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := E)
      (Y := ↥(U ×ˢ (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))))
      (Finset.univ : Finset (Fin n)) (f := fun q => q.1.1)
      (_root_.continuous_fst.comp continuous_subtype_val)
      (c := fun i q => (q.1.2 : EuclideanSpace ℝ (Fin n)) i)
      (v := fun i q => S q.1.1 i)
      (fun i _ => ?_)
      (fun i _ => (hS i).comp_continuous (_root_.continuous_fst.comp continuous_subtype_val)
        (fun q => q.2.1))
    · exact h.congr (fun q => congrArg (TotalSpace.mk _) ((S q.1.1).sum_repr_symm _))
    · exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp
        (continuous_subtype_val.comp (_root_.continuous_snd.comp continuous_subtype_val))

end Sphere

/-- The space of the bundle that a real vector bundle `E` of rank `n` with inner product induces
on its unit sphere bundle: the set of the pairs of a unit vector `⟨x, v⟩` of `E` and a vector `w`
of the same fibre `E x` orthogonal to `v`, inside the total space of the pullback of `E` along
the projection of the unit sphere bundle, the second component. The pullback is a vector bundle
over the space of unit vectors, and this set has the topology of a subspace of its total
space. -/
def frameAndSphereBundle.orthogonalVectors {B : Type*} [TopologicalSpace B] (n : ℕ)
    (E : B → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] :
    Set (TotalSpace (EuclideanSpace ℝ (Fin n))
      (⇑(frameAndSphereBundle n E).2.1 *ᵖ E)) :=
  {q | inner ℝ q.proj.1.2 q.2 = 0}

section Induced

variable {B : Type*} [TopologicalSpace B] {n : ℕ} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The fibre of the induced bundle over a unit vector `⟨x, v⟩` is the orthogonal complement of
the line of `v` in `E x`. -/
theorem frameAndSphereBundle.mk_mem_orthogonalVectors_iff
    (v : frameAndSphereBundle.unitVectors n E) (w : E v.1.proj) :
    (⟨v, w⟩ : TotalSpace (EuclideanSpace ℝ (Fin n))
        (⇑(frameAndSphereBundle n E).2.1 *ᵖ E)) ∈
      frameAndSphereBundle.orthogonalVectors n E ↔ w ∈ (ℝ ∙ v.1.2)ᗮ :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.symm

/-- The fibre of the induced bundle over a unit vector `⟨x, v⟩` is the subspace
`Bundle.sphereComplement` of `E x` at `⟨x, v⟩`. -/
theorem frameAndSphereBundle.mk_mem_orthogonalVectors_iff_mem_sphereComplement
    (v : frameAndSphereBundle.unitVectors n E) (w : E v.1.proj) :
    (⟨v, w⟩ : TotalSpace (EuclideanSpace ℝ (Fin n))
        (⇑(frameAndSphereBundle n E).2.1 *ᵖ E)) ∈
      frameAndSphereBundle.orthogonalVectors n E ↔ w ∈ Bundle.sphereComplement n E v :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.symm

/-- A unit vector is not orthogonal to itself: the pair of a unit vector and itself is not a
point of the induced bundle. -/
theorem frameAndSphereBundle.self_notMem_orthogonalVectors
    (v : frameAndSphereBundle.unitVectors n E) :
    (⟨v, v.1.2⟩ : TotalSpace (EuclideanSpace ℝ (Fin n))
        (⇑(frameAndSphereBundle n E).2.1 *ᵖ E)) ∉
      frameAndSphereBundle.orthogonalVectors n E := by
  intro h
  have h0 : inner ℝ v.1.2 v.1.2 = (0 : ℝ) := h
  have h1 : ‖v.1.2‖ = 1 := v.2
  rw [real_inner_self_eq_norm_sq, h1] at h0
  norm_num at h0

/-- The zero vector over a unit vector is a point of the induced bundle, so the projection of
the induced bundle to the space of unit vectors is surjective: the induced bundle has a zero
section. -/
theorem frameAndSphereBundle.surjective_proj_orthogonalVectors :
    Function.Surjective fun q : frameAndSphereBundle.orthogonalVectors n E => q.1.proj :=
  fun v => ⟨⟨⟨v, (0 : E v.1.proj)⟩, inner_zero_right _⟩, rfl⟩

/-- The projection of the induced bundle to the space of unit vectors is continuous. -/
theorem frameAndSphereBundle.continuous_proj_orthogonalVectors :
    Continuous fun q : frameAndSphereBundle.orthogonalVectors n E => q.1.proj :=
  (Pullback.continuous_proj (EuclideanSpace ℝ (Fin n)) E
    ⇑(frameAndSphereBundle n E).2.1).comp continuous_subtype_val

/-- The induced bundle of a bundle of rank `n` has rank `n - 1`: its fibre over a unit vector
`⟨x, v⟩` is a linear subspace of `E x` whose dimension, increased by one, is `n`. -/
theorem frameAndSphereBundle.exists_submodule_finrank_add_one_eq
    (v : frameAndSphereBundle.unitVectors n E) :
    ∃ K : Submodule ℝ (E v.1.proj), Module.finrank ℝ K + 1 = n ∧
      ∀ w : E v.1.proj, (⟨v, w⟩ : TotalSpace (EuclideanSpace ℝ (Fin n))
          (⇑(frameAndSphereBundle n E).2.1 *ᵖ E)) ∈
        frameAndSphereBundle.orthogonalVectors n E ↔ w ∈ K := by
  have := OrthonormalFrameB.finiteDimensional_fibre (n := n) (E := E) v.1.proj
  have hv : v.1.2 ≠ 0 := by
    intro h0
    have h1 : ‖v.1.2‖ = 1 := v.2
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  refine ⟨(ℝ ∙ v.1.2)ᗮ, ?_, fun w => Submodule.mem_orthogonal_singleton_iff_inner_right.symm⟩
  have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v.1.2)
  rw [finrank_span_singleton hv, OrthonormalFrameB.finrank_fibre (n := n) (E := E) v.1.proj] at h
  omega

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- In a real vector bundle, the sum of a continuous map into the fibres and of a multiple, by
a continuous function, of another over the same base map is continuous into the total
space. -/
theorem continuous_totalSpace_add_smul {Y : Type*} [TopologicalSpace Y] {f : Y → B}
    {c : Y → ℝ} {u v : ∀ y, E (f y)} (hc : Continuous c)
    (hu : Continuous (fun y => (⟨f y, u y⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)))
    (hv : Continuous (fun y => (⟨f y, v y⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E))) :
    Continuous (fun y => (⟨f y, u y + c y • v y⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin n)) E)) := by
  have hf : Continuous f :=
    (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n)) E).comp hu
  have h := continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := E)
    (Finset.univ : Finset (Fin 2)) hf (c := ![fun _ => 1, c]) (v := ![u, v])
    (fun i _ => by fin_cases i; exacts [continuous_const, hc])
    (fun i _ => by fin_cases i; exacts [hu, hv])
  simpa [Fin.sum_univ_two] using h

/-- The sum of the induced bundle with the trivial line bundle is the pullback of `E` to the
space of unit vectors: a homeomorphism from the product of the space of the induced bundle with
`ℝ` onto the total space of the pullback, over the space of unit vectors, sends a vector `w`
orthogonal to the unit vector `⟨x, v⟩` and a number `t` to `w + t • v`. -/
theorem frameAndSphereBundle.exists_homeomorph_prod_real :
    ∃ e : frameAndSphereBundle.orthogonalVectors n E × ℝ ≃ₜ
        TotalSpace (EuclideanSpace ℝ (Fin n))
          (⇑(frameAndSphereBundle n E).2.1 *ᵖ E),
      ∀ (v : frameAndSphereBundle.unitVectors n E) (w : E v.1.proj)
        (h : (⟨v, w⟩ : TotalSpace (EuclideanSpace ℝ (Fin n))
          (⇑(frameAndSphereBundle n E).2.1 *ᵖ E)) ∈
            frameAndSphereBundle.orthogonalVectors n E) (t : ℝ),
        e (⟨⟨v, w⟩, h⟩, t) = ⟨v, w + t • v.1.2⟩ := by
  let p : frameAndSphereBundle.unitVectors n E → B := ⇑(frameAndSphereBundle n E).2.1
  have hind := inducing_pullbackTotalSpaceEmbedding (F := EuclideanSpace ℝ (Fin n)) (E := E) p
  have hproj : Continuous (fun r : TotalSpace (EuclideanSpace ℝ (Fin n)) (p *ᵖ E) => r.proj) :=
    Pullback.continuous_proj (EuclideanSpace ℝ (Fin n)) E p
  have hlift : Continuous (fun r : TotalSpace (EuclideanSpace ℝ (Fin n)) (p *ᵖ E) =>
      (⟨p r.proj, r.2⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) :=
    Pullback.continuous_lift (EuclideanSpace ℝ (Fin n)) E p
  have hvec : Continuous (fun r : TotalSpace (EuclideanSpace ℝ (Fin n)) (p *ᵖ E) =>
      (⟨p r.proj, r.proj.1.2⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) :=
    continuous_subtype_val.comp hproj
  let add : ∀ (v : frameAndSphereBundle.unitVectors n E) (w : E v.1.proj) (t : ℝ),
      TotalSpace (EuclideanSpace ℝ (Fin n)) (p *ᵖ E) := fun v w t => ⟨v, w + t • v.1.2⟩
  let coef : TotalSpace (EuclideanSpace ℝ (Fin n)) (p *ᵖ E) → ℝ := fun r =>
    inner ℝ r.proj.1.2 (show E r.proj.1.proj from r.2)
  have hcoef : Continuous coef :=
    Continuous.inner_bundle (F := EuclideanSpace ℝ (Fin n)) (E := E) hvec hlift
  have hcoef_add : ∀ (v : frameAndSphereBundle.unitVectors n E) (w : E v.1.proj) (t : ℝ),
      coef (add v w t) = inner ℝ v.1.2 w + t := fun v w t => by
    have h1 : ‖v.1.2‖ = 1 := v.2
    change inner ℝ v.1.2 (w + t • v.1.2) = _
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, h1]
    ring
  have hadd_add : ∀ (v : frameAndSphereBundle.unitVectors n E) (w : E v.1.proj) (s t : ℝ),
      add v (w + s • v.1.2) t = add v w (s + t) := fun v w s t => by
    change (⟨v, w + s • v.1.2 + t • v.1.2⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin n)) (p *ᵖ E)) = ⟨v, w + (s + t) • v.1.2⟩
    rw [add_smul, add_assoc]
  have hadd_zero : ∀ (v : frameAndSphereBundle.unitVectors n E) (w : E v.1.proj),
      add v w 0 = ⟨v, w⟩ := fun v w => by
    change (⟨v, w + (0 : ℝ) • v.1.2⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin n)) (p *ᵖ E)) = ⟨v, w⟩
    rw [zero_smul, add_zero]
  refine ⟨⟨⟨fun q => add q.1.1.proj q.1.1.2 q.2,
    fun r => (⟨add r.proj r.2 (-coef r), ?_⟩, coef r), ?_, ?_⟩, ?_, ?_⟩,
    fun v w h t => rfl⟩
  · change inner ℝ r.proj.1.2 (add r.proj r.2 (-coef r)).2 = 0
    have h := hcoef_add r.proj r.2 (-coef r)
    have h' : inner ℝ r.proj.1.2 (show E r.proj.1.proj from r.2) = coef r := rfl
    rw [h', add_neg_cancel] at h
    exact h
  · rintro ⟨⟨⟨v, w⟩, h⟩, t⟩
    have hc : coef (add v w t) = t :=
      (hcoef_add v w t).trans ((congrArg (fun a : ℝ => a + t) h).trans (zero_add t))
    refine Prod.ext (Subtype.ext ?_) hc
    change add v (add v w t).2 (-coef (add v w t)) = ⟨v, w⟩
    rw [hc]
    exact (hadd_add v w t (-t)).trans ((add_neg_cancel t).symm ▸ hadd_zero v w)
  · rintro ⟨v, u⟩
    change add v (add v u (-coef ⟨v, u⟩)).2 (coef ⟨v, u⟩) = ⟨v, u⟩
    exact (hadd_add v u (-coef ⟨v, u⟩) (coef ⟨v, u⟩)).trans
      ((neg_add_cancel (coef ⟨v, u⟩)).symm ▸ hadd_zero v u)
  · refine hind.continuous_iff.mpr ?_
    have hq : Continuous (fun q : frameAndSphereBundle.orthogonalVectors n E × ℝ => q.1.1) :=
      continuous_subtype_val.comp _root_.continuous_fst
    refine (hproj.comp hq).prodMk ?_
    exact continuous_totalSpace_add_smul (E := E)
      (f := fun q : frameAndSphereBundle.orthogonalVectors n E × ℝ => p q.1.1.proj)
      (c := fun q => q.2) (u := fun q => q.1.1.2) (v := fun q => q.1.1.proj.1.2)
      _root_.continuous_snd (hlift.comp hq) (hvec.comp hq)
  · have h1 : Continuous (fun r : TotalSpace (EuclideanSpace ℝ (Fin n)) (p *ᵖ E) =>
        add r.proj r.2 (-coef r)) :=
      hind.continuous_iff.mpr (hproj.prodMk
        (continuous_totalSpace_add_smul (E := E)
          (f := fun r : TotalSpace (EuclideanSpace ℝ (Fin n)) (p *ᵖ E) => p r.proj)
          (c := fun r => -coef r) (u := fun r => r.2) (v := fun r => r.proj.1.2)
          hcoef.neg hlift hvec))
    exact (h1.subtype_mk _).prodMk hcoef

end Induced

section Splitting

variable {B : Type*} [TopologicalSpace B] {n : ℕ} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The total space of the induced vector bundle is, in the total space of the pullback, the
set of the pairs of a unit vector and a vector orthogonal to it, with the subspace topology. -/
theorem frameAndSphereBundle.range_inclusion_complement :
    Set.range (VectorSubbundle.inclusion (F₀ := EuclideanSpace ℝ (Fin (n - 1)))
        (F := EuclideanSpace ℝ (Fin n)) (S := frameAndSphereBundle.complement n E)) =
      frameAndSphereBundle.orthogonalVectors n E := by
  ext ⟨v, w⟩
  refine ⟨?_, fun h => ⟨⟨v, ⟨w, (mem_orthogonalComplementAt _ _).2 h⟩⟩, rfl⟩⟩
  rintro ⟨⟨v', w'⟩, h⟩
  rw [← h]
  exact (mem_orthogonalComplementAt _ _).1 w'.2

/-- The splitting sends a vector `w` orthogonal to the unit vector `⟨x, v⟩` and a number `t` to
`w + t • v`. -/
theorem frameAndSphereBundle.splitting_apply (v : frameAndSphereBundle.unitVectors n E)
    (w : VectorSubbundle.Fiber (EuclideanSpace ℝ (Fin n))
      (frameAndSphereBundle.complement n E) v) (t : ℝ) :
    Eq (α := E v.1.proj) ((frameAndSphereBundle n E).2.2.2.fiberEquiv v (w, t))
      (HAdd.hAdd (α := E v.1.proj) (β := E v.1.proj) w.1 (t • v.1.2)) :=
  rfl

/-- The universal property of the space of unit vectors with its induced bundle and splitting.
Let `K` be a vector bundle of rank `n - 1` over `Y` and `α` an isomorphism of vector bundles
from its sum with the trivial line bundle to the pullback of `E` along `f`, which carries `1`
to unit vectors and `K` into their orthogonal complements. Then exactly one continuous map `g`
from `Y` to the space of unit vectors over `f` admits isomorphisms `e y` of the fibre of `K` at
`y` onto the fibre of the induced bundle at `g y` that carry `α` to the splitting, and the map
of bundles that these make up is continuous. -/
theorem frameAndSphereBundle.existsUnique_classifyingMap {Y : Type*} [TopologicalSpace Y]
    (f : C(Y, B)) {K : Y → Type*} [∀ y, AddCommGroup (K y)] [∀ y, Module ℝ (K y)]
    [∀ y, TopologicalSpace (K y)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - 1))) K)]
    [FiberBundle (EuclideanSpace ℝ (Fin (n - 1))) K]
    [VectorBundle ℝ (EuclideanSpace ℝ (Fin (n - 1))) K]
    (α : VectorBundleIso ℝ (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) (K ×ᵇ Trivial Y ℝ)
      (EuclideanSpace ℝ (Fin n)) (⇑f *ᵖ E))
    (hnorm : ∀ y, Norm.norm (E := E (f y)) (α.fiberEquiv y (0, (1 : ℝ))) = 1)
    (horth : ∀ y (w : K y), Inner.inner (E := E (f y)) ℝ (α.fiberEquiv y (0, (1 : ℝ)))
      (α.fiberEquiv y (w, (0 : ℝ))) = 0) :
    ∃! g : C(Y, frameAndSphereBundle.unitVectors n E),
      ∃ e : ∀ y, K y ≃ₗ[ℝ] VectorSubbundle.Fiber (EuclideanSpace ℝ (Fin n))
          (frameAndSphereBundle.complement n E) (g y),
        (∀ y (w : K y) (t : ℝ),
          (⟨f y, α.fiberEquiv y (w, t)⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
            ⟨(frameAndSphereBundle n E).2.1 (g y),
              (frameAndSphereBundle n E).2.2.2.fiberEquiv (g y) (e y w, t)⟩) ∧
        Continuous fun q : TotalSpace (EuclideanSpace ℝ (Fin (n - 1))) K =>
          (⟨g q.proj, e q.proj q.snd⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n - 1)))
            (VectorSubbundle.Fiber (EuclideanSpace ℝ (Fin n))
              (frameAndSphereBundle.complement n E))) := by
  let u : ∀ y, E (f y) := fun y => α.fiberEquiv y (0, (1 : ℝ))
  let a : ∀ y, K y →ₗ[ℝ] E (f y) := fun y =>
    { toFun := fun w => α.fiberEquiv y (w, (0 : ℝ))
      map_add' := fun w w' => by
        refine Eq.trans (congrArg (α.fiberEquiv y) ?_)
          ((α.fiberEquiv y).map_add (w, (0 : ℝ)) (w', (0 : ℝ)))
        exact Prod.ext rfl (add_zero (0 : ℝ)).symm
      map_smul' := fun r w => by
        refine Eq.trans (congrArg (α.fiberEquiv y) ?_)
          ((α.fiberEquiv y).map_smul r (w, (0 : ℝ)))
        exact Prod.ext rfl (mul_zero r).symm }
  have hsplit : ∀ y (w : K y) (t : ℝ),
      Eq (α := E (f y)) (α.fiberEquiv y (w, t)) (a y w + t • u y) := by
    intro y w t
    refine Eq.trans ?_ ((α.fiberEquiv y).map_add (w, (0 : ℝ)) (t • ((0 : K y), (1 : ℝ)))
      |>.trans (congrArg _ ((α.fiberEquiv y).map_smul t _)))
    refine congrArg _ (Prod.ext ?_ ?_)
    · change w = w + t • 0
      rw [smul_zero, add_zero]
    · change t = (0 : ℝ) + t * 1
      rw [zero_add, mul_one]
  have hlift := Pullback.continuous_lift (EuclideanSpace ℝ (Fin n)) E ⇑f
  have hu : Continuous fun y => (⟨f y, u y⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) := by
    have h₀ : Continuous fun y => (⟨y, ((0 : K y), (1 : ℝ))⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) (K ×ᵇ Trivial Y ℝ)) :=
      continuous_induced_rng.2 ((Bundle.Trivialization.continuous_zeroSection ℝ).prodMk
        ((Trivial.homeomorphProd Y ℝ).symm.continuous.comp
          (continuous_id.prodMk continuous_const)))
    exact (hlift.comp (α.continuous_toFun.comp h₀) :)
  let g : C(Y, frameAndSphereBundle.unitVectors n E) :=
    ⟨fun y => ⟨⟨f y, u y⟩, hnorm y⟩, hu.subtype_mk _⟩
  let e₀ : ∀ y, K y →ₗ[ℝ] VectorSubbundle.Fiber (EuclideanSpace ℝ (Fin n))
      (frameAndSphereBundle.complement n E) (g y) := fun y =>
    LinearMap.codRestrict (frameAndSphereBundle.complement n E (g y)) (a y) fun w =>
      (mem_orthogonalComplementAt _ _).2 (horth y w)
  have he₀ : ∀ y, Function.Bijective (e₀ y) := by
    intro y
    constructor
    · intro w w' h
      exact congrArg Prod.fst ((α.fiberEquiv y).injective
        (show α.fiberEquiv y (w, (0 : ℝ)) = α.fiberEquiv y (w', (0 : ℝ)) from
          congrArg Subtype.val h))
    · intro z
      obtain ⟨⟨w, t⟩, hwt⟩ := (α.fiberEquiv y).surjective z.1
      have hz : inner ℝ (u y) (show E (f y) from z.1) = (0 : ℝ) :=
        (mem_orthogonalComplementAt _ _).1 z.2
      have h' : inner ℝ (u y) (a y w + t • u y) = (0 : ℝ) := by
        rw [← hsplit y w t]
        exact (congrArg (inner ℝ (u y)) hwt).trans hz
      have hn : ‖u y‖ = 1 := hnorm y
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hn,
        show inner ℝ (u y) (a y w) = (0 : ℝ) from horth y w] at h'
      have ht : t = 0 := by simpa using h'
      subst ht
      exact ⟨w, Subtype.ext hwt⟩
  refine ⟨g, ⟨fun y => LinearEquiv.ofBijective (e₀ y) (he₀ y), fun y w t => ?_, ?_⟩, ?_⟩
  · exact congrArg (TotalSpace.mk (f y)) (hsplit y w t)
  · refine continuous_into_complement (g.continuous.comp (FiberBundle.continuous_proj _ K)) ?_
    have h₀ : Continuous fun q : TotalSpace (EuclideanSpace ℝ (Fin (n - 1))) K =>
        (⟨q.proj, (q.snd, (0 : ℝ))⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) (K ×ᵇ Trivial Y ℝ)) :=
      continuous_induced_rng.2 (continuous_id.prodMk
        ((Trivial.homeomorphProd Y ℝ).symm.continuous.comp
          ((FiberBundle.continuous_proj _ K).prodMk continuous_const)))
    exact (hlift.comp (α.continuous_toFun.comp h₀) :)
  · rintro g' ⟨e', he', -⟩
    refine ContinuousMap.ext fun y => Subtype.ext ?_
    have h := he' y 0 1
    rw [(e' y).map_zero] at h
    refine Eq.trans (Eq.symm ?_) h.symm
    refine congrArg (TotalSpace.mk (g' y).1.proj) ?_
    change (0 : E (g' y).1.proj) + (1 : ℝ) • (g' y).1.2 = (g' y).1.2
    rw [one_smul, zero_add]

end Splitting

section RankOne

variable {B : Type*} [TopologicalSpace B] {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 1)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 1)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 1)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1)) E]

/-- The induced bundle of a line bundle is the zero bundle: over each unit vector there is
only the zero vector, and the projection to the space of unit vectors is injective. -/
theorem frameAndSphereBundle.injective_proj_orthogonalVectors_of_rank_one :
    Function.Injective fun q : frameAndSphereBundle.orthogonalVectors 1 E => q.1.proj := by
  have key : ∀ q : frameAndSphereBundle.orthogonalVectors 1 E,
      (show E q.1.proj.1.proj from q.1.2) = 0 := by
    intro q
    obtain ⟨K, hK, hw⟩ :=
      frameAndSphereBundle.exists_submodule_finrank_add_one_eq (n := 1) (E := E) q.1.proj
    have := OrthonormalFrameB.finiteDimensional_fibre (n := 1) (E := E) q.1.proj.1.proj
    have hK0 : Module.finrank ℝ K = 0 := by omega
    have hbot : K = ⊥ := Submodule.finrank_eq_zero.1 hK0
    have hmem := (hw q.1.2).1 q.2
    rw [hbot] at hmem
    exact hmem
  rintro ⟨⟨v₁, w₁⟩, h₁⟩ ⟨⟨v₂, w₂⟩, h₂⟩ h
  change v₁ = v₂ at h
  subst h
  have e₁ := key ⟨⟨v₁, w₁⟩, h₁⟩
  have e₂ := key ⟨⟨v₁, w₂⟩, h₂⟩
  refine Subtype.ext ?_
  change (⟨v₁, w₁⟩ : TotalSpace (EuclideanSpace ℝ (Fin 1))
    (⇑(frameAndSphereBundle 1 E).2.1 *ᵖ E)) = ⟨v₁, w₂⟩
  congr 1
  exact e₁.trans e₂.symm

end RankOne

section RankZero

variable {B : Type*} [TopologicalSpace B] {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 0)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 0)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 0)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 0)) E]

/-- A bundle of rank zero has no unit vectors. -/
theorem frameAndSphereBundle.unitVectors_zero : frameAndSphereBundle.unitVectors 0 E = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun v hv => ?_
  have := OrthonormalFrameB.finiteDimensional_fibre (n := 0) (E := E) v.proj
  have h0 : v.2 = 0 := by
    have := Module.finrank_zero_iff.1 (OrthonormalFrameB.finrank_fibre (n := 0) (E := E) v.proj)
    exact Subsingleton.elim _ _
  have h1 : ‖v.2‖ = 1 := hv
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

end RankZero

section FirstVector

variable {B : Type*} [TopologicalSpace B] {n : ℕ} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin (n + 1))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (n + 1))) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1))) E]

/-- The map from the bundle of frames of a bundle of positive rank to its space of unit
vectors that sends a frame to its first vector. -/
noncomputable def frameAndSphereBundle.firstVector
    (f : (frameAndSphereBundle (n + 1) E).1.TotalSpace) :
    frameAndSphereBundle.unitVectors (n + 1) E :=
  ⟨⟨f.proj, f.basis 0⟩, f.basis.orthonormal.1 0⟩

/-- The map sending an orthonormal frame to its first vector commutes with the projections of
the bundle of frames and of the unit sphere bundle to the base. -/
theorem frameAndSphereBundle.snd_firstVector (f : (frameAndSphereBundle (n + 1) E).1.TotalSpace) :
    (frameAndSphereBundle (n + 1) E).2.1 (frameAndSphereBundle.firstVector f) =
      (frameAndSphereBundle (n + 1) E).1.proj f :=
  rfl

/-- Every unit vector of a bundle of positive rank is the first vector of an orthonormal
frame. -/
theorem frameAndSphereBundle.firstVector_surjective :
    Function.Surjective (frameAndSphereBundle.firstVector (n := n) (E := E)) := by
  rintro ⟨⟨x, w⟩, hv⟩
  have hw : ‖w‖ = 1 := hv
  have := OrthonormalFrameB.finiteDimensional_fibre (n := n + 1) (E := E) x
  have hcard : Module.finrank ℝ (E x) = Fintype.card (Fin (n + 1)) := by
    rw [OrthonormalFrameB.finrank_fibre (n := n + 1) (E := E) x, Fintype.card_fin]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) hcard
    (v := fun _ => w) (s := {0}) ⟨fun _ => hw, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  exact ⟨OrthonormalFrameB.mk x b, Subtype.ext (congrArg (TotalSpace.mk x) (hb 0 rfl))⟩

/-- The projection of the unit sphere bundle of a bundle of positive rank is surjective. -/
theorem frameAndSphereBundle.snd_surjective :
    Function.Surjective (frameAndSphereBundle (n + 1) E).2.1 := by
  intro x
  obtain ⟨b⟩ := OrthonormalFrameB.nonempty_orthonormalBasis (n := n + 1) (E := E) x
  exact ⟨frameAndSphereBundle.firstVector (OrthonormalFrameB.mk x b), rfl⟩

/-- The space of unit vectors of a bundle of positive rank is a quotient space of the bundle
of orthonormal frames: the map sending a frame to its first vector is a surjective open
quotient map. -/
theorem frameAndSphereBundle.isOpenQuotientMap_firstVector :
    IsOpenQuotientMap (frameAndSphereBundle.firstVector (n := n) (E := E)) := by
  refine ⟨frameAndSphereBundle.firstVector_surjective,
    (OrthonormalFrameB.continuous_basis_apply 0).subtype_mk _, ?_⟩
  rw [isOpenMap_iff_nhds_le]
  intro f₀ t ht
  obtain ⟨O, hO, h₀, σ, hσ, hσ₀, hsec⟩ :=
    OrthonormalFrameB.exists_continuousOn_frame_basis_zero f₀
  have hσ' : ContinuousAt σ ⟨f₀.proj, f₀.basis 0⟩ := hσ.continuousAt (hO.mem_nhds h₀)
  have h1 : σ ⁻¹' (frameAndSphereBundle.firstVector (n := n) (E := E) ⁻¹' t) ∈
      nhds (⟨f₀.proj, f₀.basis 0⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E) :=
    hσ'.preimage_mem_nhds (by rw [hσ₀]; exact ht)
  have h2 := continuous_subtype_val.continuousAt.preimage_mem_nhds
    (x := frameAndSphereBundle.firstVector f₀) (Filter.inter_mem h1 (hO.mem_nhds h₀))
  refine Filter.mem_of_superset h2 ?_
  rintro ⟨v, hv⟩ ⟨hvt, hvO⟩
  have h3 := hsec v hvO hv
  have h4 : frameAndSphereBundle.firstVector (σ v) = ⟨v, hv⟩ := Subtype.ext h3
  rw [← h4]
  exact hvt

/-- Two orthonormal frames have the same first vector exactly when one is carried to the other
by an orthogonal matrix fixing the first vector of the standard basis: the fibres of the map
from the bundle of frames to the space of unit vectors are the orbits of the stabiliser of a
unit vector, a copy of the orthogonal group of rank one less. -/
theorem frameAndSphereBundle.firstVector_eq_iff
    (f f' : (frameAndSphereBundle (n + 1) E).1.TotalSpace) :
    frameAndSphereBundle.firstVector f = frameAndSphereBundle.firstVector f' ↔
      ∃ g : Matrix.orthogonalGroup (Fin (n + 1)) ℝ,
        (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).mulVec (Pi.single 0 1) = Pi.single 0 1 ∧
          g • f = f' := by
  constructor
  · obtain ⟨x, b⟩ := f
    obtain ⟨x', b'⟩ := f'
    intro h
    have h' : (⟨x, b 0⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E) = ⟨x', b' 0⟩ :=
      congrArg Subtype.val h
    obtain rfl : x = x' := congrArg TotalSpace.proj h'
    have h0 : b 0 = b' 0 := eq_of_heq (TotalSpace.mk.inj h').2
    refine ⟨frameMatrix b b', ?_, congrArg (TotalSpace.mk x) (rotateBasis_frameMatrix b b')⟩
    rw [Matrix.mulVec_single_one]
    funext j
    change inner ℝ (b 0) (b' j) = _
    rw [h0, orthonormal_iff_ite.1 b'.orthonormal 0 j, Pi.single_apply]
    simp [eq_comm]
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨x, b⟩ := f
    refine Subtype.ext (congrArg (TotalSpace.mk x) ?_)
    have h1 : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).transpose.mulVec (Pi.single 0 1) =
        Pi.single 0 1 := by
      conv_lhs => rw [← hg, Matrix.mulVec_mulVec]
      have h2 : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).transpose * g = 1 := by
        have := (Matrix.mem_orthogonalGroup_iff' (Fin (n + 1)) ℝ).mp g.2
        simpa [Matrix.star_eq_conjTranspose] using this
      rw [h2, Matrix.one_mulVec]
    rw [Matrix.mulVec_single_one] at h1
    change b 0 = rotateBasis g b 0
    rw [rotateBasis_apply]
    have h3 : ∀ i, (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 i =
        (Pi.single 0 1 : Fin (n + 1) → ℝ) i := fun i => congrFun h1 i
    simp [h3, Pi.single_apply]

/-- The vectors of a frame of a bundle of rank `n + 1` other than the first are orthonormal,
and the fibre of the induced bundle over the first vector consists of their linear
combinations: they form a frame of the induced bundle, which has rank `n`. -/
theorem frameAndSphereBundle.orthonormal_succ_and_setOf_mem_orthogonalVectors
    (f : (frameAndSphereBundle (n + 1) E).1.TotalSpace) :
    Orthonormal ℝ (fun i : Fin n => f.basis i.succ) ∧
      {w : E f.proj | (⟨frameAndSphereBundle.firstVector f, w⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin (n + 1)))
            (⇑(frameAndSphereBundle (n + 1) E).2.1 *ᵖ E)) ∈
        frameAndSphereBundle.orthogonalVectors (n + 1) E} =
      Set.range (fun c : Fin n → ℝ => ∑ i, c i • f.basis i.succ) := by
  refine ⟨f.basis.orthonormal.comp Fin.succ (Fin.succ_injective n), ?_⟩
  ext w
  constructor
  · intro h
    have h0 : inner ℝ (f.basis 0) w = 0 := h
    refine ⟨fun i => inner ℝ (f.basis i.succ) w, ?_⟩
    have h1 := f.basis.sum_repr' w
    rw [Fin.sum_univ_succ, h0, zero_smul, zero_add] at h1
    exact h1
  · rintro ⟨c, rfl⟩
    change inner ℝ (f.basis 0) (∑ i, c i • f.basis i.succ) = 0
    rw [inner_sum]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [inner_smul_right, orthonormal_iff_ite.1 f.basis.orthonormal 0 i.succ,
      if_neg (Fin.succ_ne_zero i).symm, mul_zero]

/-- Every orthonormal frame of a fibre of the induced bundle comes from one frame of `E`: for a
unit vector `⟨x, v⟩` and an orthonormal family of `n` vectors of the fibre of the induced bundle
over it, exactly one frame of `E` has `⟨x, v⟩` as first vector and the family as its other
vectors. -/
theorem frameAndSphereBundle.existsUnique_firstVector_eq_and_basis_succ_eq
    (v : frameAndSphereBundle.unitVectors (n + 1) E) (u : Fin n → E v.1.proj)
    (hu : Orthonormal ℝ u)
    (hv : ∀ i, (⟨v, u i⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n + 1)))
        (⇑(frameAndSphereBundle (n + 1) E).2.1 *ᵖ E)) ∈
      frameAndSphereBundle.orthogonalVectors (n + 1) E) :
    ∃! f : (frameAndSphereBundle (n + 1) E).1.TotalSpace,
      frameAndSphereBundle.firstVector f = v ∧ ∀ i,
        (⟨f.proj, f.basis i.succ⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E) =
          ⟨v.1.proj, u i⟩ := by
  obtain ⟨⟨x, v'⟩, hv'⟩ := v
  have hnorm : ‖v'‖ = 1 := hv'
  have h0 : ∀ i, inner ℝ v' (u i) = (0 : ℝ) := hv
  have hon : Orthonormal ℝ (Fin.cons v' u : Fin (n + 1) → E x) := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [hnorm]
    · simp [h0 j, (Fin.succ_ne_zero j).symm]
    · simp [real_inner_comm v' (u i), h0 i, Fin.succ_ne_zero]
    · simp [orthonormal_iff_ite.1 hu i j, Fin.succ_inj]
  have := OrthonormalFrameB.finiteDimensional_fibre (n := n + 1) (E := E) x
  have hcard : Module.finrank ℝ (E x) = Fintype.card (Fin (n + 1)) := by
    rw [OrthonormalFrameB.finrank_fibre (n := n + 1) (E := E) x, Fintype.card_fin]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) hcard
    (v := (Fin.cons v' u : Fin (n + 1) → E x)) (s := Set.univ)
    (hon.comp _ Subtype.val_injective)
  refine ⟨OrthonormalFrameB.mk x b,
    ⟨Subtype.ext (congrArg (TotalSpace.mk x) (hb 0 trivial)),
      fun i => congrArg (TotalSpace.mk x) (hb i.succ trivial)⟩, ?_⟩
  rintro ⟨x', b'⟩ ⟨h1, h2⟩
  have hx : x' = x :=
    congrArg (fun w : frameAndSphereBundle.unitVectors (n + 1) E => w.1.proj) h1
  subst hx
  have h3 : b' 0 = v' :=
    TotalSpace.mk_inj.1
      (congrArg (fun w : frameAndSphereBundle.unitVectors (n + 1) E => w.1) h1)
  have hbb : b' = b := by
    refine DFunLike.ext _ _ (fun i => ?_)
    refine Fin.cases ?_ (fun i => ?_) i
    · exact h3.trans (hb 0 trivial).symm
    · exact (TotalSpace.mk_inj.1 (h2 i)).trans (hb i.succ trivial).symm
  rw [hbb]
  rfl

/-- Around every unit vector of a bundle of rank `n + 1` there are frames that depend
continuously on the unit vector and have it as first vector: an open set of unit vectors and a
choice, for every unit vector, of an orthonormal basis of its fibre that begins with it and
whose vectors are continuous on the open set. -/
theorem frameAndSphereBundle.exists_continuousOn_basis_zero_eq
    (v₀ : frameAndSphereBundle.unitVectors (n + 1) E) :
    ∃ U : Set (frameAndSphereBundle.unitVectors (n + 1) E), IsOpen U ∧ v₀ ∈ U ∧
      ∃ τ : ∀ v : frameAndSphereBundle.unitVectors (n + 1) E,
          OrthonormalBasis (Fin (n + 1)) ℝ (E v.1.proj),
        (∀ v, τ v 0 = v.1.2) ∧ ∀ i, ContinuousOn (fun v =>
          (⟨v.1.proj, τ v i⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E)) U := by
  obtain ⟨f₀, hf₀⟩ := frameAndSphereBundle.firstVector_surjective v₀
  obtain ⟨O, hO, hmem, σ, hσ, -, hσv⟩ :=
    OrthonormalFrameB.exists_continuousOn_frame_basis_zero (n := n) (E := E) f₀
  have transport : ∀ (f : OrthonormalFrameB (n + 1) E) (x : B), f.proj = x →
      ∃ b : OrthonormalBasis (Fin (n + 1)) ℝ (E x), ∀ i,
        (⟨x, b i⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E) = ⟨f.proj, f.basis i⟩ := by
    rintro f x rfl
    exact ⟨f.basis, fun i => rfl⟩
  have key : ∀ v : frameAndSphereBundle.unitVectors (n + 1) E,
      ∃ b : OrthonormalBasis (Fin (n + 1)) ℝ (E v.1.proj), b 0 = v.1.2 ∧
        (v.1 ∈ O → ∀ i, (⟨v.1.proj, b i⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E) =
          ⟨(σ v.1).proj, (σ v.1).basis i⟩) := by
    intro v
    by_cases hv : v.1 ∈ O
    · have h := hσv v.1 hv v.2
      obtain ⟨b, hb⟩ := transport (σ v.1) v.1.proj (congrArg TotalSpace.proj h)
      refine ⟨b, ?_, fun _ => hb⟩
      have h0 : (⟨v.1.proj, b 0⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E) =
          ⟨v.1.proj, v.1.2⟩ := (hb 0).trans h
      exact TotalSpace.mk_inj.1 h0
    · obtain ⟨f, hf⟩ := frameAndSphereBundle.firstVector_surjective v
      subst hf
      exact ⟨f.basis, rfl, fun h => absurd h hv⟩
  choose τ hτ0 hτ using key
  refine ⟨Subtype.val ⁻¹' O, hO.preimage continuous_subtype_val, ?_, τ, hτ0, fun i => ?_⟩
  · rw [← hf₀]
    exact hmem
  · have h1 : ContinuousOn (fun v : frameAndSphereBundle.unitVectors (n + 1) E =>
        (⟨(σ v.1).proj, (σ v.1).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E))
        (Subtype.val ⁻¹' O) :=
      (OrthonormalFrameB.continuous_basis_apply i).comp_continuousOn
        (hσ.comp continuous_subtype_val.continuousOn (fun v hv => hv))
    exact h1.congr (fun v hv => hτ v hv i)

/-- The induced bundle of a bundle of rank `n + 1` is a vector bundle of rank `n`: every unit
vector lies in the base set of a local trivialisation with fibre `ℝⁿ` of the projection of the
induced bundle to the space of unit vectors, and the trivialisation is linear on the fibres
over its base set. -/
theorem frameAndSphereBundle.exists_trivialization_orthogonalVectors
    (v₀ : frameAndSphereBundle.unitVectors (n + 1) E) :
    ∃ e : Trivialization (EuclideanSpace ℝ (Fin n))
        (fun q : frameAndSphereBundle.orthogonalVectors (n + 1) E => q.1.proj),
      v₀ ∈ e.baseSet ∧
      ∀ v ∈ e.baseSet, ∀ (w₁ w₂ : E v.1.proj) (a : ℝ)
        (h₁ : (⟨v, w₁⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n + 1)))
          (⇑(frameAndSphereBundle (n + 1) E).2.1 *ᵖ E)) ∈
            frameAndSphereBundle.orthogonalVectors (n + 1) E)
        (h₂ : (⟨v, w₂⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n + 1)))
          (⇑(frameAndSphereBundle (n + 1) E).2.1 *ᵖ E)) ∈
            frameAndSphereBundle.orthogonalVectors (n + 1) E)
        (h₃ : (⟨v, w₁ + a • w₂⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n + 1)))
          (⇑(frameAndSphereBundle (n + 1) E).2.1 *ᵖ E)) ∈
            frameAndSphereBundle.orthogonalVectors (n + 1) E),
        (e ⟨⟨v, w₁ + a • w₂⟩, h₃⟩).2 = (e ⟨⟨v, w₁⟩, h₁⟩).2 + a • (e ⟨⟨v, w₂⟩, h₂⟩).2 := by
  obtain ⟨U, hU, hv₀, τ, hτ0, hτ⟩ := frameAndSphereBundle.exists_continuousOn_basis_zero_eq v₀
  let p : frameAndSphereBundle.unitVectors (n + 1) E → B := ⇑(frameAndSphereBundle (n + 1) E).2.1
  have hind :=
    inducing_pullbackTotalSpaceEmbedding (F := EuclideanSpace ℝ (Fin (n + 1))) (E := E) p
  have hcont : Continuous
      (fun q : frameAndSphereBundle.orthogonalVectors (n + 1) E => q.1.proj) :=
    frameAndSphereBundle.continuous_proj_orthogonalVectors
  have hlift : Continuous (fun q : frameAndSphereBundle.orthogonalVectors (n + 1) E =>
      (⟨p q.1.proj, q.1.2⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E)) :=
    (Pullback.continuous_lift (EuclideanSpace ℝ (Fin (n + 1))) E p).comp continuous_subtype_val
  have horth : ∀ (v : frameAndSphereBundle.unitVectors (n + 1) E)
      (c : EuclideanSpace ℝ (Fin n)), inner ℝ v.1.2 (∑ i, c i • τ v i.succ) = (0 : ℝ) := by
    intro v c
    rw [← hτ0 v, inner_sum]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [inner_smul_right, orthonormal_iff_ite.1 (τ v).orthonormal 0 i.succ,
      if_neg (Fin.succ_ne_zero i).symm, mul_zero]
  refine ⟨{
    toFun := fun q => (q.1.proj, WithLp.toLp 2 fun i =>
      inner ℝ (τ q.1.proj i.succ) (show E q.1.proj.1.proj from q.1.2))
    invFun := fun r => ⟨⟨r.1, ∑ i, r.2 i • τ r.1 i.succ⟩, horth r.1 r.2⟩
    source := (fun q : frameAndSphereBundle.orthogonalVectors (n + 1) E => q.1.proj) ⁻¹' U
    target := U ×ˢ Set.univ
    map_source' := fun q hq => ⟨hq, Set.mem_univ _⟩
    map_target' := fun r hr => hr.1
    left_inv' := ?_
    right_inv' := ?_
    open_source := hU.preimage hcont
    open_target := hU.prod isOpen_univ
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_
    baseSet := U
    open_baseSet := hU
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun _ _ => rfl }, hv₀, ?_⟩
  · rintro ⟨⟨v, w⟩, h⟩ -
    have h0 : inner ℝ v.1.2 (show E v.1.proj from w) = (0 : ℝ) := h
    refine Subtype.ext ?_
    change (⟨v, ∑ i : Fin n, inner ℝ (τ v i.succ) (show E v.1.proj from w) • τ v i.succ⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) (p *ᵖ E)) = ⟨v, w⟩
    congr 1
    have h1 := (τ v).sum_repr' (show E v.1.proj from w)
    rw [Fin.sum_univ_succ, hτ0 v, h0, zero_smul, zero_add] at h1
    exact h1
  · rintro ⟨v, c⟩ -
    refine Prod.ext rfl ?_
    ext i
    change inner ℝ (τ v i.succ) (∑ j, c j • τ v j.succ) = c i
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_right, orthonormal_iff_ite.1 (τ v).orthonormal i.succ i.succ, if_pos rfl,
        mul_one]
    · intro j _ hj
      rw [inner_smul_right, orthonormal_iff_ite.1 (τ v).orthonormal i.succ j.succ,
        if_neg (fun h => hj (Fin.succ_injective n h).symm), mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · refine ContinuousOn.prodMk hcont.continuousOn ?_
    refine (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).isInducing.continuousOn_iff.mpr ?_
    refine continuousOn_pi.mpr (fun i => ?_)
    exact ContinuousOn.inner_bundle (F := EuclideanSpace ℝ (Fin (n + 1))) (E := E)
      (b := fun q : frameAndSphereBundle.orthogonalVectors (n + 1) E => q.1.proj.1.proj)
      (v := fun q => τ q.1.proj i.succ) (w := fun q => q.1.2)
      (s := (fun q : frameAndSphereBundle.orthogonalVectors (n + 1) E => q.1.proj) ⁻¹' U)
      ((hτ i.succ).comp hcont.continuousOn (fun q hq => hq)) hlift.continuousOn
  · refine (Topology.IsInducing.subtypeVal).continuousOn_iff.mpr ?_
    refine hind.continuousOn_iff.mpr ?_
    refine ContinuousOn.prodMk _root_.continuous_fst.continuousOn ?_
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    exact continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin (n + 1))) (E := E)
      (Y := ↥(U ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))))
      (Finset.univ : Finset (Fin n)) (f := fun r => r.1.1.1.proj)
      ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin (n + 1))) E).comp
        (continuous_subtype_val.comp (_root_.continuous_fst.comp continuous_subtype_val)))
      (c := fun i r => r.1.2 i) (v := fun i r => τ r.1.1 i.succ)
      (fun i _ => (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp
        (_root_.continuous_snd.comp continuous_subtype_val))
      (fun i _ => (hτ i.succ).comp_continuous
        (_root_.continuous_fst.comp continuous_subtype_val) (fun r => r.2.1))
  · intro v _ w₁ w₂ a h₁ h₂ h₃
    ext i
    change inner ℝ (τ v i.succ) (w₁ + a • w₂) =
      inner ℝ (τ v i.succ) w₁ + a * inner ℝ (τ v i.succ) w₂
    rw [inner_add_right, inner_smul_right]

end FirstVector

section Examples

/-- For the trivial bundle `B × ℝⁿ` the first component is the product `B × O(n)`: a
homeomorphism from its total space, over the base, under which the rows of the matrix of a
frame are the vectors of the frame and the group acts by left multiplication on the second
factor. -/
theorem frameAndSphereBundle.fst_trivial (B : Type*) [TopologicalSpace B] (n : ℕ) :
    ∃ e : (frameAndSphereBundle n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n)))).1.TotalSpace ≃ₜ
        B × Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ p, (e p).1 =
        (frameAndSphereBundle n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n)))).1.proj p) ∧
      (∀ p j i, ((e p).2 : Matrix (Fin n) (Fin n) ℝ) j i =
        (p.basis j : EuclideanSpace ℝ (Fin n)) i) ∧
      ∀ g p, e (g • p) = ((e p).1, g * (e p).2) :=
  ⟨OrthonormalFrameB.trivialHomeomorph B n, OrthonormalFrameB.trivialHomeomorph_fst,
    OrthonormalFrameB.trivialHomeomorph_snd_apply, OrthonormalFrameB.trivialHomeomorph_smul⟩

/-- The unit vectors of the trivial bundle `B × ℝⁿ` form the product of `B` with the unit sphere
of `ℝⁿ`. -/
theorem frameAndSphereBundle.image_unitVectors_trivial (B : Type*) [TopologicalSpace B] (n : ℕ) :
    Bundle.Trivial.homeomorphProd B (EuclideanSpace ℝ (Fin n)) ''
        frameAndSphereBundle.unitVectors n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n))) =
      Set.univ ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  ext ⟨x, v⟩
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨Set.mem_univ _, mem_sphere_zero_iff_norm.2 hw⟩
  · rintro ⟨-, hv⟩
    exact ⟨⟨x, v⟩, mem_sphere_zero_iff_norm.1 hv, rfl⟩

/-- The projection of the unit sphere bundle of the trivial bundle `B × ℝⁿ` is the projection
of `B × ℝⁿ` to `B`. -/
theorem frameAndSphereBundle.snd_trivial (B : Type*) [TopologicalSpace B] (n : ℕ)
    (v : frameAndSphereBundle.unitVectors n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n)))) :
    (frameAndSphereBundle n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n)))).2.1 v =
      (Bundle.Trivial.homeomorphProd B (EuclideanSpace ℝ (Fin n)) v.1).1 :=
  rfl

/-- The vectors of the standard basis are unit vectors of the trivial bundle `B × ℝⁿ`. -/
theorem frameAndSphereBundle.single_mem_unitVectors_trivial (B : Type*) [TopologicalSpace B]
    (n : ℕ) (x : B) (i : Fin n) :
    (⟨x, EuclideanSpace.single i (1 : ℝ)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial B (EuclideanSpace ℝ (Fin n)))) ∈
      frameAndSphereBundle.unitVectors n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n))) := by
  change ‖EuclideanSpace.single i (1 : ℝ)‖ = 1
  simp

/-- Over a vector `eᵢ` of the standard basis, a unit vector of the trivial bundle `B × ℝⁿ`, the
vector `eⱼ` is a point of the induced bundle exactly when `j ≠ i`. -/
theorem frameAndSphereBundle.single_mem_orthogonalVectors_trivial_iff (B : Type*)
    [TopologicalSpace B] (n : ℕ) (x : B) (i j : Fin n) :
    (⟨⟨⟨x, EuclideanSpace.single i (1 : ℝ)⟩,
        frameAndSphereBundle.single_mem_unitVectors_trivial B n x i⟩,
      EuclideanSpace.single j (1 : ℝ)⟩ : TotalSpace (EuclideanSpace ℝ (Fin n))
        ((fun v : frameAndSphereBundle.unitVectors n
          (Bundle.Trivial B (EuclideanSpace ℝ (Fin n))) => v.1.proj) *ᵖ
            (Bundle.Trivial B (EuclideanSpace ℝ (Fin n))))) ∈
      frameAndSphereBundle.orthogonalVectors n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n))) ↔
        j ≠ i := by
  change inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = (0 : ℝ) ↔ _
  rw [EuclideanSpace.inner_single_left]
  by_cases h : j = i
  · simp [h]
  · simp [h, Ne.symm h]

/-- For the trivial line bundle over the circle both projections have a continuous section. -/
theorem frameAndSphereBundle.exists_continuous_section_trivial :
    (∃ s : Circle → (frameAndSphereBundle 1
        (Bundle.Trivial Circle (EuclideanSpace ℝ (Fin 1)))).1.TotalSpace,
      Continuous s ∧ ∀ z, (frameAndSphereBundle 1
        (Bundle.Trivial Circle (EuclideanSpace ℝ (Fin 1)))).1.proj (s z) = z) ∧
    ∃ s : Circle → frameAndSphereBundle.unitVectors 1
        (Bundle.Trivial Circle (EuclideanSpace ℝ (Fin 1))),
      Continuous s ∧ ∀ z, (frameAndSphereBundle 1
        (Bundle.Trivial Circle (EuclideanSpace ℝ (Fin 1)))).2.1 (s z) = z :=
  ⟨⟨fun z => (OrthonormalFrameB.trivialHomeomorph Circle 1).symm (z, 1),
      (OrthonormalFrameB.trivialHomeomorph Circle 1).symm.continuous.comp
        (continuous_id.prodMk continuous_const), fun _ => rfl⟩,
    ⟨fun z => ⟨⟨z, EuclideanSpace.single 0 1⟩,
        frameAndSphereBundle.single_mem_unitVectors_trivial Circle 1 z 0⟩,
      (OrthonormalFrameB.continuous_trivial_mk Circle continuous_id _).subtype_mk _,
      fun _ => rfl⟩⟩

/-- For the Möbius bundle over the circle neither projection has a continuous section: the
first vectors of the frames of a section, or the vectors of a section of the unit sphere
bundle, would be unit vectors of the Möbius bundle that depend continuously on the point. So
neither component is that of the trivial line bundle. -/
theorem frameAndSphereBundle.not_exists_continuous_section_mobius :
    (¬ ∃ s : Circle → (frameAndSphereBundle 1 MobiusLine).1.TotalSpace,
      Continuous s ∧ ∀ z, (frameAndSphereBundle 1 MobiusLine).1.proj (s z) = z) ∧
    ¬ ∃ s : Circle → frameAndSphereBundle.unitVectors 1 MobiusLine,
      Continuous s ∧ ∀ z, (frameAndSphereBundle 1 MobiusLine).2.1 (s z) = z := by
  constructor
  · rintro ⟨s, hs, hsz⟩
    exact Mobius.not_exists_continuous_unit_section
      ⟨fun z => ⟨(s z).proj, (s z).basis 0⟩,
        (OrthonormalFrameB.continuous_basis_apply 0).comp hs,
        fun z => ⟨hsz z, (s z).basis.orthonormal.1 0⟩⟩
  · rintro ⟨s, hs, hsz⟩
    exact Mobius.not_exists_continuous_unit_section
      ⟨fun z => (s z).1, continuous_subtype_val.comp hs, fun z => ⟨hsz z, (s z).2⟩⟩

end Examples

end VectorBundle

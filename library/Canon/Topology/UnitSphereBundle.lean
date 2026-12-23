import Canon.Lemmas.Topology.OrthogonalComplementBundle
import Canon.Topology.OrthonormalFrameBundle

/-!
# The orthonormal frame bundle and the unit sphere bundle of a vector bundle with inner product

Let `E` be a real vector bundle of rank `n` over a space `B` with a continuously varying inner
product on the fibres. Four pieces of structure belong to it: the principal `O(n)`-bundle of
its orthonormal frames; the projection `p` to `B` of the space of its unit vectors; on that
space, the vector bundle of rank `n - 1` whose fibre at a unit vector `v` is the orthogonal
complement of `v`; and the isomorphism that splits `p *ᵖ E` into this bundle and a trivial line.

## Main definitions

* `VectorBundle.frameAndSphereBundle.unitVectors n E`: the unit vectors in the total space.
* `VectorBundle.frameAndSphereBundle.projection n E`: their projection `p` to the base.
* `VectorBundle.frameAndSphereBundle.complement n E`: the orthogonal complements, as subspaces
  of the fibres of `p *ᵖ E`.
* `VectorBundle.frameAndSphereBundle n E`: the four pieces together.
-/

open Bundle

namespace VectorBundle

universe u w

/-- The points of the total space of `E` whose vector has norm `1`, topologised as a subspace:
the total space of the unit sphere bundle. -/
def frameAndSphereBundle.unitVectors {B : Type u} [TopologicalSpace B] (n : ℕ) (E : B → Type w)
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] :
    Set (TotalSpace (EuclideanSpace ℝ (Fin n)) E) :=
  {v | ‖v.2‖ = 1}

variable {B : Type u} [TopologicalSpace B] (n : ℕ) (E : B → Type w)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

namespace frameAndSphereBundle

/-- The projection `p` of the space of unit vectors to the base, which sends `⟨x, v⟩` to `x`. -/
def projection : C(unitVectors n E, B) :=
  ⟨fun v => v.1.proj,
    (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n)) E).comp continuous_subtype_val⟩

/-- At a unit vector `⟨x, v⟩` the subspace `vᗮ` of `E x`, the fibre there of the pullback of `E`
along the projection. -/
noncomputable def complement (v : unitVectors n E) :
    Submodule ℝ ((⇑(projection n E) *ᵖ E) v) :=
  orthogonalComplementAt (projection n E) (fun w => w.1.2) v

/-- A unit vector is not zero. -/
theorem snd_ne_zero (v : unitVectors n E) : v.1.2 ≠ 0 :=
  norm_ne_zero_iff.1 ((show ‖v.1.2‖ = 1 from v.2).trans_ne one_ne_zero)

end frameAndSphereBundle

open frameAndSphereBundle in
/-- The orthonormal frame bundle and the unit sphere bundle of a real vector bundle `E` of rank
`n` with inner product over a space `B`, with the bundle induced on the unit sphere bundle. The
value has four components, in this order:

* the principal `O(n)`-bundle `Bundle.orthonormalFrameBundle n E`: the pairs of a point `x` of
  `B` and an orthonormal frame of `E x`;
* the map `p : ⟨x, v⟩ ↦ x` from the unit vectors to `B`;
* the proof that the subspaces `vᗮ` of `E x` at the unit vectors `⟨x, v⟩` form a vector bundle
  of rank `n - 1` over the space of unit vectors, topologised as a subspace of `p *ᵖ E`;
* the isomorphism of vector bundles over the space of unit vectors from the sum of that bundle
  with the trivial line bundle to `p *ᵖ E`, `(w, t) ↦ w + t • v` at `⟨x, v⟩`.

See more: lurie-classification-tft-cobordism-hypothesis p.52
Convention: the rank n may be any natural number, the source taking n ≥ 2; for n = 0 there are
no unit vectors. Precomposition u ↦ u ∘ h of the isometry u from ℝⁿ that a frame gives is
written as a left action, in which a matrix g sends u to u ∘ g⁻¹. -/
noncomputable def frameAndSphereBundle :
    PrincipalBundleB.{0, u, max u w} (Matrix.orthogonalGroup (Fin n) ℝ) B ×
      C(unitVectors n E, B) ×
      PLift (IsVectorSubbundle ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin (n - 1)))
        (complement n E)) ×
      VectorBundleIso ℝ (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)
        (VectorSubbundle.Fiber (EuclideanSpace ℝ (Fin n)) (complement n E) ×ᵇ
          Trivial (unitVectors n E) ℝ)
        (EuclideanSpace ℝ (Fin n)) (⇑(projection n E) *ᵖ E) :=
  (Bundle.orthonormalFrameBundle n E, projection n E,
    ⟨Bundle.isVectorSubbundle_orthogonal (projection n E) (fun v => v.1.2)
      continuous_subtype_val (frameAndSphereBundle.snd_ne_zero n E)⟩,
    Bundle.orthogonalSplitting (projection n E) (fun v => v.1.2)
      continuous_subtype_val (frameAndSphereBundle.snd_ne_zero n E))

end VectorBundle

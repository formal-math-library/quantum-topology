import Canon.Topology.VectorBundle.IsomorphismClass
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Orientation

open Bundle Set
open scoped Manifold

namespace Bundle

section Orientation

variable {B : Type*} (F : Type*) (E : B → Type*) [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)]

/-- An *orientation of a real vector bundle* `p : E → B` with model fibre `F`, finite
dimensional: a choice, for every point `b`, of an orientation of the fibre `E b`, such that near
each point some local trivialization, linear on fibres, carries all these fibre orientations to
the orientation of one and the same ordered basis of `F`.

For `F = ℝⁿ` the basis may be taken to be the standard one, as a trivialization can be followed
by a linear automorphism of `ℝⁿ`. In rank `0` the only ordered basis is the empty one, so every
bundle has exactly one orientation; Mathlib's two orientations of a zero-dimensional space do
not give two.

See more: standard textbooks
Convention: an orientation of a fibre is Mathlib's ray of top alternating forms; only rays of ordered bases are allowed, so rank 0 has one orientation; an infinite-dimensional model fibre has none over a non-empty base. -/
structure VectorBundleOrientation where
  /-- The orientation of the fibre `E b`. -/
  orientation : ∀ b, Orientation ℝ (E b) (Fin (Module.finrank ℝ F))
  /-- Near `b₀`, a linear local trivialization carries every fibre orientation to the orientation
  of one ordered basis of `F`. -/
  exists_trivialization : ∀ b₀, ∃ (e : Trivialization F (π F E)) (_ : e.IsLinear ℝ),
    b₀ ∈ e.baseSet ∧ ∃ β : Module.Basis (Fin (Module.finrank ℝ F)) ℝ F,
      ∀ b (hb : b ∈ e.baseSet),
        Orientation.map _ (e.linearEquivAt ℝ b hb) (orientation b) = β.orientation

end Orientation

end Bundle

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- Auxiliary: a *`GL⁺(E)`-atlas of `TM`*, the presentation of orientability behind
`Manifold.IsOrientable`: local trivializations of the tangent bundle, linear on fibres and covering
`M`, any two of which differ over each common point by a linear automorphism of `E` of positive
determinant. It is the `GL⁺` form of a reduction of the structure group of `TM`, presented by an
atlas; no `O(m)`-structure (no metric) is assumed. The family is not required to be maximal, so
many atlases give one orientation (on `ℝ`, the global chart alone, and the global chart together
with its composite with `v ↦ 2 • v`, are distinct terms): a term witnesses orientability and is
not an orientation, which is `Manifold.TangentOrientation`. For a model `E` that is not
finite-dimensional `LinearMap.det` is `1`, so `det_pos` holds of every family of linear
trivializations; statements that need the usual meaning carry `[FiniteDimensional ℝ E]`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Freed, Bordism: old and new, (9.13); Michel–Weber, Michel Kervaire work on knots in higher
dimensions, arXiv:1409.0704 (auxiliary; the standard notion is Manifold.TangentOrientation).
Catalogue: ht-def-orientable-manifold. -/
structure OrientedTangentAtlas where
  /-- The charts of the `GL⁺(E)`-atlas. -/
  atlas : Set (Trivialization E (π E (TangentSpace I : M → Type _)))
  isLinear : ∀ e ∈ atlas, e.IsLinear ℝ
  exists_mem : ∀ x, ∃ e ∈ atlas, x ∈ e.baseSet
  /-- The coordinate changes lie in `GL⁺(E)`. -/
  det_pos : ∀ e (he : e ∈ atlas) e' (he' : e' ∈ atlas) x, x ∈ e.baseSet → x ∈ e'.baseSet →
    haveI := isLinear e he; haveI := isLinear e' he'
    0 < LinearMap.det ((e.coordChangeL ℝ e' x : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E)

/-- A (`C¹`) manifold `M` is *orientable* if the structure group of its tangent bundle reduces
from `GL(E)` to `GL⁺(E)`, i.e. it has an oriented tangent atlas.
The empty manifold is
orientable. Not claimed: the comparison with reductions from `O(m)` to `SO(m)` through a metric.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Freed, Bordism: Old and New, (9.13); Robbin–Salamon, Introduction to Differential Topology.
Catalogue: ht-def-orientable-manifold. -/
def IsOrientable : Prop := Nonempty (OrientedTangentAtlas I M)

/-- An *orientation of the tangent bundle* of `M`: an orientation of the real vector bundle `TM`.
A term is fixed by the orientations of the tangent spaces. An *oriented manifold* is a manifold
`M` together with `o : TangentOrientation I M`. -/
abbrev TangentOrientation : Type _ := VectorBundleOrientation E (TangentSpace I : M → Type _)

end Manifold

namespace Bundle

variable (B : Type*) [TopologicalSpace B] (n : ℕ)

/-- An *oriented `n`-dimensional real vector bundle* over `B`: a rank-`n` real vector bundle
together with an orientation of it.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Freed, Bordism: old and new, Definition 2.14; Bauer, Characteristic classes in topology,
geometry, and algebra.
Catalogue: ht-def-vect-n-b-isomorphism-classes-of-oriented-n-dimensional-real. -/
structure OrientedVectorBundleOfRank where
  /-- The underlying rank-`n` real vector bundle. -/
  toVectorBundleOfRank : VectorBundleOfRank ℝ B n
  /-- Its orientation. -/
  orientation : VectorBundleOrientation (EuclideanSpace ℝ (Fin n)) toVectorBundleOfRank.E

namespace OrientedVectorBundleOfRank

variable {B n}

/-- Two oriented rank-`n` bundles are *isomorphic* if some isomorphism of the underlying bundles
(a homeomorphism of total spaces over `B`, linear on fibres) carries the orientation of each fibre
of the first to that of the corresponding fibre of the second.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Freed, Bordism: old and new, Definition 2.14; Bauer, Characteristic classes in topology,
geometry, and algebra.
Catalogue: ht-def-vect-n-b-isomorphism-classes-of-oriented-n-dimensional-real. -/
def Isomorphic (ξ η : OrientedVectorBundleOfRank B n) : Prop :=
  ∃ h : ∀ b, ξ.toVectorBundleOfRank.E b ≃ₗ[ℝ] η.toVectorBundleOfRank.E b,
    Continuous (fun p : TotalSpace (EuclideanSpace ℝ (Fin n)) ξ.toVectorBundleOfRank.E =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.proj (h p.proj p.snd)) ∧
    Continuous (fun p : TotalSpace (EuclideanSpace ℝ (Fin n)) η.toVectorBundleOfRank.E =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.proj ((h p.proj).symm p.snd)) ∧
    ∀ b, Orientation.map _ (h b) (ξ.orientation.orientation b) = η.orientation.orientation b

variable (B n) in
/-- Orientation-preserving isomorphism of oriented rank-`n` bundles is an equivalence relation.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Freed, Bordism: old and new, Definition 2.14; Bauer, Characteristic classes in topology,
geometry, and algebra.
Catalogue: ht-def-vect-n-b-isomorphism-classes-of-oriented-n-dimensional-real. -/
def isoSetoid : Setoid (OrientedVectorBundleOfRank B n) where
  r := Isomorphic
  iseqv :=
    { refl := fun ξ => ⟨fun b => LinearEquiv.refl ℝ _, continuous_id, continuous_id,
        fun b => by simp only [Orientation.map_refl, Equiv.refl_apply]⟩
      symm := fun ⟨h, h₁, h₂, h₃⟩ =>
        ⟨fun b => (h b).symm, h₂, by simpa only [LinearEquiv.symm_symm] using h₁,
          fun b => by rw [← h₃ b, ← Orientation.map_symm, Equiv.symm_apply_apply]⟩
      trans := @fun ξ _ _ ⟨h, h₁, h₂, h₃⟩ ⟨k, k₁, k₂, k₃⟩ =>
        ⟨fun b => (h b).trans (k b), k₁.comp h₁, h₂.comp k₂, fun b => by
          rw [← k₃ b, ← h₃ b]
          generalize ξ.orientation.orientation b = x
          induction x using Module.Ray.ind with | h v hv => rfl⟩ }

end OrientedVectorBundleOfRank

/-- `Vect⁺ₙ(B)`: the oriented rank-`n` real vector bundles over `B` up to the isomorphisms that
preserve the orientations. -/
def OrientedVectOfRank : Type _ := Quotient (OrientedVectorBundleOfRank.isoSetoid B n)

variable {B n}

/-- The class `[ξ] ∈ Vect⁺ₙ(B)` of an oriented rank-`n` bundle.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Freed, Bordism: old and new, Definition 2.14; Bauer, Characteristic classes in topology,
geometry, and algebra.
Catalogue: ht-def-vect-n-b-isomorphism-classes-of-oriented-n-dimensional-real. -/
def OrientedVectOfRank.mk (ξ : OrientedVectorBundleOfRank B n) : OrientedVectOfRank B n :=
  Quotient.mk _ ξ

end Bundle

/-
Boundaries and gluings of compact piecewise-linear manifolds.
-/
import Canon.Lemmas.StatementNotions.PLManifold.Boundary
import Canon.Lemmas.TopManifold.Double
import Canon.StatementNotions.PLCompactManifold

/-!
# Boundaries and gluings of compact piecewise-linear manifolds

## Main definitions

* `PLBlob.Manifold.boundary X`: the boundary of a compact piecewise-linear manifold.
* `PLBlob.Manifold.IsBall X`, `PLBlob.Manifold.IsSum i j`: balls, disjoint unions.
* `PLBlob.Gluing X W`: the manifold `W` is `X` glued to itself along two copies of a manifold in
  the boundary.
* `PLBlob.GluingSequence X W`: gluing decompositions.
-/

open Set Topology

noncomputable section

namespace PLBlob

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {k : ℕ}

namespace Manifold

/-- The piecewise-linear homeomorphisms between two manifolds. -/
abbrev Homeo (X Y : Manifold k) : Type := PLHomeo X.carrier Y.carrier

section ofSet

variable [FiniteDimensional ℝ V] (P : Set V)

/-- Coordinates of a finite-dimensional space. -/
def coordinates (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := .ofFinrankEq (by simp)

/-- A subset of a finite-dimensional space in coordinates. -/
def coordinatesHomeo : PLHomeo P (coordinates V '' P) :=
  .ofAffine (coordinates V).toLinearMap.toAffineMap (coordinates V).symm.toLinearMap.toAffineMap
    (coordinates V).continuous (coordinates V).symm.continuous (mapsTo_image _ _)
    (by rintro _ ⟨x, hx, rfl⟩; simpa using hx) (by simp) (by simp)

/-- A subset of a finite-dimensional space that is compact and locally a cube, as a manifold. -/
def ofSet (hP : IsCompact P) (h : ∀ x ∈ P, IsLocallyCube k P x) : Manifold k where
  ambientDim := Module.finrank ℝ V
  carrier := coordinates V '' P
  isCompact := hP.image (coordinates V).continuous
  isLocallyCube := by
    rintro _ ⟨x, hx, rfl⟩
    exact IsLocallyCube.of_germ subset_rfl self_mem_nhdsWithin (coordinatesHomeo P).symm
      (mem_image_of_mem _ hx) subset_rfl self_mem_nhdsWithin (h _ (Subtype.coe_prop _))

/-- The manifold of a subset is homeomorphic to it. -/
def ofSetHomeo (hP : IsCompact P) (h : ∀ x ∈ P, IsLocallyCube k P x) :
    PLHomeo P (ofSet P hP h).carrier :=
  coordinatesHomeo P

end ofSet

/-- The **boundary** of a compact piecewise-linear `(k+1)`-manifold, a compact piecewise-linear
`k`-manifold.

See more: morrison-walker-blob-complex p.14 -/
def boundary (X : Manifold (k + 1)) : Manifold k where
  ambientDim := X.ambientDim
  carrier := boundarySet (k + 1) X.carrier
  isCompact := isCompact_boundarySet X.isCompact X.isLocallyCube
  isLocallyCube x hx :=
    isLocallyCube_boundarySet (X.isLocallyCube x (boundarySet_subset _ hx)) hx

theorem boundary_subset (X : Manifold (k + 1)) : X.boundary.carrier ⊆ X.carrier :=
  boundarySet_subset X.carrier

/-- The inclusion of the boundary. -/
def incl (X : Manifold (k + 1)) : X.boundary → X := inclusion X.boundary_subset

theorem isPL_incl (X : Manifold (k + 1)) : IsPL X.incl := isPL_inclusion X.boundary_subset

theorem incl_injective (X : Manifold (k + 1)) : Function.Injective X.incl :=
  inclusion_injective X.boundary_subset

theorem mem_range_incl_iff {X : Manifold (k + 1)} {x : X} :
    x ∈ range X.incl ↔ x ∈ TopManifold.boundary (k + 1) X := by
  rw [← mem_boundarySet_iff]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨(⟨x, h⟩ : boundarySet (k + 1) X.carrier), rfl⟩⟩

/-- Homeomorphisms preserve the boundary. -/
theorem mem_boundary_iff {X Y : Manifold (k + 1)} (e : X.Homeo Y) (x : X) :
    x.1 ∈ X.boundary.carrier ↔ (e x).1 ∈ Y.boundary.carrier :=
  mem_boundarySet_iff_of_germ subset_rfl subset_rfl e.toHomeomorph x self_mem_nhdsWithin
    self_mem_nhdsWithin

/-- The homeomorphism of boundaries induced by a homeomorphism. -/
def Homeo.boundary {X Y : Manifold (k + 1)} (e : X.Homeo Y) : X.boundary.Homeo Y.boundary :=
  e.restrict X.boundary_subset Y.boundary_subset (mem_boundary_iff e)

@[simp] theorem incl_boundary {X Y : Manifold (k + 1)} (e : X.Homeo Y) (x : X.boundary) :
    Y.incl (e.boundary x) = e (X.incl x) := rfl

/-- A manifold is a **ball** if it is homeomorphic to the cube.

See more: morrison-walker-blob-complex p.18 ; morrison-walker-blob-complex p.50 -/
def IsBall (X : Manifold k) : Prop := Nonempty (PLHomeo X.carrier (cube k))

/-- The manifold `Z` is the **disjoint union** of `X` and `Y`, embedded by `i` and `j`. -/
structure IsSum {X Y Z : Manifold k} (i : X → Z) (j : Y → Z) : Prop where
  isPL_left : IsPL i
  isPL_right : IsPL j
  injective_left : Function.Injective i
  injective_right : Function.Injective j
  isCompl_range : IsCompl (range i) (range j)

/-- The boundary points of a manifold; a manifold of dimension `0` has none. -/
def rim : ∀ {k : ℕ} (X : Manifold k), Set X
  | 0, _ => ∅
  | _ + 1, X => range X.incl

end Manifold

/-- A **gluing**: `W` is obtained from `X` by gluing two disjoint copies of a manifold `seam` in
the boundary of `X` to each other.

See more: morrison-walker-blob-complex p.22 -/
structure Gluing (X W : Manifold (k + 1)) where
  /-- The manifold along which is glued. -/
  seam : Manifold k
  /-- The first copy. -/
  fst : seam → X.boundary
  /-- The second copy. -/
  snd : seam → X.boundary
  isPL_fst : IsPL fst
  isPL_snd : IsPL snd
  fst_injective : Function.Injective fst
  snd_injective : Function.Injective snd
  disjoint_range : Disjoint (range fst) (range snd)
  /-- The identification map. -/
  proj : X → W
  isPL_proj : IsPL proj
  proj_surjective : Function.Surjective proj
  proj_eq_iff : ∀ x y, proj x = proj y ↔ x = y ∨ ∃ p,
    (x = X.incl (fst p) ∧ y = X.incl (snd p)) ∨ (x = X.incl (snd p) ∧ y = X.incl (fst p))

/-- A **gluing decomposition** of `W` starting at `X`: a sequence of gluings from `X` to a
manifold homeomorphic to `W`.  In dimension `0`, where nothing can be glued, it is a
homeomorphism.

See more: morrison-walker-blob-complex p.22 -/
inductive GluingSequence : ∀ {k : ℕ}, Manifold k → Manifold k → Type
  | homeo {k : ℕ} {X W : Manifold k} (e : X.Homeo W) : GluingSequence X W
  | glue {k : ℕ} {X Z W : Manifold (k + 1)} (g : Gluing X Z) (h : GluingSequence Z W) :
      GluingSequence X W

namespace GluingSequence

/-- The composite map of a gluing decomposition. -/
def proj : ∀ {k : ℕ} {X W : Manifold k}, GluingSequence X W → X → W
  | _, _, _, .homeo e => e
  | _, _, _, .glue g h => h.proj ∘ g.proj

theorem isPL_proj : ∀ {k : ℕ} {X W : Manifold k} (h : GluingSequence X W), IsPL h.proj
  | _, _, _, .homeo e => e.isPL
  | _, _, _, .glue g h => h.isPL_proj.comp g.isPL_proj

theorem proj_surjective : ∀ {k : ℕ} {X W : Manifold k} (h : GluingSequence X W),
    Function.Surjective h.proj
  | _, _, _, .homeo e => EquivLike.surjective e
  | _, _, _, .glue g h => h.proj_surjective.comp g.proj_surjective

end GluingSequence

end PLBlob

end

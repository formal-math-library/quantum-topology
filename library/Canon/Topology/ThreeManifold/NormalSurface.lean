import Canon.Topology.ThreeManifold.NormalCoordinates.Index
import Mathlib.Geometry.Convex.Cone.Face.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic

namespace HakenCone

variable {V : Type*} [DecidableEq V]

/-- The disk type `d` (a splitting of the vertices of a tetrahedron into two sides) meets the
face with vertex set `F` in an arc that cuts off the corner `w` of `F` (an edge of the face
meeting the two sides of `F` at `w`): one side of `d` meets `F` exactly in `w`.
See more: Hass, Lagarias, Pippenger, The computational complexity of knot and link problems,
§5, p. 11 of the pdf (matching conditions).

Catalogue: qt-def-normal-surface-vector-and-matching-equations. -/
def CutsCorner (d : Sym2 (Finset V)) (F : Finset V) (w : V) : Prop :=
  Sym2.lift ⟨fun A B => A ∩ F = {w} ∨ B ∩ F = {w}, fun _ _ => propext or_comm⟩ d

/-- Cutting off a corner is decidable.
See more: Hass, Lagarias, Pippenger, The computational complexity of knot and link problems,
§5, p. 11 of the pdf (matching conditions).

Catalogue: qt-def-normal-surface-vector-and-matching-equations. -/
instance instDecidableCutsCorner (d : Sym2 (Finset V)) (F : Finset V) (w : V) :
    Decidable (CutsCorner d F w) := by
  unfold CutsCorner
  exact Quot.recOnSubsingleton d fun p =>
    inferInstanceAs (Decidable (p.1 ∩ F = {w} ∨ p.2 ∩ F = {w}))

/-- The index set of the normal coordinates of a triangulation with tetrahedra `𝒯`: a
tetrahedron together with one of its disk types (`7t` of them for `t` members of four vertices
each; members of other sizes are not excluded). The print
fixes an ordering of the tetrahedra and of the disk types to write vectors in `ℤ^{7t}`; here the
index type stands in for that ordering, and no ordering is chosen.
See more: Hass, Lagarias, Pippenger, The computational complexity of knot and link problems,
§5, p. 11 of the pdf, display (2).
Catalogue: qt-def-normal-surface-vector-and-matching-equations. -/
abbrev NormalIndex (𝒯 : Finset (Finset V)) : Type _ :=
  Σ T : 𝒯, PLManifold.DiskType (T : Finset V)

/-- For a simplicial complex `K` whose tetrahedra are exactly the members of `𝒯`, the index set
`NormalIndex 𝒯` is the standing index set `K.NormalCoordinateIndex`: an equivalence that keeps
the tetrahedron and the disk type.
See more: Hass, Lagarias, Pippenger, The computational complexity of knot and link problems,
§5, p. 11 of the pdf, display (2).

Catalogue: qt-def-normal-surface-vector-and-matching-equations. -/
theorem normalIndex_equiv {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) (𝒯 : Finset (Finset E))
    (h : ∀ σ, σ ∈ 𝒯 ↔ σ ∈ K.faces ∧ σ.card = 4) :
    ∃ e : NormalIndex 𝒯 ≃ K.NormalCoordinateIndex,
      ∀ i, (e i).1.1 = i.1.1 ∧ (e i).2.1 = i.2.1 :=
  ⟨Equiv.sigmaCongrLeft (β := fun σ : K.Tetrahedron => PLManifold.DiskType σ.1)
    (Equiv.subtypeEquivRight h), fun _ => ⟨rfl, rfl⟩⟩

variable (𝒯 : Finset (Finset V)) {R : Type*} [AddCommMonoid R]

/-- The number of edges, in the face `F`, cutting off its corner `w`, that the disks of the
tetrahedron `T` produce when their numbers are given by `v`.
See more: Hass, Lagarias, Pippenger, The computational complexity of knot and link problems,
§5, p. 11 of the pdf (matching conditions).

Catalogue: qt-def-normal-surface-vector-and-matching-equations. -/
def arcCount (v : NormalIndex 𝒯 → R) (T : 𝒯) (F : Finset V) (w : V) : R :=
  ∑ p ∈ Finset.univ.filter (fun p : PLManifold.DiskType (T : Finset V) => CutsCorner p.1 F w),
    v ⟨T, p⟩

/-- The *matching conditions*: whenever two tetrahedra `T₁`, `T₂` have a common face `F`, for
each corner `w` of `F` the number of edges in `F` cutting off `w` that come from the disk types
of `T₁` equals the number coming from `T₂`.
See more: Hass, Lagarias, Pippenger, The computational complexity of knot and link problems,
§5, p. 11 of the pdf, condition (ii).
Catalogue: qt-def-normal-surface-vector-and-matching-equations. -/
def IsMatching (v : NormalIndex 𝒯 → R) : Prop :=
  ∀ T₁ T₂ : 𝒯, ∀ F ∈ (T₁ : Finset V).powerset, F ⊆ T₂ → F.card = 3 → ∀ w ∈ F,
    arcCount 𝒯 v T₁ F w = arcCount 𝒯 v T₂ F w

/-- The *quadrilateral conditions*: in each tetrahedron at most one type of quadrilateral occurs
(has a nonzero coordinate).
See more: Hass, Lagarias, Pippenger, The computational complexity of knot and link problems,
§5, p. 12 of the pdf, condition (iii).
Catalogue: qt-def-normal-surface-vector-and-matching-equations. -/
def SatisfiesQuadConditions (v : NormalIndex 𝒯 → R) : Prop :=
  ∀ T : 𝒯, ∀ p q : PLManifold.DiskType (T : Finset V), p.IsQuadrilateral → q.IsQuadrilateral →
    v ⟨T, p⟩ ≠ 0 → v ⟨T, q⟩ ≠ 0 → p = q

/-- The number of arcs is additive in the normal coordinates.
See more: Hass, Lagarias, Pippenger, The computational complexity of knot and link problems,
§5, p. 11 of the pdf (matching conditions).

Catalogue: qt-def-normal-surface-vector-and-matching-equations. -/
theorem arcCount_add (v w : NormalIndex 𝒯 → R) (T : 𝒯) (F : Finset V)
    (x : V) : arcCount 𝒯 (v + w) T F x = arcCount 𝒯 v T F x + arcCount 𝒯 w T F x := by
  simp only [arcCount, Pi.add_apply, Finset.sum_add_distrib]

/-- The number of arcs commutes with scalars.
See more: Hass, Lagarias, Pippenger, The computational complexity of knot and link problems,
§5, p. 11 of the pdf (matching conditions).

Catalogue: qt-def-normal-surface-vector-and-matching-equations. -/
theorem arcCount_smul {S : Type*} [Monoid S] [DistribMulAction S R] (c : S)
    (v : NormalIndex 𝒯 → R) (T : 𝒯) (F : Finset V) (x : V) :
    arcCount 𝒯 (c • v) T F x = c • arcCount 𝒯 v T F x := by
  simp only [arcCount, Pi.smul_apply, Finset.smul_sum]

/-- The number of arcs commutes with an additive map of the coefficients.
See more: Hass, Lagarias, Pippenger, The computational complexity of knot and link problems,
§5, p. 11 of the pdf (matching conditions).

Catalogue: qt-def-normal-surface-vector-and-matching-equations. -/
theorem arcCount_map {S : Type*} [AddCommMonoid S] (f : R →+ S) (v : NormalIndex 𝒯 → R)
    (T : 𝒯) (F : Finset V) (x : V) :
    arcCount 𝒯 (fun i => f (v i)) T F x = f (arcCount 𝒯 v T F x) := by
  simp only [arcCount, map_sum]

/-- The matching conditions are carried along an additive map of the coefficients.
See more: Hass, Lagarias, Pippenger, The computational complexity of knot and link problems,
§5, p. 11 of the pdf, condition (ii).

Catalogue: qt-def-normal-surface-vector-and-matching-equations. -/
theorem IsMatching.map {S : Type*} [AddCommMonoid S] (f : R →+ S) {v : NormalIndex 𝒯 → R}
    (h : IsMatching 𝒯 v) : IsMatching 𝒯 (fun i => f (v i)) := by
  intro T₁ T₂ F hF hF₂ hc w hw
  rw [arcCount_map, arcCount_map, h T₁ T₂ F hF hF₂ hc w hw]

/-- The *Haken normal cone* `C_M ⊆ ℝ^{7t}`: the polyhedral cone cut out by the nonnegativity
conditions `vᵢ ≥ 0` and the matching conditions.
See more: Hass, Lagarias, Pippenger, The computational complexity of knot and link problems,
§5, p. 12 of the pdf; conditions (i), (ii) on p. 11; displays (7), (8) on p. 15.
Catalogue: qt-def-haken-normal-cone. -/
def hakenNormalCone : PointedCone ℝ (NormalIndex 𝒯 → ℝ) where
  carrier := {v | (∀ i, 0 ≤ v i) ∧ IsMatching 𝒯 v}
  add_mem' {v w} hv hw := by
    refine ⟨fun i => add_nonneg (hv.1 i) (hw.1 i), ?_⟩
    intro T₁ T₂ F hF hF₂ hc x hx
    rw [arcCount_add, arcCount_add, hv.2 T₁ T₂ F hF hF₂ hc x hx, hw.2 T₁ T₂ F hF hF₂ hc x hx]
  zero_mem' := by
    refine ⟨fun _ => le_rfl, ?_⟩
    intro T₁ T₂ F _ _ _ x _
    simp only [arcCount, Pi.zero_apply, Finset.sum_const_zero]
  smul_mem' c v hv := by
    refine ⟨fun i => ?_, ?_⟩
    · change 0 ≤ (c : ℝ) * v i
      exact mul_nonneg c.2 (hv.1 i)
    · intro T₁ T₂ F hF hF₂ hc x hx
      rw [arcCount_smul, arcCount_smul, hv.2 T₁ T₂ F hF hF₂ hc x hx]

/-- Two normal coordinates are *incompatible* when their elementary disc types necessarily
intersect. In a tetrahedron this is rendered by the printed example: two disc types of one
tetrahedron are incompatible when both are quadrilaterals (squares) and they differ. That no
other pair of disc types of a tetrahedron necessarily intersects is not printed in the passage;
elementary discs themselves are not used here.
See more: Lackenby, A polynomial upper bound on Reidemeister moves, §5.2, p. 24 of the pdf;
Hass, Lagarias, Pippenger, The computational complexity of knot and link problems, §5, p. 12.
Catalogue: qt-def-normal-surface-vector-and-matching-equations. -/
def Incompatible (i j : NormalIndex 𝒯) : Prop :=
  i.1 = j.1 ∧ i.2.IsQuadrilateral ∧ j.2.IsQuadrilateral ∧ i ≠ j

/-- Incompatibility of two normal coordinates is decidable.
See more: Lackenby, A polynomial upper bound on Reidemeister moves, §5.2, p. 24 of the pdf.

Catalogue: qt-def-normal-surface-vector-and-matching-equations. -/
instance instDecidableIncompatible (i j : NormalIndex 𝒯) : Decidable (Incompatible 𝒯 i j) := by
  unfold Incompatible; infer_instance

/-- The quadrilateral conditions are the *compatibility conditions*: for each pair of
incompatible disc types, the coordinate of at least one of them is zero.
See more: Lackenby, A polynomial upper bound on Reidemeister moves, §5.2, p. 24 of the pdf.

Catalogue: qt-def-normal-surface-vector-and-matching-equations. -/
theorem satisfiesQuadConditions_iff (v : NormalIndex 𝒯 → R) :
    SatisfiesQuadConditions 𝒯 v ↔ ∀ i j, Incompatible 𝒯 i j → v i = 0 ∨ v j = 0 := by
  constructor
  · rintro h ⟨T, p⟩ ⟨T', q⟩ ⟨hT, hp, hq, hne⟩
    change T = T' at hT
    subst hT
    by_contra hc
    rw [not_or] at hc
    exact hne (by rw [h T p q hp hq hc.1 hc.2])
  · intro h T p q hp hq hvp hvq
    by_contra hpq
    have hne : (⟨T, p⟩ : NormalIndex 𝒯) ≠ ⟨T, q⟩ :=
      fun e => hpq (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
    rcases h ⟨T, p⟩ ⟨T, q⟩ ⟨rfl, hp, hq, hne⟩ with e | e
    · exact hvp e
    · exact hvq e

/-- The *normal surface solution space* `𝒩`: the vectors of `ℝ^k` (`k = 7t`) with nonnegative
real coordinates that lie in the Haken normal cone and satisfy the quadrilateral conditions. For
one tetrahedron it is not a cone: it is not closed under addition (a sum of two squares of
different types).
See more: Lackenby, A polynomial upper bound on Reidemeister moves, §5.2, p. 24 of the pdf.
Catalogue: qt-def-normal-surface-vector-and-matching-equations. -/
def normalSolutionSpace : Set (NormalIndex 𝒯 → ℝ) :=
  {v | v ∈ hakenNormalCone 𝒯 ∧ SatisfiesQuadConditions 𝒯 v}

/-- A set `Z` of coordinates *covers the incompatible pairs* when, whenever two disc types are
incompatible, at least one of their coordinates lies in `Z`: the property asked of `Z` in the
definition of `𝒩_Z`.
See more: Lackenby, A polynomial upper bound on Reidemeister moves, §5.2, p. 24 of the pdf.
Catalogue: qt-def-normal-surface-vector-and-matching-equations. -/
def CoversIncompatible (Z : Finset (NormalIndex 𝒯)) : Prop :=
  ∀ i j, Incompatible 𝒯 i j → i ∈ Z ∨ j ∈ Z

/-- Covering the incompatible pairs is decidable.
See more: Lackenby, A polynomial upper bound on Reidemeister moves, §5.2, p. 24 of the pdf.

Catalogue: qt-def-normal-surface-vector-and-matching-equations. -/
instance instDecidableCoversIncompatible (Z : Finset (NormalIndex 𝒯)) :
    Decidable (CoversIncompatible 𝒯 Z) :=
  @Fintype.decidableForallFintype (NormalIndex 𝒯) _ (fun i =>
    @Fintype.decidableForallFintype (NormalIndex 𝒯) _ (fun j =>
      @instDecidableForall _ _ (instDecidableIncompatible 𝒯 i j) (instDecidableOr)) _) _

/-- The cone `𝒩_Z`: the vectors with real nonnegative entries that satisfy the matching
equations and whose coordinates in `Z` are zero. The print takes `Z` covering the incompatible
pairs (`CoversIncompatible`); the set is read here for every `Z`, the property being asked where
it is used. For `Z = ∅` it is the Haken normal cone.
See more: Lackenby, A polynomial upper bound on Reidemeister moves, §5.2, pp. 24–25 of the pdf.
Catalogue: qt-def-normal-surface-vector-and-matching-equations. -/
def solutionCone (Z : Finset (NormalIndex 𝒯)) : PointedCone ℝ (NormalIndex 𝒯 → ℝ) where
  carrier := {v | v ∈ hakenNormalCone 𝒯 ∧ ∀ i ∈ Z, v i = 0}
  add_mem' {v w} hv hw := by
    refine ⟨(hakenNormalCone 𝒯).add_mem hv.1 hw.1, fun i hi => ?_⟩
    change v i + w i = 0
    rw [hv.2 i hi, hw.2 i hi, add_zero]
  zero_mem' := ⟨(hakenNormalCone 𝒯).zero_mem, fun _ _ => rfl⟩
  smul_mem' c v hv := by
    refine ⟨Submodule.smul_mem (hakenNormalCone 𝒯) c hv.1, fun i hi => ?_⟩
    change (c : ℝ) * v i = 0
    rw [hv.2 i hi, mul_zero]

/-- Membership in `𝒩_Z`, unfolded.
See more: Lackenby, A polynomial upper bound on Reidemeister moves, §5.2, p. 24 of the pdf.

Catalogue: qt-def-normal-surface-vector-and-matching-equations. -/
theorem mem_solutionCone (Z : Finset (NormalIndex 𝒯)) (v : NormalIndex 𝒯 → ℝ) :
    v ∈ solutionCone 𝒯 Z ↔ v ∈ hakenNormalCone 𝒯 ∧ ∀ i ∈ Z, v i = 0 :=
  Iff.rfl

/-- The polytope `P_Z`: the intersection of `𝒩_Z` with the hyperplane `x₁ + ⋯ + x_k = 1`. That
it is compact, and that `𝒩_Z` is a cone on it, are printed claims, not clauses of this set.
See more: Lackenby, A polynomial upper bound on Reidemeister moves, §5.2, p. 25 of the pdf.
Catalogue: qt-def-normal-surface-vector-and-matching-equations. -/
def solutionPolytope (Z : Finset (NormalIndex 𝒯)) : Set (NormalIndex 𝒯 → ℝ) :=
  {v | v ∈ solutionCone 𝒯 Z ∧ ∑ i, v i = 1}

/-- An *extremal ray* of a cone `C`: a one-dimensional face, the ray `ℝ≥0 w` spanned by a
nonzero vector `w` that is a face of `C`.
See more: Hass, Lagarias, Pippenger, The computational complexity of knot and link problems,
§5, p. 14 of the pdf; §6, p. 15 (where the term "extreme ray" is used).

Catalogue: qt-def-vertex-solution-of-the-haken-normal-cone. -/
def IsExtremalRay {M : Type*} [AddCommGroup M] [Module ℝ M] (C R : PointedCone ℝ M) : Prop :=
  (∃ w : M, w ≠ 0 ∧ R = PointedCone.hull ℝ {w}) ∧ R.IsFaceOf C

/-- A *vertex solution* of the Haken normal cone: the normal coordinates `v ∈ ℤ^{7t}` of a
vertex surface, that is an admissible vector lying on an extremal ray of `C_M`. Admissibility is
rendered by the conditions (i)–(iii) (nonnegativity and matching, implied by lying in the cone,
and the quadrilateral conditions), which characterise normal coordinates by Haken's Hauptsatz.
The source does not say whether the empty surface counts: here `0` is a vertex solution exactly
when `C_M` has an extremal ray. The quadrilateral clause is not implied by the ray clause: on
three tetrahedra around an edge, six quadrilaterals span an extremal ray and break it.
See more: Hass, Lagarias, Pippenger, The computational complexity of knot and link problems,
§5, p. 14 of the pdf; admissibility on pp. 11–12 and Theorem 5.1.
Catalogue: qt-def-vertex-solution-of-the-haken-normal-cone. -/
def IsVertexSolution (v : NormalIndex 𝒯 → ℤ) : Prop :=
  SatisfiesQuadConditions 𝒯 v ∧
    ∃ R, IsExtremalRay (hakenNormalCone 𝒯) R ∧ (fun i => (v i : ℝ)) ∈ R

/-- A *minimal vertex solution* of a cone `C ⊆ ℝ^ι`: the smallest nonzero integral point on an
extreme ray of `C`: `v ≠ 0` lies on an extremal ray `R`, and every nonzero integral point of `R`
is `c • v` with `c ≥ 1`. The source states it for pointed homogeneous rational cones; the
definition is read on any cone.
See more: Hass, Lagarias, Pippenger, The computational complexity of knot and link problems,
§6, pp. 15–16 of the pdf.
Catalogue: qt-def-vertex-solution-of-the-haken-normal-cone. -/
def IsMinimalVertexSolution {ι : Type*} (C : PointedCone ℝ (ι → ℝ)) (v : ι → ℤ) : Prop :=
  v ≠ 0 ∧ ∃ R, IsExtremalRay C R ∧ (fun i => (v i : ℝ)) ∈ R ∧
    ∀ u : ι → ℤ, u ≠ 0 → (fun i => (u i : ℝ)) ∈ R →
      ∃ c : ℝ, 1 ≤ c ∧ (fun i => (u i : ℝ)) = c • fun i => (v i : ℝ)

/-- A *fundamental vertex solution* of the Haken normal cone: a minimal vertex solution of
`C_M`, as the source defines it. The quadrilateral conditions are not part of it.
See more: Hass, Lagarias, Pippenger, The computational complexity of knot and link problems,
§6, p. 16 of the pdf.
Catalogue: qt-def-vertex-solution-of-the-haken-normal-cone. -/
def IsFundamentalVertexSolution (v : NormalIndex 𝒯 → ℤ) : Prop :=
  IsMinimalVertexSolution (hakenNormalCone 𝒯) v

end HakenCone

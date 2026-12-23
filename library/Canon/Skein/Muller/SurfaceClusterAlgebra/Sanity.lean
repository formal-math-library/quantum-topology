/-
Tests for the quantum cluster algebra of a marked surface.
-/
import Canon.Lemmas.Cluster.TorusUnits
import Canon.Skein.Muller.Cluster.Sanity
import Canon.Skein.Muller.SurfaceClusterAlgebra

/-!
# Tests for the quantum cluster algebra of a marked surface

`Skein.MullerSkein.IsQuantumClusterAlgebra o v T φ A B` says that `A` and `B` are the quantum
cluster algebra and the quantum upper cluster algebra of the seed of the triangulation `T`.
That a triangulation has a seed, in a skew field of fractions of the skein algebra, is a theorem
of Muller; so the tests say what the pair is as soon as there is a seed.

* Link: the notion unfolds to the seed of a triangulation of the theorem library and to the two
  algebras of a quantum seed; any seed of the triangulation computes the pair, and the pair is
  unique.
* Properties: the quantum cluster algebra lies in the quantum upper cluster algebra; it holds
  the classes of all the edges and the inverses of the classes of the boundary edges; the
  inverse of the class of an interior edge is not in the quantum upper cluster algebra, whose
  elements are Laurent polynomials in the classes of the edges.
* Independence of the triangulation: two triangulations with mutation equivalent seeds have the
  same pair; so has the flip of a triangulation, when the class of the new edge is the new
  cluster variable.
* Examples: on the disc with three marked points both algebras are the based quantum torus of
  the three chords; on the disc with four marked points the two algebras agree, the inverse of
  the class of an arc lies in them exactly for the four boundary arcs, and the two diameters
  give the same pair.
* Non-examples: the reversed orientation, the empty surface, the half-plane with two marked
  points, a second pair.
-/

namespace Skein.SurfaceClusterAlgebraSanity

open scoped Manifold ContDiff

open Skein.MullerSkein Skein.MullerClusterSanity

/-! ### The pair of a seed -/

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
  {R : Type*} [CommRing R] {K : Type*} [DivisionRing K] [Algebra R K]
  {o : Manifold.Orientation (𝓡∂ 2) S} {v : Rˣ} {U : TopologicalSpace.Opens S}
  {T : Surface.IdealTriangulation U F E}
  {φ : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2) →ₐ[R] K} {ex : Finset E}
  {Sd : Cluster.QuantumSeed v K ex} {A B : Subalgebra R K}

/-- The link with the theorem library: the pair is made of the quantum cluster algebra and the
quantum upper cluster algebra, in the sense of `Cluster.QuantumSeed`, of a quantum seed that is
the seed of the triangulation in the sense of `Skein.MullerSkein.IsTriangulationSeed`.  The
clause on the skew field of fractions follows from the seed, so it adds no condition. -/
theorem isQuantumClusterAlgebra_iff :
    IsQuantumClusterAlgebra o v T φ A B ↔
      ∃ (ex : Finset E) (Sd : Cluster.QuantumSeed v K ex),
        IsTriangulationSeed o v T φ Sd ∧ A = Sd.clusterAlgebra ∧ B = Sd.upperClusterAlgebra :=
  ⟨fun h => h.2, fun ⟨ex, Sd, hS, hA, hB⟩ => ⟨hS.2.1, ex, Sd, hS, hA, hB⟩⟩

/-- The two algebras of the seed of a triangulation are the pair of the marked surface. -/
theorem isQuantumClusterAlgebra_of_isTriangulationSeed (h : IsTriangulationSeed o v T φ Sd) :
    IsQuantumClusterAlgebra o v T φ Sd.clusterAlgebra Sd.upperClusterAlgebra :=
  ⟨h.2.1, ex, Sd, h, rfl, rfl⟩

/-- Two seeds of one triangulation have the same exchangeable indices. -/
theorem ex_eq_of_isTriangulationSeed {ex' : Finset E} {Sd' : Cluster.QuantumSeed v K ex'}
    (h : IsTriangulationSeed o v T φ Sd) (h' : IsTriangulationSeed o v T φ Sd') : ex = ex' :=
  Finset.ext fun e => by
    rw [← not_iff_not, not_mem_ex_iff_isBoundaryEdge h e, not_mem_ex_iff_isBoundaryEdge h' e]

/-- The seed that the definition takes is no choice: whichever seed of the triangulation is
given, the pair is made of its quantum cluster algebra and its quantum upper cluster
algebra. -/
theorem isQuantumClusterAlgebra_iff_of_isTriangulationSeed
    (h : IsTriangulationSeed o v T φ Sd) :
    IsQuantumClusterAlgebra o v T φ A B ↔
      A = Sd.clusterAlgebra ∧ B = Sd.upperClusterAlgebra := by
  refine ⟨?_, ?_⟩
  · rintro ⟨-, ex', Sd', h', rfl, rfl⟩
    obtain rfl := ex_eq_of_isTriangulationSeed h h'
    obtain rfl := eq_of_isTriangulationSeed h h'
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact isQuantumClusterAlgebra_of_isTriangulationSeed h

/-- The quantum cluster algebra and the quantum upper cluster algebra of a triangulated marked
surface are unique: once `A` and `B` are the pair, another pair of subalgebras is the pair
exactly when it is equal to it. -/
theorem isQuantumClusterAlgebra_iff_eq {A' B' : Subalgebra R K}
    (h : IsQuantumClusterAlgebra o v T φ A B) :
    IsQuantumClusterAlgebra o v T φ A' B' ↔ A' = A ∧ B' = B := by
  obtain ⟨-, ex, Sd, hS, rfl, rfl⟩ := h
  exact isQuantumClusterAlgebra_iff_of_isTriangulationSeed hS

/-- The first standing assumption: the marked surface is triangulated by `T`. -/
theorem isTriangulation_of_isQuantumClusterAlgebra (h : IsQuantumClusterAlgebra o v T φ A B) :
    IsTriangulation o T := by
  obtain ⟨-, ex, Sd, hS, -, -⟩ := h
  exact hS.1

/-- The second standing assumption: the two algebras are subalgebras of a skew field of
fractions of the skein algebra of the marked surface. -/
theorem isSkewFieldOfFractions_of_isQuantumClusterAlgebra
    (h : IsQuantumClusterAlgebra o v T φ A B) : IsSkewFieldOfFractions φ.toRingHom :=
  h.1

/-- The quantum Laurent phenomenon: the quantum cluster algebra of a marked surface lies in its
quantum upper cluster algebra. -/
theorem le_of_isQuantumClusterAlgebra (h : IsQuantumClusterAlgebra o v T φ A B) : A ≤ B := by
  obtain ⟨-, ex, Sd, -, rfl, rfl⟩ := h
  exact Sd.clusterAlgebra_le_upperClusterAlgebra

/-- The classes of the edges of the triangulation, the cluster variables of its seed, lie in the
quantum cluster algebra. -/
theorem apply_mem_of_isEdgeClass (h : IsQuantumClusterAlgebra o v T φ A B) {e : E}
    {x : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2)} (hx : IsEdgeClass o v T e x) : φ x ∈ A := by
  obtain ⟨-, ex, Sd, hS, rfl, rfl⟩ := h
  rw [← M_single_eq_of_isEdgeClass hS hx]
  refine Sd.M_mem_clusterAlgebra fun l _ => ?_
  by_cases hl : l = e
  · subst hl
    simp
  · simp [hl]

/-- The boundary arcs are frozen, and the frozen variables are invertible: the inverse of the
class of a boundary edge lies in the quantum cluster algebra. -/
theorem inv_apply_mem_of_isBoundaryEdge (h : IsQuantumClusterAlgebra o v T φ A B) {e : E}
    (he : T.IsBoundaryEdge e) {x : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2)}
    (hx : IsEdgeClass o v T e x) : (φ x)⁻¹ ∈ A := by
  obtain ⟨-, ex, Sd, hS, rfl, rfl⟩ := h
  rw [← M_single_eq_of_isEdgeClass hS hx, ← Sd.M_neg]
  refine Sd.M_mem_clusterAlgebra fun l hl => ?_
  have hne : l ≠ e := fun hle => (not_mem_ex_iff_isBoundaryEdge hS e).2 he (hle ▸ hl)
  simp [hne]

/-- The interior edges are exchangeable, and an exchangeable variable is not invertible: the
inverse of the class of an edge that is not a boundary edge is not in the quantum upper cluster
algebra, so it is not in the quantum cluster algebra either. -/
theorem inv_apply_notMem_of_not_isBoundaryEdge (h : IsQuantumClusterAlgebra o v T φ A B)
    {e : E} (he : ¬ T.IsBoundaryEdge e) {x : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2)}
    (hx : IsEdgeClass o v T e x) : (φ x)⁻¹ ∉ B := by
  obtain ⟨-, ex, Sd, hS, rfl, rfl⟩ := h
  have hk : e ∈ ex := by
    by_contra hk
    exact he ((not_mem_ex_iff_isBoundaryEdge hS e).1 hk)
  rw [← M_single_eq_of_isEdgeClass hS hx]
  intro hmem
  exact Cluster.QuantumSeed.inv_M_single_not_mem_torus_of_isMutation
    (Sd.isMutation_mutate ⟨e, hk⟩)
    ((Sd.mem_upperClusterAlgebra_iff_isMutation.1 hmem).2 ⟨e, hk⟩ _
      (Sd.isMutation_mutate ⟨e, hk⟩))

/-- The elements of the quantum upper cluster algebra are Laurent polynomials in the classes of
the edges: it lies in the based quantum torus of the seed of the triangulation. -/
theorem le_torus_of_isQuantumClusterAlgebra (h : IsTriangulationSeed o v T φ Sd)
    (hq : IsQuantumClusterAlgebra o v T φ A B) : B ≤ Sd.torus := by
  obtain ⟨-, rfl⟩ := (isQuantumClusterAlgebra_iff_of_isTriangulationSeed h).1 hq
  rw [Sd.upperClusterAlgebra_eq_inf_mutate]
  exact inf_le_left

/-- When every edge of the triangulation is a boundary edge, as for a single triangle, there is
nothing to mutate, and both algebras are the based quantum torus of the seed: the Laurent
polynomials in the classes of the edges. -/
theorem eq_torus_of_forall_isBoundaryEdge (h : IsTriangulationSeed o v T φ Sd)
    (hq : IsQuantumClusterAlgebra o v T φ A B) (hb : ∀ e, T.IsBoundaryEdge e) :
    A = Sd.torus ∧ B = Sd.torus := by
  obtain ⟨rfl, rfl⟩ := (isQuantumClusterAlgebra_iff_of_isTriangulationSeed h).1 hq
  have : IsEmpty ex := ⟨fun j => (not_mem_ex_iff_isBoundaryEdge h j).2 (hb j) j.2⟩
  have hU : Sd.upperClusterAlgebra = Sd.torus := by
    rw [Sd.upperClusterAlgebra_eq_inf_mutate, iInf_of_empty, inf_top_eq]
  exact ⟨(Sd.clusterAlgebra_eq_upperClusterAlgebra_of_isolated fun l => isEmptyElim l).trans hU,
    hU⟩

/-- The two algebras are the same whichever triangulation is used, for two triangulations whose
seeds are mutation equivalent: they have the same quantum cluster algebra and the same quantum
upper cluster algebra. -/
theorem isQuantumClusterAlgebra_iff_of_mutationEquiv {T' : Surface.IdealTriangulation U F E}
    {Sd' : Cluster.QuantumSeed v K ex} (h : IsTriangulationSeed o v T φ Sd)
    (h' : IsTriangulationSeed o v T' φ Sd') (hm : Sd.MutationEquiv Sd') :
    IsQuantumClusterAlgebra o v T φ A B ↔ IsQuantumClusterAlgebra o v T' φ A B := by
  rw [isQuantumClusterAlgebra_iff_of_isTriangulationSeed h,
    isQuantumClusterAlgebra_iff_of_isTriangulationSeed h', hm.clusterAlgebra_eq,
    hm.upperClusterAlgebra_eq]

end

/-! ### The flip of a triangulation -/

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} [Fintype F] [DecidableEq F] [Fintype E]
  [DecidableEq E] {R : Type*} [CommRing R] {K : Type*} [DivisionRing K] [Algebra R K]
  {o : Manifold.Orientation (𝓡∂ 2) S} {v : Rˣ} {U : TopologicalSpace.Opens S}
  {T T' : Surface.IdealTriangulation U F E}
  {φ : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2) →ₐ[R] K} {ex : Finset E}
  {Sd Sd' : Cluster.QuantumSeed v K ex} {A B : Subalgebra R K} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- The two algebras do not change under a flip.  Let the triangulation `T'` be obtained from
the triangulation `T` by flipping the edge `e₀`, let every edge `e` of `T'` have exactly one
class `x' e`, which for the edges other than `e₀` is also a class of `e` as an edge of `T`, and
let the class `x' e₀` of the new edge be the new cluster variable of the mutation at `e₀` of
the seed of `T`, as the skein relation at the crossing of the two diagonals gives it.  Then the
two triangulations have the same quantum cluster algebra and the same quantum upper cluster
algebra. -/
theorem isQuantumClusterAlgebra_iff_of_isDiagonalExchange (h : IsTriangulationSeed o v T φ Sd)
    (hT' : IsTriangulation o T') (hex : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) {e₀ : E}
    (he₀ : T.side f₁ k₁ = e₀) (hk : e₀ ∈ ex) (hmut : Sd.IsMutation ⟨e₀, hk⟩ Sd')
    {x' : E → MullerSkein o ((U : Set S)ᶜ) R (v ^ 2)}
    (hx' : ∀ e y, IsEdgeClass o v T' e y ↔ y = x' e)
    (hkeep : ∀ e, e ≠ e₀ → IsEdgeClass o v T e (x' e))
    (hM : Sd'.M (Pi.single e₀ 1) = φ (x' e₀)) :
    IsQuantumClusterAlgebra o v T φ A B ↔ IsQuantumClusterAlgebra o v T' φ A B :=
  isQuantumClusterAlgebra_iff_of_mutationEquiv h
    (isTriangulationSeed_flip_of_isMutation h hT' hex he₀ hk hmut hx' hkeep hM)
    (Relation.EqvGen.rel _ _ (Or.inl ⟨_, hmut⟩))

end

/-! ### Existence, from the embedding in a quantum torus -/

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
  {R : Type*} [CommRing R] {o : Manifold.Orientation (𝓡∂ 2) S} {v : Rˣ}
  {U : TopologicalSpace.Opens S} {T : Surface.IdealTriangulation U F E}

/-- Existence of the pair, from the embedding of the skein algebra in a quantum torus.  Let `T`
be a triangulation of a marked surface, over a commutative domain, with orientation matrix `Λ`,
and let `ψ` make the skew field of fractions of the quantum torus of `Λ` a skew field of
fractions of the skein algebra, every class of an edge going to the generator of that edge, as
in Muller's Theorem 6.14.  Then the marked surface has a quantum cluster algebra and a quantum
upper cluster algebra in that skew field, and the first holds the generators of the quantum
torus. -/
theorem exists_isQuantumClusterAlgebra_of_torus [IsDomain R] (hT : IsTriangulation o T)
    {Λ : Matrix E E ℤ} (hΛ : Λ = T.orientationMatrix)
    (ψ : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2) →ₐ[R]
      Skein.QuantumTorus.FractionField R v (Cluster.TorusModel.form Λ))
    (hψ : IsSkewFieldOfFractions ψ.toRingHom)
    (hgen : ∀ e x, IsEdgeClass o v T e x →
      ψ x = Cluster.TorusModel.monomial v Λ (Pi.single e 1)) :
    ∃ A B : Subalgebra R (Skein.QuantumTorus.FractionField R v (Cluster.TorusModel.form Λ)),
      IsQuantumClusterAlgebra o v T ψ A B ∧
        ∀ e, Cluster.TorusModel.monomial v Λ (Pi.single e 1) ∈ A := by
  obtain ⟨ex, Sd, hS, -⟩ := exists_isTriangulationSeed_of_torus hT hΛ ψ hψ hgen
  have hq := isQuantumClusterAlgebra_of_isTriangulationSeed hS
  refine ⟨_, _, hq, fun e => ?_⟩
  obtain ⟨x, hx⟩ := exists_isEdgeClass_of_isTriangulation v hT e
  rw [← hgen e x hx]
  exact apply_mem_of_isEdgeClass hq hx

end

/-! ### The reversed orientation and the empty surface -/

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
  {R : Type*} [CommRing R] {K : Type*} [DivisionRing K] [Algebra R K]
  {o : Manifold.Orientation (𝓡∂ 2) S} {v : Rˣ} {U : TopologicalSpace.Opens S}
  {T : Surface.IdealTriangulation U F E}
  {φ : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2) →ₐ[R] K} {A B : Subalgebra R K}

/-- A non-example: the pair is tied to the orientation of the surface.  A triangulation that
gives a quantum cluster algebra gives none for the marked surface with the reversed
orientation, in any skew field of fractions of the skein algebra of the reversed surface: its
triangles are negatively oriented there. -/
theorem not_isQuantumClusterAlgebra_neg (h : IsQuantumClusterAlgebra o v T φ A B)
    {K' : Type*} [DivisionRing K'] [Algebra R K']
    (φ' : MullerSkein (-o) ((U : Set S)ᶜ) R (v ^ 2) →ₐ[R] K') (A' B' : Subalgebra R K') :
    ¬ IsQuantumClusterAlgebra (-o) v T φ' A' B' := by
  obtain ⟨-, ex, Sd, hS, -, -⟩ := h
  rintro ⟨-, ex', Sd', hS', -, -⟩
  exact not_isTriangulationSeed_neg hS φ' Sd' hS'

end

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [IsEmpty S] {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
  {k : Type*} [Field k] (o : Manifold.Orientation (𝓡∂ 2) S) (v : kˣ)
  {U : TopologicalSpace.Opens S} (T : Surface.IdealTriangulation U F E)

/-- A non-example: the empty surface.  Over a field its skein algebra is the field itself, which
is its own skew field of fractions and has quantum seeds; but there is nothing to triangulate,
and no pair of subalgebras is the quantum cluster algebra and the quantum upper cluster algebra
of the empty surface. -/
theorem exists_isSkewFieldOfFractions_not_isQuantumClusterAlgebra_of_isEmpty :
    ∃ φ : MullerSkein o ((U : Set S)ᶜ) k (v ^ 2) →ₐ[k] k,
      IsSkewFieldOfFractions φ.toRingHom ∧
        ∀ A B : Subalgebra k k, ¬ IsQuantumClusterAlgebra o v T φ A B := by
  obtain ⟨φ, hφ⟩ := exists_isSkewFieldOfFractions_of_isEmpty o ((U : Set S)ᶜ) k (v ^ 2)
  exact ⟨φ, hφ, fun A B h =>
    not_isTriangulation_of_isEmpty o T (isTriangulation_of_isQuantumClusterAlgebra h)⟩

end

/-! ### The half-plane with two marked points -/

section

open Skein.MarkedHalfPlane

variable {R : Type*} [CommRing R] {K : Type*} [DivisionRing K] [Algebra R K] (v : Rˣ)
  (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2))
  (φ : MullerSkein o ((opens : Set (EuclideanHalfSpace 2))ᶜ) R (v ^ 2) →ₐ[R] K)

/-- A non-example: the triangle that fills the half-plane with two marked points gives no
quantum cluster algebra: two of its edges run to infinity and are no arcs of the marked
surface. -/
theorem not_isQuantumClusterAlgebra_halfPlane (A B : Subalgebra R K) :
    ¬ IsQuantumClusterAlgebra o v triangulation φ A B :=
  fun h => not_isTriangulation_halfPlane o (isTriangulation_of_isQuantumClusterAlgebra h)

end

/-! ### The disc with three marked points -/

section

open Manifold Surface.MarkedDisc Skein.MarkedDisc

variable {R : Type*} [CommRing R] {K : Type*} [DivisionRing K] [Algebra R K] (v : Rˣ)
  (φ : MullerSkein (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2) →ₐ[R] K)
  {A B : Subalgebra R K}

/-- The disc with three marked points, cut into one triangle, with no hypothesis on the classes
of the edges.  The pair is made twice of the based quantum torus of a seed without exchangeable
index, in a skew field of fractions of the skein algebra, that has the matrices of the triangle
and the images of the classes of the three chords as its cluster variables: both algebras are
the algebra of the Laurent polynomials in the classes of the three chords. -/
theorem isQuantumClusterAlgebra_disc_iff :
    IsQuantumClusterAlgebra (ClosedBall.orientation 2) v triangulation φ A B ↔
      IsSkewFieldOfFractions φ.toRingHom ∧
        ∃ Sd : Cluster.QuantumSeed v K (∅ : Finset (Fin 3)),
          IsTriangulationSeed.IsSeedOf Sd triangulation (fun k =>
            φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2)
              (arcTangleOpens k))) ∧ A = Sd.torus ∧ B = Sd.torus := by
  constructor
  · rintro ⟨hφ, ex, Sd, hS, hA, hB⟩
    obtain rfl := ex_eq_empty_of_isTriangulationSeed_disc v φ hS
    exact ⟨hφ, Sd, ((isTriangulationSeed_disc_iff v φ Sd).1 hS).2,
      eq_torus_of_forall_isBoundaryEdge hS ⟨hφ, _, Sd, hS, hA, hB⟩ disc_isBoundaryEdge⟩
  · rintro ⟨hφ, Sd, hs, hA, hB⟩
    have hS := (isTriangulationSeed_disc_iff v φ Sd).2 ⟨hφ, hs⟩
    have hq := isQuantumClusterAlgebra_of_isTriangulationSeed hS
    obtain ⟨h1, h2⟩ := eq_torus_of_forall_isBoundaryEdge hS hq disc_isBoundaryEdge
    rw [h1, h2] at hq
    rw [hA, hB]
    exact hq

/-- On the disc with three marked points the quantum cluster algebra is equal to the quantum
upper cluster algebra. -/
theorem eq_of_isQuantumClusterAlgebra_disc
    (h : IsQuantumClusterAlgebra (ClosedBall.orientation 2) v triangulation φ A B) : A = B := by
  obtain ⟨-, Sd, -, rfl, rfl⟩ := (isQuantumClusterAlgebra_disc_iff v φ).1 h
  rfl

/-- On the disc with three marked points the classes of the three chords, all boundary arcs, are
invertible in the quantum cluster algebra. -/
theorem inv_arc_mem_of_isQuantumClusterAlgebra_disc
    (h : IsQuantumClusterAlgebra (ClosedBall.orientation 2) v triangulation φ A B) (k : Fin 3) :
    (φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2)
      (arcTangleOpens k)))⁻¹ ∈ A :=
  inv_apply_mem_of_isBoundaryEdge h (disc_isBoundaryEdge k)
    (MullerSkeinSanity.isEdgeClass_arc v k)

end

/-! ### The disc with four marked points -/

section

open Manifold Surface.MarkedSquare

variable {R : Type*} [CommRing R] {K : Type*} [DivisionRing K] [Algebra R K] (v : Rˣ)
  (φ : MullerSkein (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2) →ₐ[R] K)
  {A B : Subalgebra R K}

/-- Muller's theorem on the disc with four marked points cut by a diameter: the quantum cluster
algebra is equal to the quantum upper cluster algebra.  The diameter is the only exchangeable
index. -/
theorem eq_of_isQuantumClusterAlgebra_square
    (h : IsQuantumClusterAlgebra (ClosedBall.orientation 2) v triangulation φ A B) : A = B := by
  obtain ⟨-, ex, Sd, hS, rfl, rfl⟩ := h
  obtain ⟨rfl, -⟩ := ex_B_of_isTriangulationSeed_square v φ hS
  refine Sd.clusterAlgebra_eq_upperClusterAlgebra_of_isolated fun l j => ?_
  have h1 := Sd.principal_skew l j
  have h2 : l = j :=
    Subtype.ext ((Finset.mem_singleton.1 l.2).trans (Finset.mem_singleton.1 j.2).symm)
  rw [h2] at h1 ⊢
  omega

/-- The values on the disc with four marked points: the inverse of the class of one of the five
arcs lies in the quantum cluster algebra exactly when the arc is one of the four boundary arcs.
The class of the diameter is an exchangeable variable, with no inverse in the quantum upper
cluster algebra. -/
theorem inv_arc_mem_iff_of_isQuantumClusterAlgebra_square
    (h : IsQuantumClusterAlgebra (ClosedBall.orientation 2) v triangulation φ A B) (e : Fin 5) :
    (φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2)
      (Skein.MarkedSquare.arcTangleOpens e)))⁻¹ ∈ A ↔ e ≠ 0 := by
  constructor
  · intro hmem he
    exact inv_apply_notMem_of_not_isBoundaryEdge h
      (fun hb => (square_isBoundaryEdge_iff e).1 hb he)
      (MullerSkeinSanity.isEdgeClass_square v e) (le_of_isQuantumClusterAlgebra h hmem)
  · intro he
    exact inv_apply_mem_of_isBoundaryEdge h ((square_isBoundaryEdge_iff e).2 he)
      (MullerSkeinSanity.isEdgeClass_square v e)

/-- The two diameters of the disc with four marked points give the same pair, with no hypothesis
on the classes of the edges.  Let the first triangulation have a seed, and let the class of the
curve next to the other diameter be the new cluster variable of the mutation of that seed at the
diameter.  Then the quantum cluster algebra and the quantum upper cluster algebra computed from
the second triangulation are those computed from the first. -/
theorem isQuantumClusterAlgebra_square_iff_squareFlip {ex : Finset (Fin 5)}
    {Sd Sd' : Cluster.QuantumSeed v K ex}
    (h : IsTriangulationSeed (ClosedBall.orientation 2) v triangulation φ Sd)
    (hk : (0 : Fin 5) ∈ ex) (hmut : Sd.IsMutation ⟨0, hk⟩ Sd')
    (hM : Sd'.M (Pi.single 0 1) = φ (mk (ClosedBall.orientation 2)
      ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2) (Skein.MarkedSquare.flipArcTangleOpens 0))) :
    IsQuantumClusterAlgebra (ClosedBall.orientation 2) v triangulation φ A B ↔
      IsQuantumClusterAlgebra (ClosedBall.orientation 2) v flipTriangulation φ A B :=
  isQuantumClusterAlgebra_iff_of_mutationEquiv h
    ((isTriangulationSeed_squareFlip_iff v φ h hk hmut).2 hM)
    (Relation.EqvGen.rel _ _ (Or.inl ⟨_, hmut⟩))

end

end Skein.SurfaceClusterAlgebraSanity

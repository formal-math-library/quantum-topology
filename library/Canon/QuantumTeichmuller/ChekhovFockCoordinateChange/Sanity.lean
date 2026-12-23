/-
Tests for the Chekhov–Fock coordinate change isomorphism.
-/
import Canon.QuantumTeichmuller.ChekhovFockCoordinateChange
import Canon.QuantumTeichmuller.ClusterSeed.Sanity
import Canon.Lemmas.QuantumTeichmuller.ScaledCoordinateChange

/-!
# Tests for `FareySet.IdealTriangulation.IsChekhovFockCoordinateChange`

Throughout `Y i` is the generator `T.innerFractionGen κ i hi` of an inner edge and
`σ = T.adjacency`.

* The theorem of Chekhov–Fock, Kashaev and Liu: for every pair of triangulations exactly one
  isomorphism is the coordinate change (`existsUnique_isChekhovFockCoordinateChange`).
* Condition (1): the coordinate change from a triangulation to itself is the identity and no
  other automorphism is (`isChekhovFockCoordinateChange_refl_iff`), the coordinate changes
  compose (`isChekhovFockCoordinateChange_trans`) and the inverse of one is the coordinate change
  back (`isChekhovFockCoordinateChange_symm`).
* Condition (2): on a re-indexing the generators are matched (`apply_innerFractionGen_reindex`).
* Condition (3), a diagonal exchange in the edge `i`: `Y i` goes to `(Y i)⁻¹`
  (`apply_innerFractionGen_of_isFlip`), the generator of an edge off the square is matched
  (`apply_innerFractionGen_of_not_side`), a side `h` with `σ i h = -1` gets the factor
  `1 + κ Y i` (`apply_innerFractionGen_of_adjacency_eq_neg_one`) and one with `σ i h = 1` the
  inverse of `1 + κ (Y i)⁻¹` (`apply_innerFractionGen_of_adjacency_eq_one`).
* Surfaces without boundary: every edge of a triangulation is an inner edge exactly when no
  two distinct cusps are next to each other, that is, when the surface has no boundary arc
  (`forall_isInnerEdge_iff`).  The fraction algebras then have a generator for every edge, and
  conditions (2) and (3) hold for all the edges
  (`exists_forall_apply_innerFractionGen_reindex`,
  `exists_forall_apply_innerFractionGen_of_isFlip`).
* Examples: a diagonal exchange of the hexagon, where the four sides of the square are distinct
  edges and both factors occur (`exists_hexagon_apply_innerFractionGen`), and the diagonal
  exchange of the torus with one puncture, where the three edges of both triangulations are
  inner edges, opposite sides of the square coincide and the factors are doubled
  (`exists_puncturedTorus_apply_innerFractionGen`).
* What fails: an isomorphism that matches the generators of the exchanged edge
  (`not_isChekhovFockCoordinateChange_of_apply_eq`), the automorphism that inverts the generators
  (`exists_not_isChekhovFockCoordinateChange`), and the members of a family that obeys
  conditions (1) and (2) only (`exists_not_isChekhovFockCoordinateChange_of_isFlip`).
* The link with the families: a family is a family of coordinate changes exactly when each of
  its members is the coordinate change (`isCoordinateChange_iff_forall`).
-/

namespace FareySet

namespace ChekhovFockCoordinateChangeSanity

open IdealTriangulation

variable {X : Type*} [TopologicalSpace X] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → X} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
  [IsDomain R] {κ : Rˣ} {T T' T'' : IdealTriangulation G p cusp ι}
  {φ : T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ} {i h : ι}

/-! ### Existence, uniqueness and condition (1) -/

/-- **The theorem of Chekhov–Fock, Kashaev and Liu.**  For two ideal triangulations of a
surface, exactly one isomorphism between their fraction algebras is the coordinate change. -/
theorem existsUnique_isChekhovFockCoordinateChange (κ : Rˣ)
    (T T' : IdealTriangulation G p cusp ι) :
    ∃! φ : T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ,
      IsChekhovFockCoordinateChange κ T T' φ := by
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange G p cusp ι R κ
  refine ⟨Θ T T', ⟨Θ, hΘ, rfl⟩, ?_⟩
  rintro φ ⟨Θ', hΘ', rfl⟩
  rw [hΘ'.unique hΘ]

/-- The coordinate change from a triangulation to itself is the identity, and nothing else. -/
theorem isChekhovFockCoordinateChange_refl_iff
    (φ : T.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ) :
    IsChekhovFockCoordinateChange κ T T φ ↔ φ = AlgEquiv.refl := by
  constructor
  · rintro ⟨Θ, hΘ, rfl⟩
    ext x
    exact hΘ.1 T x
  · rintro rfl
    obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange G p cusp ι R κ
    refine ⟨Θ, hΘ, ?_⟩
    ext x
    exact hΘ.1 T x

/-- Condition (1): `Φ_{T T''} = Φ_{T T'} ∘ Φ_{T' T''}`. -/
theorem isChekhovFockCoordinateChange_trans
    {ψ : T''.InnerFractionAlgebra R κ ≃ₐ[R] T'.InnerFractionAlgebra R κ}
    (hφ : IsChekhovFockCoordinateChange κ T T' φ)
    (hψ : IsChekhovFockCoordinateChange κ T' T'' ψ) :
    IsChekhovFockCoordinateChange κ T T'' (ψ.trans φ) := by
  obtain ⟨Θ, hΘ, rfl⟩ := hφ
  obtain ⟨Θ', hΘ', rfl⟩ := hψ
  rw [hΘ'.unique hΘ]
  refine ⟨Θ, hΘ, ?_⟩
  ext x
  exact hΘ.2.1 T T' T'' x

/-- The inverse of the coordinate change from `T'` to `T` is the coordinate change from `T` to
`T'`. -/
theorem isChekhovFockCoordinateChange_symm (hφ : IsChekhovFockCoordinateChange κ T T' φ) :
    IsChekhovFockCoordinateChange κ T' T φ.symm := by
  obtain ⟨Θ, hΘ, rfl⟩ := hφ
  exact ⟨Θ, hΘ, (hΘ.symm_eq T T').symm⟩

/-! ### Condition (2): re-indexings -/

/-- Condition (2): if `T'` is `T` re-indexed by the permutation `α`, so that the edge `i` of
`T'` is the edge `α i` of `T`, the coordinate change sends the generator `Y i` of `T'` to the
generator `Y (α i)` of `T`. -/
theorem apply_innerFractionGen_reindex (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι)
    {φ : (T.reindex α).InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ}
    (hφ : IsChekhovFockCoordinateChange κ T (T.reindex α) φ) (i : ι)
    (hi : T.IsInnerEdge (α i)) (hi' : (T.reindex α).IsInnerEdge i) :
    φ ((T.reindex α).innerFractionGen κ i hi') = T.innerFractionGen κ (α i) hi := by
  obtain ⟨Θ, hΘ, rfl⟩ := hφ
  exact hΘ.2.2.1 T α i hi hi'

/-! ### Condition (3): diagonal exchanges -/

/-- Condition (3), the exchanged edge: if `T'` is the diagonal exchange of `T` in the edge `i`,
the coordinate change sends the generator of the new diagonal to the inverse of the generator of
the old one. -/
theorem apply_innerFractionGen_of_isFlip (hφ : IsChekhovFockCoordinateChange κ T T' φ)
    (hf : T.IsFlip T' i) (hi : T.IsInnerEdge i) (hi' : T'.IsInnerEdge i) :
    φ (T'.innerFractionGen κ i hi') = (T.innerFractionGen κ i hi)⁻¹ := by
  obtain ⟨Θ, hΘ, rfl⟩ := hφ
  exact (hΘ.2.2.2 T T' i hi hi' hf).1

/-- Condition (3), off the square: the coordinate change of the diagonal exchange in the edge
`i`, inside the square `v₁ v₂ v₃ v₄` with diagonal `v₂ v₄`, matches the generators of an edge
`h` that is not a side of the square. -/
theorem apply_innerFractionGen_of_not_side {v₁ v₂ v₃ v₄ : C}
    (hφ : IsChekhovFockCoordinateChange κ T T' φ) (hf : T.IsFlip T' i)
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hl : T.label s(v₂, v₄) = some i)
    (hi : T.IsInnerEdge i) (hi' : T'.IsInnerEdge i) (hh : T.IsInnerEdge h)
    (hh' : T'.IsInnerEdge h) (hne : h ≠ i) (n1 : T.label s(v₁, v₂) ≠ some h)
    (n2 : T.label s(v₂, v₃) ≠ some h) (n3 : T.label s(v₃, v₄) ≠ some h)
    (n4 : T.label s(v₄, v₁) ≠ some h) :
    φ (T'.innerFractionGen κ h hh') = T.innerFractionGen κ h hh := by
  obtain ⟨Θ, hΘ, rfl⟩ := hφ
  exact ClusterSeedSanity.apply_innerFractionGen_of_not_side hΘ hf hq hl hi hi' hh hh' hne n1 n2
    n3 n4

/-- Condition (3), a side with `σ i h = -1`: the coordinate change of the diagonal exchange in
the edge `i` sends `Y h` to `(1 + κ Y i) Y h`. -/
theorem apply_innerFractionGen_of_adjacency_eq_neg_one
    (hφ : IsChekhovFockCoordinateChange κ T T' φ) (hf : T.IsFlip T' i) (hi : T.IsInnerEdge i)
    (hi' : T'.IsInnerEdge i) (hh : T.IsInnerEdge h) (hh' : T'.IsInnerEdge h) (hne : h ≠ i)
    (hσ : T.adjacency i h = -1) :
    φ (T'.innerFractionGen κ h hh') =
      (1 + (κ : R) • T.innerFractionGen κ i hi) * T.innerFractionGen κ h hh := by
  obtain ⟨Θ, hΘ, rfl⟩ := hφ
  refine ClusterSeedSanity.apply_innerFractionGen_of_adjacency_eq_one hΘ hf hi hi' hh hh' hne ?_
  rw [T.adjacency_antisymm h i, hσ, neg_neg]

/-- Condition (3), a side with `σ i h = 1`: the coordinate change of the diagonal exchange in
the edge `i` sends `Y h` to `(1 + κ (Y i)⁻¹)⁻¹ Y h`. -/
theorem apply_innerFractionGen_of_adjacency_eq_one
    (hφ : IsChekhovFockCoordinateChange κ T T' φ) (hf : T.IsFlip T' i) (hi : T.IsInnerEdge i)
    (hi' : T'.IsInnerEdge i) (hh : T.IsInnerEdge h) (hh' : T'.IsInnerEdge h) (hne : h ≠ i)
    (hσ : T.adjacency i h = 1) :
    φ (T'.innerFractionGen κ h hh') =
      (1 + (κ : R) • (T.innerFractionGen κ i hi)⁻¹)⁻¹ * T.innerFractionGen κ h hh := by
  obtain ⟨Θ, hΘ, rfl⟩ := hφ
  refine ClusterSeedSanity.apply_innerFractionGen_of_adjacency_eq_neg_one hΘ hf hi hi' hh hh' hne
    ?_
  rw [T.adjacency_antisymm h i, hσ]

/-! ### Surfaces without boundary -/

omit [Fintype ι] [DecidableEq ι] in
/-- On a surface without boundary, and only there, every edge is an inner edge.  A boundary arc
joins two distinct cusps that are next to each other on the circle: no cusp lies strictly
between the first and the second.  Every edge of the triangulation `T` is an inner edge exactly
when there is no such pair of cusps.  The fraction algebras of the coordinate change then have
a generator for every edge of the triangulation, as on the punctured surfaces of Chekhov and
Fock. -/
theorem forall_isInnerEdge_iff (T : IdealTriangulation G p cusp ι) :
    (∀ i : ι, T.IsInnerEdge i) ↔ ∀ a b : C, a ≠ b → ∃ c : C, sbtw a c b := by
  constructor
  · intro hT a b hab
    by_cases he : T.IsEdge s(a, b)
    · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp he
      exact hT i a b hi
    · obtain ⟨u, -, -, hu, -⟩ := T.exists_isEdge_crosses hab he
      exact ⟨u, hu⟩
  · exact fun hC i a b hab => hC a b (T.isEdge_of_label_eq_some hab).ne

/-- Condition (2) on a surface without boundary, where between two distinct cusps there is
always a third: every edge of `T` and of its re-indexing by `α` is an inner edge, and the
coordinate change sends the generator `Y i` of the re-indexed triangulation to the generator
`Y (α i)` of `T`, for every edge `i`. -/
theorem exists_forall_apply_innerFractionGen_reindex
    (hC : ∀ a b : C, a ≠ b → ∃ c : C, sbtw a c b) (T : IdealTriangulation G p cusp ι)
    (α : Equiv.Perm ι)
    {φ : (T.reindex α).InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ}
    (hφ : IsChekhovFockCoordinateChange κ T (T.reindex α) φ) :
    ∃ (hT : ∀ h, T.IsInnerEdge h) (hT' : ∀ h, (T.reindex α).IsInnerEdge h),
      ∀ i, φ ((T.reindex α).innerFractionGen κ i (hT' i)) =
        T.innerFractionGen κ (α i) (hT (α i)) := by
  have hT := (forall_isInnerEdge_iff T).2 hC
  have hT' := (forall_isInnerEdge_iff (T.reindex α)).2 hC
  exact ⟨hT, hT', fun i => apply_innerFractionGen_reindex T α hφ i (hT (α i)) (hT' i)⟩

/-- Condition (3) on a surface without boundary, where between two distinct cusps there is
always a third: every edge of `T` and of its diagonal exchange `T'` in the edge `i` is an inner
edge, and the coordinate change sends `Y i` to `(Y i)⁻¹` and, for every other edge `h`, sends
`Y h` to `(1 + κ Y i) Y h` if `σ i h = -1` and to `(1 + κ (Y i)⁻¹)⁻¹ Y h` if `σ i h = 1`. -/
theorem exists_forall_apply_innerFractionGen_of_isFlip
    (hC : ∀ a b : C, a ≠ b → ∃ c : C, sbtw a c b)
    (hφ : IsChekhovFockCoordinateChange κ T T' φ) (hf : T.IsFlip T' i) :
    ∃ (hT : ∀ h, T.IsInnerEdge h) (hT' : ∀ h, T'.IsInnerEdge h),
      φ (T'.innerFractionGen κ i (hT' i)) = (T.innerFractionGen κ i (hT i))⁻¹ ∧
      ∀ h, h ≠ i →
        (T.adjacency i h = -1 → φ (T'.innerFractionGen κ h (hT' h)) =
          (1 + (κ : R) • T.innerFractionGen κ i (hT i)) * T.innerFractionGen κ h (hT h)) ∧
        (T.adjacency i h = 1 → φ (T'.innerFractionGen κ h (hT' h)) =
          (1 + (κ : R) • (T.innerFractionGen κ i (hT i))⁻¹)⁻¹ *
            T.innerFractionGen κ h (hT h)) := by
  have hT := (forall_isInnerEdge_iff T).2 hC
  have hT' := (forall_isInnerEdge_iff T').2 hC
  exact ⟨hT, hT', apply_innerFractionGen_of_isFlip hφ hf (hT i) (hT' i), fun h hne =>
    ⟨apply_innerFractionGen_of_adjacency_eq_neg_one hφ hf (hT i) (hT' i) (hT h) (hT' h) hne,
      apply_innerFractionGen_of_adjacency_eq_one hφ hf (hT i) (hT' i) (hT h) (hT' h) hne⟩⟩

/-! ### Examples -/

/-- Example.  The hexagon cut by three diagonals, with the diagonal exchange in the middle
diagonal `7`: the four sides of its square are distinct edges, two of them the inner edges `6`
and `8`, with `σ 7 6 = -1` and `σ 7 8 = 1`.  The coordinate change sends `Y 6` to
`(1 + κ Y 7) Y 6` and `Y 8` to `(1 + κ (Y 7)⁻¹)⁻¹ Y 8`. -/
theorem exists_hexagon_apply_innerFractionGen :
    ∃ (T T' : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 6))) (Fin 6) (Fin 9))
      (h6 : T.IsInnerEdge 6) (h7 : T.IsInnerEdge 7) (h8 : T.IsInnerEdge 8)
      (h6' : T'.IsInnerEdge 6) (h8' : T'.IsInnerEdge 8),
      T.IsFlip T' 7 ∧ T.adjacency 7 6 = -1 ∧ T.adjacency 7 8 = 1 ∧
      ∀ (R : Type) [CommRing R] [IsDomain R] (κ : Rˣ)
        (φ : T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ),
        IsChekhovFockCoordinateChange κ T T' φ →
          φ (T'.innerFractionGen κ 6 h6') =
            (1 + (κ : R) • T.innerFractionGen κ 7 h7) * T.innerFractionGen κ 6 h6 ∧
          φ (T'.innerFractionGen κ 8 h8') =
            (1 + (κ : R) • (T.innerFractionGen κ 7 h7)⁻¹)⁻¹ * T.innerFractionGen κ 8 h8 := by
  obtain ⟨T, T', h6, h7, h8, h6', h8', hf, a1, a2, hall⟩ :=
    ClusterSeedSanity.exists_isFlip_apply_innerFractionGen_of_adjacency_eq_one_neg_one
  refine ⟨T, T', h6, h7, h8, h6', h8', hf, ?_, ?_, ?_⟩
  · rw [T.adjacency_antisymm 7 6, a1]
  · rw [T.adjacency_antisymm 7 8, a2, neg_neg]
  · rintro R _ _ κ φ ⟨Θ, hΘ, rfl⟩
    exact hall R κ Θ hΘ

open Modular in
/-- Example.  The torus with one puncture, a punctured surface without boundary cut into two
triangles by three edges.  Its cusps are the rational numbers and the point at infinity, and
between two of them there is a third, so that the three edges are inner edges, before and
after a diagonal exchange.  It has a diagonal exchange in the edge `1`, whose square has its
opposite sides equal.  The coordinate change inverts `Y 1`, multiplies `Y 2` by the two factors
`1 + κ Y 1` and `1 + κ ^ 3 Y 1`, and multiplies `Y 0` by the inverse of the two factors
`1 + κ (Y 1)⁻¹` and `1 + κ ^ 3 (Y 1)⁻¹`. -/
theorem exists_puncturedTorus_apply_innerFractionGen (κ : Rˣ) :
    ∃ (T' : ModelTriangulation torusGroup Cusp (Fin 3))
      (φ : T'.InnerFractionAlgebra R κ ≃ₐ[R] puncturedTorus.InnerFractionAlgebra R κ),
      puncturedTorus.IsFlip T' 1 ∧ IsChekhovFockCoordinateChange κ puncturedTorus T' φ ∧
      ∃ (h0 : puncturedTorus.IsInnerEdge 0) (h1 : puncturedTorus.IsInnerEdge 1)
        (h2 : puncturedTorus.IsInnerEdge 2) (h0' : T'.IsInnerEdge 0) (h1' : T'.IsInnerEdge 1)
        (h2' : T'.IsInnerEdge 2),
        φ (T'.innerFractionGen κ 1 h1') = (puncturedTorus.innerFractionGen κ 1 h1)⁻¹ ∧
        φ (T'.innerFractionGen κ 2 h2') =
          (1 + (κ : R) • puncturedTorus.innerFractionGen κ 1 h1) *
            (1 + (κ : R) ^ 3 • puncturedTorus.innerFractionGen κ 1 h1) *
              puncturedTorus.innerFractionGen κ 2 h2 ∧
        φ (T'.innerFractionGen κ 0 h0') =
          ((1 + (κ : R) • (puncturedTorus.innerFractionGen κ 1 h1)⁻¹) *
            (1 + (κ : R) ^ 3 • (puncturedTorus.innerFractionGen κ 1 h1)⁻¹))⁻¹ *
              puncturedTorus.innerFractionGen κ 0 h0 := by
  obtain ⟨T', hf, -⟩ := exists_isFlip_puncturedTorus
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange torusGroup
    (modelProj torusGroup Cusp (Fin 3)) (modelCusp torusGroup Cusp (Fin 3)) (Fin 3) R κ
  have hin : ∀ (T : ModelTriangulation torusGroup Cusp (Fin 3)) (k : Fin 3), T.IsInnerEdge k :=
    fun T => (forall_isInnerEdge_iff T).2 fun _ _ hab => exists_sbtw_of_ne hab
  have h0 := hin puncturedTorus 0
  have h1 := hin puncturedTorus 1
  have h2 := hin puncturedTorus 2
  have h0' := hin T' 0
  have h1' := hin T' 1
  have h2' := hin T' 2
  obtain ⟨e1, e2⟩ := ClusterSeedSanity.puncturedTorus_apply_innerFractionGen κ Θ hΘ hf h1 h2
    h1' h2'
  exact ⟨T', Θ puncturedTorus T', hf, ⟨Θ, hΘ, rfl⟩, h0, h1, h2, h0', h1', h2', e1, e2,
    ClusterSeedSanity.puncturedTorus_apply_innerFractionGen_zero κ Θ hΘ hf h0 h1 h0' h1'⟩

/-! ### What fails -/

/-- Non-example.  An isomorphism that sends the generator of the new diagonal of a diagonal
exchange to the generator of the old one, instead of its inverse, is not the coordinate
change. -/
theorem not_isChekhovFockCoordinateChange_of_apply_eq (hf : T.IsFlip T' i)
    (hi : T.IsInnerEdge i) (hi' : T'.IsInnerEdge i)
    (hφ : φ (T'.innerFractionGen κ i hi') = T.innerFractionGen κ i hi) :
    ¬ IsChekhovFockCoordinateChange κ T T' φ := by
  intro h
  rw [apply_innerFractionGen_of_isFlip h hf hi hi'] at hφ
  exact inv_innerFractionGen_ne κ T i hi hφ

/-- Non-example.  A triangulation with an inner edge has an automorphism of its fraction
algebra, the one that inverts every generator, that is not a coordinate change. -/
theorem exists_not_isChekhovFockCoordinateChange (T : IdealTriangulation G p cusp ι) (κ : Rˣ)
    (hi : T.IsInnerEdge i) :
    ∃ φ : T.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ,
      ¬ IsChekhovFockCoordinateChange κ T T φ := by
  obtain ⟨c, hc⟩ := ClusterSeedSanity.exists_algEquiv_apply_innerFractionGen_eq_inv (R := R) T κ
  refine ⟨c, fun h => ?_⟩
  rw [isChekhovFockCoordinateChange_refl_iff] at h
  have h1 := hc i hi
  rw [h] at h1
  exact inv_innerFractionGen_ne κ T i hi h1.symm

/-- Conditions (1) and (2) leave the coordinate changes undetermined.  If `T'` is a diagonal
exchange of `T` and `c` is a unit of the ground ring with `c * c ≠ 1`, some family of
isomorphisms between the fraction algebras of all the triangulations is compatible with
composition and matches the generators on every re-indexing, and yet its member at `(T, T')` is
not the coordinate change. -/
theorem exists_not_isChekhovFockCoordinateChange_of_isFlip (κ : Rˣ) (hf : T.IsFlip T' i) (c : Rˣ)
    (hc : (c : R) * c ≠ 1) :
    ∃ Θ' : ∀ T T' : IdealTriangulation G p cusp ι,
      T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ,
      (∀ (T T' T'' : IdealTriangulation G p cusp ι) (x : T''.InnerFractionAlgebra R κ),
        Θ' T T'' x = Θ' T T' (Θ' T' T'' x)) ∧
      (∀ (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (i : ι)
        (hi : T.IsInnerEdge (α i)) (hi' : (T.reindex α).IsInnerEdge i),
        Θ' T (T.reindex α) ((T.reindex α).innerFractionGen κ i hi') =
          T.innerFractionGen κ (α i) hi) ∧
      ¬ IsChekhovFockCoordinateChange κ T T' (Θ' T T') := by
  have := T.isFareyAction
  have hi : T.IsInnerEdge i := hf.isInnerEdge
  have hi' : T'.IsInnerEdge i := hf.symm.isInnerEdge
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange G p cusp ι R κ
  obtain ⟨Θ', -, h2, h3, h4⟩ := hΘ.exists_scaled c
  refine ⟨Θ', h2, h3, fun h => ?_⟩
  have e := apply_innerFractionGen_of_isFlip h hf hi hi'
  rw [h4 T T' i hi hi' hf] at e
  refine smul_inv_innerFractionGen_ne κ T i hi (fun h1 => hc ?_) e
  have h5 : c⁻¹ * c⁻¹ = 1 := Units.ext h1
  have h6 : c * c = 1 := by
    rw [← mul_inv, inv_eq_one] at h5
    exact h5
  rw [← Units.val_mul, h6, Units.val_one]

/-! ### The families -/

/-- Link.  A family of isomorphisms is a family of Chekhov–Fock coordinate changes, in the sense
of `IsCoordinateChange`, exactly when each of its members is the coordinate change. -/
theorem isCoordinateChange_iff_forall
    {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
      T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ} :
    IsCoordinateChange κ Θ ↔ ∀ T T', IsChekhovFockCoordinateChange κ T T' (Θ T T') := by
  constructor
  · exact fun hΘ T T' => ⟨Θ, hΘ, rfl⟩
  · intro h
    obtain ⟨Θ₀, hΘ₀⟩ := exists_isCoordinateChange G p cusp ι R κ
    have e : Θ = Θ₀ := by
      funext T T'
      obtain ⟨Θ', hΘ', e'⟩ := h T T'
      rw [← e', hΘ'.unique hΘ₀]
    rw [e]
    exact hΘ₀

end ChekhovFockCoordinateChangeSanity

end FareySet

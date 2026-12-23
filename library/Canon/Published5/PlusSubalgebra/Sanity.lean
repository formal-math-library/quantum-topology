/-
Tests for Muller's skein algebra inside the stated and the reduced stated skein algebra.
-/
import Canon.Lemmas.Skein.PuncturedStateSum
import Canon.Lemmas.Skein.VerticalArcEnds
import Canon.Published5.PlusSubalgebra
import Canon.Skein.MullerBasis.Sanity
import Canon.Skein.ReducedLeBasis.Sanity

/-!
# Tests of the algebra of the tangles with positive states

* The subalgebra `S⁺` of the stated skein algebra is the smallest subalgebra with the classes of the
  tangles with positive states; its image in the reduced stated skein algebra is spanned by them.
* Every element of `S⁺` has degree at least zero over every boundary component, the degree being the
  number of ends with the state `+` less the number of ends with the state `-`.  So the class of a
  tangle of negative degree lies in the subalgebra only if it is zero.
* Values.  On the ideal triangle, over every non-trivial ring, the classes of the corner arcs with
  the states `+ +` lie in the reduced subalgebra, and those of the corner arcs with the states `+ -`
  and `- -` do not; the fourth is a bad arc, whose class is zero.  On the half-plane without the
  origin, of the four stated corner arcs only the one with the states `+ +` has its class in `S⁺`.
  On a surface without boundary both subalgebras are the whole algebras.
* The simple diagrams with positive states are the diagrams of the increasing basis and of the
  signed basis of the reduced stated skein algebra that have no end with the state `-`.  Examples:
  the empty diagram, the arc across the bigon, one or two parallel corner arcs.  Non-examples: the
  U-turn, which cuts off a half-disc; two copies of an arc on top of each other; parallel corner
  arcs whose heights fall along the boundary edges; a corner arc with a state `-`.
* The standard basis contains the unit and lies in the reduced subalgebra.  On a surface without
  boundary punctures it is the signed basis; on the half-plane without the origin it is smaller.
-/

namespace Published5.PlusSubalgebraSanity

open Set Skein
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)

/-- The subalgebra `S⁺` is the smallest subalgebra that contains the classes of the stated tangles
all of whose states are `+`. -/
theorem plusSubalgebra_le_iff (B : Subalgebra R (StatedSkein o R r)) :
    plusSubalgebra o R r ≤ B ↔
      ∀ T : StatedSurfaceTangle I S, T.1.2 (-1) = ∅ → StatedSkein.mk o R r T ∈ B := by
  constructor
  · exact fun h T hT => h (Submodule.subset_span ⟨T, hT, rfl⟩)
  · intro h
    refine (Submodule.span_le (p := Subalgebra.toSubmodule B)).2 ?_
    rintro _ ⟨T, hT, rfl⟩
    exact h T hT

/-- The subalgebra of the reduced stated skein algebra is the set of the linear combinations of the
classes of the stated tangles all of whose states are `+`. -/
theorem toSubmodule_reducedPlusSubalgebra :
    Subalgebra.toSubmodule (reducedPlusSubalgebra o R r) =
      Submodule.span R {x | ∃ T : StatedSurfaceTangle I S, T.1.2 (-1) = ∅ ∧
        x = ReducedStatedSkein.ofStatedSkein o R r (StatedSkein.mk o R r T)} := by
  have h : Subalgebra.toSubmodule (reducedPlusSubalgebra o R r) =
      (Submodule.span R (plusClasses o R r)).map
        (ReducedStatedSkein.ofStatedSkein o R r).toLinearMap := rfl
  rw [h, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    exact ⟨T, hT, rfl⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨_, ⟨T, hT, rfl⟩, rfl⟩

end General

section Degree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ) {C : Set S}
  (hC : ∀ x ∈ I.boundary S, x ∈ C → connectedComponentIn (I.boundary S) x ⊆ C)

/-- The projection to the part of the stated skein algebra of a given degree over a union `C` of
boundary components, on a product with the class of a stated tangle. -/
theorem stateSumProj_mk_mul (T : StatedSurfaceTangle I S) (k : ℤ) (b : StatedSkein o R r) :
    StatedSkein.stateSumProj o R r C hC k (StatedSkein.mk o R r T * b) =
        StatedSkein.mk o R r T * StatedSkein.stateSumProj o R r C hC (k - T.stateSum C) b ∧
      StatedSkein.stateSumProj o R r C hC k (b * StatedSkein.mk o R r T) =
        StatedSkein.stateSumProj o R r C hC (k - T.stateSum C) b * StatedSkein.mk o R r T := by
  classical
  induction b using StatedSkein.induction_on with
  | hmk T' =>
    rw [StatedSkein.mk_mul_mk, StatedSkein.mk_mul_mk, StatedSkein.stateSumProj_mk,
      StatedSkein.stateSumProj_mk, StatedSkein.stateSumProj_mk, StatedTangle.stateSum_stack,
      StatedTangle.stateSum_stack]
    by_cases h : T'.stateSum C = k - T.stateSum C
    · rw [if_pos h, if_pos (by omega), if_pos (by omega), StatedSkein.mk_mul_mk,
        StatedSkein.mk_mul_mk]
      exact ⟨rfl, rfl⟩
    · rw [if_neg h, if_neg (by omega), if_neg (by omega), mul_zero, zero_mul]
      exact ⟨rfl, rfl⟩
  | hzero => simp
  | hadd x y hx hy =>
    rw [mul_add, add_mul, map_add, map_add, map_add, mul_add, add_mul, hx.1, hx.2, hy.1, hy.2]
    exact ⟨rfl, rfl⟩
  | hsmul c x hx =>
    rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, map_smul, mul_smul_comm,
      smul_mul_assoc, hx.1, hx.2]
    exact ⟨rfl, rfl⟩

/-- The ideal of bad arcs is homogeneous: it contains the parts of its elements. -/
theorem stateSumProj_mem_badArcIdeal {b : StatedSkein o R r}
    (hb : b ∈ StatedSkein.badArcIdeal o R r) (k : ℤ) :
    StatedSkein.stateSumProj o R r C hC k b ∈ StatedSkein.badArcIdeal o R r := by
  classical
  have hsmul : ∀ (c : R) {x : StatedSkein o R r}, x ∈ StatedSkein.badArcIdeal o R r →
      c • x ∈ StatedSkein.badArcIdeal o R r := fun c x hx => by
    rw [Algebra.smul_def]
    exact TwoSidedIdeal.mul_mem_left _ _ _ hx
  have hmul : ∀ x y : StatedSkein o R r,
      (∀ k, StatedSkein.stateSumProj o R r C hC k y ∈ StatedSkein.badArcIdeal o R r) →
      ∀ k, StatedSkein.stateSumProj o R r C hC k (x * y) ∈ StatedSkein.badArcIdeal o R r ∧
        StatedSkein.stateSumProj o R r C hC k (y * x) ∈ StatedSkein.badArcIdeal o R r := by
    intro x y hy k
    induction x using StatedSkein.induction_on with
    | hmk T =>
      rw [(stateSumProj_mk_mul o R r hC T k y).1, (stateSumProj_mk_mul o R r hC T k y).2]
      exact ⟨TwoSidedIdeal.mul_mem_left _ _ _ (hy _), TwoSidedIdeal.mul_mem_right _ _ _ (hy _)⟩
    | hzero =>
      rw [zero_mul, mul_zero, map_zero]
      exact ⟨zero_mem _, zero_mem _⟩
    | hadd x₁ x₂ h₁ h₂ =>
      rw [add_mul, mul_add, map_add, map_add]
      exact ⟨add_mem h₁.1 h₂.1, add_mem h₁.2 h₂.2⟩
    | hsmul c x hx =>
      rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul]
      exact ⟨hsmul c hx.1, hsmul c hx.2⟩
  let J : TwoSidedIdeal (StatedSkein o R r) := TwoSidedIdeal.mk'
    {y | ∀ k, StatedSkein.stateSumProj o R r C hC k y ∈ StatedSkein.badArcIdeal o R r}
    (fun k => by rw [map_zero]; exact zero_mem _)
    (fun hx hy k => by rw [map_add]; exact add_mem (hx k) (hy k))
    (fun hx k => by rw [map_neg]; exact neg_mem (hx k))
    (fun hy k => (hmul _ _ hy k).1) (fun hx k => (hmul _ _ hx k).2)
  have hJ : StatedSkein.badArcIdeal o R r ≤ J := by
    refine (ReducedStatedSanity.badArcIdeal_le_iff o R r J).2 fun T hT => ?_
    refine (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).2 fun k => ?_
    rw [StatedSkein.stateSumProj_mk]
    split_ifs
    · exact ReducedStatedSanity.mk_mem_badArcIdeal o R r hT
    · exact zero_mem _
  exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).1 (hJ hb) k

omit [FiniteDimensional ℝ E] in
/-- A stated tangle without end with the state `-` has no negative state sum. -/
theorem stateSum_nonneg {T : StatedSurfaceTangle I S} (hT : T.1.2 (-1) = ∅) (C : Set S) :
    0 ≤ T.stateSum C := by
  have h : IsEmpty (ConnectedComponents ↥(T.1.2 (-1) ∩ Prod.fst ⁻¹' C)) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨⟨p, hp, -⟩, -⟩ := ConnectedComponents.surjective_coe x
    rw [hT] at hp
    exact hp
  rw [← T.card_sub_card_eq_stateSum C, Nat.card_eq_zero.2 (Or.inl h)]
  simp

/-- The subalgebra `S⁺` has no part of negative degree. -/
theorem stateSumProj_eq_zero_of_mem {k : ℤ} (hk : k < 0) {x : StatedSkein o R r}
    (hx : x ∈ plusSubalgebra o R r) : StatedSkein.stateSumProj o R r C hC k x = 0 := by
  classical
  have h : Submodule.span R (plusClasses o R r) ≤
      LinearMap.ker (StatedSkein.stateSumProj o R r C hC k) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨T, hT, rfl⟩
    refine (StatedSkein.stateSumProj_mk o R r C hC k T).trans (if_neg fun e => ?_)
    exact absurd (stateSum_nonneg hT C) (not_le.2 (e ▸ hk))
  exact h hx

include hC in
/-- If the class of a stated tangle `T` in the stated skein algebra lies in `S⁺`, and over some
union `C` of boundary components `T` has more ends with the state `-` than ends with the state `+`,
then this class is zero. -/
theorem mk_eq_zero_of_mem {T : StatedSurfaceTangle I S} (hT : T.stateSum C < 0)
    (h : StatedSkein.mk o R r T ∈ plusSubalgebra o R r) : StatedSkein.mk o R r T = 0 := by
  classical
  have h1 := stateSumProj_eq_zero_of_mem o R r hC hT h
  rwa [StatedSkein.stateSumProj_mk, if_pos rfl] at h1

include hC in
/-- **The degree over a boundary component.**  If the class of a stated tangle `T` in the reduced
stated skein algebra lies in the subalgebra of the tangles with positive states, and over some union
`C` of boundary components `T` has more ends with the state `-` than ends with the state `+`, then
this class is zero. -/
theorem ofStatedSkein_mk_eq_zero_of_mem {T : StatedSurfaceTangle I S} (hT : T.stateSum C < 0)
    (h : ReducedStatedSkein.ofStatedSkein o R r (StatedSkein.mk o R r T) ∈
      reducedPlusSubalgebra o R r) :
    ReducedStatedSkein.ofStatedSkein o R r (StatedSkein.mk o R r T) = 0 := by
  classical
  obtain ⟨s, hs, hsT⟩ := h
  have h1 := stateSumProj_mem_badArcIdeal o R r hC
    ((ReducedStatedSanity.ofStatedSkein_eq_iff o R r _ _).1 hsT.symm) (T.stateSum C)
  rw [map_sub, stateSumProj_eq_zero_of_mem o R r hC hT hs, sub_zero, StatedSkein.stateSumProj_mk,
    if_pos rfl] at h1
  exact (ReducedStatedSanity.ofStatedSkein_eq_zero_iff o R r _).2 h1

omit [FiniteDimensional ℝ E] in
/-- A stated tangle with at least one end, all of whose states are `-`, has a negative state sum. -/
theorem stateSum_neg {T : StatedSurfaceTangle I S} (hT : T.1.2 1 = ∅)
    (hne : (T.1.2 (-1)).Nonempty) : T.stateSum univ < 0 := by
  classical
  obtain ⟨n, m, c, a, σ, h, -, he⟩ := T.2
  have hσ : ∀ e : Fin m × Bool, σ e.1 e.2 = -1 := by
    intro e
    refine (Int.units_eq_one_or (σ e.1 e.2)).resolve_left fun h1 => ?_
    have hmem : a e.1 (endParam e.2, 0) ∈ T.1.2 1 := by
      rw [he]
      exact mem_bandEnds_iff.2 ⟨e, h1, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
    rw [hT] at hmem
    exact hmem
  have hm : 0 < m := by
    obtain ⟨p, hp⟩ := hne
    rw [he] at hp
    obtain ⟨j, -⟩ := hp
    exact j.pos
  rw [T.stateSum_eq h he, paramStateSum]
  simp only [mem_univ, if_true, hσ, Units.val_neg, Units.val_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  simp
  omega

end Degree

section Triangle

universe u

open Surface TriangleQuantumTorus

/-- **The corner arcs of the ideal triangle.**  Let `K` be the arc at a vertex of the ideal
triangle, with the states `μ` and `ν` at its ends on the edges `i + 2` and `i + 1`.  Over every
non-trivial ring its class lies in the subalgebra of the reduced stated skein algebra exactly when
`ν` is `+`.  With the states `+ +` it is one of the generators; with `- +` the arc is a bad arc, and
its class is zero; with `+ -` and `- -` the class is outside. -/
theorem mk_isVerticalArc_mem_triangle_iff (R : Type*) [CommRing R] [Nontrivial R] (r : Rˣ)
    (i : Fin 3) {K : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}} {p₁ p₂ : ModelTriangle.{u} × ℝ}
    {μ ν : ℤˣ} (hK : K.IsVerticalArc p₁ p₂ μ ν)
    (h₁ : p₁.1 ∈ ModelTriangle.triangulation.{u}.edgeSet (i + 2))
    (h₂ : p₂.1 ∈ ModelTriangle.triangulation.{u}.edgeSet (i + 1)) :
    ReducedStatedSkein.ofStatedSkein ModelTriangle.orientation.{u} R r
        (StatedSkein.mk ModelTriangle.orientation.{u} R r K) ∈
      reducedPlusSubalgebra ModelTriangle.orientation.{u} R r ↔ ν = 1 := by
  classical
  have : T2Space ModelTriangle.{u} := ModelTriangle.triangulation.{u}.t2Space
  constructor
  · intro h
    by_contra hν
    obtain rfl : ν = -1 := (Int.units_eq_one_or ν).resolve_left hν
    have h1 : p₁.1 ∉ ModelTriangle.triangulation.{u}.edgeSet (i + 1) := fun h =>
      disjoint_left.1 (ModelTriangle.triangulation.{u}.edgeSet_disjoint
        ((by decide : ∀ j : Fin 3, j + 2 ≠ j + 1) i)) h₁ h
    have h0 := ofStatedSkein_mk_eq_zero_of_mem ModelTriangle.orientation.{u} R r
      (C := ModelTriangle.triangulation.{u}.edgeSet (i + 1))
      (fun x hx hxe =>
        ModelTriangle.triangulation.{u}.connectedComponentIn_boundary_subset_edgeSet _ hx hxe)
      (T := K) (by rw [StatedTangle.IsVerticalArc.stateSum_eq hK, if_neg h1, if_pos h₂]; decide) h
    obtain ⟨e, he⟩ := ReducedStatedSanity.exists_algEquiv_triangle.{u} R r
    have hu : ∀ x : (TriangleQuantumTorus R (r ^ 2))ˣ,
        (x : TriangleQuantumTorus R (r ^ 2)) ≠ 0 := by
      intro x hx
      refine ReducedStatedSanity.one_ne_zero_triangle.{u} R r (e.injective ?_)
      rw [map_one, map_zero, ← x.mul_inv, hx, zero_mul]
    have h2 := congrArg e h0
    rw [map_zero] at h2
    rcases Int.units_eq_one_or μ with rfl | rfl
    · rw [(he i K p₁ p₂ h₁ h₂).2.2 hK, ← Units.val_mul] at h2
      refine hu (genUnit (r ^ 2) (i + 1) * (genUnit (r ^ 2) (i + 2))⁻¹) ?_
      rw [← one_smul R (Units.val _), ← r.mul_inv, mul_smul, h2, smul_zero]
    · rw [(he i K p₁ p₂ h₁ h₂).1 (-1) hK] at h2
      exact hu _ h2
  · rintro rfl
    rcases Int.units_eq_one_or μ with rfl | rfl
    · refine ⟨_, Submodule.subset_span ⟨K, eq_empty_of_forall_notMem fun q hq => ?_, rfl⟩, rfl⟩
      obtain ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ := (StatedTangle.IsVerticalArc.mem_ends_iff hK (-1) q).1 hq
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · rw [ofStatedSkein_mk_eq_zero_of_isVerticalArc i hK h₁ h₂]
      exact zero_mem _

end Triangle

/-! ### Simple diagrams with positive states -/

section Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- Without end with the state `-`, every end has the state `+`. -/
theorem eq_one_of_nonempty {T : StatedSurfaceTangle I S} (h : T.1.2 (-1) = ∅) (l : ℤˣ)
    (hl : (T.1.2 l).Nonempty) : l = 1 :=
  (Int.units_eq_one_or l).resolve_right fun e => hl.ne_empty (e ▸ h)

/-- **A part of the increasing basis.**  The simple diagrams with positive states are the
increasingly stated simple diagrams without bad arcs that have no state `-`. -/
theorem isPlusDiagram_iff_isReducedLeDiagram {T : StatedSurfaceTangle I S} :
    IsPlusDiagram o T ↔ T.IsReducedLeDiagram o ∧ T.1.2 (-1) = ∅ :=
  ⟨fun h => ⟨ReducedLeBasisSanity.isReducedLeDiagram_of_forall_eq o 1 h.1 h.2.1 h.2.2.1
      (eq_one_of_nonempty h.2.2.2), h.2.2.2⟩,
    fun h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2⟩⟩

/-- **A part of the signed basis.**  The simple diagrams with positive states are the stated simple
diagrams of the basis of Karuo and Korinman that have no state `-`. -/
theorem isPlusDiagram_iff_isMullerDiagram {T : StatedSurfaceTangle I S} :
    IsPlusDiagram o T ↔ T.IsMullerDiagram o ∧ T.1.2 (-1) = ∅ :=
  ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1, fun _ _ l p hp _ => eq_one_of_nonempty h.2.2.2 l ⟨p, hp⟩,
      fun _ _ => ⟨1, fun _ _ l p hp _ => eq_one_of_nonempty h.2.2.2 l ⟨p, hp⟩⟩⟩, h.2.2.2⟩,
    fun h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2⟩⟩

/-- The empty tangle is a simple diagram with positive states. -/
theorem isPlusDiagram_empty : IsPlusDiagram o (StatedTangle.empty I (I.boundary S) ℤˣ) :=
  (isPlusDiagram_iff_isMullerDiagram o).2 ⟨MullerBasisSanity.isMullerDiagram_empty o, rfl⟩

end Diagram

section Basis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)

/-- The standard basis contains the unit, the class of the empty diagram. -/
theorem one_mem_reducedPlusBasis : (1 : ReducedStatedSkein o R r) ∈ reducedPlusBasis o R r :=
  ⟨_, isPlusDiagram_empty o, (map_one (ReducedStatedSkein.ofStatedSkein o R r)).symm⟩

/-- The standard basis of Muller's skein algebra lies in the subalgebra of the tangles with positive
states, and it is a part of the increasing basis and of the signed basis of the reduced stated skein
algebra. -/
theorem reducedPlusBasis_subset :
    reducedPlusBasis o R r ⊆ (reducedPlusSubalgebra o R r : Set (ReducedStatedSkein o R r)) ∩
      (ReducedStatedSkein.leBasis o R r ∩ ReducedStatedSkein.mullerBasis o R r) := by
  rintro _ ⟨T, hT, rfl⟩
  exact ⟨⟨_, Submodule.subset_span ⟨T, hT.2.2.2, rfl⟩, rfl⟩,
    ⟨T, ((isPlusDiagram_iff_isReducedLeDiagram o).1 hT).1, rfl⟩,
    ⟨T, ((isPlusDiagram_iff_isMullerDiagram o).1 hT).1, rfl⟩⟩

/-- **Surfaces without boundary punctures.**  There, for instance on a compact surface, no diagram
of the signed basis has an end with the state `-`, and the standard basis of Muller's skein algebra
is the whole signed basis. -/
theorem reducedPlusBasis_eq_mullerBasis
    (h : ∀ ψ : EuclideanHalfSpace 2 → S, ¬ IsCornerChart I ψ) :
    reducedPlusBasis o R r = ReducedStatedSkein.mullerBasis o R r := by
  refine Subset.antisymm (fun x hx => (reducedPlusBasis_subset o R r hx).2.2) ?_
  rintro _ ⟨T, hT, rfl⟩
  refine ⟨T, (isPlusDiagram_iff_isMullerDiagram o).2
    ⟨hT, eq_empty_of_forall_notMem fun p hp => ?_⟩, rfl⟩
  exact absurd (MullerBasisSanity.state_eq_one_of_forall_not_isCornerChart o hT h hp) (by decide)

/-- **Surfaces without boundary.**  A stated tangle has no ends there, and the two subalgebras are
the whole algebras. -/
theorem plusSubalgebra_eq_top [BoundarylessManifold I S] :
    plusSubalgebra o R r = ⊤ ∧ reducedPlusSubalgebra o R r = ⊤ := by
  have h : plusSubalgebra o R r = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    induction x using StatedSkein.induction_on with
    | hmk T =>
      exact Submodule.subset_span ⟨T, MullerBasisSanity.ends_eq_empty_of_boundaryless T _, rfl⟩
    | hzero => exact zero_mem _
    | hadd x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | hsmul c x hx => exact Subalgebra.smul_mem _ (hx trivial) c
  refine ⟨h, eq_top_iff.2 fun x _ => ?_⟩
  obtain ⟨y, rfl⟩ := ReducedStatedSanity.ofStatedSkein_surjective o R r x
  exact ⟨y, h ▸ trivial, rfl⟩

end Basis

/-- **Without crossings.**  The class of the arc across the bigon with positive states belongs to
the standard basis.  Two copies of this arc on top of each other are not a simple diagram with
positive states. -/
theorem mem_reducedPlusBasis_strip_and_not_stack (R : Type*) [CommRing R] (r : Rˣ) :
    IsPlusDiagram Bigon.orientation (stripTangle 0 0 1 one_pos 1 1) ∧
      ReducedStatedSkein.ofStatedSkein Bigon.orientation R r
        (StatedSkein.mk _ R r (stripTangle 0 0 1 one_pos 1 1)) ∈
          reducedPlusBasis Bigon.orientation R r ∧
      ¬ IsPlusDiagram Bigon.orientation
        ((stripTangle 0 0 1 one_pos 1 1).stack (stripTangle 0 0 1 one_pos 1 1)) := by
  have h := (isPlusDiagram_iff_isMullerDiagram _).2
    ⟨MullerBasisSanity.isMullerDiagram_bigon_arc 1, eq_empty_of_forall_notMem fun p hp =>
      absurd (StripBoundary.eq_of_mem_stripTangle_ends one_pos 1 hp) (by decide)⟩
  exact ⟨h, ⟨_, h, rfl⟩, fun h => MullerBasisSanity.not_isMullerDiagram_stack_strip _ 0 0 1 one_pos
    ((isPlusDiagram_iff_isMullerDiagram _).1 h).1⟩

/-- **Without trivial arcs.**  The standard basis of the half-plane contains the class of the empty
diagram.  The U-turn is not a simple diagram with positive states: it cuts off a half-disc. -/
theorem one_mem_reducedPlusBasis_and_not_uTurn (R : Type*) [CommRing R] (r : Rˣ) :
    1 ∈ reducedPlusBasis halfPlaneOrientation R r ∧
      ∀ (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : ℤˣ),
        ¬ IsPlusDiagram halfPlaneOrientation (uTurnTangle h₀ h₁ hh ε₀ ε₁) :=
  ⟨one_mem_reducedPlusBasis _ R r, fun h₀ h₁ hh ε₀ ε₁ h =>
    MullerBasisSanity.not_isMullerDiagram_uTurn h₀ h₁ hh ε₀ ε₁
      ((isPlusDiagram_iff_isMullerDiagram _).1 h).1⟩

/-! ### The arcs around the puncture of the half-plane without the origin -/

section Puncture

open Skein.HalfPlaneBoundary Skein.PuncturedHalfPlane Skein.PuncturedBoundary

/-- The half-plane is a Hausdorff space. -/
local instance : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- The corner arc is a simple diagram with positive states exactly when both its ends have the
state `+`. -/
theorem isPlusDiagram_cornerTangle_iff (μ ν : ℤˣ) :
    IsPlusDiagram (halfPlaneOrientation.restrictOpens puncturedHalfPlane) (cornerTangle μ ν) ↔
      μ = 1 ∧ ν = 1 := by
  constructor
  · exact fun h => ⟨eq_one_of_nonempty h.2.2.2 μ ⟨_, low_mem_cornerTangle_ends μ ν⟩,
      eq_one_of_nonempty h.2.2.2 ν ⟨_, high_mem_cornerTangle_ends μ ν⟩⟩
  · rintro ⟨rfl, rfl⟩
    exact (isPlusDiagram_iff_isMullerDiagram _).2
      ⟨MullerBasisSanity.isMullerDiagram_cornerTangle 1, eq_empty_of_forall_notMem fun p hp =>
        absurd (eq_of_mem_cornerTangle_ends 1 hp) (by decide)⟩

/-- **Positive states.**  A corner arc is a simple diagram with positive states exactly when both
its ends have the state `+`, and then its class belongs to the standard basis. -/
theorem mem_reducedPlusBasis_cornerTangle (R : Type*) [CommRing R] (r : Rˣ) :
    (∀ μ ν : ℤˣ, IsPlusDiagram (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
      (cornerTangle μ ν) ↔ μ = 1 ∧ ν = 1) ∧
      ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (StatedSkein.mk _ R r (cornerTangle 1 1)) ∈
          reducedPlusBasis (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r :=
  ⟨isPlusDiagram_cornerTangle_iff, _, (isPlusDiagram_cornerTangle_iff 1 1).2 ⟨rfl, rfl⟩, rfl⟩

/-- **The positive order.**  Two parallel corner arcs with positive states whose ends rise along the
two boundary edges are a simple diagram with positive states, and its class belongs to the standard
basis.  For the opposite orientation of the surface their ends fall along the edges, and they are no
such diagram. -/
theorem mem_reducedPlusBasis_cornerPair (R : Type*) [CommRing R] (r : Rˣ) :
    IsPlusDiagram (halfPlaneOrientation.restrictOpens puncturedHalfPlane) (cornerPair 1 1) ∧
      ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (StatedSkein.mk _ R r (cornerPair 1 1)) ∈
          reducedPlusBasis (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r ∧
      ¬ IsPlusDiagram (-(halfPlaneOrientation.restrictOpens puncturedHalfPlane))
        (cornerPair 1 1) := by
  have h := (isPlusDiagram_iff_isMullerDiagram _).2
    ⟨MullerBasisSanity.isMullerDiagram_cornerPair 1, eq_empty_of_forall_notMem fun p hp =>
      absurd (eq_of_mem_cornerPair_ends 1 hp) (by decide)⟩
  exact ⟨h, ⟨_, h, rfl⟩, fun h => ReducedLeBasisSanity.not_isReducedLeDiagram_cornerPair_neg 1
    ((isPlusDiagram_iff_isReducedLeDiagram _).1 h).1⟩

/-- **The subalgebra `S⁺` of the half-plane without the origin.**  Let `3 = 0` in the non-trivial
ring `R` and let `r² = -1`.  Of the four stated corner arcs only the one with the states `+ +` has
its class in `S⁺`. -/
theorem mk_cornerTangle_mem_iff {R : Type*} [CommRing R] [Nontrivial R] {r : Rˣ}
    (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) (μ ν : ℤˣ) :
    StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r (cornerTangle μ ν) ∈
      plusSubalgebra (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r ↔
        μ = 1 ∧ ν = 1 := by
  have key : ∀ p : ↥((𝓡∂ 2).boundary puncturedHalfPlane),
      StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
          (cornerTangle μ ν) ∈
        plusSubalgebra (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r →
      ¬ (cornerTangle μ ν).stateSum
        (Subtype.val '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk p})) < 0 :=
    fun p h hneg => mk_cornerTangle_ne_zero h3 hr μ ν
      (mk_eq_zero_of_mem _ R r (connectedComponentIn_subset_image_val _) hneg h)
  constructor
  · intro h
    have h0 := key ⟨_, curve_mem_boundary.1⟩ h
    have h1 := key ⟨_, curve_mem_boundary.2⟩ h
    rw [stateSum_cornerTangle_edge, if_neg (by rw [curve_zero_val_one]; norm_num)] at h0
    rw [stateSum_cornerTangle_edge, if_pos (by rw [curve_one_val_one]; norm_num)] at h1
    exact ⟨(Int.units_eq_one_or μ).resolve_right fun e => h0 (by rw [e]; decide),
      (Int.units_eq_one_or ν).resolve_right fun e => h1 (by rw [e]; decide)⟩
  · rintro ⟨rfl, rfl⟩
    exact Submodule.subset_span ⟨_, ((isPlusDiagram_cornerTangle_iff 1 1).2 ⟨rfl, rfl⟩).2.2.2, rfl⟩

/-- **The sign `-` at a puncture is excluded.**  Under the same hypotheses, in the reduced stated
skein algebra of the half-plane without the origin, where both corner arcs with two equal states
belong to the signed basis, the class of the one with the states `+ +` alone belongs to the standard
basis of Muller's skein algebra, and to the subalgebra. -/
theorem ofStatedSkein_mk_cornerTangle_mem_iff {R : Type*} [CommRing R] [Nontrivial R] {r : Rˣ}
    (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) (ε : ℤˣ) :
    (ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (StatedSkein.mk _ R r (cornerTangle ε ε)) ∈
      reducedPlusSubalgebra (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r ↔ ε = 1) ∧
    (ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (StatedSkein.mk _ R r (cornerTangle ε ε)) ∈
      reducedPlusBasis (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r ↔ ε = 1) := by
  have h1 : ReducedStatedSkein.ofStatedSkein
        (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (StatedSkein.mk _ R r (cornerTangle ε ε)) ∈
      reducedPlusSubalgebra (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r →
      ε = 1 := by
    refine fun h => (Int.units_eq_one_or ε).resolve_right ?_
    rintro rfl
    refine ReducedStatedSanity.ofStatedSkein_mk_cornerTangle_same_ne_zero h3 hr (-1)
      (ofStatedSkein_mk_eq_zero_of_mem _ R r (C := univ) (fun _ _ _ => subset_univ _)
        (stateSum_neg (eq_empty_of_forall_notMem fun p hp => ?_)
          ⟨_, low_mem_cornerTangle_ends (-1) (-1)⟩) h)
    exact absurd (eq_of_mem_cornerTangle_ends (-1) hp) (by decide)
  have h2 : ε = 1 → ReducedStatedSkein.ofStatedSkein
        (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (StatedSkein.mk _ R r (cornerTangle ε ε)) ∈
      reducedPlusBasis (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r := by
    rintro rfl
    exact ⟨_, (isPlusDiagram_cornerTangle_iff 1 1).2 ⟨rfl, rfl⟩, rfl⟩
  exact ⟨⟨h1, fun h => (reducedPlusBasis_subset _ R r (h2 h)).1⟩,
    ⟨fun h => h1 (reducedPlusBasis_subset _ R r h).1, h2⟩⟩

end Puncture

end Published5.PlusSubalgebraSanity

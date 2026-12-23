/-
Tests of triangulations subordinate to the canonical decomposition.
-/
import Canon.ThreeDIndex.Subordinate
import Canon.Lemmas.Hyperbolic.IdealVertex
import Canon.Lemmas.ThreeDIndex.LiftTorsor
import Canon.Lemmas.FurtherTheory.OctahedralKnot.Subordinate
import Canon.Lemmas.ThreeDIndex.Quadrilateral
import Canon.Lemmas.ThreeDIndex.SimplicialCells
import Canon.Lemmas.SpineCalculus.EpsteinPenner.EqualVolume
import Canon.Lemmas.FurtherTheory.ThreeDIndex.DeckVertices
import Canon.Lemmas.FurtherTheory.ThreeDIndex.FlipCrossing
import Canon.Lemmas.FurtherTheory.ThreeDIndex.OctahedralAngles
import Canon.Lemmas.FurtherTheory.ThreeDIndex.BridgeNodup
import Canon.Lemmas.FurtherTheory.ThreeDIndex.Layered
import Canon.Lemmas.FurtherTheory.ThreeDIndex.OctahedralFlat
import Canon.Lemmas.FurtherTheory.ThreeDIndex.OctahedralMirror
import Canon.Lemmas.FurtherTheory.ThreeDIndex.PentagonFan
import Canon.Lemmas.FurtherTheory.ThreeDIndex.PillowFilling

/-!
# Tests of subordinate triangulations

* In the ball, doubled from a tetrahedron, each tetrahedron has exactly one lift; in general the
  lifts of a tetrahedron are permuted simply transitively by the deck transformations.  A lift
  has at most one quadruple of ideal vertices, and none next to a finite vertex.
* Positively oriented tetrahedra are solid in their cells; two on one simplex, or none, triangulate
  no cell.
* A flip in a pentagon keeps the third triangle, and a second one may be laid on it; one flat
  tetrahedron bridges between the two diagonals of the quadrilateral `0, 1, 2, ∞`; no
  tetrahedron bridges only between equal ones.  A part of a triangulation, two overlapping
  triangles, a triangle of vertices outside the polygon or a tetrahedron on a triangle are refused.
* Layered tetrahedra are flat, those of a bridge are distinct, and none is laid on a triangle; so
  each lift in a filling is solid in a cell or flat in a common face, with at least four vertices,
  of two cells.
* Two cells that share a face are filled by two lifts; an unbridged face, an unplaced lift and a
  negatively oriented one are refused, and the doubled ball is not subordinate.
* Two square pyramids, cut along different diagonals of their common face, are filled with a flat
  lift between them, in a ball of five tetrahedra.
* A triangulation whose lifts are the cells of the canonical decomposition, glued along their
  common faces, is subordinate.
* The class does not depend on the system of cusp neighbourhoods of equal volume, nor on the
  lifts chosen for them, and a subordinate triangulation with a lift has an oriented structure.
* The lifts of one tetrahedron have one shape.  A bridge tetrahedron has crossing diagonals, the
  one removed and the one added, hence the angles `0, 0, π`; when all 2-cells are triangles no
  tetrahedron is flat.  In the example of two octahedra the angles of the lifts are `π / 2`,
  `π / 4`, `π / 4`, and they add up to `2π` around each edge.
* A one-cusped hyperbolic manifold of finite volume, made of two regular ideal octahedra, has
  a subordinate triangulation by eight tetrahedra.  A 2–3 move within one octahedron puts a flat
  tetrahedron inside it, and the new triangulation is not subordinate; nor is the old one for the
  mirror image of the structure.
-/

noncomputable section

open scoped Manifold Topology
open Hyperbolic TruncatedDouble

namespace TuraevViro.GluedTetrahedra.SubordinateSanity

open DoubledBall

/-! ### Lifts -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}

/-- A deck transformation carries a lift to a lift. -/
theorem exists_lift_smul (L : T.Lift S) {γ :
    Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (hγ : γ ∈ S.Γ) :
    ∃ L' : T.Lift S, L'.tet = L.tet ∧ ∀ x, L'.map x = γ (L.map x) := by
  refine ⟨⟨L.tet, ⟨fun x => γ (L.map x), γ.continuous.comp L.map.continuous⟩, fun x => ?_⟩,
    rfl, fun _ => rfl⟩
  rw [← L.proj_map x]
  refine congrArg Subtype.val (congrArg S.homeomorph.symm (Quotient.sound ?_))
  exact ⟨⟨γ, hγ⟩, rfl⟩

/-- The lifts of a tetrahedron form a torsor under the group of the structure: of any two, exactly
one deck transformation carries one to the other. -/
theorem lifts_torsor (L L' : T.Lift S) (h : L'.tet = L.tet) :
    ∃! γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace,
      γ ∈ S.Γ ∧ ∀ x, L'.map x = γ (L.map x) :=
  L.existsUnique_deck L' h

/-- A tetrahedron in the interior has a lift through every point over its barycentre. -/
theorem exists_lift_through (t : T.Tet)
    (hint : ∀ x : puncturedTetrahedron,
      T.homeo (Quot.mk _ ⟨t, ⟨x.1, x.2.1, fun a _ => (x.2.2 a).le⟩⟩) ∈ (𝓡∂ 3).interior M)
    (q : Hyperbolic.UpperHalfSpace) (hq : (S.proj q : M) = T.homeo (Quot.mk _
      ⟨t, ⟨fun _ => 1 / 4, barycentre_mem_puncturedTetrahedron.1,
        fun a _ => (barycentre_mem_puncturedTetrahedron.2 a).le⟩⟩)) :
    ∃ L : T.Lift S, L.tet = t ∧ L.map ⟨_, barycentre_mem_puncturedTetrahedron⟩ = q :=
  Lift.nonempty_of_mem_interior t hint q hq

/-- A point of the truncated tetrahedron is a limit of the tetrahedron less its truncation
triangles. -/
theorem neBot_comap {y : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4)) (hle : ∀ a, y a ≤ 2 / 3) :
    (Filter.comap (Subtype.val : puncturedTetrahedron → Fin 4 → ℝ) (𝓝 y)).NeBot := by
  let γ : ℝ → Fin 4 → ℝ := fun r i => (1 - r) * y i + r * (1 / 4)
  have hγ : Continuous γ := by fun_prop
  have h0 : γ 0 = y := funext fun i => by simp [γ]
  have hclos : y ∈ closure (Set.range ((↑) : puncturedTetrahedron → Fin 4 → ℝ)) := by
    rw [← h0]
    refine map_mem_closure hγ (s := Set.Ioc (0 : ℝ) 1)
      (by rw [closure_Ioc (by norm_num)]; simp) fun r hr =>
        ⟨⟨γ r, ⟨fun i => ?_, ?_⟩, fun i => ?_⟩, rfl⟩
    · have := hy.1 i
      simp only [γ]
      nlinarith [hr.1, hr.2]
    · simp only [γ, Finset.sum_add_distrib, ← Finset.mul_sum, hy.2]
      simp
    · have := hle i
      simp only [γ]
      nlinarith [hr.1, hr.2]
  rw [Filter.comap_neBot_iff]
  intro U hU
  obtain ⟨_, hzU, z, rfl⟩ := mem_closure_iff_nhds.1 hclos U hU
  exact ⟨z, hzU⟩

/-- The ideal vertices of a lift are unique. -/
theorem hasIdealVertices_unique (L : T.Lift S) {v v' : Fin 4 → OnePoint ℂ}
    (h : L.HasIdealVertices v) (h' : L.HasIdealVertices v') : v = v' := by
  funext a
  let y : Fin 4 → ℝ := fun i => if i = a then 2 / 3 else 1 / 9
  have hy : y ∈ stdSimplex ℝ (Fin 4) := by
    refine ⟨fun i => by simp only [y]; split_ifs <;> norm_num, ?_⟩
    fin_cases a <;> simp [y, Fin.sum_univ_four] <;> norm_num
  have := neBot_comap hy fun i => by simp only [y]; split_ifs <;> norm_num
  exact eq_of_tendsto_idealNhds (h a y hy (by simp [y])) (h' a y hy (by simp [y]))

/-- The lift of the tetrahedron `t` of the doubled ball. -/
def doubleLift (t : Fin 2) : triangulation.Lift hyperbolicStructure :=
  ⟨t, liftMap t, fun x => proj_liftMap t x⟩

/-- Each tetrahedron of the doubled ball has exactly one lift. -/
theorem existsUnique_lift : ∀ t : Fin 2,
    ∃! L : triangulation.Lift hyperbolicStructure, L.tet = t := by
  refine fun t => ⟨doubleLift t, rfl, fun L hL => ?_⟩
  obtain ⟨t', f, hf⟩ := L
  obtain rfl : t' = t := hL
  congr 1
  ext1 x
  exact eq_of_proj_eq ((hf x).trans (proj_liftMap t' x).symm)

theorem eq_doubleLift (L : triangulation.Lift hyperbolicStructure) : L = doubleLift L.tet :=
  (existsUnique_lift L.tet).unique rfl rfl

/-- The two lifts are glued along every side, neither to itself. -/
theorem isGlued_values : ∀ (L L' : triangulation.Lift hyperbolicStructure) (b : Fin 4),
    L.IsGlued b L' ↔ L'.tet ≠ L.tet := by
  refine fun L L' b => ⟨fun h e => ?_, fun h => ?_⟩
  · have := h.1
    rw [e, neighbourSide_triangulation] at this
    generalize L.tet = t at this
    revert this; clear h; revert t b; decide
  · rw [eq_doubleLift L, eq_doubleLift L']
    refine ⟨?_, fun x y hx hy => liftMap_eq x y (Ne.symm h) hx ?_⟩
    · show L'.tet = (triangulation.neighbourSide L.tet b).1
      rw [neighbourSide_triangulation]
      revert h
      generalize L.tet = t, L'.tet = t'
      revert t t' b; decide
    · rw [hy, gluingPerm_triangulation]
      rfl

/-- Next to a finite vertex a lift tends into hyperbolic space: it has no ideal vertices. -/
theorem not_hasIdealVertices : ∀ (L : triangulation.Lift hyperbolicStructure)
    (v : Fin 4 → OnePoint ℂ), ¬L.HasIdealVertices v := by
  intro L v hv
  rw [eq_doubleLift L] at hv
  let y : Fin 4 → ℝ := ![1 / 9, 2 / 3, 1 / 9, 1 / 9]
  have hy : y ∈ stdSimplex ℝ (Fin 4) :=
    ⟨fun i => by fin_cases i <;> norm_num [y], by simp [y, Fin.sum_univ_four]; norm_num⟩
  obtain ⟨p, hp⟩ := exists_tendsto_liftMap L.tet hy (by simp [y]; norm_num)
  have := neBot_comap hy fun i => by fin_cases i <;> norm_num [y]
  have h := Filter.tendsto_comap_iff.1 (hv 1 y hy (by simp [y]))
  have hc : Continuous fun q : Hyperbolic.UpperHalfSpace =>
      (((q.z, q.t) : ℂ × ℝ) : OnePoint (ℂ × ℝ)) :=
    OnePoint.continuous_coe.comp continuous_subtype_val
  have he := tendsto_nhds_unique h ((hc.tendsto p).comp hp)
  generalize v 1 = w at he
  induction w using OnePoint.rec with
  | infty => exact absurd he.symm (OnePoint.coe_ne_infty _)
  | coe b => exact p.t_pos.ne (congrArg Prod.snd (OnePoint.coe_injective he))

/-! ### Cells -/

/-- A positively oriented tetrahedron in a cell is solid; with two vertices exchanged, or with a
vertex outside, it is not. -/
theorem isSolidIn_values : ∀ L : triangulation.Lift hyperbolicStructure,
    IsSolidIn (fun _ => simplex) (Set.range simplex) L ∧
      ¬IsSolidIn (fun _ => simplex ∘ Equiv.swap 0 1) (Set.range simplex) L ∧
      ¬IsSolidIn (fun _ => reflected) (Set.range simplex) L := by
  refine fun L => ⟨⟨subset_rfl, positive_values.1⟩, fun h => positive_values.2.2.1 h.2, fun h => ?_⟩
  exact mem_range_values.1 (h.1 ⟨2, rfl⟩)

/-- A cell with one positive tetrahedron is triangulated by it. -/
theorem isTriangulatedCell_simplex :
    IsTriangulatedCell
      (fun L : triangulation.Lift hyperbolicStructure => if L.tet = 0 then simplex else flat)
      (Set.range simplex) := by
  have hs : ∀ L : triangulation.Lift hyperbolicStructure,
      IsSolidIn (fun L : triangulation.Lift hyperbolicStructure =>
          if L.tet = 0 then simplex else flat) (Set.range simplex) L →
        L.tet = 0 := fun L hL => by
    by_contra h
    have := hL.2
    simp only [if_neg h] at this
    exact positive_values.2.2.2 this
  refine ⟨isRegular_range affineIndependent_values.1 (Set.ext fun R => ⟨?_, ?_⟩),
    fun L hL L' hL' _ =>
    (existsUnique_lift (0 : Fin 2)).unique (hs L hL) (hs L' hL')⟩
  · rintro ⟨L, hL, rfl⟩
    have := hs L hL
    simp [this]
  · rintro rfl
    refine ⟨doubleLift 0, ?_, by simp [doubleLift]⟩
    simp [IsSolidIn, doubleLift, positive_values.1]

/-- Two lifts on one simplex do not triangulate a cell. -/
theorem not_isTriangulatedCell_twice :
    ¬IsTriangulatedCell (fun _ : triangulation.Lift hyperbolicStructure => simplex)
      (Set.range simplex) := fun h => by
  have e := h.2 (x₁ := doubleLift 0) ⟨subset_rfl, positive_values.1⟩ (x₂ := doubleLift 1)
    ⟨subset_rfl, positive_values.1⟩ rfl
  exact absurd (congrArg Lift.tet e) (by decide)

/-- Without a positive tetrahedron a cell is not triangulated. -/
theorem not_isTriangulatedCell_empty :
    ¬IsTriangulatedCell
      (fun _ : triangulation.Lift hyperbolicStructure => simplex ∘ Equiv.swap 0 1)
      (Set.range simplex) := fun h => by
  refine not_isRegular_empty ?_
  convert h.1
  refine (Set.eq_empty_iff_forall_notMem.2 ?_).symm
  rintro R ⟨L, hL, -⟩
  exact positive_values.2.2.1 hL.2

/-! ### Layerings -/

/-- The two faces of a pillow carry triangulations of its polygon. -/
theorem isLayered_faces {v : T.Lift S → Fin 4 → OnePoint ℂ} {F : Set (OnePoint ℂ)}
    {X Y : Set (T.Lift S × Fin 4)} {l : List (T.Lift S)} (h : IsLayered v F X l Y) :
    IsPolygonTriangulation v F X ∧ IsPolygonTriangulation v F Y := by
  induction h with
  | nil hX hY _ => exact ⟨hX, hY⟩
  | cons hX _ _ _ _ _ _ ih => exact ⟨hX, ih.2⟩

/-- In a layered triangulation the vertices of a tetrahedron are four vertices of the polygon. -/
theorem isLayered_vertices {v : T.Lift S → Fin 4 → OnePoint ℂ} {F : Set (OnePoint ℂ)}
    {X Y : Set (T.Lift S × Fin 4)} {L : T.Lift S} {l : List (T.Lift S)}
    (h : IsLayered v F X (L :: l) Y) : Set.range (v L) ⊆ F := by
  cases h with
  | @cons _ _ _ _ s s' a a' hX hs hs' hne hg hg' hl =>
    rintro _ ⟨c, rfl⟩
    by_cases hc : c = a
    · exact (hX.2.2.1 s' hs').1 (hg'.2.2.symm ▸ ⟨c, hc ▸ hne, rfl⟩)
    · exact (hX.2.2.1 s hs).1 (hg.2.2.symm ▸ ⟨c, hc, rfl⟩)

/-- Each layer is a diagonal flip: the tetrahedron has four distinct vertices, and the two
triangles it covers have as their common edge the diagonal between those of its vertices that are
opposite to its exposed sides. -/
theorem isLayered_flipsDiagonal {v : T.Lift S → Fin 4 → OnePoint ℂ} {F : Set (OnePoint ℂ)}
    {X Y : Set (T.Lift S × Fin 4)} {L : T.Lift S} {l : List (T.Lift S)}
    (h : IsLayered v F X (L :: l) Y) :
    Function.Injective (v L) ∧ ∃ s ∈ X, ∃ s' ∈ X, ∃ a a' : Fin 4, a ≠ a' ∧
      IsGluedSide v s (L, a) ∧ IsGluedSide v s' (L, a') ∧
      sideVertices v s ∩ sideVertices v s' = v L '' {c | c ≠ a ∧ c ≠ a'} := by
  cases h with
  | @cons _ _ _ _ s s' a a' hX hs hs' hne hg hg' hl =>
    have h3 : ∀ b, (sideVertices v (L, b)).ncard = 3 := by
      intro b
      by_cases hb : b = a
      · rw [hb, ← hg.2.2]; exact (hX.2.2.1 s hs).2
      by_cases hb' : b = a'
      · rw [hb', ← hg'.2.2]; exact (hX.2.2.1 s' hs').2
      exact ((isLayered_faces hl).1.2.2.1 (L, b) (Or.inr ⟨rfl, hb, hb'⟩)).2
    have hi : Function.Injective (v L) := by
      intro x y he
      obtain ⟨b, hx, hy⟩ : ∃ b : Fin 4, x ≠ b ∧ y ≠ b := by
        clear * -
        revert x y
        decide
      exact Set.injOn_of_ncard_image_eq ((h3 b).trans (ncard_ne b).symm) (Set.toFinite _) hx hy he
    refine ⟨hi, s, hs, s', hs', a, a', hne, hg, hg', ?_⟩
    rw [hg.2.2, hg'.2.2]
    simp only [sideVertices]
    rw [← Set.image_inter hi]
    rfl

theorem neighbourSide_snd (L : triangulation.Lift hyperbolicStructure) (b : Fin 4) :
    (triangulation.neighbourSide L.tet b).2 = b := by
  rw [neighbourSide_triangulation]

/-- The two lifts are glued side to side. -/
theorem isGluedSide_values (w : Fin 4 → OnePoint ℂ)
    (L L' : triangulation.Lift hyperbolicStructure) (h : L'.tet ≠ L.tet) (b : Fin 4) :
    IsGluedSide (fun _ => w) (L, b) (L', b) :=
  ⟨(isGlued_values L L' b).2 h, neighbourSide_snd L b, rfl⟩

/-- The diagonals `0, 2` and `1, ∞` each triangulate the quadrilateral. -/
theorem isPolygonTriangulation_values (L : triangulation.Lift hyperbolicStructure) :
    IsPolygonTriangulation (fun _ => flat) (Set.range flat) {(L, 1), (L, 3)} ∧
      IsPolygonTriangulation (fun _ => flat) (Set.range flat) {(L, 0), (L, 2)} := by
  have key : ∀ b b' : Fin 4, (b, b') = (1, 3) ∨ (b, b') = (0, 2) →
      IsPolygonTriangulation (fun _ => flat) (Set.range flat) {(L, b), (L, b')} := by
    intro b b' h
    obtain ⟨hU, hI⟩ := flat_diagonals b b' h
    have hne : flat '' {a | a ≠ b} ≠ flat '' {a | a ≠ b'} := fun he => by
      have := injective_flat.mem_set_image.1 (he ▸ (Set.mem_image_of_mem flat
        (show b' ∈ {a | a ≠ b} by rcases h with h | h <;> cases h <;> decide)))
      exact this rfl
    refine ⟨by rw [Set.ncard_range_of_injective injective_flat, Nat.card_fin]; norm_num, ?_,
      fun s _ => ⟨Set.image_subset_range _ _, ncard_flat_image _⟩, ?_, ?_⟩
    · rintro s (rfl | rfl) t (rfl | rfl) he
      exacts [rfl, absurd he hne, absurd he.symm hne, rfl]
    · rw [Set.biUnion_insert, Set.biUnion_singleton]
      exact hU
    · rintro s (rfl | rfl) t (rfl | rfl)
      · rw [Set.inter_self, Set.inter_self]
      · exact hI
      · simp only [sideVertices]
        rw [Set.inter_comm, Set.inter_comm (flat '' _)]
        exact hI
      · rw [Set.inter_self, Set.inter_self]
  exact ⟨key 1 3 (Or.inl rfl), key 0 2 (Or.inr rfl)⟩

/-- A flat tetrahedron bridges between the two diagonals of the quadrilateral. -/
theorem isLayered_flip : ∀ L L' : triangulation.Lift hyperbolicStructure, L'.tet ≠ L.tet →
    IsLayered (fun _ => flat) (Set.range flat) {(L, 1), (L, 3)} [L'] {(L, 0), (L, 2)} := by
  intro L L' h
  refine IsLayered.cons (s := (L, 1)) (s' := (L, 3)) (a := 1) (a' := 3)
    (isPolygonTriangulation_values L).1 (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl)
    (by decide) (isGluedSide_values flat L L' h 1) (isGluedSide_values flat L L' h 3) ?_
  rw [show (({(L, 1), (L, 3)} : Set (triangulation.Lift hyperbolicStructure × Fin 4)) \
      {(L, 1), (L, 3)}) ∪ {x | x.1 = L' ∧ x.2 ≠ 1 ∧ x.2 ≠ 3} = {(L', 0), (L', 2)} by
    ext ⟨K, b⟩
    fin_cases b <;> simp]
  refine IsLayered.nil (isPolygonTriangulation_values L').2 (isPolygonTriangulation_values L).2 ?_
  rintro s (rfl | rfl)
  exacts [⟨_, Or.inl rfl, isGluedSide_values flat L' L h.symm 0⟩,
    ⟨_, Or.inr rfl, isGluedSide_values flat L' L h.symm 2⟩]

/-- Equal triangulations are bridged by no tetrahedron, unequal ones are not. -/
theorem isLayered_empty : ∀ L L' : triangulation.Lift hyperbolicStructure, L'.tet ≠ L.tet →
    IsLayered (fun _ => flat) (Set.range flat) {(L, 1), (L, 3)} [] {(L', 1), (L', 3)} ∧
      ¬IsLayered (fun _ => flat) (Set.range flat) {(L, 1), (L, 3)} [] {(L', 0), (L', 2)} := by
  intro L L' h
  refine ⟨IsLayered.nil (isPolygonTriangulation_values L).1 (isPolygonTriangulation_values L').1 ?_,
    fun hl => ?_⟩
  · rintro s (rfl | rfl)
    exacts [⟨_, Or.inl rfl, isGluedSide_values flat L L' h 1⟩,
      ⟨_, Or.inr rfl, isGluedSide_values flat L L' h 3⟩]
  · cases hl with
    | nil hX hY hg =>
      obtain ⟨s, hs, -, hsnd, -⟩ := hg (L, 1) (Or.inl rfl)
      rw [neighbourSide_snd] at hsnd
      rcases hs with rfl | rfl
      exacts [absurd hsnd (show (1 : Fin 4) ≠ 0 by decide),
        absurd hsnd (show (1 : Fin 4) ≠ 2 by decide)]

/-- One triangle is not a triangulation of the quadrilateral, nor is it bridged to one. -/
theorem not_isLayered_part : ∀ (L L' : triangulation.Lift hyperbolicStructure),
    ¬IsLayered (fun _ => flat) (Set.range flat) {(L, 1)} [] {(L', 1), (L', 3)} := by
  intro L L' h
  have hU := (isLayered_faces h).1.2.2.2.1
  rw [Set.biUnion_singleton] at hU
  have hB : kleinPoint (flat 1) ∈ convexHull ℝ (kleinPoint '' Set.range flat) :=
    subset_convexHull ℝ _ ⟨_, ⟨1, rfl⟩, rfl⟩
  rw [← hU] at hB
  let f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := 2 • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 -
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2
  have hsub : kleinPoint '' sideVertices (fun _ => flat) (L, 1) ⊆ {p | f p ≤ 1} := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have := congrFun kleinPoint_flat a
    simp only [Function.comp_apply] at this
    rw [Set.mem_ofPred_eq, this]
    fin_cases a <;> first | exact absurd rfl ha | (simp [f]; try norm_num)
  have := convexHull_min hsub (convex_halfSpace_le f.isLinear _) hB
  have h1 := congrFun kleinPoint_flat 1
  simp only [Function.comp_apply] at h1
  rw [Set.mem_ofPred_eq, h1] at this
  simp [f] at this

/-- Two overlapping triangles are not a triangulation: the sides omitting `2` and `∞` share an
edge of the quadrilateral, not a diagonal. -/
theorem not_isPolygonTriangulation_overlap (L : triangulation.Lift hyperbolicStructure) :
    ¬IsPolygonTriangulation (fun _ => flat) (Set.range flat) {(L, 2), (L, 3)} := by
  rintro ⟨-, -, -, -, hI⟩
  have hk : ∀ a, kleinPoint (flat a) =
      (![![0, 0, -1], ![1, 0, 0], ![4 / 5, 0, 3 / 5], ![0, 0, 1]] : Fin 4 → Fin 3 → ℝ) a :=
    congrFun kleinPoint_flat
  have m : ∀ b a : Fin 4, a ≠ b →
      kleinPoint (flat a) ∈ kleinPoint '' sideVertices (fun _ => flat) (L, b) :=
    fun b a h => ⟨_, ⟨a, h, rfl⟩, rfl⟩
  have h2 : (2 / 3 : ℝ) • kleinPoint (flat 1) + (1 / 3 : ℝ) • kleinPoint (flat 3) ∈
      convexHull ℝ (kleinPoint '' sideVertices (fun _ => flat) (L, 2)) :=
    (convex_convexHull ℝ _) (subset_convexHull ℝ _ (m 2 1 (by decide)))
      (subset_convexHull ℝ _ (m 2 3 (by decide))) (by norm_num) (by norm_num) (by norm_num)
  have h3 : (1 / 6 : ℝ) • kleinPoint (flat 0) + (5 / 6 : ℝ) • kleinPoint (flat 2) ∈
      convexHull ℝ (kleinPoint '' sideVertices (fun _ => flat) (L, 3)) :=
    (convex_convexHull ℝ _) (subset_convexHull ℝ _ (m 3 0 (by decide)))
      (subset_convexHull ℝ _ (m 3 2 (by decide))) (by norm_num) (by norm_num) (by norm_num)
  have e : (1 / 6 : ℝ) • kleinPoint (flat 0) + (5 / 6 : ℝ) • kleinPoint (flat 2) =
      (2 / 3 : ℝ) • kleinPoint (flat 1) + (1 / 3 : ℝ) • kleinPoint (flat 3) := by
    simp only [hk]
    ext j
    fin_cases j <;> simp <;> norm_num
  rw [e] at h3
  let f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2 -
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0
  have hsub : kleinPoint '' (sideVertices (fun _ => flat) (L, 2) ∩
      sideVertices (fun _ => flat) (L, 3)) ⊆ {p | f p ≤ -1} := by
    rintro _ ⟨_, ⟨⟨a, ha, rfl⟩, ⟨a', ha', he⟩⟩, rfl⟩
    obtain rfl := injective_flat he
    rw [Set.mem_ofPred_eq, hk]
    fin_cases a' <;>
      first | exact absurd rfl ha | exact absurd rfl ha' | simp [f]
  have := convexHull_min hsub (convex_halfSpace_le f.isLinear _)
    (hI (L, 2) (Or.inl rfl) (L, 3) (Or.inr rfl) ⟨h2, h3⟩)
  simp [f, hk] at this
  norm_num at this

/-- No tetrahedron is laid on a triangle: a single side cannot be two. -/
theorem not_isLayered_once : ∀ (w : Fin 4 → OnePoint ℂ)
    (L L' : triangulation.Lift hyperbolicStructure) (F : Set (OnePoint ℂ))
    (Y : Set (triangulation.Lift hyperbolicStructure × Fin 4)),
    ¬IsLayered (fun _ => w) F {(L, 2)} [L'] Y := by
  intro w L L' F Y h
  cases h with
  | cons hX hs hs' hne hg hg' hl =>
    obtain rfl := Set.mem_singleton_iff.1 hs
    obtain rfl := Set.mem_singleton_iff.1 hs'
    exact hne (hg.2.1.symm.trans hg'.2.1)

/-- A tetrahedron with a vertex outside the polygon is not laid on it. -/
theorem not_isLayered_outside : ∀ L L' : triangulation.Lift hyperbolicStructure,
    ¬∃ Y, IsLayered (fun _ => reflected) (Set.range simplex) {(L, 2), (L, 3)} [L'] Y := by
  rintro L L' ⟨Y, h⟩
  exact mem_range_values.1 (isLayered_vertices h ⟨2, rfl⟩)

/-- The tetrahedra of a layered triangulation are flat: none is positively oriented. -/
theorem isLayered_flat {v : T.Lift S → Fin 4 → OnePoint ℂ} {F : Set (OnePoint ℂ)}
    {X Y : Set (T.Lift S × Fin 4)} {L : T.Lift S} {l : List (T.Lift S)}
    (h : IsLayered v F X l Y) (hL : L ∈ l) :
    Set.range (v L) ⊆ F ∧ ¬IsPositiveTetrahedron (v L) :=
  ⟨FurtherTheory.range_subset_of_mem h hL, FurtherTheory.not_isPositive_of_mem h hL⟩

/-- A triangle has only the empty layering: pillows are inserted between non-triangular faces. -/
theorem isLayered_triangle {v : T.Lift S → Fin 4 → OnePoint ℂ} {F : Set (OnePoint ℂ)}
    (hF : F.ncard = 3) {X Y : Set (T.Lift S × Fin 4)} {l : List (T.Lift S)}
    (h : IsLayered v F X l Y) : l = [] :=
  FurtherTheory.eq_nil_of_isLayered hF h

/-- A face whose sides on one cell are glued to no solid tetrahedron of the other is not
bridged. -/
theorem not_isBridge_unglued :
    ¬IsBridge (fun L : triangulation.Lift hyperbolicStructure =>
        if L.tet = 0 then simplex else flat) (Set.range simplex) (Set.range reflected) [] := by
  intro h
  obtain ⟨-, -, -, hU, -⟩ := (isLayered_faces h).2
  have he : sidesAlong (fun L : triangulation.Lift hyperbolicStructure =>
      if L.tet = 0 then simplex else flat) (Set.range reflected) (Set.range simplex) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun s hs => ?_
    obtain ⟨⟨hr, hp⟩, -⟩ := hs
    dsimp only at hr hp
    split_ifs at hr hp
    · exact mem_range_values.2.1 (hr ⟨2, rfl⟩)
    · exact positive_values.2.2.2 hp
  rw [he, Set.biUnion_empty, eq_comm, convexHull_eq_empty, Set.image_eq_empty] at hU
  exact (hU.subset ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩ : ((0 : ℂ) : OnePoint ℂ) ∈ (∅ : Set (OnePoint ℂ)))

/-- When the tetrahedra of the first face lie outside the pillow, each flip has a tetrahedron of
its own: none is laid twice. -/
theorem isLayered_nodup {v : T.Lift S → Fin 4 → OnePoint ℂ} {F : Set (OnePoint ℂ)}
    {X Y : Set (T.Lift S × Fin 4)} {l : List (T.Lift S)} (h : IsLayered v F X l Y)
    (hX : ∀ s ∈ X, s.1 ∉ l) : l.Nodup :=
  (FurtherTheory.nodup_of_isLayered h {K | K ∉ l} ∅ (fun _ hK h => h hK)
    (fun s hs => Or.inr (hX s hs)) fun _ hK => hK.elim).1

/-- The tetrahedra glued on are new: when each tetrahedron at the first face has a vertex off the
polygon, as in a bridge, none of these is glued on, and no other twice. -/
theorem isLayered_new {v : T.Lift S → Fin 4 → OnePoint ℂ} {F : Set (OnePoint ℂ)}
    {X Y : Set (T.Lift S × Fin 4)} {l : List (T.Lift S)} (h : IsLayered v F X l Y)
    (hX : ∀ s ∈ X, ¬Set.range (v s.1) ⊆ F) : l.Nodup ∧ ∀ s ∈ X, s.1 ∉ l :=
  have hl := fun s hs hL => hX s hs (isLayered_flat h hL).1
  ⟨isLayered_nodup h hl, hl⟩

/-- In the pentagon `-1, 0, 1, 2, ∞` a flip replaces two triangles and keeps the third, which is
glued to the other face as it is. -/
theorem isLayered_pentagon :
    ∃ (L : FurtherTheory.PillowBall.triangulation.Lift hyperbolicStructure)
      (X Y : Set (FurtherTheory.PillowBall.triangulation.Lift hyperbolicStructure × Fin 4)),
      IsLayered (fun L : FurtherTheory.PillowBall.triangulation.Lift hyperbolicStructure =>
          FurtherTheory.PillowBall.pentagon L.tet)
        (Set.range FurtherTheory.PillowBall.corners) X [L] Y :=
  ⟨_, _, _, FurtherTheory.PillowBall.isLayered_pentagon⟩

/-- Two flips in the pentagon, one on the other, by two tetrahedra that carry no triangle of the two
faces. -/
theorem isLayered_two :
    ∃ (L L' : FurtherTheory.PillowBall.triangulation.Lift hyperbolicStructure)
      (X Y : Set (FurtherTheory.PillowBall.triangulation.Lift hyperbolicStructure × Fin 4)),
      IsLayered (fun L : FurtherTheory.PillowBall.triangulation.Lift hyperbolicStructure =>
          FurtherTheory.PillowBall.pentagon L.tet)
        (Set.range FurtherTheory.PillowBall.corners) X [L, L'] Y ∧ ∀ s ∈ X ∪ Y, s.1 ∉ [L, L'] :=
  FurtherTheory.PillowBall.exists_isLayered_pentagon_two

/-- The tetrahedra of a bridge are distinct: no lift is laid twice in one pillow. -/
theorem isBridge_nodup {v : T.Lift S → Fin 4 → OnePoint ℂ} {P P' : Set (OnePoint ℂ)}
    {l : List (T.Lift S)} (h : IsBridge v P P' l) : l.Nodup :=
  FurtherTheory.nodup_of_isBridge h

/-! ### Filling -/

/-- The vertices given to the lifts: `0, 1, i, ∞` and its reflection. -/
abbrev twoCells (L : triangulation.Lift hyperbolicStructure) : Fin 4 → OnePoint ℂ :=
  if L.tet = 0 then simplex else reflected

theorem isSolidIn_twoCells (P : Set (OnePoint ℂ)) (L : triangulation.Lift hyperbolicStructure) :
    IsSolidIn twoCells P L ↔ Set.range (twoCells L) ⊆ P := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  unfold twoCells
  split_ifs
  exacts [positive_values.1, positive_values.2.1]

theorem tet_of_solid {L : triangulation.Lift hyperbolicStructure} :
    (IsSolidIn twoCells (Set.range simplex) L ↔ L.tet = 0) ∧
      (IsSolidIn twoCells (Set.range reflected) L ↔ L.tet = 1) := by
  simp only [isSolidIn_twoCells, twoCells]
  constructor
  · by_cases h : L.tet = 0
    · simp [h]
    · simp only [h, if_false, iff_false]
      exact fun hs => mem_range_values.1 (hs ⟨2, rfl⟩)
  · by_cases h : L.tet = 0
    · simp only [if_pos h, show L.tet ≠ 1 by rw [h]; decide, iff_false]
      exact fun hs => mem_range_values.2.1 (hs ⟨2, rfl⟩)
    · simp only [if_neg h, subset_rfl, true_iff]
      revert h
      generalize L.tet = t
      revert t; decide

/-- The common face of the two cells is the one side of the tetrahedron in the first cell along
the second. -/
theorem sidesAlong_values :
    sidesAlong (fun L : triangulation.Lift hyperbolicStructure =>
        if L.tet = 0 then simplex else reflected) (Set.range simplex) (Set.range reflected) =
      {(doubleLift 0, 2)} := by
  refine Set.ext fun ⟨L, b⟩ => ⟨fun h => ?_, ?_⟩
  · have hL : L = doubleLift 0 :=
      (eq_doubleLift L).trans (congrArg doubleLift (tet_of_solid.1.1 h.1))
    subst hL
    by_contra hb
    exact mem_range_values.2.1 (h.2 2 fun e => hb (by rw [Set.mem_singleton_iff, e]))
  · rintro ⟨⟩
    refine ⟨tet_of_solid.1.2 rfl, fun a ha => ?_⟩
    fin_cases a
    exacts [⟨1, rfl⟩, ⟨0, rfl⟩, absurd rfl ha, ⟨3, rfl⟩]

/-- Two cells with a common face are filled by the two lifts, with empty bridges. -/
theorem isFilled_twoCells :
    IsFilled (fun L : triangulation.Lift hyperbolicStructure =>
        if L.tet = 0 then simplex else reflected)
      {Set.range simplex, Set.range reflected} := by
  have hbridge : ∀ P P' : Set (OnePoint ℂ),
      P = Set.range simplex ∧ P' = Set.range reflected ∨
        P = Set.range reflected ∧ P' = Set.range simplex → IsBridge twoCells P P' [] := by
    intro P P' hP
    have hs : ∀ t : Fin 2, ∀ Q Q' : Set (OnePoint ℂ),
        Q = Set.range (twoCells (doubleLift t)) ∧ Q' = Set.range (twoCells (doubleLift (1 - t))) →
        sidesAlong twoCells Q Q' = {(doubleLift t, 2)} ∧
          Q ∩ Q' = sideVertices twoCells (doubleLift t, 2) := by
      rintro t Q Q' ⟨rfl, rfl⟩
      have hQ' : ∀ a, twoCells (doubleLift t) a ∈ Set.range (twoCells (doubleLift (1 - t))) ↔
          a ≠ 2 := by
        intro a
        fin_cases t <;> fin_cases a <;>
          simp [twoCells, doubleLift, simplex, reflected, Complex.ext_iff] <;> norm_num
      refine ⟨Set.ext fun x => ⟨fun hx => ?_, ?_⟩, Set.ext fun p => ⟨?_, ?_⟩⟩
      · obtain ⟨L, b⟩ := x
        have hL : L = doubleLift t := by
          refine (eq_doubleLift L).trans (congrArg doubleLift ?_)
          fin_cases t
          exacts [tet_of_solid.1.1 hx.1, tet_of_solid.2.1 hx.1]
        subst hL
        by_contra hb
        exact (hQ' 2).1 (hx.2 2 fun h2 => hb (by rw [Set.mem_singleton_iff, h2])) rfl
      · rintro rfl
        exact ⟨(isSolidIn_twoCells _ _).2 subset_rfl, fun a ha => (hQ' a).2 ha⟩
      · rintro ⟨⟨a, rfl⟩, h⟩
        exact ⟨a, (hQ' a).1 h, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a, rfl⟩, (hQ' a).2 ha⟩
    obtain ⟨t, hP⟩ : ∃ t : Fin 2, P = Set.range (twoCells (doubleLift t)) ∧
        P' = Set.range (twoCells (doubleLift (1 - t))) := by
      rcases hP with h | h
      exacts [⟨0, h⟩, ⟨1, h⟩]
    obtain ⟨hX, hF⟩ := hs t P P' hP
    obtain ⟨hY, hF'⟩ := hs (1 - t) P' P ⟨hP.2, by rw [sub_sub_cancel]; exact hP.1⟩
    rw [IsBridge, hX, hY]
    have htri : ∀ t' : Fin 2, P ∩ P' = sideVertices twoCells (doubleLift t', 2) →
        IsPolygonTriangulation twoCells (P ∩ P') {(doubleLift t', 2)} := by
      intro t' he
      have hinj : Function.Injective (twoCells (doubleLift t')) := by
        intro a b
        fin_cases t' <;> fin_cases a <;> fin_cases b <;>
          simp [twoCells, doubleLift, simplex, reflected, Complex.ext_iff]
      have h3 : (P ∩ P').ncard = 3 := by
        rw [he, sideVertices, Set.ncard_image_of_injective _ hinj, ncard_ne]
      refine ⟨h3.ge, Set.injOn_singleton _ _, ?_, by rw [Set.biUnion_singleton, he], ?_⟩
      · rintro _ rfl
        exact ⟨he.ge, by rw [← he, h3]⟩
      · rintro _ rfl _ rfl
        simp
    refine IsLayered.nil (htri t hF) (htri _ (Set.inter_comm P P' ▸ hF')) ?_
    rintro _ rfl
    refine ⟨_, rfl, (isGlued_values _ _ _).2 ?_, neighbourSide_snd _ _,
      hF.symm.trans ((Set.inter_comm P P').trans hF')⟩
    show (1 : Fin 2) - t ≠ t
    clear * -
    revert t; decide
  refine ⟨?_, ?_, fun L => Or.inl ?_⟩
  · rintro P (rfl | rfl)
    · refine ⟨isRegular_range affineIndependent_values.1 (Set.ext fun R => ⟨?_, ?_⟩),
        fun L hL L' hL' _ => (existsUnique_lift 0).unique (tet_of_solid.1.1 hL)
          (tet_of_solid.1.1 hL')⟩
      · rintro ⟨L, hL, rfl⟩
        simp [tet_of_solid.1.1 hL]
      · rintro rfl
        exact ⟨doubleLift 0, tet_of_solid.1.2 rfl, rfl⟩
    · refine ⟨isRegular_range affineIndependent_values.2 (Set.ext fun R => ⟨?_, ?_⟩),
        fun L hL L' hL' _ => (existsUnique_lift 1).unique (tet_of_solid.2.1 hL)
          (tet_of_solid.2.1 hL')⟩
      · rintro ⟨L, hL, rfl⟩
        simp [tet_of_solid.2.1 hL]
      · rintro rfl
        exact ⟨doubleLift 1, tet_of_solid.2.2 rfl, rfl⟩
  · rintro P (rfl | rfl) P' (rfl | rfl) hne -
    exacts [absurd rfl hne, ⟨[], hbridge _ _ (Or.inl ⟨rfl, rfl⟩)⟩,
      ⟨[], hbridge _ _ (Or.inr ⟨rfl, rfl⟩)⟩, absurd rfl hne]
  · by_cases h : L.tet = 0
    · exact ⟨_, Or.inl rfl, tet_of_solid.1.2 h⟩
    · refine ⟨_, Or.inr rfl, tet_of_solid.2.2 ?_⟩
      revert h
      generalize L.tet = t
      revert t; decide

/-- A non-empty pillow is accepted: two square pyramids, each cut into two tetrahedra along
different diagonals of their common face, are filled by these four lifts and one flat lift, which
is solid in neither and bridges between the diagonals. -/
theorem isFilled_pillow :
    IsFilled (fun L : FurtherTheory.PillowBall.triangulation.Lift hyperbolicStructure =>
        FurtherTheory.PillowBall.vertices L.tet)
        {FurtherTheory.PillowBall.upper, FurtherTheory.PillowBall.lower} ∧
      ∃ L : FurtherTheory.PillowBall.triangulation.Lift hyperbolicStructure,
        IsBridge (fun L : FurtherTheory.PillowBall.triangulation.Lift hyperbolicStructure =>
            FurtherTheory.PillowBall.vertices L.tet)
          FurtherTheory.PillowBall.upper FurtherTheory.PillowBall.lower [L] ∧
        ¬IsPositiveTetrahedron (FurtherTheory.PillowBall.vertices L.tet) :=
  FurtherTheory.PillowBall.isFilled_pillow

/-- A face between two cells that is not bridged is refused. -/
theorem not_isFilled_unbridged :
    ¬IsFilled (fun L : triangulation.Lift hyperbolicStructure =>
        if L.tet = 0 then simplex else reflected)
      {Set.range simplex, Set.range reflected,
        {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty}} := by
  rintro ⟨-, hb, -⟩
  set P₃ : Set (OnePoint ℂ) := {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty}
  have hsub : P₃ ⊆ Set.range simplex := by
    rintro p (rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩]
  have hne : Set.range simplex ≠ P₃ := fun h => mem_range_values.2.2 (h.subset ⟨2, rfl⟩)
  have h3 : Set.range simplex ∩ P₃ = P₃ := Set.inter_eq_self_of_subset_right hsub
  obtain ⟨l, hl⟩ := hb _ (Set.mem_insert _ _) P₃
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)) hne
    (by rw [h3, Set.ncard_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩])
  obtain ⟨-, -, -, hU, -⟩ := (isLayered_faces hl).2
  have he : sidesAlong twoCells P₃ (Set.range simplex) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun s hs => ?_
    have hr := hs.1.1
    unfold twoCells at hr
    split_ifs at hr
    · exact mem_range_values.2.2 (hr ⟨2, rfl⟩)
    · exact mem_range_values.1 (hsub (hr ⟨2, rfl⟩))
  rw [show sidesAlong (fun L : triangulation.Lift hyperbolicStructure =>
      if L.tet = 0 then simplex else reflected) P₃ (Set.range simplex) = ∅ from he,
    Set.biUnion_empty, eq_comm, convexHull_eq_empty, Set.image_eq_empty, h3] at hU
  exact (Set.insert_nonempty _ _).ne_empty hU

/-- A common face with four vertices must be bridged as well. -/
theorem not_isFilled_fourPoints :
    ¬IsFilled (fun L : triangulation.Lift hyperbolicStructure =>
        if L.tet = 0 then simplex else reflected)
      {Set.range simplex, Set.range simplex ∪ Set.range reflected} := by
  rintro ⟨-, hb, -⟩
  have hne : Set.range simplex ∪ Set.range reflected ≠ Set.range simplex := fun h =>
    mem_range_values.1 (h.subset (Or.inr ⟨2, rfl⟩))
  have h4 : (Set.range simplex ∪ Set.range reflected) ∩ Set.range simplex = Set.range simplex :=
    Set.inter_eq_self_of_subset_right Set.subset_union_left
  have hinj : Function.Injective simplex := fun a b => by
    fin_cases a <;> fin_cases b <;> simp [simplex, Complex.ext_iff]
  obtain ⟨l, hl⟩ := hb _ (Set.mem_insert_of_mem _ rfl) _ (Set.mem_insert _ _) hne
    (by rw [h4, Set.ncard_range_of_injective hinj, Nat.card_fin]; norm_num)
  obtain ⟨-, hI, -⟩ := (isLayered_faces hl).1
  have m : ∀ t : Fin 2, ((doubleLift t, 2) : triangulation.Lift hyperbolicStructure × Fin 4) ∈
      sidesAlong twoCells (Set.range simplex ∪ Set.range reflected) (Set.range simplex) := by
    intro t
    fin_cases t
    · exact ⟨⟨Set.subset_union_left, positive_values.1⟩, fun a _ => ⟨a, rfl⟩⟩
    · refine ⟨⟨Set.subset_union_right, positive_values.2.1⟩, fun a ha => ?_⟩
      fin_cases a
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩, absurd rfl ha, ⟨3, rfl⟩]
  have e := hI (m 0) (m 1) (Set.ext fun p => ⟨?_, ?_⟩)
  · exact absurd (congrArg (fun s => s.1.tet) e) (by decide)
  all_goals
    rintro ⟨a, ha, rfl⟩
    fin_cases a
    exacts [⟨1, by decide, rfl⟩, ⟨0, by decide, rfl⟩, absurd rfl ha, ⟨3, by decide, rfl⟩]

/-- A lift in no cell and no bridge is refused. -/
theorem not_isFilled_unplaced :
    ¬IsFilled (fun L : triangulation.Lift hyperbolicStructure =>
        if L.tet = 0 then simplex else flat) {Set.range simplex} := by
  rintro ⟨-, -, h⟩
  rcases h (doubleLift 1) with ⟨P, -, -, hp⟩ | ⟨P, rfl, P', rfl, hne, -⟩
  · exact positive_values.2.2.2 (by simpa [doubleLift] using hp)
  · exact hne rfl

/-- When the cells are filled, each lift is either solid in a cell or flat with all its vertices in
a common face of two cells, and that face has at least four vertices. -/
theorem isFilled_flat_in_face {v : T.Lift S → Fin 4 → OnePoint ℂ} {C : Set (Set (OnePoint ℂ))}
    (h : IsFilled v C) (L : T.Lift S) :
    (IsPositiveTetrahedron (v L) ∧ ∃ P ∈ C, Set.range (v L) ⊆ P) ∨
      (¬IsPositiveTetrahedron (v L) ∧
        ∃ P ∈ C, ∃ P' ∈ C, P ≠ P' ∧ 4 ≤ (P ∩ P').ncard ∧ Set.range (v L) ⊆ P ∩ P') := by
  rcases h.2.2 L with ⟨P, hP, hr, hp⟩ | ⟨P, hP, P', hP', hne, h3, l, hl, hL⟩
  · exact Or.inl ⟨hp, P, hP, hr⟩
  · obtain ⟨hr, hp⟩ := isLayered_flat hl hL
    refine Or.inr ⟨hp, P, hP, P', hP', hne, h3.lt_of_ne' fun e => ?_, hr⟩
    rw [isLayered_triangle e hl] at hL
    exact List.not_mem_nil hL

/-- A negatively oriented lift on the simplex of a cell is refused, though it lies in the cell. -/
theorem not_isFilled_negative :
    ¬IsFilled (fun L : triangulation.Lift hyperbolicStructure =>
        if L.tet = 0 then simplex else simplex ∘ Equiv.swap 0 1) {Set.range simplex} := by
  rintro ⟨-, -, h⟩
  rcases h (doubleLift 1) with ⟨P, -, -, hp⟩ | ⟨P, rfl, P', rfl, hne, -⟩
  · exact positive_values.2.2.1 (by simpa [doubleLift] using hp)
  · exact hne rfl

/-- The doubled ball, which has finite vertices, is not subordinate. -/
theorem not_isSubordinate_double : ¬triangulation.IsSubordinate hyperbolicStructure :=
  fun h => absurd (h.1.1 0 1) (by decide)

/-- In a subordinate triangulation the ideal vertices of the lifts are determined. -/
theorem isSubordinate_vertices (h : T.IsSubordinate S) :
    ∃! v : T.Lift S → Fin 4 → OnePoint ℂ, ∀ L : T.Lift S, L.HasIdealVertices (v L) := by
  obtain ⟨-, k, g, v, -, hv, -⟩ := h
  exact ⟨v, hv, fun v' hv' => funext fun L => hasIdealVertices_unique L (hv' L) (hv L)⟩

/-- The common volume, the order of the cusps and the lifts chosen for their neighbourhoods do
not matter: the ideal vertices fill the cells of every system of equal volume. -/
theorem isSubordinate_any_system (hS : S.IsOriented) (h : T.IsSubordinate S) {k : ℕ}
    {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ} (hg : S.IsEqualVolumeSystem g)
    {v : T.Lift S → Fin 4 → OnePoint ℂ} (hv : ∀ L : T.Lift S, L.HasIdealVertices (v L)) :
    IsFilled v {P | S.IsCanonicalCell g P} := by
  obtain ⟨-, k', g', v', hg', hv', hfill⟩ := h
  rw [show {P | S.IsCanonicalCell g P} = {P | S.IsCanonicalCell g' P} from Set.ext fun P =>
      SpineCalculus.EpsteinPenner.isCanonicalCell_iff_of_isEqualVolumeSystem hS hg' hg P,
    show v = v' from funext fun L => hasIdealVertices_unique L (hv L) (hv' L)]
  exact hfill

/-- One system of equal volume decides whether a triangulation is subordinate: if the cells of
this one are not filled, no other choice of the neighbourhoods makes it subordinate. -/
theorem isSubordinate_iff_of_system (hS : S.IsOriented) (hT : T.IsOrientedIdeal) {k : ℕ}
    {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ} (hg : S.IsEqualVolumeSystem g)
    {v : T.Lift S → Fin 4 → OnePoint ℂ} (hv : ∀ L : T.Lift S, L.HasIdealVertices (v L)) :
    T.IsSubordinate S ↔ IsFilled v {P | S.IsCanonicalCell g P} :=
  ⟨fun h => isSubordinate_any_system hS h hg hv, fun h => ⟨hT, k, g, v, hg, hv, h⟩⟩

/-- A subordinate triangulation with a lift needs a structure oriented by hyperbolic space: an
orientation-reversing deck transformation would make a solid tetrahedron negative. -/
theorem isSubordinate_isOriented (h : T.IsSubordinate S) (L : T.Lift S) : S.IsOriented := by
  obtain ⟨-, k, g, v, -, hv, hfill⟩ := h
  exact FurtherTheory.isOriented_of_isFilled hv hfill L

/-- The lifts of one tetrahedron of a subordinate triangulation differ by Möbius transformations,
so they have the same shape at each edge and one is solid when the other is. -/
theorem isSubordinate_shape (h : T.IsSubordinate S) {L L' : T.Lift S} (he : L'.tet = L.tet)
    {w w' : Fin 4 → OnePoint ℂ} (hw : L.HasIdealVertices w) (hw' : L'.HasIdealVertices w') :
    (∀ π : Equiv.Perm (Fin 4), shapeParameter (w' ∘ π) = shapeParameter (w ∘ π)) ∧
      (IsPositiveTetrahedron w' ↔ IsPositiveTetrahedron w) := by
  obtain ⟨γ, ⟨hγ, hx⟩, -⟩ := L.existsUnique_deck L' he
  obtain ⟨A, rfl⟩ := isSubordinate_isOriented h L hγ
  obtain rfl : w' = fun a => moebiusAtInfinity A (w a) :=
    (hasIdealVertices_unique L' hw' (FurtherTheory.hasIdealVertices_of_deck hx hw)).trans
      (funext fun a => sphereMap_moebius A (w a))
  exact ⟨fun π => shapeParameter_smul A _,
    FurtherTheory.isPositiveTetrahedron_moebiusAtInfinity_iff A w⟩

/-- Each tetrahedron of a subordinate triangulation is a positive ideal tetrahedron or a flat one
whose two diagonals, four different ends, cross: the angle `π` at these two opposite edges and
`0` at the other four. -/
theorem isSubordinate_semiAngle (h : T.IsSubordinate S) (L : T.Lift S) {w : Fin 4 → OnePoint ℂ}
    (hw : L.HasIdealVertices w) :
    IsPositiveTetrahedron w ∨ (¬IsPositiveTetrahedron w ∧ Function.Injective w ∧
      ∃ a a' b c : Fin 4, [a, a', b, c].Nodup ∧
        (segment ℝ (kleinPoint (w b)) (kleinPoint (w c)) ∩
          segment ℝ (kleinPoint (w a)) (kleinPoint (w a'))).Nonempty) := by
  obtain ⟨-, k, g, v, -, hv, hfill⟩ := h
  obtain rfl : w = v L := hasIdealVertices_unique L hw (hv L)
  rcases hfill.2.2 L with ⟨P, -, -, hp⟩ | ⟨P, -, P', -, -, -, l, hl, hL⟩
  · exact Or.inl hp
  · obtain ⟨a, a', b, c, hnd, hinj, hx⟩ := FurtherTheory.diagonals_cross hl hL
    exact Or.inr ⟨(isLayered_flat hl hL).2, hinj, a, a', b, c, hnd, hx⟩

/-- Pillows stand only between faces with at least four sides: if no two cells have four common
vertices, every tetrahedron of a subordinate triangulation is solid. -/
theorem isSubordinate_triangles (hS : S.IsOriented) (h : T.IsSubordinate S) {k : ℕ}
    {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ} (hg : S.IsEqualVolumeSystem g)
    (h3 : ∀ P P', S.IsCanonicalCell g P → S.IsCanonicalCell g P' → P ≠ P' →
      (P ∩ P').ncard < 4) (L : T.Lift S) :
    ∃ P, S.IsCanonicalCell g P ∧ ∃ w, L.HasIdealVertices w ∧ IsPositiveTetrahedron w ∧
      Set.range w ⊆ P := by
  obtain ⟨v, hv, -⟩ := isSubordinate_vertices h
  rcases isFilled_flat_in_face (isSubordinate_any_system hS h hg hv) L with
    ⟨hp, P, hP, hr⟩ | ⟨-, P, hP, P', hP', hne, h4, -⟩
  · exact ⟨P, hP, v L, hv L, hp, hr⟩
  · exact absurd h4 (h3 P P' hP hP' hne).not_ge

/-- A triangulation is subordinate when its lifts are the cells of the canonical decomposition,
all positive, and two that have a face in common are glued along it. -/
theorem isSubordinate_cells (hT : T.IsOrientedIdeal) {k : ℕ}
    {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ} {v : T.Lift S → Fin 4 → OnePoint ℂ}
    (hg : S.IsEqualVolumeSystem g) (hv : ∀ L : T.Lift S, L.HasIdealVertices (v L))
    (hpos : ∀ L, IsPositiveTetrahedron (v L))
    (hcell : ∀ P, S.IsCanonicalCell g P ↔ ∃ L, Set.range (v L) = P)
    (hinj : Function.Injective fun L => Set.range (v L))
    (hglue : ∀ L L' b, L ≠ L' → sideVertices v (L, b) ⊆ Set.range (v L') →
      ∃ b', IsGluedSide v (L, b) (L', b')) :
    T.IsSubordinate S :=
  isSubordinate_of_cells hT hg hv hpos hcell hinj hglue

/-- Eight tetrahedra, four around a diagonal of each of two regular ideal octahedra, make a
manifold with one torus of boundary and a complete hyperbolic structure of finite volume on its
interior, and are subordinate: each cell of the canonical decomposition is an octahedron with its
regular triangulation, and every bridge is empty. -/
theorem exists_isSubordinate_octahedra :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3)
          (GluedSpace FurtherTheory.OctahedralKnot.pairing
            FurtherTheory.OctahedralKnot.glueMap fun _ _ => True))
      (S : CompleteStructure ↥((𝓡∂ 3).interior
          (GluedSpace FurtherTheory.OctahedralKnot.pairing
            FurtherTheory.OctahedralKnot.glueMap fun _ _ => True))),
      S.volume < ⊤ ∧ FurtherTheory.OctahedralKnot.triangulation.IsSubordinate S :=
  FurtherTheory.OctahedralKnot.exists_isSubordinate

/-- The dihedral angles of the lifts of the subordinate triangulation by eight tetrahedra form a
semi-angle structure: `π / 2` at the diagonal and its opposite edge and `π / 4` elsewhere, `π` at
each vertex and `2π` around each edge. -/
theorem exists_isSubordinate_angles :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3)
          (GluedSpace FurtherTheory.OctahedralKnot.pairing
            FurtherTheory.OctahedralKnot.glueMap fun _ _ => True))
      (S : CompleteStructure ↥((𝓡∂ 3).interior
          (GluedSpace FurtherTheory.OctahedralKnot.pairing
            FurtherTheory.OctahedralKnot.glueMap fun _ _ => True))),
      S.volume < ⊤ ∧ FurtherTheory.OctahedralKnot.triangulation.IsSubordinate S ∧
        ∀ (L : FurtherTheory.OctahedralKnot.triangulation.Lift S) (w : Fin 4 → OnePoint ℂ),
          L.HasIdealVertices w → ∀ π : Equiv.Perm (Fin 4),
            |Complex.arg (shapeParameter (w ∘ π))| =
              FurtherTheory.OctahedralAngles.angle (TetEdge.join (π 0) (π 1)) :=
  FurtherTheory.OctahedralAngles.exists_isSubordinate_angles

/-- The angle is `π / 2` at the diagonal `0 3` and at `1 2`, and `π / 4` at the other edges. -/
theorem angle_values :
    FurtherTheory.OctahedralAngles.angle ⟨{0, 3}, rfl⟩ = Real.pi / 2 ∧
      FurtherTheory.OctahedralAngles.angle ⟨{1, 2}, rfl⟩ = Real.pi / 2 ∧
      ∀ s : TetEdge, s.1 ≠ {0, 3} → s.1 ≠ {1, 2} →
        FurtherTheory.OctahedralAngles.angle s = Real.pi / 4 := by
  simp only [FurtherTheory.OctahedralAngles.angle, FurtherTheory.OctahedralAngles.quarters]
  refine ⟨?_, ?_, fun s h h' => by simp [h, h']⟩ <;> simp <;> ring

open Classical in
/-- These angles add up to `π` at each vertex and to `2π` around each edge. -/
theorem sum_angles_octahedra :
    (∀ a : Fin 4, ∑ s : TetEdge with a ∈ s.1, FurtherTheory.OctahedralAngles.angle s = Real.pi) ∧
      ∀ e : FurtherTheory.OctahedralKnot.triangulation.Edge,
        ∑ t, ∑ s : TetEdge with FurtherTheory.OctahedralKnot.triangulation.edge t s = e,
          FurtherTheory.OctahedralAngles.angle s = 2 * Real.pi :=
  ⟨FurtherTheory.OctahedralAngles.sum_vertex, FurtherTheory.OctahedralAngles.sum_edge⟩

/-- A flat tetrahedron inside a polyhedron is refused: after a 2–3 move within one octahedron the
triangulation of that manifold is still oriented and ideal, and each of its lifts has ideal
vertices among those of one cell, but it is not subordinate. -/
theorem exists_not_isSubordinate_flat :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3)
          (GluedSpace FurtherTheory.OctahedralKnot.pairing
            FurtherTheory.OctahedralKnot.glueMap fun _ _ => True))
      (S : CompleteStructure ↥((𝓡∂ 3).interior
          (GluedSpace FurtherTheory.OctahedralKnot.pairing
            FurtherTheory.OctahedralKnot.glueMap fun _ _ => True)))
      (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
      (T' : GluedTetrahedra (GluedSpace FurtherTheory.OctahedralKnot.pairing
            FurtherTheory.OctahedralKnot.glueMap fun _ _ => True)),
      S.volume < ⊤ ∧ FurtherTheory.OctahedralKnot.triangulation.IsSubordinate S ∧
        Nonempty (TwoThreeMove FurtherTheory.OctahedralKnot.triangulation T') ∧
        T'.IsOrientedIdeal ∧ S.IsEqualVolumeSystem (fun _ : Fin 1 => g) ∧
        (∀ L : T'.Lift S, ∃ w, L.HasIdealVertices w ∧
          ∃ P, S.IsCanonicalCell (fun _ : Fin 1 => g) P ∧ Set.range w ⊆ P) ∧
        ¬T'.IsSubordinate S :=
  FurtherTheory.OctahedralFlat.exists_flatSubdivision

/-- Orientation counts for each lift: for the mirror image of the hyperbolic structure the eight
tetrahedra form an oriented ideal triangulation whose lifts have ideal vertices, all negative, and
are not subordinate. -/
theorem exists_not_isSubordinate_mirror :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3)
          (GluedSpace FurtherTheory.OctahedralKnot.pairing
            FurtherTheory.OctahedralKnot.glueMap fun _ _ => True))
      (S : CompleteStructure ↥((𝓡∂ 3).interior
          (GluedSpace FurtherTheory.OctahedralKnot.pairing
            FurtherTheory.OctahedralKnot.glueMap fun _ _ => True))),
      S.volume < ⊤ ∧ FurtherTheory.OctahedralKnot.triangulation.IsOrientedIdeal ∧
      (∀ L : FurtherTheory.OctahedralKnot.triangulation.Lift S,
        ∃ w, L.HasIdealVertices w ∧ ¬IsPositiveTetrahedron w) ∧
      ¬FurtherTheory.OctahedralKnot.triangulation.IsSubordinate S :=
  FurtherTheory.OctahedralFlat.exists_not_isSubordinate_mirror

end TuraevViro.GluedTetrahedra.SubordinateSanity

end

/-
Tests of normal surfaces and of 1-efficiency.
-/
import Canon.ThreeDIndex.NormalSurface
import Canon.Lemmas.ThreeDIndex.SphereTetrahedron
import Canon.Lemmas.ThreeDIndex.NormalVector
import Canon.Lemmas.ThreeDIndex.Surfaces
import Canon.Lemmas.ThreeDIndex.CuspLinkSurface
import Canon.Lemmas.ThreeDIndex.KleinBottleModel

/-!
# Tests: normal surfaces

* The links of cusps are surfaces; unmatched discs and two types of quadrilateral in one
  tetrahedron are refused.
* A quadrilateral of type `j` misses the two edges of type `j`; the solutions of edges and
  tetrahedra of the compatibility equations are surfaces once nonnegative and admissible.
* Euler characteristics: `0` for a torus link, `2` for a sphere link, `0` for surfaces with
  quadrilaterals; connectedness follows the arcs in their order from the corners.
* A vertex link splits off: no surface plus a link is connected, as the triangles come before the
  quadrilaterals at every corner.
* A spherical link alone spoils 1-efficiency; a link with a quadrilateral added is no link.
* The figure-eight triangulation is 1-efficient; a twisted double with a further torus or Klein
  bottle and the oriented double with spherical links are not.
* On torus-cusped triangulations 1-efficiency is the clauses of the source, told apart by the
  Euler characteristic and the sidedness of connected surfaces; a two-sided torus and a one-sided
  Klein bottle each break one clause alone, in oriented triangulations.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra.NormalSurfaceSanity

open IdealExamples IndexExamples NormalSurface

/-! ### Two further models -/

/-- The link of the cusp of `sphereTetrahedron`. -/
abbrev sphereLink : sphereTetrahedron.NormalSurface where
  tri _ _ := 1
  quad _ _ := 0
  admissible := by decide
  matching := by unfold faceArcs; decide +kernel

theorem eulerChar_sphereLink : sphereLink.eulerChar = 2 := by
  rw [eulerChar, ← sphereTetrahedronEdgeEquiv.symm.sum_comp]
  unfold faceArcs pairType
  decide +kernel

theorem isConnected_sphereLink : sphereLink.IsConnected :=
  sphereLink.isConnected_of_rank ((0 : Fin 1), .inl 0, 0) (by show 0 < 1; decide)
    (fun x => Sum.elim (fun a => if a = 0 then 0 else 1) (fun _ => 0) x.2.1)
    (by decide +kernel)

/-- The link together with one quadrilateral, in the folded tetrahedron. -/
abbrev foldedLinkQuad : foldedTetrahedron.NormalSurface where
  tri _ _ := 1
  quad _ j := ![0, 0, 1] j
  admissible := by decide
  matching := by unfold faceArcs pairType; decide +kernel

/-! ### Surfaces -/

/-- A lone triangle is not a surface. -/
theorem not_surface_loneTriangle (S : figureEight.NormalSurface) :
    S.tri ≠ (fun t a => if (t, a) = (false, 0) then 1 else 0) ∨ S.quad ≠ fun _ _ => 0 := by
  by_contra h
  simp only [not_or, not_not] at h
  have := S.matching
  rw [h.1, h.2] at this
  revert this
  unfold faceArcs
  decide +kernel

/-- The matching equations of the folded tetrahedron allow quadrilaterals of two types, which
would meet each other. -/
theorem not_surface_twoQuads (S : foldedTetrahedron.NormalSurface) :
    S.quad ≠ fun _ j => ![1, 1, 0] j := fun h => by
  have := S.admissible (0 : Fin 1) 0 1 (by rw [h]; decide) (by rw [h]; decide)
  exact absurd this (by decide)

theorem matching_twoQuads :
    ∀ f c, c ≠ (foldedTetrahedron.side (f, false)).2 →
      faceArcs (T := foldedTetrahedron) (fun _ _ => 0) (fun _ j => ![1, 1, 0] j)
          (foldedTetrahedron.side (f, true)).1 (foldedTetrahedron.side (f, true)).2
          (foldedTetrahedron.perm f c) =
        faceArcs (T := foldedTetrahedron) (fun _ _ => 0) (fun _ j => ![1, 1, 0] j)
          (foldedTetrahedron.side (f, false)).1 (foldedTetrahedron.side (f, false)).2 c := by
  unfold faceArcs pairType
  decide +kernel

/-- One quadrilateral in each tetrahedron, of whatever types, is no surface in the figure-eight
triangulation, though each face then carries one arc from either side. -/
theorem not_surface_quadEach (j k : Fin 3) (S : figureEight.NormalSurface) :
    S.tri ≠ (fun _ _ => 0) ∨ S.quad ≠ fun t i => if i = (if t then j else k) then 1 else 0 := by
  by_contra h
  simp only [not_or, not_not] at h
  have := S.matching
  rw [h.1, h.2] at this
  clear h
  revert this
  revert j k
  unfold faceArcs pairType
  decide +kernel

/-- A quadrilateral of type `2` misses `{0, 3}` and `{1, 2}` and meets the other four edges. -/
theorem weightAt_foldedQuad (s : TetEdge) :
    foldedQuad.weightAt (0 : Fin 1) s = if s.1 = {0, 3} ∨ s.1 = {1, 2} then 0 else 1 := by
  revert s
  unfold NormalSurface.weightAt
  decide +kernel

/-- The two types of arcs in a face: triangles cut off corners, a quadrilateral cuts off the
corner on the edge that it separates from the far vertex. -/
theorem faceArcs_values :
    faceArcs (T := foldedTetrahedron) foldedQuad.tri foldedQuad.quad (0 : Fin 1) 0 3 = 1 ∧
      faceArcs (T := foldedTetrahedron) foldedQuad.tri foldedQuad.quad (0 : Fin 1) 0 1 = 0 ∧
      faceArcs (T := figureEight) torusLink.tri torusLink.quad false 2 1 = 1 := by
  unfold faceArcs pairType
  decide +kernel

/-- The tetrahedral and edge solutions solve the compatibility equations: every nonnegative
admissible combination of them, given by edge weights `k`, values `ω` on the tetrahedra and `n`
vertex links, is the vector of a surface. -/
theorem exists_surface_weightVector {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    (k : T.Edge → ℤ) (ω : T.Tet → ℤ) (n : ℤ) (ht : ∀ t a, 0 ≤ weightTri k ω n t a)
    (hq : ∀ t j, 0 ≤ weightQuad k ω t j)
    (ha : ∀ t i j, weightQuad k ω t i ≠ 0 → weightQuad k ω t j ≠ 0 → i = j) :
    ∃ S : T.NormalSurface, (∀ t a, (S.tri t a : ℤ) = weightTri k ω n t a) ∧
      ∀ t j, (S.quad t j : ℤ) = weightQuad k ω t j := by
  refine ⟨⟨fun t a => (weightTri k ω n t a).toNat, fun t j => (weightQuad k ω t j).toNat,
    fun t i j hi hj => ha t i j (by omega) (by omega), fun f c hc => ?_⟩,
    fun t a => Int.toNat_of_nonneg (ht t a), fun t j => Int.toNat_of_nonneg (hq t j)⟩
  have h := isMatched_weightVector k ω n f c hc
  have e : ∀ b u : Fin 4, u ≠ b → pairType b u = pairIndex u b := by
    unfold pairType pairIndex
    decide +kernel
  have hp : T.perm f c ≠ (T.side (f, true)).2 := by
    rw [← T.perm_apex f]
    exact (T.perm f).injective.ne hc
  simp only [arcsAtCorner, faceArcs, e _ _ hc, e _ _ hp] at h ⊢
  have := ht (T.side (f, true)).1 (T.perm f c)
  have := ht (T.side (f, false)).1 c
  have := hq (T.side (f, true)).1 (pairIndex (T.perm f c) (T.side (f, true)).2)
  have := hq (T.side (f, false)).1 (pairIndex c (T.side (f, false)).2)
  omega

/-- Those solutions span: twice the vector of a surface is a combination of them. -/
theorem exists_weightVector_of_surface {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    (S : T.NormalSurface) :
    ∃ (k : T.Edge → ℤ) (ω : T.Tet → ℤ), (∀ t a, 2 * (S.tri t a : ℤ) = weightTri k ω 0 t a) ∧
      ∀ t j, 2 * (S.quad t j : ℤ) = weightQuad k ω t j := by
  have e : ∀ b u : Fin 4, u ≠ b → pairType b u = pairIndex u b := by
    unfold pairType pairIndex
    decide +kernel
  have hm : IsMatched (T := T) (fun t a => (S.tri t a : ℤ)) fun t j => (S.quad t j : ℤ) :=
    fun f c hc => by
      have hp : T.perm f c ≠ (T.side (f, true)).2 := by
        rw [← T.perm_apex f]
        exact (T.perm f).injective.ne hc
      have h := S.matching f c hc
      simp only [faceArcs, e _ _ hc, e _ _ hp] at h
      simp only [arcsAtCorner]
      exact_mod_cast h.symm
  obtain ⟨y, hy⟩ := hm.exists_weight
  let k : T.Edge → ℤ := fun x => -y x
  let ω : T.Tet → ℤ := fun t =>
    ThreeDIndex.edgeSum (fun e t j => (T.edgeCount e t j : ℤ)) k t 0 - 2 * S.quad t 0
  have hval : ∀ t j, ThreeDIndex.edgeSum (fun e t j => (T.edgeCount e t j : ℤ)) k t j =
      -∑ s : TetEdge with s.parameterIndex = j,
        discsAtEdge (fun t a => (S.tri t a : ℤ)) (fun t j => (S.quad t j : ℤ)) t s := fun t j => by
    rw [← sum_neg_distrib]
    exact ((sum_mul_edgeCount_eq_sum_tetEdge k t j).trans (sum_congr rfl fun s _ => by
      show -y _ = _
      rw [hy]))
  refine ⟨k, ω, fun t a => ?_, fun t j => ?_⟩
  · simp only [weightTri, k, ω, hy, hval, sum_parameterIndex, filter_mem_tetEdge]
    fin_cases a <;>
      simp +decide [discsAtEdge, Fin.sum_univ_three, TetEdge.mk', TetEdge.parameterIndex] <;> ring
  · simp only [weightQuad, ω, hval, sum_parameterIndex]
    fin_cases j <;>
      simp +decide [discsAtEdge, Fin.sum_univ_three, TetEdge.mk', TetEdge.parameterIndex] <;> ring

/-! ### Euler characteristic -/

open scoped Classical in
theorem edge_sum_eq {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M} {κ : Type}
    [Fintype κ] (e : T.Edge ≃ κ) (f : T.Edge → ℤ) : ∑ x, f x = ∑ k, f (e.symm k) :=
  (e.symm.sum_comp f).symm

theorem eulerChar_torusLink : torusLink.eulerChar = 0 := by
  have h := eulerChar_figureEight torusLink
  simpa using h

theorem eulerChar_values :
    twistedTorus.eulerChar = 0 ∧ foldedQuad.eulerChar = 0 ∧ foldedQuads.eulerChar = 0 ∧
      doubleSphere.eulerChar = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eulerChar, edge_sum_eq twistedDoubleEdgeEquiv]
    unfold faceArcs pairType
    decide +kernel
  · rw [eulerChar, edge_sum_eq foldedEdgeEquiv]
    unfold faceArcs pairType
    decide +kernel
  · rw [eulerChar, edge_sum_eq foldedEdgeEquiv]
    unfold faceArcs pairType
    decide +kernel
  · rw [eulerChar, edge_sum_eq doubleEdgeEquiv]
    unfold faceArcs pairType
    decide +kernel

/-- The quadrilaterals are discs: one of them closes up to a surface of Euler characteristic
zero. -/
theorem exists_eulerChar_foldedQuad : ∃ S : foldedTetrahedron.NormalSurface,
    (S.tri = fun _ _ => 0) ∧ (S.quad = fun _ j => ![0, 0, 1] j) ∧ S.eulerChar = 0 :=
  ⟨foldedQuad, rfl, rfl, eulerChar_values.2.1⟩

/-- The Euler characteristic is linear in the coordinates: it adds when the numbers of discs of
two surfaces are added to those of a third. -/
theorem eulerChar_add {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    (S S' S'' : T.NormalSurface) (ht : ∀ t a, S''.tri t a = S.tri t a + S'.tri t a)
    (hq : ∀ t j, S''.quad t j = S.quad t j + S'.quad t j) :
    S''.eulerChar = S.eulerChar + S'.eulerChar := by
  have he : ∀ e, (S''.edgeWeight e : ℤ) = S.edgeWeight e + S'.edgeWeight e := by
    rintro ⟨t, s⟩
    show (S''.weightAt t s : ℤ) = S.weightAt t s + S'.weightAt t s
    simp only [weightAt, ht, hq, sum_add_distrib]
    push_cast
    ring
  simp only [eulerChar, he, faceArcs, ht, hq, Nat.cast_add, sum_add_distrib]
  ring

/-- The sphere is the link of its cusp. -/
theorem cuspLink_orientedDouble :
    doubleSphere = cuspLink (T := orientedDouble) (orientedDouble.cuspAt false 0) := by
  classical
  refine NormalSurface.ext (funext fun t => funext fun a => ?_) rfl
  exact if_congr (doubleCuspEquiv.injective.eq_iff (a := orientedDouble.cuspAt t a)
    (b := orientedDouble.cuspAt false 0)) rfl rfl

/-! ### Connectedness -/

theorem isConnected_torusLink : torusLink.IsConnected :=
  torusLink.isConnected_of_rank (false, .inl 0, 0) (by show 0 < 1; decide)
    (fun x => Sum.elim (fun a => if x.1 then ![3, 1, 1, 3] a else ![0, 2, 4, 2] a) (fun _ => 0)
      x.2.1)
    (by decide +kernel)

theorem isConnected_twistedTorus : twistedTorus.IsConnected :=
  twistedTorus.isConnected_of_rank (false, .inr 1, 0) (by show 0 < 1; decide)
    (fun x => if x.1 then Sum.elim (fun a => if a = 3 ∨ (a = 2 ∧ x.2.2 = 0) then 3 else 1)
        (fun _ => 1) x.2.1
      else Sum.elim (fun _ => 2) (fun _ => 0) x.2.1)
    (by decide +kernel)

/-- The order of parallel arcs from the corners makes the two quadrilaterals one surface. -/
theorem isConnected_foldedQuads : foldedQuads.IsConnected :=
  foldedQuads.isConnected_of_rank ((0 : Fin 1), .inr 2, 0) (by show 0 < 2; decide)
    (fun x => x.2.2)
    (by decide +kernel)

/-- Two parallel quadrilaterals of the folded tetrahedron form one surface. -/
theorem exists_isConnected_quadPair : ∃ S : foldedTetrahedron.NormalSurface,
    S.IsConnected ∧ (S.tri = fun _ _ => 0) ∧ S.quad = fun _ j => ![0, 0, 2] j :=
  ⟨foldedQuads, isConnected_foldedQuads, rfl, rfl⟩

theorem not_isConnected_doubleLink : ¬doubleLink.IsConnected := fun h => by
  have := doubleLink.label_eq_of_isConnected (fun x => x.2.2)
    (by unfold NormalSurface.arcDiscs; decide +kernel) h
    (x := (false, .inl 0, 0)) (y := (false, .inl 0, 1)) (by show 0 < 2; decide)
    (by show 1 < 2; decide)
  exact absurd this (by decide)

/-- At every corner the triangles come before the quadrilaterals, so the innermost triangles at a
cusp close up among themselves: a connected surface with a triangle at every vertex of a cusp is
the link of that cusp. -/
theorem isVertexLink_of_isConnected {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    {S : T.NormalSurface} {h : T.Cusp} (hc : S.IsConnected)
    (hpos : ∀ t a, T.cuspAt t a = h → 0 < S.tri t a) : S.IsVertexLink h := by
  classical
  let inner : Disc T → Bool := fun x => decide (∃ a, x.2 = (.inl a, 0) ∧ T.cuspAt x.1 a = h)
  have hinv : ∀ f c, c ≠ (T.side (f, false)).2 →
      ∀ p ∈ List.zip (S.arcDiscs (T.side (f, false)).1 (T.side (f, false)).2 c)
        (S.arcDiscs (T.side (f, true)).1 (T.side (f, true)).2 (T.perm f c)),
        inner p.1 = inner p.2 := by
    intro f c hcf p hp
    have hcusp : T.cuspAt (T.side (f, false)).1 c = T.cuspAt (T.side (f, true)).1 (T.perm f c) :=
      Quot.sound (a := ((T.side (f, false)).1, c)) ⟨f, rfl, hcf, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
    obtain ⟨h₁, h₂⟩ := List.getElem?_zip_eq_some.1 hi
    have key : ∀ t b u x, (S.arcDiscs t b u)[i]? = some x →
        (inner x = true ↔ i = 0 ∧ T.cuspAt t u = h) := by
      intro t b u x hx
      simp only [inner, decide_eq_true_eq]
      by_cases hlt : i < S.tri t u
      · rw [arcDiscs, List.getElem?_append_left (by simpa using hlt)] at hx
        simp only [List.getElem?_map, List.getElem?_range hlt, Option.map_some,
          Option.some.injEq] at hx
        subst hx
        simp [and_comm, eq_comm]
      · rw [arcDiscs, List.getElem?_append_right (by simpa using Nat.not_lt.1 hlt),
          List.getElem?_map, Option.map_eq_some_iff] at hx
        obtain ⟨v, -, rfl⟩ := hx
        refine ⟨fun ⟨a, ha, _⟩ => by simp at ha, fun ⟨h0, hu⟩ => ?_⟩
        exact absurd (h0 ▸ hpos t u hu) hlt
    rw [Bool.eq_iff_iff, key _ _ _ _ h₁, key _ _ _ _ h₂, hcusp]
  obtain ⟨⟨t₀, a₀⟩, ht₀⟩ := Quot.exists_rep h
  have hx₀ : S.HasDisc (t₀, .inl a₀, 0) := hpos t₀ a₀ ht₀
  have hall : ∀ y, S.HasDisc y → inner y = true := fun y hy =>
    (S.label_eq_of_isConnected inner hinv hc hy hx₀).trans (decide_eq_true ⟨a₀, rfl, ht₀⟩)
  refine ⟨fun t a => ?_, fun t j => ?_⟩
  · split_ifs with ha
    · by_contra hne
      obtain ⟨a', he, -⟩ := of_decide_eq_true (hall (t, .inl a, 1)
        (show 1 < S.tri t a by have := hpos t a ha; omega))
      simp at he
    · by_contra hne
      obtain ⟨a', he, he'⟩ := of_decide_eq_true (hall (t, .inl a, 0) (Nat.pos_of_ne_zero hne))
      obtain rfl : a = a' := by simpa using he
      exact ha he'
  · by_contra hne
    obtain ⟨a', he, -⟩ := of_decide_eq_true (hall (t, .inr j, 0) (Nat.pos_of_ne_zero hne))
    simp at he

/-- A vertex link is a summand that splits off: a surface with a disc, plus the link of a cusp, is
never connected, whatever quadrilaterals the surface has. -/
theorem not_isConnected_add_link {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    {F L S : T.NormalSurface} {h : T.Cusp} (hL : L.IsVertexLink h) (hF : ∃ x, F.HasDisc x)
    (ht : ∀ t a, S.tri t a = F.tri t a + L.tri t a)
    (hq : ∀ t j, S.quad t j = F.quad t j + L.quad t j) : ¬S.IsConnected := fun hc => by
  have hS : S.IsVertexLink h := isVertexLink_of_isConnected hc fun t a ha => by
    rw [ht, hL.1, if_pos ha]; omega
  obtain ⟨⟨t, k, i⟩, hx⟩ := hF
  cases k with
  | inl a =>
    have h1 : i < F.tri t a := hx
    have := ht t a
    rw [hS.1, hL.1] at this
    omega
  | inr j =>
    have h1 : i < F.quad t j := hx
    have := hq t j
    rw [hS.2, hL.2] at this
    omega

/-- The torus of the twisted double, which has quadrilaterals, together with the link. -/
abbrev twistedTorusLink : twistedDouble.NormalSurface where
  tri _ a := ![1, 2, 3, 2] a
  quad _ j := ![0, 1, 0] j
  admissible := by decide
  matching := by unfold faceArcs pairType; decide +kernel

/-- The torus with quadrilaterals and the link do not meet: putting the quadrilaterals nearer
the corner than the triangles would join them. -/
theorem not_isConnected_twistedTorus_add_link : ¬twistedTorusLink.IsConnected := fun hc =>
  absurd ((isVertexLink_of_isConnected (h := twistedDouble.cuspAt false 0) hc
    fun _ a _ => (by decide : ∀ a : Fin 4, 0 < ![1, 2, 3, 2] a) a).2 false 1) (by decide)

/-- A surface with quadrilaterals and the link, in the same coordinates. -/
theorem exists_not_isConnected_quad_add_link : ∃ S : twistedDouble.NormalSurface,
    ¬S.IsConnected ∧ (S.tri = fun _ a => ![1, 2, 3, 2] a) ∧ S.quad = fun _ j => ![0, 1, 0] j :=
  ⟨twistedTorusLink, not_isConnected_twistedTorus_add_link, rfl, rfl⟩

theorem not_isConnected_noSurface : ¬noSurface.IsConnected := by
  rintro ⟨⟨⟨t, k, i⟩, hx⟩, -⟩
  cases k <;> exact Nat.not_lt_zero _ hx

/-! ### Vertex links -/

theorem isVertexLink_torusLink (h : figureEight.Cusp) : torusLink.IsVertexLink h :=
  ⟨fun t a => by rw [if_pos (figureEightCuspEquiv.injective (Subsingleton.elim _ _))],
    fun _ _ => rfl⟩

/-- A link of the cusp has one triangle at each vertex: parallel copies are no link. -/
theorem isVertexLink_tri_figureEight : ∀ (S : figureEight.NormalSurface) (h : figureEight.Cusp),
    S.IsVertexLink h → S.tri false 0 = 1 := fun S h hl => by
  rw [hl.1, if_pos (figureEightCuspEquiv.injective (Subsingleton.elim _ _))]

theorem not_isVertexLink :
    (∀ h, ¬doubleLink.IsVertexLink h) ∧ (∀ h, ¬twistedTorus.IsVertexLink h) ∧
      ¬(cuspLink (T := orientedDouble) (orientedDouble.cuspAt false 0)).IsVertexLink
          (orientedDouble.cuspAt false 1) := by
  classical
  refine ⟨fun h hl => ?_, fun h hl => absurd (hl.2 false 1) (by decide), fun hl => ?_⟩
  · have := hl.1 false 0
    split_ifs at this <;> exact absurd this (by decide)
  · have hne : orientedDouble.cuspAt false 0 ≠ orientedDouble.cuspAt false 1 := fun e =>
      absurd (congrArg doubleCuspEquiv e : (0 : Fin 4) = 1) (by decide)
    have := hl.1 false 0
    rw [if_neg hne] at this
    simp at this

/-- The link with a quadrilateral added is no vertex link. -/
theorem not_isVertexLink_foldedLinkQuad (h : foldedTetrahedron.Cusp) :
    ¬foldedLinkQuad.IsVertexLink h := fun hl => absurd (hl.2 (0 : Fin 1) 2) (by decide)

/-! ### 1-efficiency -/

theorem isOneEfficient_figureEight : figureEight.IsOneEfficient := by
  intro S hc hχ
  classical
  have hE := eulerChar_figureEight S
  have hq : ∀ t j, S.quad t j = 0 := by
    intro t j
    by_contra h
    have h1 : 1 ≤ ∑ j, (S.quad t j : ℤ) :=
      le_trans (by omega) (Finset.single_le_sum (f := fun j => (S.quad t j : ℤ))
        (fun i _ => Int.natCast_nonneg _) (mem_univ j))
    have h2 : ∑ j, (S.quad t j : ℤ) ≤ ∑ t, ∑ j, (S.quad t j : ℤ) :=
      Finset.single_le_sum (f := fun t => ∑ j, (S.quad t j : ℤ))
        (fun i _ => Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _) (mem_univ t)
    omega
  refine ⟨?_, figureEight.cuspAt false 0, ?_, hq⟩
  · simp only [hq, Nat.cast_zero, Finset.sum_const_zero, neg_zero] at hE
    omega
  have hglue : ∀ (f : Fin 4) (c : Fin 4), c ≠ f →
      S.tri true (figureEightPerm f c) = S.tri false c := fun f c hcf => by
    have := S.matching f c hcf
    simpa [faceArcs, hq] using this
  have g01 : S.tri true 3 = S.tri false 2 := hglue 0 2 (by decide)
  have g02 : S.tri true 2 = S.tri false 3 := hglue 0 3 (by decide)
  have g03 : S.tri true 1 = S.tri false 1 := hglue 0 1 (by decide)
  have g10 : S.tri true 1 = S.tri false 0 := hglue 1 0 (by decide)
  have g20 : S.tri true 2 = S.tri false 0 := hglue 2 0 (by decide)
  have g21 : S.tri true 3 = S.tri false 1 := hglue 2 1 (by decide)
  have g13 : S.tri true 0 = S.tri false 3 := hglue 1 3 (by decide)
  have hconst : ∀ t a, S.tri t a = S.tri false 0 := by
    intro t a
    match t, a with
    | false, 0 => rfl
    | false, 1 => omega
    | false, 2 => omega
    | false, 3 => omega
    | true, 0 => omega
    | true, 1 => omega
    | true, 2 => omega
    | true, 3 => omega
  have hn : S.tri false 0 = 1 := by
    obtain ⟨⟨t, k, i⟩, hx⟩ := hc.1
    have h0 : 0 < S.tri false 0 := by
      cases k with
      | inl a => have : i < S.tri t a := hx; rw [hconst] at this; omega
      | inr j => have : i < S.quad t j := hx; rw [hq] at this; omega
    by_contra hne
    have hlab := S.label_eq_of_isConnected (fun x => x.2.2) (fun f c hcf p hp => by
      simp only [NormalSurface.arcDiscs, hq, List.range_zero, List.reverse_nil, ite_self,
        List.map_nil, List.append_nil, hconst, List.zip_map, List.mem_map] at hp
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := hp
      rw [List.zip_eq_zipWith, List.zipWith_self] at hij
      simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hij
      obtain ⟨k, -, rfl, rfl⟩ := hij
      rfl) hc (x := (false, .inl 0, 0)) (y := (false, .inl 0, 1)) h0
      (by show 1 < S.tri false 0; omega)
    exact absurd hlab (by decide)
  intro t a
  rw [hconst, hn, if_pos (figureEightCuspEquiv.injective (Subsingleton.elim _ _))]

theorem not_isOneEfficient_twistedDouble : ¬twistedDouble.IsOneEfficient := fun h => by
  obtain ⟨-, c, -, hq⟩ := h twistedTorus isConnected_twistedTorus
    (by rw [eulerChar_values.1])
  exact absurd (hq false 1) (by decide)

theorem not_isOneEfficient_orientedDouble : ¬orientedDouble.IsOneEfficient := fun h => by
  have hconn : doubleSphere.IsConnected :=
    doubleSphere.isConnected_of_rank (false, .inl 0, 0) (by show 0 < 1; decide)
      (fun x => if x.1 then 1 else 0)
      (by decide +kernel)
  have := (h _ hconn (by rw [eulerChar_values.2.2.2]; decide)).1
  rw [eulerChar_values.2.2.2] at this
  exact absurd this (by decide)

/-- A spherical link spoils 1-efficiency, also when every other connected surface is absent. -/
theorem not_isOneEfficient_sphereTetrahedron : ¬sphereTetrahedron.IsOneEfficient := fun h => by
  have h0 := (h sphereLink isConnected_sphereLink (by rw [eulerChar_sphereLink]; decide)).1
  rw [eulerChar_sphereLink] at h0
  exact absurd h0 (by decide)

/-! ### The clauses of the source -/

/-- Whether the chosen normal of a disc points to the corner `c` of the face opposite to `b`,
where the value `true` of `σ` points to the vertex of a triangle and to the edge at the vertex `0`
of a quadrilateral. -/
def pointsToCorner {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (σ : Disc T → Bool)
    (x : Disc T) (b c : Fin 4) : Bool :=
  match x.2.1 with
  | .inl _ => σ x
  | .inr _ => if b = 0 ∨ c = 0 then σ x else !σ x

/-- A surface is two-sided: its discs have normals that agree along every arc. -/
def IsTwoSided {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (S : T.NormalSurface) :
    Prop :=
  ∃ σ : Disc T → Bool, ∀ f c, c ≠ (T.side (f, false)).2 →
    ∀ p ∈ List.zip (S.arcDiscs (T.side (f, false)).1 (T.side (f, false)).2 c)
      (S.arcDiscs (T.side (f, true)).1 (T.side (f, true)).2 (T.perm f c)),
      pointsToCorner σ p.1 (T.side (f, false)).2 c =
        pointsToCorner σ p.2 (T.side (f, true)).2 (T.perm f c)

/-- A vertex link is two-sided. -/
theorem isTwoSided_of_isVertexLink {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    {S : T.NormalSurface} {h : T.Cusp} (hS : S.IsVertexLink h) : IsTwoSided S := by
  refine ⟨fun _ => true, fun f c _ p hp => ?_⟩
  have key : ∀ t b c, ∀ x ∈ S.arcDiscs t b c, pointsToCorner (fun _ => true) x b c = true := by
    intro t b c x hx
    simp only [arcDiscs, hS.2, List.range_zero, List.reverse_nil, ite_self, List.map_nil,
      List.append_nil, List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    rfl
  obtain ⟨h₁, h₂⟩ := List.of_mem_zip hp
  rw [key _ _ _ _ h₁, key _ _ _ _ h₂]

/-- On a torus-cusped triangulation 1-efficiency is the conjunction of the clauses of the source:
no connected surface of positive Euler characteristic (spheres and projective planes), every
two-sided one of characteristic zero (torus) is a vertex link, none is one-sided (Klein bottle).
The links are then connected two-sided surfaces of characteristic zero, one at every cusp. -/
theorem isOneEfficient_iff_clauses {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    (hT : T.IsTorusCusped) :
    (T.IsOneEfficient ↔
      (∀ S : T.NormalSurface, S.IsConnected → ¬0 < S.eulerChar) ∧
      (∀ S : T.NormalSurface, S.IsConnected → IsTwoSided S → S.eulerChar = 0 →
        ∃ h, S.IsVertexLink h) ∧
      ∀ S : T.NormalSurface, S.IsConnected → ¬IsTwoSided S → S.eulerChar ≠ 0) ∧
      ∀ h : T.Cusp, ∃ S : T.NormalSurface,
        S.IsVertexLink h ∧ S.IsConnected ∧ IsTwoSided S ∧ S.eulerChar = 0 := by
  refine ⟨⟨fun H => ⟨fun S hc hp => ?_, fun S hc _ h0 => (H S hc h0.ge).2, fun S hc hs h0 => ?_⟩,
    ?_⟩, fun h => ?_⟩
  · have := (H S hc hp.le).1
    omega
  · obtain ⟨-, k, hk⟩ := H S hc h0.ge
    exact hs (isTwoSided_of_isVertexLink hk)
  · rintro ⟨hp, ht, hk⟩ S hc h0
    have he : S.eulerChar = 0 := le_antisymm (not_lt.1 (hp S hc)) h0
    by_cases hs : IsTwoSided S
    · exact ⟨he, ht S hc hs he⟩
    · exact absurd he (hk S hc hs)
  · obtain ⟨S, hS, hc, he⟩ := hT.exists_isVertexLink h
    exact ⟨S, hS, hc, isTwoSided_of_isVertexLink hS, he⟩

/-- In the oriented twisted double the surface with quadrilaterals is a torus: it is two-sided. -/
theorem isTwoSided_twistedTorus : IsTwoSided twistedTorus := by
  refine ⟨fun x => Sum.elim (fun a => decide (¬(a = 2 ∧ x.2.2 = 1))) (fun _ => true) x.2.1, ?_⟩
  unfold pointsToCorner NormalSurface.arcDiscs pairType
  decide +kernel

/-- In an oriented triangulation with a torus cusp, the surface with quadrilaterals is a connected
torus that is not the link: it breaks the clause on tori. -/
theorem torus_clause :
    twistedDouble.IsTorusCusped ∧ twistedTorus.IsConnected ∧ IsTwoSided twistedTorus ∧
      twistedTorus.eulerChar = 0 ∧ ∀ h, ¬twistedTorus.IsVertexLink h :=
  ⟨⟨⟨fun _ _ => trivial, by decide⟩, (forall_two_mul_card_iff twistedDoubleVertexEquiv
    twistedDoubleCuspEquiv (fun _ => 0) (by decide +kernel)).2 (by decide +kernel)⟩,
    isConnected_twistedTorus, isTwoSided_twistedTorus, eulerChar_values.1, not_isVertexLink.2.1⟩

/-- In an oriented triangulation with a torus cusp, two triangles and a quadrilateral form a
connected one-sided surface of Euler characteristic zero: a Klein bottle. -/
theorem kleinBottle_clause :
    kleinTriple.IsTorusCusped ∧ kleinBottle.IsConnected ∧ ¬IsTwoSided kleinBottle ∧
      kleinBottle.eulerChar = 0 ∧ ¬kleinTriple.IsOneEfficient := by
  have hconn : kleinBottle.IsConnected :=
    kleinBottle.isConnected_of_rank ((1 : Fin 3), .inl 0, 0) (by show 0 < 1; decide)
      (fun x => if x.1 = 1 then 0 else 1) (by decide +kernel)
  have hχ : kleinBottle.eulerChar = 0 := by
    rw [eulerChar, edge_sum_eq kleinTripleEdgeEquiv]
    unfold faceArcs pairType
    decide +kernel
  refine ⟨⟨⟨fun _ _ => trivial, by decide +kernel⟩,
    (forall_two_mul_card_iff kleinTripleVertexEquiv kleinTripleCuspEquiv (fun _ => 0)
      (by decide +kernel)).2 (by decide +kernel)⟩, hconn, ?_, hχ, fun h => ?_⟩
  · rintro ⟨σ, hσ⟩
    have h3 := hσ (3 : Fin 6) 0 (by decide)
      (((1 : Fin 3), .inl 0, 0), ((2 : Fin 3), .inr 1, 0))
      (List.mem_of_getElem? (i := 0) (by rfl))
    have h4 := hσ (4 : Fin 6) 0 (by decide)
      (((1 : Fin 3), .inl 0, 0), ((2 : Fin 3), .inr 1, 0))
      (List.mem_of_getElem? (i := 0) (by rfl))
    change σ _ = σ _ at h3
    change σ _ = !σ _ at h4
    rw [h3] at h4
    revert h4
    generalize σ ((2 : Fin 3), .inr 1, 0) = v
    cases v <;> decide
  · obtain ⟨-, c, -, hq⟩ := h _ hconn hχ.ge
    exact absurd (hq (2 : Fin 3) 1) (by decide)


end TuraevViro.GluedTetrahedra.NormalSurfaceSanity

end

import Canon.Lemmas.Surface.IntersectionSimpleDiagram
import Canon.Skein.Surface.IdealTriangulation
import Canon.Skein.Algebra.CrossingFiltration
import Canon.Skein.Triangulation.LeadTerm
import Mathlib.Data.Sym.Card

noncomputable section

open Set SurfaceFramedLink CombinatorialTriangulation

local notation "𝕀" => Ioo (-1 : ℝ) 1

namespace IdealTriangulationSanity

theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

/-- The parameter `1/2`. -/
def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The vertex `vᵢ` of `Δ²`. -/
def vertex (i : Fin 3) : stdSimplex ℝ (Fin 3) := ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩

/-- The barycentre of `Δ²`. -/
def baryA : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
  ⟨⟨![1 / 3, 1 / 3, 1 / 3], fun i => by fin_cases i <;> norm_num, by
    simp [Fin.sum_univ_three]; norm_num⟩, fun j => by fin_cases j <;> norm_num⟩

/-- Another interior point of `Δ²`. -/
def baryB : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
  ⟨⟨![1 / 2, 1 / 4, 1 / 4], fun i => by fin_cases i <;> norm_num, by
    simp [Fin.sum_univ_three]; norm_num⟩, fun j => by fin_cases j <;> norm_num⟩

theorem baryA_apply (j : Fin 3) : (baryA.1 : Fin 3 → ℝ) j = 1 / 3 := by
  rcases fin3_cases j with rfl | rfl | rfl <;> rfl

theorem triangleEdge_coe (i : Fin 3) (t : unitInterval) :
    (triangleEdge i t : Fin 3 → ℝ) =
      (1 - (t : ℝ)) • Pi.single i 1 + (t : ℝ) • Pi.single (i + 1) 1 :=
  rfl

theorem triangleEdge_apply_add_two (i : Fin 3) (t : unitInterval) :
    (triangleEdge i t : Fin 3 → ℝ) (i + 2) = 0 := by
  rw [triangleEdge_coe]
  rcases fin3_cases i with rfl | rfl | rfl <;> simp

/-- The triangulation with no faces and no edges. -/
abbrev emptyTriangulation : CombinatorialTriangulation where
  Edge := Empty
  Face := Empty
  side T := T.elim
  card_side e := e.elim

/-- One face whose three sides are three boundary edges. -/
abbrev oneTriangle : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Unit
  side _ i := i
  card_side e := by rw [Nat.card_eq_fintype_card]; revert e; decide

/-- Two triangles glued along all three sides, the second one reversed: the thrice-punctured
sphere. -/
abbrev twoTriangles : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Fin 2
  side T i := if T = 0 then i else -i
  card_side e := by rw [Nat.card_eq_fintype_card]; revert e; decide

/-- `i(α, β)` is at most the number of common points in the given position. -/
theorem geometricIntersection_le_encard_inter {F : Type*} [TopologicalSpace F] (α β : Set F) :
    geometricIntersection α β ≤ (α ∩ β).encard := by
  have key : geometricIntersection α β ≤
      ((Homeomorph.refl F : F → F) '' α ∩ (Homeomorph.refl F : F → F) '' β).encard := by
    rw [geometricIntersection_eq_iInf]
    exact iInf₂_le (fun _ _ => Homeomorph.refl F)
      (fun _ => ⟨continuous_snd, rfl, ∅, isCompact_empty, fun _ _ _ => rfl⟩)
  simpa using key

theorem geometricIntersection_empty_right {F : Type*} [TopologicalSpace F] (C : Set F) :
    geometricIntersection C (∅ : Set F) = 0 :=
  le_antisymm ((geometricIntersection_le_encard_inter C ∅).trans (by simp)) zero_le

theorem geometricIntersection_empty_left {F : Type*} [TopologicalSpace F] (C : Set F) :
    geometricIntersection (∅ : Set F) C = 0 :=
  le_antisymm ((geometricIntersection_le_encard_inter ∅ C).trans (by simp)) zero_le

theorem diagram_empty {F : Type*} [TopologicalSpace F] :
    (⋃ k, range (core (FramedLink.empty (F × 𝕀)) k)) = ∅ :=
  Set.iUnion_eq_empty.2 fun k => Empty.elim k

theorem isSimpleDiagram_empty {F : Type*} [TopologicalSpace F] :
    IsSimpleDiagram (FramedLink.empty (F × 𝕀)) :=
  ⟨fun k => Empty.elim k, fun p _ _ => Empty.elim p.1, fun k => Empty.elim k⟩

theorem parallelCopy_one (j : Fin 1) (y : Circle × unitInterval × unitInterval) :
    FramedLink.parallelCopy 1 j y = y := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
  simp [FramedLink.parallelCopy]; norm_num

theorem cable_one_ribbon {M : Type*} [TopologicalSpace M] (L : FramedLink M) :
    (L.cable fun _ => 1).ribbon = L.ribbon := by
  ext x
  simp only [FramedLink.ribbon, FramedLink.cable, ContinuousMap.comp_apply, parallelCopy_one]
  exact ⟨fun ⟨a, θ, s, h⟩ => ⟨a.1, θ, s, h⟩, fun ⟨k, θ, s, h⟩ => ⟨⟨k, 0⟩, θ, s, h⟩⟩

theorem empty_ribbon {M : Type*} [TopologicalSpace M] : (FramedLink.empty M).ribbon = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ ⟨k, _⟩ => Empty.elim k

/-- The vertices are removed: `vᵢ` is not a point of the ideal triangle.
Catalogue: qt-def-ideal-triangle. -/
theorem vertex_notMem_idealTriangle (i : Fin 3) : vertex i ∉ idealTriangle :=
  fun h => h i (Pi.single_eq_same i 1)

/-- No interior puncture: every point of the open triangle lies in the ideal triangle.
Catalogue: qt-def-ideal-triangle. -/
theorem mem_idealTriangle_of_pos (x : stdSimplex ℝ (Fin 3)) (hx : ∀ j, 0 < x.1 j) :
    x ∈ idealTriangle := by
  intro j hj
  obtain ⟨-, hs⟩ := x.2
  rw [Fin.sum_univ_three] at hs
  rcases fin3_cases j with rfl | rfl | rfl <;> linarith [hx 0, hx 1, hx 2]

/-- The side `i` runs from `vᵢ` to `v_{i+1}`: it contains the midpoint of `triangleEdge i`.
Catalogue: qt-def-ideal-triangle. -/
theorem triangleEdge_half_mem_idealTriangleSide (i : Fin 3) :
    triangleEdge i half ∈ idealTriangleSide i := by
  refine ⟨?_, triangleEdge_apply_add_two i _⟩
  intro j
  show (triangleEdge i half : Fin 3 → ℝ) j ≠ 1
  have hne : ∀ i : Fin 3, i ≠ i + 1 := by decide
  rw [triangleEdge_coe]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases h1 : j = i
  · have h2 : ¬j = i + 1 := fun h2 => hne i (by rw [h1] at h2; exact h2)
    rw [if_pos h1, if_neg h2]
    norm_num [half]
  · by_cases h2 : j = i + 1
    · rw [if_neg h1, if_pos h2]
      norm_num [half]
    · rw [if_neg h1, if_neg h2]
      norm_num

/-- Exactly three boundary components: distinct sides are disjoint.
Catalogue: qt-def-ideal-triangle. -/
theorem disjoint_idealTriangleSide {i j : Fin 3} (h : i ≠ j) :
    Disjoint (idealTriangleSide i) (idealTriangleSide j) := by
  rw [Set.disjoint_left]
  rintro x ⟨hx, hi⟩ ⟨-, hj⟩
  obtain ⟨-, hs⟩ := x.2
  rw [Fin.sum_univ_three] at hs
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    simp at h hi hj <;>
    first | exact hx 0 (by linarith) | exact hx 1 (by linarith) | exact hx 2 (by linarith)

/-- The boundary points of the ideal triangle are exactly the points of its three
sides, which are pairwise disjoint (three boundary edges, no other boundary).
Catalogue: qt-def-ideal-triangle. -/
theorem boundary_idealTriangle_eq_iUnion_idealTriangleSide :
    ({x | x ∈ idealTriangle ∧ ∃ j, x.1 j = 0} = ⋃ i, idealTriangleSide i) ∧
      Pairwise fun i j => Disjoint (idealTriangleSide i) (idealTriangleSide j) := by
  refine ⟨Set.ext fun x => ⟨fun ⟨hx, j, hj⟩ => Set.mem_iUnion.2 ⟨j + 1, hx, ?_⟩, fun h => ?_⟩,
    fun _ _ h => disjoint_idealTriangleSide h⟩
  · have h3 : ∀ j : Fin 3, j + 1 + 2 = j := by decide
    rwa [h3]
  · obtain ⟨i, hx, hi⟩ := Set.mem_iUnion.1 h
    exact ⟨hx, i + 2, hi⟩

/-- The empty space is triangulable (by the triangulation with no faces).
Catalogue: qt-def-triangulable-surface-2. -/
theorem isIdealTriangulable_of_isEmpty (X : Type*) [TopologicalSpace X] [IsEmpty X] :
    IsIdealTriangulable X := by
  let e : (Σ _ : emptyTriangulation.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) ≃ₜ X :=
    ⟨Equiv.equivOfIsEmpty _ X, continuous_of_const fun x => isEmptyElim x,
      continuous_of_const fun x => isEmptyElim x⟩
  exact ⟨emptyTriangulation, ⟨⟨⟨e, e.continuous⟩, e.isQuotientMap, fun x => isEmptyElim x⟩⟩⟩

/-- A non-empty triangulable space: the ideal triangle itself, by one face whose three sides are
three boundary edges (no gluing).
Catalogue: qt-def-triangulable-surface-2. -/
theorem isIdealTriangulable_idealTriangle : IsIdealTriangulable idealTriangle := by
  let e : (Σ _ : oneTriangle.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) ≃ₜ
      idealTriangle :=
    { toFun := fun p => ⟨p.2.1, p.2.2⟩
      invFun := fun y => ⟨(), ⟨y.1, y.2⟩⟩
      left_inv := fun ⟨(), _⟩ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_sigma fun _ => by fun_prop
      continuous_invFun := continuous_sigmaMk.comp (by fun_prop) }
  refine ⟨oneTriangle, ⟨⟨⟨e, e.continuous⟩, e.isQuotientMap, fun x y => ?_⟩⟩⟩
  constructor
  · intro h
    have : x = y := e.injective h
    subst this
    exact Relation.EqvGen.refl _
  · intro h
    induction h with
    | rel x y r =>
      obtain ⟨f, g, i, j, t, hne, hs, -⟩ := r
      exact absurd (Prod.ext (Subsingleton.elim f g) hs) hne
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A point is not triangulable: a face would have two interior points glued together.
Catalogue: qt-def-triangulable-surface-2. -/
theorem not_isIdealTriangulable_unit : ¬IsIdealTriangulable Unit := by
  rintro ⟨Δ, ⟨T⟩⟩
  obtain ⟨⟨f, -⟩, -⟩ := T.isQuotientMap.surjective ()
  let P : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} := ⟨f, baryA⟩
  let Q : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} := ⟨f, baryB⟩
  have h := (T.apply_eq_iff P Q).1 (Subsingleton.elim _ _)
  have nP : ∀ (c : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) k s,
      c.2.1 = triangleEdge k s → c ≠ P := by
    rintro c k s hc rfl
    have := congrArg (fun x : stdSimplex ℝ (Fin 3) => (x : Fin 3 → ℝ) (k + 2)) hc
    simp only [triangleEdge_apply_add_two, P, baryA_apply] at this
    norm_num at this
  have hS : Equivalence (fun a b : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} =>
      (a = P ↔ b = P)) := ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩
  have key := hS.eqvGen_iff.1 (Relation.EqvGen.mono (by
    intro a b hab
    obtain ⟨-, -, i, j, t, -, -, -, ha, -, hb⟩ := hab
    exact ⟨fun h => absurd h (nP _ _ _ ha), fun h => absurd h (nP _ _ _ hb)⟩) P Q h)
  have hQP := congrArg (fun c : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} =>
    (c.2.1 : Fin 3 → ℝ) 0) (key.1 rfl)
  change (1 / 2 : ℝ) = 1 / 3 at hQP
  norm_num at hQP

variable (Δ : CombinatorialTriangulation)

/-- Every face has exactly three corners.
Catalogue: qt-def-corner-of-an-ideal-triangulation. -/
theorem card_corner : Fintype.card Δ.Corner = 3 * Fintype.card Δ.Face := by
  rw [Fintype.card_prod, Sym2.card_subtype_not_diag, Fintype.card_fin,
    show Nat.choose 3 2 = 3 from rfl, mul_comm]

/-- A pair `{i, i}` of equal sides is not a corner.
Catalogue: qt-def-corner-of-an-ideal-triangulation. -/
theorem corner_ne_diag (c : Δ.Corner) (i : Fin 3) : c.2.1 ≠ s(i, i) := fun h =>
  c.2.2 (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)

/-- Corners sit at sides: every corner of `T` is the corner `{i, i + 1}` at exactly one side `i`.
Catalogue: qt-def-corner-of-an-ideal-triangulation. -/
theorem existsUnique_sideCorner_eq (c : Δ.Corner) : ∃! i, Δ.sideCorner c.1 i false = c := by
  obtain ⟨T, s, hs⟩ := c
  have ex : ∀ s : Sym2 (Fin 3), ¬s.IsDiag → ∃ i : Fin 3, s(i, i + 1) = s := by decide
  have un : ∀ i j : Fin 3, s(i, i + 1) = s(j, j + 1) → i = j := by decide
  obtain ⟨i, hi⟩ := ex s hs
  refine ⟨i, Prod.ext rfl (Subtype.ext hi), fun j hj => un j i ?_⟩
  rw [hi]
  exact congrArg Subtype.val (congrArg Prod.snd hj)

/-- The arcs crossing a side: `g_f(T, {i, i+1}) + g_f(T, {i, i+2}) = f(side i)` when
`f(a) + f(b) + f(c)` is even.
Catalogue: qt-def-corner-coordinates. -/
theorem cornerCoordinate_sideCorner_add (f : Δ.Edge → ℤ) (T : Δ.Face)
    (hf : Even (f (Δ.side T 0) + f (Δ.side T 1) + f (Δ.side T 2))) (i : Fin 3) :
    Δ.cornerCoordinate f (Δ.sideCorner T i false) + Δ.cornerCoordinate f (Δ.sideCorner T i true) =
      f (Δ.side T i) := by
  obtain ⟨r, hr⟩ := hf
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp [cornerCoordinate, sideCorner, Fin.sum_univ_three] <;> omega

/-- On an admissible edge coloring (triangle inequalities) every corner number is `≥ 0`.
Catalogue: qt-def-corner-coordinates. -/
theorem cornerCoordinate_nonneg (f : Δ.Edge → ℕ) (hf : f ∈ Δ.admissibleColorings)
    (c : Δ.Corner) : 0 ≤ Δ.cornerCoordinate (fun e => (f e : ℤ)) c := by
  obtain ⟨T, s, hs⟩ := c
  obtain ⟨-, ht⟩ := hf T
  have t0 := ht 0
  have t1 := ht 1
  have t2 := ht 2
  simp at t0 t1 t2
  revert hs
  induction s using Sym2.ind with
  | h i j =>
    intro hs
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [cornerCoordinate, Sym2.mk_isDiag_iff, Fin.sum_univ_three] at hs ⊢ <;> omega

/-- The odd face sum: `⌊·/2⌋`. On one face with `f = (1, 0, 0)` the corner `{1, 2}` gets
`⌊(0 + 0 - 1)/2⌋ = -1` (truncating division would give `0`).
Catalogue: qt-def-corner-coordinates. -/
theorem cornerCoordinate_oneTriangle_odd :
    oneTriangle.cornerCoordinate ![1, 0, 0] ((), ⟨s(1, 2), by decide⟩) = -1 := by
  simp [cornerCoordinate, Fin.sum_univ_three]

/-- The boundary-edge case: (3.12) is vacuous at an edge carried by one side, so on one
face with three boundary edges every corner coloring is admissible.
Catalogue: qt-def-admissible-corner-coloring. -/
theorem isAdmissibleCornerColoring_oneTriangle (g : oneTriangle.Corner → ℕ) :
    oneTriangle.IsAdmissibleCornerColoring g := by
  rintro ⟨⟩ i ⟨⟩ j (h : i = j)
  subst h
  rfl

/-- The corner numbers of an admissible edge coloring form an admissible corner coloring.
Catalogue: qt-def-admissible-corner-coloring. -/
theorem isAdmissibleCornerColoring_cornerCoordinate (f : Δ.Edge → ℕ)
    (hf : f ∈ Δ.admissibleColorings) :
    Δ.IsAdmissibleCornerColoring fun c => (Δ.cornerCoordinate (fun e => (f e : ℤ)) c).toNat := by
  intro T i T' j h
  have ev : ∀ T, Even ((f (Δ.side T 0) : ℤ) + f (Δ.side T 1) + f (Δ.side T 2)) := fun T => by
    have := ((hf T).1).natCast (α := ℤ)
    push_cast at this
    exact this
  have e1 := cornerCoordinate_sideCorner_add Δ (fun e => (f e : ℤ)) T (ev T) i
  have e2 := cornerCoordinate_sideCorner_add Δ (fun e => (f e : ℤ)) T' (ev T') j
  have n1 := cornerCoordinate_nonneg Δ f hf (Δ.sideCorner T i false)
  have n2 := cornerCoordinate_nonneg Δ f hf (Δ.sideCorner T i true)
  have n3 := cornerCoordinate_nonneg Δ f hf (Δ.sideCorner T' j false)
  have n4 := cornerCoordinate_nonneg Δ f hf (Δ.sideCorner T' j true)
  simp only at e1 e2 ⊢
  rw [h] at e1
  omega

/-- On the thrice-punctured sphere, one arc in one corner of one face is not admissible: its edge
is crossed once from one side and never from the other.
Catalogue: qt-def-admissible-corner-coloring. -/
theorem not_isAdmissibleCornerColoring_twoTriangles :
    ¬twoTriangles.IsAdmissibleCornerColoring
      fun c => if c = twoTriangles.sideCorner 0 0 false then 1 else 0 := by
  intro h
  have := h 0 0 1 0 (by decide)
  revert this
  decide

section Residue

variable {Δ} {g : ℕ} {V : Finset (ClosedSurface g)}
  (T : Δ.IdealRealization (FiniteTypeSurface g V))

/-- The empty diagram has no peripheral loop: `∅ ∈ S•`.
Catalogue: qt-con-simple-diagrams-without-peripheral-loops-s-a. -/
theorem empty_mem_nonperipheralSimpleDiagrams :
    Quot.mk _ (FramedLink.empty _) ∈ FiniteTypeSurface.nonperipheralSimpleDiagrams g V :=
  ⟨_, isSimpleDiagram_empty, fun k => Empty.elim k, rfl⟩

end Residue

/-- The degenerate case of `X̄`: the empty set generates the zero group, `∅̄ = 0`.
Catalogue: qt-def-residue-group-r-f-and-the-number-d-f. -/
theorem coordinateGroup_empty : Δ.coordinateGroup ∅ = ⊥ := by
  simp only [coordinateGroup, Set.image_empty, AddSubgroup.closure_empty]

/-- `X̄` is the group generated by `X`, not its saturation: `(1, 1, 1) ∉ ⟨(2, 2, 2)⟩`.
Catalogue: qt-def-residue-group-r-f-and-the-number-d-f. -/
theorem one_notMem_coordinateGroup_two :
    (fun _ => (1 : ℤ)) ∉ oneTriangle.coordinateGroup {fun _ => 2} := by
  simp only [coordinateGroup, Set.image_singleton, AddSubgroup.mem_closure_singleton, not_exists]
  intro n hn
  have := congrFun hn 0
  simp at this
  omega

/-- `ord ζ = 6` (`m = 3`, `4 ∤ 6`) on the four-punctured sphere: `D_ζ = 3^{2} = 9`.
Catalogue: qt-def-residue-group-r-f-and-the-number-d-f. -/
theorem residueNumber_orderOf_six (ζ : ℂˣ) (hζ : orderOf ζ = 6) (V : Finset (ClosedSurface 0))
    (hV : V.card = 4) : FiniteTypeSurface.residueNumber 0 V ζ = 9 := by
  have hm : Kauffman.chebyshevFrobeniusOrder ζ = 3 := by
    rw [Kauffman.chebyshevFrobeniusOrder, orderOf_pow' ζ (by norm_num), hζ]; rfl
  rw [FiniteTypeSurface.residueNumber, hm, hV, hζ]; decide

/-- `ord ζ = 4` (`m = 1`, `4 ∣ 4`) on the once-punctured torus: `D_ζ = 2^{2} = 4`.
Catalogue: qt-def-residue-group-r-f-and-the-number-d-f. -/
theorem residueNumber_orderOf_four (ζ : ℂˣ) (hζ : orderOf ζ = 4) (V : Finset (ClosedSurface 1))
    (hV : V.card = 1) : FiniteTypeSurface.residueNumber 1 V ζ = 4 := by
  have hm : Kauffman.chebyshevFrobeniusOrder ζ = 1 := by
    rw [Kauffman.chebyshevFrobeniusOrder, orderOf_pow' ζ (by norm_num), hζ]; rfl
  rw [FiniteTypeSurface.residueNumber, hm, hV, hζ]; decide

/-- `ord ζ = 8` (`m = 2`, `4 ∣ 8`) on the closed genus-2 surface: `D_ζ = 2^{4} 2^{6} = 1024`.
Catalogue: qt-def-residue-group-r-f-and-the-number-d-f. -/
theorem residueNumber_orderOf_eight (ζ : ℂˣ) (hζ : orderOf ζ = 8) :
    FiniteTypeSurface.residueNumber 2 ∅ ζ = 1024 := by
  have hm : Kauffman.chebyshevFrobeniusOrder ζ = 2 := by
    rw [Kauffman.chebyshevFrobeniusOrder, orderOf_pow' ζ (by norm_num), hζ]; rfl
  rw [FiniteTypeSurface.residueNumber, hm, hζ]; decide

/-- The degenerate case: on `F_{0,p}`, `p ≤ 2`, the exponent `6g - 6 + 2p` truncates to
`0` and `D_ζ = 1`, for every `ζ`.
Catalogue: qt-def-residue-group-r-f-and-the-number-d-f. -/
theorem residueNumber_zero_of_card_le_two (V : Finset (ClosedSurface 0)) (hV : V.card ≤ 2)
    (ζ : ℂˣ) : FiniteTypeSurface.residueNumber 0 V ζ = 1 := by
  rw [FiniteTypeSurface.residueNumber, Nat.sub_eq_zero_of_le (by omega)]
  split_ifs <;> simp only [mul_zero, pow_zero, mul_one]

/-- `m = ord(ζ⁴)` is Mathlib's `orderOf (ζ ^ 4)`, and `m = ord ζ / gcd(4, ord ζ)`.
Catalogue: qt-not-m-ord. -/
theorem chebyshevFrobeniusOrder_agreement (ζ : ℂˣ) :
    Kauffman.chebyshevFrobeniusOrder ζ = orderOf (ζ ^ 4) ∧
      Kauffman.chebyshevFrobeniusOrder ζ = orderOf ζ / Nat.gcd 4 (orderOf ζ) :=
  ⟨rfl, by rw [Kauffman.chebyshevFrobeniusOrder, orderOf_pow' ζ (by norm_num), Nat.gcd_comm]⟩

/-- The canonical order on `K_Δ` is the pointwise order, Mathlib's `Pi.partialOrder` restricted
to `K_Δ` by `Subtype.partialOrder`: `k ≤ k'` iff `k(e) ≤ k'(e)` for every edge `e`; and it refines
every lexicographic order `≺_I` (`k ≤ k'` implies `lexKey idx k ≤ lexKey idx k'`).
Catalogue: qt-not-the-canonical-partial-ordering-on-k. -/
theorem balancedMaps_le_agreement {n : ℕ} (idx : Δ.Edge ≃ Fin n) (k k' : Δ.balancedMaps) :
    ((Subtype.partialOrder (· ∈ Δ.balancedMaps)).le k k' ↔
        (Pi.partialOrder : PartialOrder (Δ.Edge → ℤ)).le k k') ∧
      (k ≤ k' ↔ ∀ e, (k : Δ.Edge → ℤ) e ≤ (k' : Δ.Edge → ℤ) e) ∧
      (k ≤ k' → Δ.lexKey idx k ≤ Δ.lexKey idx k') := by
  refine ⟨Iff.rfl, Iff.rfl, fun h => ?_⟩
  have h' : (k : Δ.Edge → ℤ) ≤ k' := h
  simp only [lexKey, WithBot.map_coe]
  exact WithBot.coe_le_coe.2 (Pi.toLex_monotone fun j => h' (idx.symm j))

end IdealTriangulationSanity

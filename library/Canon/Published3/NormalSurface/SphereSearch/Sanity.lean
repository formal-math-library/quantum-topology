/-
Tests for almost normal spheres and for the search for a fundamental one.
-/
import Canon.Lemmas.Links3.NormalSurface.ProjectiveSpace
import Canon.Lemmas.Links3.NormalSurface.SphereSearch
import Canon.Lemmas.NormalSurface.Gluing.CellDictionary
import Canon.Lemmas.NormalSurfaces.LinkSurface
import Canon.Published3.NormalSurface.PieceCoordinates.Sanity
import Canon.Published3.NormalSurface.SphereSearch

/-!
# Tests for the search for an almost normal sphere

Almost normal spheres:

* `Published3.NormalSurface.isAlmostNormalSphere_iff`: they are the connected surfaces with one
  octagon and the Euler characteristic two.
* `Published3.NormalSurface.exists_isAlmostNormalSphere_octagon`: an octagon in the 3-sphere.
* `Published3.NormalSurface.not_isAlmostNormalSphere_of_isVertexLink`: the link of a vertex is
  normal.
* `Published3.NormalSurface.IsAlmostNormalSphere.not_le`: no vertex link is a summand.
* `Published3.NormalSurface.exists_eulerCharacteristic_two`,
  `Published3.NormalSurface.not_isAlmostNormalSphere_turned`: a lens space contains a surface with
  one octagon and the Euler characteristic two, but no almost normal sphere.

The search:

* `Published3.NormalSurface.hasFundamentalSphere_iff`: it looks for a fundamental solution of the
  matching equations with the Euler characteristic two.
* `Published3.NormalSurface.IsAlmostNormalSphere.hasFundamentalSphere`: it succeeds if there is an
  almost normal sphere and every normal sphere is the link of a vertex.
* `Published3.NormalSurface.hasFundamentalSphere_folded`: it succeeds in the 3-sphere.
* `Published3.NormalSurface.not_hasFundamentalSphere_turned`: it fails in the lens space.
* `Published3.NormalSurface.not_hasFundamentalSphere_projectiveSpace`: it fails in projective space,
  although there is an almost normal sphere, the sum of two projective planes.
-/

namespace Published3.NormalSurface

open Finset Matrix TetrahedralGluing

variable {τ : Type} [Fintype τ] {g : TetrahedralGluing τ} {S : Set g.space} {x : τ × Fin 10 → ℕ}

/-! ### Almost normal spheres -/

/-- **Almost normal spheres** are the connected surfaces with one octagon and the Euler
characteristic two. -/
theorem isAlmostNormalSphere_iff (h : g.HasPieceCoordinates S x) (hrev : g.HasNoReversedEdge) :
    IsAlmostNormalSphere g S ↔ IsOctagonal x ∧ IsConnected S ∧ eulerCharacteristic g x = 2 := by
  rw [IsAlmostNormalSphere, ← FundamentalSphere.isOctagonal_iff h]
  exact and_congr_right fun hx =>
    FundamentalSphere.nonempty_homeomorph_sphere_iff h hrev (FundamentalSphere.octagons_le_one hx)

/-- The triangulation of the 3-sphere by one tetrahedron reverses no edge. -/
theorem hasNoReversedEdge_folded : foldedSphere.HasNoReversedEdge :=
  NormalSurfaces.hasNoReversedEdge_of_isSigning (μ := 0) (by
    unfold NormalSurfaces.IsSigning
    decide)

/-- The triangulation of a lens space by one tetrahedron reverses no edge. -/
theorem hasNoReversedEdge_turned : turnedTetrahedron.HasNoReversedEdge :=
  NormalSurfaces.hasNoReversedEdge_of_isSigning (μ := 0) (by
    unfold NormalSurfaces.IsSigning
    decide)

/-- **An octagon** in the 3-sphere is an almost normal sphere. -/
theorem exists_isAlmostNormalSphere_octagon :
    ∃ S, foldedSphere.HasPieceCoordinates S (Pi.single ((), 7) 1) ∧
      IsAlmostNormalSphere foldedSphere S := by
  have ho : IsOctagonal (Pi.single ((), 7) 1 : Unit × Fin 10 → ℕ) := by
    unfold IsOctagonal
    decide +kernel
  exact FundamentalSphere.exists_sphere hasNoReversedEdge_folded
    (FundamentalSphere.isHilbertBasisElement_single (by decide +kernel)) ho
    NormalSurfaceSanity.eulerCharacteristic_octagon

/-- **The link of a vertex** has no octagon. -/
theorem not_isAlmostNormalSphere_of_isVertexLink {v : g.space} (hS : g.IsVertexLink v S) :
    ¬ IsAlmostNormalSphere g S := fun h => FundamentalSphere.not_isOctagonal_linkCoordinates
  ((FundamentalSphere.isOctagonal_iff (hS.hasPieceCoordinates g)).2 h.1)

/-- **No vertex link is a summand** of an almost normal sphere, because it would be a component. -/
theorem IsAlmostNormalSphere.not_le {v : g.space} {G : Set g.space} {z : τ × Fin 10 → ℕ}
    (h : IsAlmostNormalSphere g S) (hx : g.HasPieceCoordinates S x) (hG : g.IsVertexLink v G)
    (hz : g.HasPieceCoordinates G z) : ¬ z ≤ x := fun hle => by
  obtain rfl := HasPieceCoordinates.unique g hz (hG.hasPieceCoordinates g)
  have ho := (FundamentalSphere.isOctagonal_iff hx).2 h.1
  have hS : IsConnected S := by
    obtain ⟨e⟩ := h.2
    have := isConnected_iff_connectedSpace.1 (isConnected_sphere (E := EuclideanSpace ℝ (Fin 3))
      (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
    exact isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous)
  obtain rfl := g.eq_linkCoordinates_of_connected hG.1
    (FundamentalSphere.isConnectedCoordinates hx (FundamentalSphere.octagons_le_one ho) hS) hle
  exact FundamentalSphere.not_isOctagonal_linkCoordinates ho

/-- **A surface that is no sphere**: in the lens space `L(4, 1)` an octagon, which forms a Klein
bottle, and the link of the vertex have together the Euler characteristic two. -/
theorem exists_eulerCharacteristic_two :
    ∃ S, turnedTetrahedron.IsOctagonalAlmostNormalSurface S ∧ ∃ x,
      turnedTetrahedron.HasPieceCoordinates S x ∧ eulerCharacteristic turnedTetrahedron x = 2 := by
  obtain ⟨S, hS, hS'⟩ := FundamentalSphere.exists_surface (g := turnedTetrahedron)
    (x := fun i => ![1, 1, 1, 1, 0, 0, 0, 0, 1, 0] i.2) (by decide +kernel) (by
      unfold IsOctagonal
      decide +kernel)
  refine ⟨S, hS', _, hS, ?_⟩
  simp only [eulerCharacteristic, valency, card_edge_turned]
  decide +kernel

/-- **There is no almost normal sphere** in this lens space.  A surface with one octagon consists of
the Klein bottle and links of the vertex. -/
theorem not_isAlmostNormalSphere_turned (S : Set turnedTetrahedron.space) :
    ¬ IsAlmostNormalSphere turnedTetrahedron S := fun hS => by
  obtain ⟨x, hx, -⟩ := hS.1.exists_hasPieceCoordinates turnedTetrahedron
  obtain ⟨⟨h1, h2⟩, -, hχ⟩ := (isAlmostNormalSphere_iff hx hasNoReversedEdge_turned).1 hS
  have hx' := turnedTetrahedron.arcSum_eq_of_hasPieceCoordinates hx
  have e01 : x ((), 1) + (x ((), 4) + (x ((), 8) + x ((), 9))) =
      x ((), 2) + (x ((), 6) + (x ((), 7) + x ((), 8))) := arcs_eq hx' ((), 0) (b := 1) (by decide)
  have e02 : x ((), 2) + (x ((), 5) + (x ((), 7) + x ((), 9))) =
      x ((), 3) + (x ((), 5) + (x ((), 7) + x ((), 9))) := arcs_eq hx' ((), 0) (b := 2) (by decide)
  have e20 : x ((), 0) + (x ((), 5) + (x ((), 7) + x ((), 9))) =
      x ((), 1) + (x ((), 5) + (x ((), 7) + x ((), 9))) := arcs_eq hx' ((), 2) (b := 0) (by decide)
  have e21 : x ((), 1) + (x ((), 6) + (x ((), 7) + x ((), 8))) =
      x ((), 2) + (x ((), 4) + (x ((), 8) + x ((), 9))) := arcs_eq hx' ((), 2) (b := 1) (by decide)
  have h1' : x ((), 7) + (x ((), 8) + x ((), 9)) = 1 := by
    rw [← h1, show ({k | 7 ≤ k} : Finset (Fin 10)) = {7, 8, 9} by decide]
    simp
  have h2' : ∀ k l : Fin 10, 4 ≤ k → 4 ≤ l → k ≠ l → x ((), k) = 0 ∨ x ((), l) = 0 :=
    fun k l hk hl hkl => by
      by_contra! h
      exact hkl (h2 () k l hk hl h.1 h.2)
  have hsq : ∀ k : Fin 10, 4 ≤ k → k < 7 → x ((), k) = 0 := fun k h4 h7 => by
    have := h2' k 7 h4 (by decide) h7.ne
    have := h2' k 8 h4 (by decide) (h7.trans (by decide)).ne
    have := h2' k 9 h4 (by decide) (h7.trans (by decide)).ne
    omega
  have h4 := hsq 4 (by decide) (by decide)
  have h5 := hsq 5 (by decide) (by decide)
  have h6 := hsq 6 (by decide) (by decide)
  obtain ⟨m, rfl⟩ : ∃ m, x = fun i => ![m, m, m, m, 0, 0, 0, 0, 1, 0] i.2 := by
    refine ⟨x ((), 0), funext fun ⟨u, k⟩ => ?_⟩
    change x ((), k) = _
    fin_cases k <;> simp <;> omega
  rcases m with _ | m
  · simp only [eulerCharacteristic, valency, card_edge_turned] at hχ
    revert hχ
    decide +kernel
  · have hG := NormalSurfaces.isVertexLink_linkSet turnedTetrahedron () 0
    refine hS.not_le hx hG (hG.hasPieceCoordinates turnedTetrahedron) fun ⟨u, k⟩ => ?_
    unfold linkCoordinates
    fin_cases k <;> simp <;> split_ifs <;> simp

/-! ### The search -/

/-- **The search** looks for a fundamental solution of the matching equations with one octagon and
the Euler characteristic two. -/
theorem hasFundamentalSphere_iff [DecidableEq τ] (hrev : g.HasNoReversedEdge) :
    HasFundamentalSphere g ↔ ∃ x, IsHilbertBasisElement (matchingEquations g) x ∧ IsOctagonal x ∧
      eulerCharacteristic g x = 2 :=
  FundamentalSphere.hasFundamentalSphere_iff hrev

/-- **The search finds** an almost normal sphere if there is one and every normal sphere is the link
of a vertex. -/
theorem IsAlmostNormalSphere.hasFundamentalSphere {n : ℕ} {g : TetrahedralGluing (Fin n)}
    {S : Set g.space} (h : IsAlmostNormalSphere g S) (hrev : g.HasNoReversedEdge)
    (hN : ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S) :
    HasFundamentalSphere g := by
  have D := g.isCellDictionary hrev
  obtain ⟨x, ⟨hx, hc, ho, hχ⟩, h0, -, hi⟩ := D.exists_indecomposable_of_sphere hrev hN ⟨S, h⟩
  obtain ⟨S, hS⟩ := D.exists_surface x hx hc ho.le
  have hs (y : Fin n × Fin 10 → ℕ) : _root_.NormalSurface.SolvesAll g.matchingEquations y ↔
      matchingEquations g *ᵥ (fun k => (y k : ℤ)) = 0 :=
    (g.solvesAll_matchingEquations_iff y).trans solves_iff_arcSum.symm
  refine (hasFundamentalSphere_iff hrev).2 ⟨x, ⟨(hs x).1 hx, h0, fun y z hy _ e =>
    (hi y ((hs y).2 hy) (e ▸ le_self_add)).imp_right fun h => left_eq_add.1 (h.trans e)⟩,
      (FundamentalSphere.isOctagonal_iff hS).2 (D.isOctagonal x S ho hS), ?_⟩
  exact_mod_cast (Links.PieceCounts.hasEulerCharacteristic_iff hrev
    (g.arcSum_eq_of_hasPieceCoordinates hS)).1 hχ

/-- **The search succeeds** in the 3-sphere made of one tetrahedron. -/
theorem hasFundamentalSphere_folded : HasFundamentalSphere foldedSphere :=
  (hasFundamentalSphere_iff hasNoReversedEdge_folded).2
    ⟨_, FundamentalSphere.isHilbertBasisElement_single (by decide +kernel), by
      unfold IsOctagonal
      decide +kernel, NormalSurfaceSanity.eulerCharacteristic_octagon⟩

/-- **The search fails** in the lens space. -/
theorem not_hasFundamentalSphere_turned : ¬ HasFundamentalSphere turnedTetrahedron :=
  fun ⟨S, _, hS, _⟩ => not_isAlmostNormalSphere_turned S hS

/-- **The search fails** in projective space, although there is an almost normal sphere. -/
theorem not_hasFundamentalSphere_projectiveSpace :
    (∃ S, IsAlmostNormalSphere ProjectiveSpace.gluing S) ∧
      ¬ HasFundamentalSphere ProjectiveSpace.gluing := by
  refine ⟨ProjectiveSpace.exists_sphere, fun h => ?_⟩
  obtain ⟨x, hx, ho, hχ⟩ :=
    (hasFundamentalSphere_iff ProjectiveSpace.hasNoReversedEdge_gluing).1 h
  exact ProjectiveSpace.eulerCharacteristic_ne_two hx ho hχ

end Published3.NormalSurface

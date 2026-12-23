/-
Tests for the recognition of the 3-sphere.
-/
import Canon.AlgebraicTopology.HomologySphere.Sanity
import Canon.Lemmas.Links3.NormalSurface.LensSearch
import Canon.Lemmas.Links3.NormalSurface.SphereExamples
import Canon.Lemmas.TopManifold.Closed
import Canon.Published3.NormalSurface.Crushing.Sanity
import Canon.Published3.NormalSurface.SphereRecognition

/-!
# Tests: the recognition of the 3-sphere

* The 3-sphere is recognised in the doubled tetrahedron, which is crushed along the double of a
  square until nothing is left.
* In the triangulation of the 3-sphere by one tetrahedron with one vertex nothing is crushed, and an
  almost normal sphere is found.
* In a triangulation of a lens space by one tetrahedron nothing is crushed, and no almost normal
  sphere is found.
* A recognised space is connected.
-/

namespace Published3.SphereRecognitionSanity

open Metric NormalSurface TetrahedralGluing NormalSurfaces SphereExamples
  Canon.Models.DoubledTetrahedron

/-- Nothing is left to do when there are no tetrahedra. -/
theorem hasSphereReduction_of_isEmpty {τ : Type} [IsEmpty τ] (g : TetrahedralGluing τ) :
    HasSphereReduction g :=
  ⟨⟨τ, g⟩, .refl, fun _ h => isEmptyElim h.2.2.choose, fun v => by
    obtain ⟨x, -⟩ := Quot.exists_rep v
    exact isEmptyElim x.1⟩

/-- The doubled tetrahedron is crushed along the double of a square, which leaves no tetrahedra. -/
theorem isRecognisedAsSphere_doubledGluing : IsRecognisedAsSphere doubledGluing := by
  have e : doubledGluing.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := kHomeoSphere
  have hp : IsEmpty (uncrushed (polarization fun (t : Fin 2) (k : Fin 3) =>
      squareCoordinates (t, (k.natAdd 4).castAdd 3))) :=
    ⟨fun t => absurd (mem_uncrushed_polarization_iff.1 t.2 0) (by simp [squareCoordinates])⟩
  obtain ⟨g', hg', h⟩ := hasSphereReduction_of_isEmpty (⟨fun f => isEmptyElim f.1,
    fun f => isEmptyElim f.1, fun f => isEmptyElim f.1, fun f => isEmptyElim f.1,
      fun f => isEmptyElim f.1, fun f => isEmptyElim f.1⟩ :
        TetrahedralGluing (uncrushed (polarization fun (t : Fin 2) (k : Fin 3) =>
          squareCoordinates (t, (k.natAdd 4).castAdd 3))))
  exact ⟨(TopManifold.isClosedManifold_sphere 3).of_homeomorph e.symm,
    (AlgebraicTopology.hasHomologyOfSphere_congr ℤ e).2
      (AlgebraicTopology.hasHomologyOfSphere_sphere ℤ 3), g',
    .head ⟨_, _, _, isNontrivialNormalSphere_doubleFlatSquare, hasPieceCoordinates_doubleFlatSquare,
      fun t => isEmptyElim t, rfl⟩ hg', h⟩

/-- A recognised space is connected. -/
theorem pathConnectedSpace_of_isRecognisedAsSphere {τ : Type} {g : TetrahedralGluing τ}
    (h : IsRecognisedAsSphere g) : PathConnectedSpace g.space :=
  h.2.1.pathConnectedSpace ℤ three_ne_zero

/-- The normal torus around the edge `03` of the one tetrahedron: triangles at the other two corners
and a square. -/
def edgeTorus (p : Fin 1 × Fin 10) : ℕ := ![0, 1, 1, 0, 0, 0, 1, 0, 0, 0] p.2

/-- The torus solves the matching equations. -/
theorem arcSum_edgeTorus : ∀ f b, arcSum edgeTorus f b =
    arcSum edgeTorus (GluingSanity.oneGluing.partner f) (GluingSanity.oneGluing.vertexMap f b) := by
  decide

/-- Copies of the torus have Euler characteristic zero. -/
theorem hasEulerCharacteristic_edgeTorus (c : ℕ) :
    GluingSanity.oneGluing.HasEulerCharacteristic ((c + 1) • edgeTorus) 0 := by
  have h1 : GluingSanity.oneGluing.HasEulerCharacteristic edgeTorus 0 := by
    rw [HasEulerCharacteristic, GluingSanity.oneGluing.coordinateWeight_eq
      ((GluingSanity.oneGluing.solvesAll_matchingEquations_iff _).2 arcSum_edgeTorus)]
    decide
  induction c with
  | zero => simpa using h1
  | succ c ih =>
    rw [add_smul, one_smul, add_comm]
    simpa using h1.add (g := GluingSanity.oneGluing) GluingSanity.hasNoReversedEdge_oneGluing
      arcSum_edgeTorus ih

/-- The normal spheres of the triangulation by one tetrahedron with one vertex are vertex links. -/
theorem forall_normalSphere_oneGluing : ∀ S : Set GluingSanity.oneGluing.space,
    GluingSanity.oneGluing.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        ∃ v, GluingSanity.oneGluing.IsVertexLink v S := by
  refine (forall_normalSphere_isVertexLink_iff_coordinates
    GluingSanity.hasNoReversedEdge_oneGluing).2 fun x hx hc ho hcon hχ => ?_
  have h := (GluingSanity.oneGluing.solvesAll_matchingEquations_iff x).1 hx
  have h7 : ∀ k : Fin 10, 7 ≤ k.val → x (0, k) = 0 := apply_eq_zero_of_octagonCount ho 0
  have o7 := h7 7 (by decide)
  have o8 := h7 8 (by decide)
  have o9 := h7 9 (by decide)
  have e01 := h (0, 0) 1
  have e02 := h (0, 0) 2
  have e03 := h (0, 0) 3
  have e10 := h (0, 1) 0
  simp [arcSum, Fin.sum_univ_succ, arcNumber, GluingSanity.oneGluing, GluingSanity.turnPerm,
    Equiv.swap_apply_def] at e01 e02 e03 e10
  have c45 := hc 0 4 5 (by simp [IsMiddleType]) (by simp [IsMiddleType]) (by decide)
  obtain ⟨hv, -⟩ := GluingSanity.exists_almostNormal_sphere_oneGluing
  by_cases h0 : 0 < x (0, 0)
  · refine ⟨_, eq_linkCoordinates_of_connected _ ⟨0, 0, rfl⟩ hcon ?_⟩
    rintro ⟨s, l⟩
    obtain rfl : s = 0 := Subsingleton.elim s 0
    by_cases hl : l.val < 4
    · simp only [linkCoordinates, dif_pos hl, hv, if_true]
      fin_cases l <;> simp at hl ⊢ <;> omega
    · simp [linkCoordinates, dif_neg hl]
  · exfalso
    have hxc : x = x (0, 6) • edgeTorus := by
      funext ⟨s, k⟩
      obtain rfl : s = 0 := Subsingleton.elim s 0
      fin_cases k <;> simp [edgeTorus] <;> omega
    obtain ⟨⟨p, hp⟩, -⟩ := hcon
    obtain ⟨c, hc0⟩ : ∃ c, x (0, 6) = c + 1 := Nat.exists_eq_succ_of_ne_zero fun e => by
      rw [hxc, e, zero_smul] at hp
      exact absurd hp (lt_irrefl 0)
    rw [hxc, hc0] at hχ
    exact absurd (hχ.unique _ (hasEulerCharacteristic_edgeTorus c)) (by norm_num)

/-- The space of a triangulation by one tetrahedron is connected. -/
theorem connectedSpace_space (g : TetrahedralGluing (Fin 1)) : ConnectedSpace g.space := by
  have : PathConnectedSpace (stdSimplex ℝ (Fin 4)) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_stdSimplex ℝ (Fin 4)).isPathConnected ⟨_, single_mem_stdSimplex ℝ 0⟩)
  refine (Function.Surjective.connectedSpace (f := fun x => Quot.mk g.Glued ⟨0, x⟩)
    (fun z => ?_) (continuous_quot_mk.comp continuous_sigmaMk))
  obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep z
  obtain rfl : t = 0 := Subsingleton.elim t 0
  exact ⟨x, rfl⟩

/-- In the triangulation by one tetrahedron with one vertex an almost normal sphere is found. -/
theorem hasSphereReduction_oneGluing : HasSphereReduction GluingSanity.oneGluing := by
  refine ⟨⟨_, _⟩, .refl, fun S h => ?_, fun v => ?_⟩
  · obtain ⟨v, hv⟩ := forall_normalSphere_oneGluing S h.1 h.2.1
    exact not_isNontrivialNormalSphere hv h
  · obtain ⟨-, S, hS, -, hS1, -, hS2⟩ := GluingSanity.exists_almostNormal_sphere_oneGluing
    have := connectedSpace_space GluingSanity.oneGluing
    exact ⟨S, PreconnectedSpace.connectedComponent_eq_univ v ▸ S.subset_univ, hS, hS1, hS2⟩

/-- In the triangulation of a lens space by one tetrahedron nothing is crushed, and no almost normal
sphere is found. -/
theorem not_hasSphereReduction_fallbackGluing : ¬ HasSphereReduction fallbackGluing := by
  rintro ⟨g', hg', -, h⟩
  obtain rfl : ⟨_, fallbackGluing⟩ = g' := by
    rcases hg'.cases_head with h | ⟨_, ⟨S, -, -, hS, -⟩, -⟩
    · exact h
    · obtain ⟨v, hv⟩ := forall_normalSphere_fallbackGluing S hS.1 hS.2.1
      exact absurd hS (not_isNontrivialNormalSphere hv)
  obtain ⟨S, -, hS, ht, ⟨e⟩⟩ := h (fallbackGluing.vertex 0 0)
  exact (LensSearch.isEmpty_homeomorph_sphere hS ht).false e

end Published3.SphereRecognitionSanity

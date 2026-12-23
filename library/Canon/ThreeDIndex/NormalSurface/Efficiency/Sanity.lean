/-
Tests of the notions of efficient ideal triangulations.
-/
import Canon.Lemmas.Checks.Surface.ClosedSurfaces
import Canon.Lemmas.NormalEfficiency.CoherentSides
import Canon.Lemmas.NormalEfficiency.Dictionary
import Canon.Lemmas.NormalEfficiency.GiesekingLink
import Canon.Lemmas.NormalEfficiency.LevelCollar
import Canon.Lemmas.NormalEfficiency.ProjectiveCylinder
import Canon.Lemmas.NormalEfficiency.ProjectiveDouble
import Canon.Lemmas.NormalEfficiency.SmallModels
import Canon.Lemmas.ThreeDIndex.KleinBottleModel
import Canon.ThreeDIndex.NormalSurface.Efficiency
import Canon.ThreeDIndex.NormalSurface.Embedded.Sanity
import Canon.ThreeDIndex.NormalSurface.Sanity

/-!
# Tests: efficient ideal triangulations

* For oriented triangulations both notions are read from the vectors of normal surfaces, and
  1-efficiency is the condition on vectors of the same name.
* Examples of the four kinds of surfaces, as subsets of the manifold: the torus that links the cusp
  of the figure-eight knot, a torus that links nothing, a sphere, a projective plane and a Klein
  bottle.
* The figure-eight triangulation is 1-efficient; a triangulation with a further torus is 0-efficient
  but not 1-efficient; one with a sphere or a projective plane is not 0-efficient, and one with a
  Klein bottle is not 1-efficient.
* Two-sided projective planes and Klein bottles, which exist in manifolds that are not orientable,
  are allowed.
-/

namespace ComparisonTheorems.NormalEfficiency.EfficiencySanity

open TuraevViro GluedTetrahedra IndexExamples IdealExamples Surface Published3

variable {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M} {S : Set M} {N : T.NormalSurface}

/-! ### Types of normal surfaces -/

/-- A connected normal surface of Euler characteristic zero is a torus or a Klein bottle, according
to the sides of its discs. -/
theorem torus_or_kleinBottle {g : TetrahedralGluing T.Tet} (hT : T.IsOrientedIdeal)
    (hg : T.HasSamePairings g) (h : HasCoordinates T S N) (hN : N.IsConnected)
    (hχ : N.eulerChar = 0) :
    g.IsCoorientable N.pieceCoordinates ∧ Nonempty (S ≃ₜ Circle × Circle) ∨
      ¬g.IsCoorientable N.pieceCoordinates ∧ IsNonorientableOfGenus S 2 := by
  have ho := h.nonempty_orientation_iff hT hg
  rcases (h.types hT.not_hasReversedEdge hN).2.2.2.1 hχ with ht | hk
  · refine .inl ⟨ho.1 ?_, ht⟩
    obtain ⟨e⟩ := ht
    obtain ⟨o⟩ := nonempty_orientation_torus
    exact NormalSurfaces.nonempty_orientation_of_homeomorph e.symm o
  · exact .inr ⟨fun hco => h.not_isNonorientableOfGenus hN (ho.2 hco) 2 hk, hk⟩

/-- In an oriented ideal triangulation normal projective planes and Klein bottles are one-sided. -/
theorem not_isTwoSided (hT : T.IsOrientedIdeal) (hS : IsNormalSurface T S)
    (h : IsProjectivePlane S ∨ IsNonorientableOfGenus S 2) : ¬Manifold3.IsTwoSided S := fun h2 => by
  obtain ⟨g, hg⟩ := T.exists_tetrahedralGluing
  obtain ⟨N, hN⟩ := hS.exists_hasCoordinates
  have ho := (hN.nonempty_orientation_iff hT hg).2 <| isCoorientable_of_isTwoSided hg _
    ((hasCoordinates_iff hg).1 hN).2 (fun t y hy => (hS.2 t).2 y <| by
      rwa [tetrahedronPart_image_inclusion] at hy) h2
  rcases h with hP | hK
  · exact hN.not_isNonorientableOfGenus (hN.isConnected_of_type (.inr (.inl hP))) ho 1
      (Checks.ClosedSurfaces.isNonorientableOfGenus_one_of_isProjectivePlane hP)
  · exact hN.not_isNonorientableOfGenus (hN.isConnected_of_type (.inr (.inr (.inr hK)))) ho 2 hK

/-- The link of the cusp of the figure-eight knot is a normal torus. -/
theorem exists_torus_figureEight : ∃ S, IsNormalSurface figureEight S ∧
    Nonempty (S ≃ₜ Circle × Circle) ∧ IsVertexLinking figureEight S := by
  obtain ⟨g, hg⟩ := figureEight.exists_tetrahedralGluing
  obtain ⟨S, hS⟩ := exists_hasCoordinates torusLink
  have hl := NormalSurfaceSanity.isVertexLink_torusLink (figureEight.cuspAt false 0)
  refine ⟨S, hS.1, ?_, hS.isVertexLinking_iff.2 ⟨_, hl⟩⟩
  exact ((torus_or_kleinBottle ⟨fun _ _ => trivial, by decide⟩ hg hS
    NormalSurfaceSanity.isConnected_torusLink NormalSurfaceSanity.eulerChar_torusLink).resolve_right
      fun h => h.1 (isCoorientable_of_isVertexLink g hl)).2

/-- The twisted double contains a normal torus that links no vertex. -/
theorem exists_torus_twistedDouble : ∃ S, IsNormalSurface twistedDouble S ∧
    Nonempty (S ≃ₜ Circle × Circle) ∧ ¬IsVertexLinking twistedDouble S := by
  obtain ⟨g, hg⟩ := twistedDouble.exists_tetrahedralGluing
  obtain ⟨S, hS⟩ := exists_hasCoordinates twistedTorus
  have hc := NormalSurfaceSanity.isConnected_twistedTorus
  have hχ := NormalSurfaceSanity.eulerChar_values.1
  refine ⟨S, hS.1, ?_, fun h => ?_⟩
  · refine ((torus_or_kleinBottle ⟨fun _ _ => trivial, by decide⟩ hg hS hc hχ).resolve_right
      fun h => ?_).2
    have hd := isConnected_double hg hc h.1
    rcases twistedDouble_cases _ hd (by rw [eulerChar_double, hχ]; rfl) with ⟨c, hl⟩ | he
    · exact not_isVertexLink_double _ c hl
    · exact absurd (congrFun₂ (congrArg (·.tri) he) false 1) (by decide)
  · obtain ⟨c, hl⟩ := hS.isVertexLinking_iff.1 h
    exact NormalSurfaceSanity.not_isVertexLink.2.1 c hl

/-- In `sphereTetrahedron` the link of the vertex is a normal sphere. -/
theorem exists_sphere_sphereTetrahedron : ∃ S, IsNormalSurface sphereTetrahedron S ∧
    Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      IsVertexLinking sphereTetrahedron S := by
  obtain ⟨S, hS⟩ := exists_hasCoordinates NormalSurfaceSanity.sphereLink
  have hc := NormalSurfaceSanity.isConnected_sphereLink
  exact ⟨S, hS.1, (hS.types (IsOrientedIdeal.not_hasReversedEdge ⟨fun _ _ => trivial, by decide⟩)
    hc).2.1.1 NormalSurfaceSanity.eulerChar_sphereLink,
    hS.isVertexLinking_iff.2 (sphereTetrahedron_isVertexLink _ hc)⟩

/-- `projectiveDouble` contains a one-sided normal projective plane. -/
theorem exists_projectivePlane : ∃ S, IsNormalSurface projectiveDouble S ∧ IsProjectivePlane S ∧
    ¬Manifold3.IsTwoSided S := by
  obtain ⟨S, hS⟩ := exists_hasCoordinates projectiveQuads
  have hP := (hS.types isOrientedIdeal_projectiveDouble.not_hasReversedEdge
    isConnected_projectiveQuads).2.2.1.1 eulerChar_projectiveQuads
  exact ⟨S, hS.1, hP, not_isTwoSided isOrientedIdeal_projectiveDouble hS.1 (.inl hP)⟩

open _root_.NormalSurface in
/-- The discs of the surface `kleinBottle` have no sides that agree. -/
theorem not_isCoorientable_kleinBottle {g : TetrahedralGluing kleinTriple.Tet}
    (hg : kleinTriple.HasSamePairings g) : ¬g.IsCoorientable kleinBottle.pieceCoordinates := by
  rintro ⟨ν, hν⟩
  have h3 := hν ((1 : Fin 3), 0, 0) ((2 : Fin 3), 5, 0) 2 0 0 (by decide)
    ⟨by decide, by decide, by decide⟩
  have h4 := hν ((1 : Fin 3), 0, 0) ((2 : Fin 3), 5, 0) 3 0 0 (by decide)
    ⟨by decide, by decide, by decide⟩
  have e3 : g.partner ((1 : Fin 3), 2) = ((2 : Fin 3), 0) ∧
    g.vertexMap ((1 : Fin 3), 2) = kleinTriplePerm 3 := hg (3 : Fin 6)
  have e4 : g.partner ((1 : Fin 3), 3) = ((2 : Fin 3), 1) ∧
    g.vertexMap ((1 : Fin 3), 3) = kleinTriplePerm 4 := hg (4 : Fin 6)
  rw [e3.1, e3.2] at h3
  rw [e4.1, e4.2] at h4
  have h := (h3 rfl ⟨by decide, by decide, by decide⟩).symm.trans
    (h4 rfl ⟨by decide, by decide, by decide⟩)
  revert h
  generalize ν _ = v
  revert v
  decide

/-- `kleinTriple` contains a one-sided normal Klein bottle. -/
theorem exists_kleinBottle : ∃ S, IsNormalSurface kleinTriple S ∧ IsNonorientableOfGenus S 2 ∧
    ¬Manifold3.IsTwoSided S := by
  obtain ⟨g, hg⟩ := kleinTriple.exists_tetrahedralGluing
  obtain ⟨S, hS⟩ := exists_hasCoordinates kleinBottle
  obtain ⟨hT, hc, -, hχ, -⟩ := NormalSurfaceSanity.kleinBottle_clause
  have hK := ((torus_or_kleinBottle hT.1 hg hS hc hχ).resolve_left fun h =>
    not_isCoorientable_kleinBottle hg h.1).2
  exact ⟨S, hS.1, hK, not_isTwoSided hT.1 hS.1 (.inr hK)⟩

/-! ### Efficiency and vectors -/

/-- An oriented ideal triangulation is 1-efficient exactly when it is in terms of vectors. -/
theorem isOneEfficient_iff (hT : T.IsOrientedIdeal) : IsOneEfficient T ↔ T.IsOneEfficient :=
  ⟨fun h => isOneEfficient_of_spheres_of_tori hT (fun S hS => (h.1 S hS).1)
    fun S hS => (h.2 S hS).1, isOneEfficient_of_vectors hT⟩

/-- In an oriented ideal triangulation it is enough to consider spheres and tori: a normal surface
of the two other types is one-sided, and there is a normal sphere or torus around it. -/
theorem isOneEfficient_iff_spheres_tori (hT : T.IsOrientedIdeal) :
    IsOneEfficient T ↔ ∀ S, IsNormalSurface T S →
      ¬Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        (Nonempty (S ≃ₜ Circle × Circle) → IsVertexLinking T S) :=
  ⟨fun h S hS => ⟨(h.1 S hS).1, (h.2 S hS).1⟩, fun h => isOneEfficient_of_vectors hT
    (isOneEfficient_of_spheres_of_tori hT (fun S hS => (h S hS).1) fun S hS => (h S hS).2)⟩

/-- Without normal spheres no connected vector has positive Euler characteristic. -/
theorem eulerChar_nonpos (hT : T.IsOrientedIdeal) (h : ∀ S, IsNormalSurface T S →
    ¬Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (hN : N.IsConnected) :
    N.eulerChar ≤ 0 := by
  have hrev := hT.not_hasReversedEdge
  by_contra! hpos
  obtain ⟨S, hS⟩ := exists_hasCoordinates N
  have ht := hS.types hrev hN
  rcases (by omega : N.eulerChar = 1 ∨ N.eulerChar = 2) with h1 | h2
  · have hd := isConnected_double_of_odd hT hN (by rw [h1]; exact odd_one)
    obtain ⟨S', hS'⟩ := exists_hasCoordinates (double N)
    exact h S' hS'.1 ((hS'.types hrev hd).2.1.1 (by rw [eulerChar_double, h1]; rfl))
  · exact h S hS.1 (ht.2.1.1 h2)

/-- An oriented ideal triangulation is 0-efficient exactly when no connected vector has positive
Euler characteristic. -/
theorem isZeroEfficient_iff (hT : T.IsOrientedIdeal) :
    IsZeroEfficient T ↔ ∀ N : T.NormalSurface, N.IsConnected → N.eulerChar ≤ 0 := by
  have hrev := hT.not_hasReversedEdge
  refine ⟨fun h N => eulerChar_nonpos hT fun S hS => (h S hS).1, fun h S hS => ?_⟩
  obtain ⟨N, hN⟩ := hS.exists_hasCoordinates
  refine ⟨fun hs => ?_, fun ⟨hP, _⟩ => ?_⟩
  · have hc := hN.isConnected_of_type (.inl hs)
    have := (hN.types hrev hc).2.1.2 hs
    have := h N hc
    omega
  · have hc := hN.isConnected_of_type (.inr (.inl hP))
    have := (hN.types hrev hc).2.2.1.2 hP
    have := h N hc
    omega

/-- In an oriented ideal triangulation it is enough to consider spheres: around a one-sided normal
projective plane there is a normal sphere. -/
theorem isZeroEfficient_iff_spheres (hT : T.IsOrientedIdeal) :
    IsZeroEfficient T ↔ ∀ S, IsNormalSurface T S →
      ¬Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨fun h S hS => (h S hS).1, fun h => (isZeroEfficient_iff hT).2 fun _ => eulerChar_nonpos hT h⟩

/-! ### Triangulations -/

/-- The ideal triangulation of the complement of the figure-eight knot is 1-efficient. -/
theorem isOneEfficient_figureEight : IsOneEfficient figureEight :=
  (isOneEfficient_iff ⟨fun _ _ => trivial, by decide⟩).2
    NormalSurfaceSanity.isOneEfficient_figureEight

/-- A triangulation with a spherical vertex link is not 0-efficient. -/
theorem not_isZeroEfficient_sphereTetrahedron : ¬IsZeroEfficient sphereTetrahedron := fun h => by
  obtain ⟨S, hS, hs, -⟩ := exists_sphere_sphereTetrahedron
  exact (h S hS).1 hs

/-- A triangulation with a spherical vertex link is not 1-efficient either. -/
theorem not_isOneEfficient_sphereTetrahedron : ¬IsOneEfficient sphereTetrahedron := fun h =>
  not_isZeroEfficient_sphereTetrahedron h.1

/-- The twisted double contains no normal sphere or projective plane. -/
theorem isZeroEfficient_twistedDouble : IsZeroEfficient twistedDouble :=
  (isZeroEfficient_iff ⟨fun _ _ => trivial, by decide⟩).2 fun N _ => by
    have := (eulerChar_twistedDouble N).1
    omega

/-- The twisted double contains a normal torus that links no vertex. -/
theorem not_isOneEfficient_twistedDouble : ¬IsOneEfficient twistedDouble := fun h => by
  obtain ⟨S, hS, ht, hl⟩ := exists_torus_twistedDouble
  exact hl ((h.2 S hS).1 ht)

/-- A triangulation that contains a one-sided normal projective plane is not 0-efficient. -/
theorem not_isZeroEfficient_projectiveDouble : ¬IsZeroEfficient projectiveDouble := fun h => by
  obtain ⟨S, hS, hP⟩ := exists_projectivePlane
  exact (h S hS).2 hP

/-- A triangulation that contains a one-sided normal Klein bottle is not 1-efficient. -/
theorem not_isOneEfficient_kleinTriple : ¬IsOneEfficient kleinTriple := fun h => by
  obtain ⟨S, hS, hk, h1⟩ := exists_kleinBottle
  exact (h.2 S hS).2 ⟨hk, h1⟩

/-! ### Two-sided projective planes and Klein bottles

In a manifold that is not orientable these surfaces may be two-sided, and only the one-sided ones
are excluded. -/

/-- A vertex-linking surface is two-sided, in a space that need not be orientable. -/
theorem isTwoSided_of_isVertexLinking (hI : ∀ t a, T.ideal t a) (h : IsVertexLinking T S) :
    Manifold3.IsTwoSided S := by
  classical
  obtain ⟨N, hN⟩ := h.1.exists_hasCoordinates
  obtain ⟨c, hc⟩ := hN.isVertexLinking_iff.1 h
  have hL : ∀ k, ∀ s ∈ (fun k => if k = c then {7 / 12} else ∅ : T.Cusp → Finset ℝ) k,
      1 / 2 < s ∧ s < 2 / 3 := by
    intro k s hs
    dsimp only at hs
    split_ifs at hs
    · rw [Finset.mem_singleton.1 hs]
      norm_num
    · simp at hs
  have h' := EmbeddedSanity.hasCoordinates_levelSurface hL
  have e : levelVector (fun k => if k = c then {7 / 12} else ∅ : T.Cusp → Finset ℝ) = N := by
    refine NormalSurface.ext (funext₂ fun t a => ?_) (funext₂ fun t j => (hc.2 t j).symm)
    rw [hc.1, levelVector_tri]
    split_ifs <;> simp
  rw [e] at h'
  obtain ⟨g, hg⟩ := T.exists_tetrahedralGluing
  obtain ⟨φ, hf, hglue, hcut, hS⟩ := exists_truncated_maps hg (fun t => (h'.1.2 t).2)
    (fun t => (hN.1.2 t).2) ((hasCoordinates_iff hg).1 h').2 ((hasCoordinates_iff hg).1 hN).2
  obtain ⟨H, -, -, hH, -⟩ := isNormallyIsotopic_of_homeomorph hI hg φ hf
    (fun t x a => hcut t x a (hI t a)) hglue hS
  rw [← hH]
  refine Manifold3.IsTwoSided.image_homeomorph _ ?_
  convert isTwoSided_heightSet hI c using 1
  refine congrArg (heightSet T) (funext₂ fun k r => propext ?_)
  by_cases hk : k = c <;> simp [hk]

/-- The vertex link of the Gieseking manifold is a normal Klein bottle, and it is two-sided. -/
theorem exists_kleinBottle_gieseking : ∃ S, IsNormalSurface gieseking S ∧
    IsNonorientableOfGenus S 2 ∧ Manifold3.IsTwoSided S := by
  classical
  let N : gieseking.NormalSurface := NormalSurface.cuspLink (gieseking.cuspAt () 0)
  have hl : N.IsVertexLink (gieseking.cuspAt () 0) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨S, hS⟩ := exists_hasCoordinates N
  exact ⟨S, hS.1, isNonorientableOfGenus_giesekingLink hS hl,
    isTwoSided_of_isVertexLinking (fun _ _ => trivial) (hS.isVertexLinking_iff.2 ⟨_, hl⟩)⟩

/-- The triangulation of the Gieseking manifold is 1-efficient: the only connected normal surface is
the vertex link, a two-sided Klein bottle. -/
theorem isOneEfficient_gieseking : IsOneEfficient gieseking := by
  have hl : ∀ {S} {N : gieseking.NormalSurface}, HasCoordinates gieseking S N → N.IsConnected →
      IsVertexLinking gieseking S := fun {S N} hN hc =>
    hN.isVertexLinking_iff.2
      ((Checks.VertexLinks.exists_isVertexLink_iff N).2 ⟨hc, (gieseking_vector N).1⟩)
  refine ⟨fun S hS => ?_, fun S hS => ?_⟩
  all_goals
    obtain ⟨N, hN⟩ := hS.exists_hasCoordinates
    have h0 := (gieseking_vector N).2
  · refine ⟨fun h => ?_, fun ⟨h, _⟩ => ?_⟩
    · have hc := hN.isConnected_of_type (.inl h)
      have := (hN.types not_hasReversedEdge_gieseking hc).2.1.2 h
      omega
    · have hc := hN.isConnected_of_type (.inr (.inl h))
      have := (hN.types not_hasReversedEdge_gieseking hc).2.2.1.2 h
      omega
  · exact ⟨fun h => hl hN (hN.isConnected_of_type (.inr (.inr (.inl h)))), fun ⟨h, h1⟩ => h1
      (isTwoSided_of_isVertexLinking (fun _ _ => trivial)
        (hl hN (hN.isConnected_of_type (.inr (.inr (.inr h))))))⟩

/-- The vertex links of `projectiveCylinder` are two-sided normal projective planes. -/
theorem exists_projectivePlane_cylinder : ∃ S, IsNormalSurface projectiveCylinder S ∧
    IsProjectivePlane S ∧ Manifold3.IsTwoSided S := by
  classical
  let N : projectiveCylinder.NormalSurface :=
    NormalSurface.cuspLink (projectiveCylinder.cuspAt false 0)
  have hl : N.IsVertexLink (projectiveCylinder.cuspAt false 0) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨S, hS⟩ := exists_hasCoordinates N
  have hpos : 0 < N.eulerChar := by
    rw [(projectiveCylinder_vector N).1, hl.1, if_pos rfl]
    omega
  exact ⟨S, hS.1, (hS.types isIdeal_projectiveCylinder.2 hl.isConnected).2.2.1.1
    (projectiveCylinder_cases N hl.isConnected hpos).1,
    isTwoSided_of_isVertexLinking (fun _ _ => trivial) (hS.isVertexLinking_iff.2 ⟨_, hl⟩)⟩

/-- The triangulation `projectiveCylinder` is 0-efficient: its normal projective planes are
two-sided. -/
theorem isZeroEfficient_projectiveCylinder : IsZeroEfficient projectiveCylinder := fun S hS => by
  obtain ⟨N, hN⟩ := hS.exists_hasCoordinates
  refine ⟨fun h => ?_, fun ⟨h, h1⟩ => h1 ?_⟩
  · have hc := hN.isConnected_of_type (.inl h)
    have hχ := (hN.types isIdeal_projectiveCylinder.2 hc).2.1.2 h
    have := (projectiveCylinder_cases N hc (by omega)).1
    omega
  · have hc := hN.isConnected_of_type (.inr (.inl h))
    have hχ := (hN.types isIdeal_projectiveCylinder.2 hc).2.2.1.2 h
    exact isTwoSided_of_isVertexLinking (fun _ _ => trivial)
      (hN.isVertexLinking_iff.2 (projectiveCylinder_cases N hc (by omega)).2)

end ComparisonTheorems.NormalEfficiency.EfficiencySanity

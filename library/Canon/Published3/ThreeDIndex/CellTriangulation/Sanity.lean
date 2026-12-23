/-
Tests for triangulations of the polyhedra of the canonical decomposition.
-/
import Canon.Hyperbolic.CanonicalDecomposition.Sanity
import Canon.Lemmas.FurtherTheory.OctahedralKnot.Subordinate
import Canon.Lemmas.FurtherTheory.ThreeDIndex.DeckVertices
import Canon.Lemmas.Geometry.RegularSubdivision
import Canon.Lemmas.Links3.ThreeDIndex.OctahedraSteps
import Canon.Published3.ThreeDIndex.CellTriangulation
import Canon.Published3.ThreeDIndex.RegularIdealTriangulation.Sanity
import Canon.ThreeDIndex.Subordinate.Sanity

/-!
# Tests for triangulations of the polyhedra

* Every regular ideal triangulation of one polyhedron extends to a choice for all polyhedra.
* A triangulation of the manifold that is subordinate to the canonical decomposition gives such a
  choice: the solid tetrahedra of each polyhedron.
* So there is one for a hyperbolic manifold of finite volume with one cusp, made of two octahedra.
* It is not the only one for this manifold: a flip changes one octahedron and leaves the other one.
* Without tetrahedra a polyhedron is not triangulated.
* The extension of a deck transformation to the sphere at infinity is determined, and in hyperbolic
  space it is the identity.
-/

namespace Published3.CellTriangulationSanity

open Set Hyperbolic TuraevViro TuraevViro.GluedTetrahedra
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {K : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}

/-- The maps are the extensions of the deck transformations to infinity. -/
theorem deckMapsAtInfinity_eq {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) :
    deckMapsAtInfinity S = sphereMap '' S.Γ :=
  Set.ext fun _ => (mem_deckMapsAtInfinity_iff S).trans (exists_congr fun _ =>
    and_congr_right fun _ => eq_comm)

/-- Hyperbolic space has only the trivial deck transformation, the identity at infinity. -/
theorem deckMapsAtInfinity_space :
    deckMapsAtInfinity DoubledBall.hyperbolicStructure = {id} := by
  ext f
  rw [mem_deckMapsAtInfinity_iff, mem_singleton_iff]
  refine ⟨?_, fun h => ⟨1, one_mem _, h.trans (funext sphereMap_one).symm⟩⟩
  rintro ⟨γ, hγ, rfl⟩
  rw [Subgroup.mem_bot.1 hγ]
  exact funext sphereMap_one

/-- A polyhedron has vertices. -/
private theorem nonempty_image_of_isCanonicalCell {X : Type*} [TopologicalSpace X]
    {S : CompleteStructure X} {k : ℕ} {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ}
    {P : Set (OnePoint ℂ)} (hP : S.IsCanonicalCell g P) : (kleinPoint '' P).Nonempty := by
  by_contra he
  obtain ⟨-, L, -, -, hspan⟩ := hP
  rw [not_nonempty_iff_eq_empty.1 he, AffineSubspace.span_empty] at hspan
  exact bot_ne_top hspan

/-- The octahedron of the Picard manifold is not triangulated by no tetrahedra. -/
theorem not_isCellTriangulation_empty : ¬IsCellTriangulation picardModel
    (fun i => Picard.cuspCoord i * dilationMatrix 2 two_pos) fun _ => ∅ := fun h => by
  have hP := CanonicalDecompositionSanity.isCanonicalCell_octahedron
  obtain ⟨_, F, hF, -⟩ := Geometry.IsRegularTriangulation.nonempty (h _ hP).1
    (nonempty_image_of_isCanonicalCell hP)
  exact hF

/-- Deck transformations that preserve orientation carry solid lifts to solid lifts. -/
private theorem exists_isSolidIn (hS : S.IsOriented) {v : K.Lift S → Fin 4 → OnePoint ℂ}
    (hv : ∀ L : K.Lift S, L.HasIdealVertices (v L))
    {γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} (hγ : γ ∈ S.Γ)
    {P : Set (OnePoint ℂ)} {L : K.Lift S} (hL : IsSolidIn v P L) :
    ∃ L', IsSolidIn v (sphereMap γ '' P) L' ∧ range (v L') = sphereMap γ '' range (v L) := by
  obtain ⟨L', -, hx⟩ := SubordinateSanity.exists_lift_smul L hγ
  have e : v L' = fun a => sphereMap γ (v L a) := SubordinateSanity.hasIdealVertices_unique L'
    (hv L') (FurtherTheory.hasIdealVertices_of_deck hx (hv L))
  have er : range (v L') = sphereMap γ '' range (v L) := by rw [e, ← range_comp]; rfl
  refine ⟨L', ⟨er ▸ image_mono hL.1, ?_⟩, er⟩
  obtain ⟨A, rfl⟩ := hS hγ
  rw [e, show (fun a => sphereMap (moebius A) (v L a)) = fun a => moebiusAtInfinity A (v L a) from
    funext fun a => sphereMap_moebius A _]
  exact (FurtherTheory.isPositiveTetrahedron_moebiusAtInfinity_iff A _).2 hL.2

/-- The triangulation of one polyhedron can be prescribed. -/
theorem exists_isCellTriangulation_eq {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    {k : ℕ} {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ} {P : Set (OnePoint ℂ)}
    (hP : S.IsCanonicalCell g P) {T : Set (Set (OnePoint ℂ))}
    (hT : IsRegularIdealTriangulation P T) : ∃ τ, IsCellTriangulation S g τ ∧ τ P = T := by
  obtain ⟨_, h₀⟩ := exists_isCellTriangulation S g
  obtain ⟨τ, h, e, -⟩ := h₀.exists_update hP hT
  exact ⟨τ, h, e⟩

/-- **The solid tetrahedra of a subordinate triangulation** triangulate each polyhedron. -/
theorem isCellTriangulation_of_isFilled {k : ℕ} {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ}
    {v : K.Lift S → Fin 4 → OnePoint ℂ} (hv : ∀ L : K.Lift S, L.HasIdealVertices (v L))
    (h : IsFilled v {P | S.IsCanonicalCell g P}) :
    IsCellTriangulation S g fun P => (fun L => range (v L)) '' {L | IsSolidIn v P L} := by
  have hreg : ∀ P, S.IsCanonicalCell g P → IsRegularIdealTriangulation P
      ((fun L => range (v L)) '' {L | IsSolidIn v P L}) :=
    fun P hP => ((RegularIdealSanity.isTriangulatedCell_iff v).1 (h.1 P hP)).1
  refine fun P hP => ⟨hreg P hP, fun f hf => ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := (mem_deckMapsAtInfinity_iff S).1 hf
  obtain ⟨_, _, ⟨L₀, -, -⟩, -⟩ :=
    Geometry.IsRegularTriangulation.nonempty (hreg P hP) (nonempty_image_of_isCanonicalCell hP)
  have hS := FurtherTheory.isOriented_of_isFilled hv h L₀
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨L, hL, rfl⟩
    obtain ⟨L', hL', e⟩ := exists_isSolidIn hS hv (inv_mem hγ) hL
    have hinv : ∀ Q : Set (OnePoint ℂ), sphereMap γ⁻¹ '' (sphereMap γ '' Q) = Q := fun Q => by
      simp [image_image, sphereMap_inv_apply]
    have hinv' : ∀ Q : Set (OnePoint ℂ), sphereMap γ '' (sphereMap γ⁻¹ '' Q) = Q := fun Q => by
      simp [image_image, sphereMap_apply_inv]
    rw [hinv] at hL'
    exact ⟨_, ⟨L', hL', rfl⟩, (congrArg _ e).trans (hinv' _)⟩
  · rintro _ ⟨_, ⟨L, hL, rfl⟩, rfl⟩
    obtain ⟨L', hL', e⟩ := exists_isSolidIn hS hv hγ hL
    exact ⟨L', hL', e⟩

/-- A manifold with a triangulation subordinate to the canonical decomposition has a triangulation
of its polyhedra. -/
theorem exists_isCellTriangulation_of_isSubordinate (h : K.IsSubordinate S) :
    ∃ (k : ℕ) (g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ) (τ : _),
      S.IsEqualVolumeSystem g ∧ IsCellTriangulation S g τ := by
  obtain ⟨-, k, g, v, hg, hv, hF⟩ := h
  exact ⟨k, g, _, hg, isCellTriangulation_of_isFilled hv hF⟩

/-- Such a manifold exists: two regular ideal octahedra, glued to a hyperbolic manifold of finite
volume with one cusp. -/
theorem exists_isCellTriangulation_octahedra :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3)
          (GluedSpace FurtherTheory.OctahedralKnot.pairing
            FurtherTheory.OctahedralKnot.glueMap fun _ _ => True))
      (S : CompleteStructure ↥((𝓡∂ 3).interior
          (GluedSpace FurtherTheory.OctahedralKnot.pairing
            FurtherTheory.OctahedralKnot.glueMap fun _ _ => True)))
      (k : ℕ) (g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ) (τ : _),
      S.volume < ⊤ ∧ S.IsEqualVolumeSystem g ∧ IsCellTriangulation S g τ := by
  obtain ⟨c, S, hvol, h⟩ := SubordinateSanity.exists_isSubordinate_octahedra
  obtain ⟨k, g, τ, hg, hτ⟩ := exists_isCellTriangulation_of_isSubordinate h
  exact ⟨c, S, k, g, τ, hvol, hg, hτ⟩

/-- **The choice is not unique**: for two octahedra, two choices differ by a flip in the octahedron
`P` and agree in the octahedron `Q`. -/
theorem exists_isFlip_isCellTriangulation :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3)
          (GluedSpace FurtherTheory.OctahedralKnot.pairing
            FurtherTheory.OctahedralKnot.glueMap fun _ _ => True))
      (S : CompleteStructure ↥((𝓡∂ 3).interior
          (GluedSpace FurtherTheory.OctahedralKnot.pairing
            FurtherTheory.OctahedralKnot.glueMap fun _ _ => True)))
      (g : Fin 1 → Matrix.SpecialLinearGroup (Fin 2) ℂ) (P Q : Set (OnePoint ℂ)) (τ τ' : _),
      S.IsEqualVolumeSystem g ∧ S.IsCanonicalCell g P ∧ S.IsCanonicalCell g Q ∧
        IsCellTriangulation S g τ ∧ IsCellTriangulation S g τ' ∧ τ P ≠ τ' P ∧ τ Q = τ' Q ∧
        ∃ Z Z', PointConfiguration.IsFlip kleinPoint Z Z' (τ P) (τ' P) := by
  obtain ⟨c, S, g, P, T, T', -, hg, hne, h⟩ := exists_isFlip_octahedra
  obtain ⟨hP, hT, hT', hTT', hZ⟩ := h false
  obtain ⟨hQ, hU, -⟩ := h true
  obtain ⟨τ, hτ, eT, eU⟩ := Published3.exists_isCellTriangulation_eq hP hQ hne hT hU
  obtain ⟨τ', hτ', eT', eU'⟩ := Published3.exists_isCellTriangulation_eq hP hQ hne hT' hU
  rw [← eT, ← eT'] at hTT' hZ
  exact ⟨c, S, g, _, _, τ, τ', hg, hP, hQ, hτ, hτ', hTT', eU.trans eU'.symm, hZ⟩

end Published3.CellTriangulationSanity

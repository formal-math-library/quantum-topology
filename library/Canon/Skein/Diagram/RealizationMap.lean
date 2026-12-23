/-
The map from the skein space of diagrams to the skein module of framed links.
-/
import Canon.Lemmas.Skein.Diagram.BlackboardUnique
import Canon.Lemmas.Skein.HalfFramed.Lift
import Canon.Lemmas.SurfaceDiagram.Bracket
import Canon.Skein.Diagram.SkeinSpace

/-!
# The blackboard framing as a linear map

Let `p : M → F` be the projection of a smooth `I`-bundle with zero section from an oriented
three-manifold onto a surface.  Every basic diagram of `F`, one without vertices and without
trivial components, has a blackboard-framed link in `M`, and all those of isotopic basic diagrams
are ambient isotopic.  As the classes of the basic diagrams form a basis of the skein space of
diagrams, exactly one linear map sends each basic diagram to its blackboard-framed link.

## Main definition

* `Kauffman.diagramRealization`: this linear map.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Kauffman

open Skein Skein.HalfSkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]
  {o : Manifold.Orientation I M} {p : M → F} {s : F → M}

omit [T2Space F] in
/-- A marked diagram which gives a link diagram without crossings its blackboard framing has no
vertices. -/
theorem IsBlackboardLink.exists_vertexFree {D : SurfaceDiagram (∅ : Set F)}
    {L : HalfSkeinModule.Link I M} (hD : D.crossings = ∅) (h : IsBlackboardLink o p D L) :
    ∃ (n : ℕ) (P : Diagram.MarkedDiagram (𝓡∂ 2) F n), P.IsVertexFree ∧
      D.carrier = (⋃ k, Set.range (P k)) ∧ P.IsRealization o p (L : Set M) := by
  obtain ⟨n, P, hc, hx, -, hr⟩ := h
  refine ⟨n, P, fun i j u v he => ?_, hc, hr⟩
  by_contra hne
  exact Set.notMem_empty (P i u) (hD ▸ hx ▸ ⟨i, j, u, v, rfl, he.symm, hne⟩)

/-- A link diagram without crossings has a blackboard-framed link. -/
theorem exists_isBlackboardLink (hE : Module.finrank ℝ E = 3)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) {D : SurfaceDiagram (∅ : Set F)}
    (hD : D.crossings = ∅) : ∃ L : HalfSkeinModule.Link I M, IsBlackboardLink o p D L := by
  obtain ⟨n, P, hP, hc⟩ := Diagram.MarkedDiagram.exists_vertexFree hD
  obtain ⟨b, hb⟩ := P.exists_isRealizationBand hE (by simp) o hps
  obtain ⟨h1, h2, h3, h4⟩ := hb
  refine ⟨⟨bandSet b, n, b, h1, rfl⟩, n, P, hc, ?_,
    fun i j u v he hne => absurd (hP i j u v he) hne, ⟨s, hps⟩, b, h1, rfl, h2, h3, h4⟩
  rw [hD]
  ext x
  simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff]
  rintro ⟨i, j, u, v, hu, hv, hne⟩
  exact hne (hP i j u v (hu.trans hv.symm))

/-- The blackboard-framed links of isotopic link diagrams without crossings are ambient
isotopic. -/
theorem classOf_eq_of_isBlackboardLink (hE : Module.finrank ℝ E = 3)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    {D D' : SurfaceDiagram (∅ : Set F)}
    (hD : D.crossings = ∅) (hD' : D'.crossings = ∅) (hiso : D.IsotopicB D')
    {L L' : HalfSkeinModule.Link I M} (h : IsBlackboardLink o p D L)
    (h' : IsBlackboardLink o p D' L') : L.classOf = L'.classOf := by
  obtain ⟨n, P, hP, hc, hr⟩ := h.exists_vertexFree hD
  obtain ⟨n', P', hP', hc', hr'⟩ := h'.exists_vertexFree hD'
  obtain ⟨Φ, hΦ, hΦ0, -, himage, -⟩ := hiso
  refine Quotient.sound (s := Link.isotopySetoid I M) ?_
  exact Diagram.MarkedDiagram.ambientIsotopic_of_image_eq hE o hps hP hP' hr hr' Φ hΦ hΦ0
    (by rw [← hc, ← hc']; exact himage)

/-- Exactly one linear map sends the class of every basic diagram to the class of its
blackboard-framed link, the classes of the basic diagrams being a basis. -/
theorem existsUnique_isDiagramRealization (hE : Module.finrank ℝ E = 3)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) (o : Manifold.Orientation I M)
    (R : Type*) [CommRing R] (Ab : Rˣ) :
    ∃! g, IsDiagramRealization o p R Ab g := by
  obtain ⟨b, hb⟩ := exists_basis_multicurveClass R (crossingUnit Ab)
    (B := (∅ : Set F)) (Set.empty_subset _)
  choose D hD hDc using fun c => MulticurveClass.exists_of_eq (B := (∅ : Set F)) c
  choose L hL using fun c => exists_isBlackboardLink (o := o) hE hps (hD c).1
  have key : ∀ γ (hγ : γ ∈ basicDiagrams F) (L' : HalfSkeinModule.Link I M),
      IsBlackboardLink o p γ L' →
        (L (MulticurveClass.of γ hγ)).classOf = L'.classOf := fun γ hγ L' h' =>
    classOf_eq_of_isBlackboardLink hE hps (hD _).1 hγ.1
      ((MulticurveClass.of_eq_of_iff (hD _) hγ).1 (hDc _)) (hL _) h'
  refine ⟨b.constr R fun c => HalfSkeinModule.mk o R Ab (L c), fun γ hγ L' h' => ?_,
    fun g hg => b.ext fun c => ?_⟩
  · refine (congrArg _ (hb γ hγ).symm).trans ((b.constr_basis R _ _).trans ?_)
    rw [HalfSkeinModule.mk, HalfSkeinModule.mk, key γ hγ L' h']
  · rw [b.constr_basis, ← hDc c, hb (D c) (hD c), hDc c]
    exact hg (D c) (hD c) (L c) (hL c)

/-- The **blackboard-framing realization** `g : SD(F; R, A) → S̄(M; R, Ā)`: the `R`-linear map
from the skein space of diagrams of the surface `F` to the skein module with half-integer
framings of the oriented three-manifold `M`, an `I`-bundle over `F`, determined by its values on
the basic diagrams, which form a basis: a diagram `γ` without vertices and without trivial
components goes to `γ^fr`, the curves of `γ` with the framing parallel to `F`, whose bands may be
annuli or Möbius bands.  The surface may be orientable or not.

See more: przytycki-skein-modules-handbook p.28
See more: przytycki-fundamentals-kbsm p.11
See more: przytycki-skein-modules-handbook p.28
See more: przytycki-fundamentals-kbsm p.11
Convention: `A = -Ā²`; `F` lies in `M` as the zero section of the bundle, and a link over the curves of `γ` with bands immersed by the projection is `γ^fr`, any two being isotopic.
-/
def diagramRealization (hE : Module.finrank ℝ E = 3)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) (o : Manifold.Orientation I M)
    (R : Type*) [CommRing R] (Ab : Rˣ) :
    diagramSkeinSpace R (crossingUnit Ab) F →ₗ[R] HalfSkeinModule o R Ab :=
  (existsUnique_isDiagramRealization hE hps o R Ab).choose

end Kauffman

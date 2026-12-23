/-
Tests for surgery presentations of a 3-manifold with a framed link in it.
-/
import Canon.Published3.QuantumInvariant.PairPresentation
import Canon.WRT.BHMVPair.Sanity
import Canon.Lemmas.WRT.PairDiagramHopf

/-!
# Tests for surgery presentations of a pair

* A framed knot in the 3-sphere is presented by every diagram of it with the framing as integer, and
  by no diagram with another integer; the orientation of the sphere counts.
* The 3-sphere and `S¹ × S²` are presented by an unknot with framing `±1` and `0`, and `S¹ × S²`
  with a circle fibre by the Hopf link.
* A presented manifold is a result of surgery, the presented link counts up to isotopy, and the
  presentations of signature zero are those of `WRT.IsBHMVPairValue`.
-/

namespace Published3.PairPresentationSanity

open scoped Manifold ContDiff
open Metric Diagram WRT.PairSanity

/-- Property. Whether a link is presented depends on its isotopy class only. -/
theorem isPairPresentation_congr {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (oM : Manifold.Orientation (𝓡 3) M) {Λ Λ' : Skein.FramedLink (𝓡 3) M} (h : Λ.IsotopicB Λ')
    (D : PD) (o : D.Orientation) (f : D.Component → ℤ) (c : D.Component → Bool) :
    IsPairPresentation D o f c M oM Λ ↔ IsPairPresentation D o f c M oM Λ' :=
  ⟨fun ⟨Λ₀, h₀, hD⟩ => ⟨Λ₀, h₀.trans _ _ _ h, hD⟩,
    fun ⟨Λ₀, h₀, hD⟩ => ⟨Λ₀, h₀.trans _ _ _ (h.symm _ _), hD⟩⟩

/-- Property. The presentations on which the invariant of Blanchet, Habegger, Masbaum and Vogel is
computed are those whose surgery components have a linking matrix of signature zero. -/
theorem isDiagram_iff {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] (oM : Manifold.Orientation (𝓡 3) M) (Λ : Skein.FramedLink (𝓡 3) M)
    (D : PD) (o : D.Orientation) (f : D.Component → ℤ) (c : D.Component → Bool) :
    WRT.IsBHMVPairValue.IsDiagram D o f c M oM Λ ↔ IsPairPresentation D o f c M oM Λ ∧
      (((WRT.framedLinkingMatrix D o f).submatrix (Subtype.val : {a // c a = true} → _)
        Subtype.val).map (Int.cast : ℤ → ℝ)).signature = 0 :=
  Iff.rfl

/-- Property. A presented manifold is the result of surgery on a framed link in the 3-sphere. -/
theorem exists_isSurgery {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M} {Λ : Skein.FramedLink (𝓡 3) M} {D : PD}
    {o : D.Orientation} {f : D.Component → ℤ} {c : D.Component → Bool}
    (h : IsPairPresentation D o f c M oM Λ) :
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      Kirby.IsSurgery L M oM := by
  obtain ⟨Λ₀, -, hD⟩ := h
  exact exists_isSurgery_of_isPairValue _ _ _ M oM Λ₀ 4 1 _ ⟨D, o, f, c, hD, rfl⟩

/-- Non-example. No diagram presents `ℝ³`, which is not compact, with any link. -/
theorem not_isPairPresentation_euclidean
    (Λ : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (D : PD) (o : D.Orientation)
    (f : D.Component → ℤ) (c : D.Component → Bool) :
    ¬ IsPairPresentation D o f c (EuclideanSpace ℝ (Fin 3)) (Manifold.Orientation.euclidean 3) Λ :=
  fun h => by
    obtain ⟨n, L, hL⟩ := exists_isSurgery h
    exact Kirby.not_isSurgery_of_noncompactSpace hL

/-- Example. Let `P` be a diagram of a knot in the 3-sphere. With the linking number of the knot and
its parallel as integer on the one component, a link component, it presents the sphere with the
band between the knot and the parallel. With another integer it does not. -/
theorem isPairPresentation_sphere_knot (P : PD) (o : P.Orientation)
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hP : P.IsDiagramOfSphere o K) (T : Knot.Tube K) (n : ℤ) :
    IsPairPresentation P o (fun _ => n) (fun _ => false)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
        (T.band (Function.Embedding.refl (Fin 1))) ↔
      n = (T.corePair 0).sphereLinkingNumber 0 1 := by
  have hcard : Fintype.card P.Component = 1 := hP.card_component
  constructor
  · rintro ⟨Λ₀, h₀, hD⟩
    obtain ⟨x, -⟩ := Fintype.card_eq_one_iff.1 hcard
    exact hD.eq_sphereLinkingNumber T hcard h₀ x
  · rintro rfl
    obtain ⟨K', D, comp, par, e, h1, h2, h3, h4, h5⟩ :=
      hP.isFramedDiagramOfSphere_knot ((T.corePair 0).sphereLinkingNumber 0 1)
    obtain ⟨h, hh⟩ := Kirby.Trace.exists_homeomorph_boundary_of_fin_zero
      (WRT.attachingMaps fun i : Fin 0 => T (Fin.castAdd 1 i))
    have hemb : (Fin.natAddEmb 0 (m := 1) : Fin 1 ↪ Fin 1) = Function.Embedding.refl _ := by
      ext i
      simp
    rw [← hemb]
    exact ⟨_, Relation.EqvGen.refl _, 0, 1,
      ⟨K, fun _ => (T.corePair 0).sphereLinkingNumber 0 1⟩, T, e, id,
      fun i => by rw [Fin.fin_one_eq_zero i],
      ⟨e.bijective, K', D, comp, par, h1, h2, h3, h4, h5⟩,
      fun a => ⟨fun hc => Bool.noConfusion hc, fun hi => hi.choose.elim0⟩,
      ⟨h, fun x _ => hh x, contMDiffOn_id, fun x _ => Manifold.Orientation.preservesAt_id _ x⟩,
      (Set.image_id _).symm⟩

/-- Non-example. The orientation of the manifold counts: for `n ≠ 0` the round circle with the
integer `n` presents the 3-sphere with a framed unknot, but not the 3-sphere with the opposite
orientation and the same framed unknot. -/
theorem not_isPairPresentation_sphere_neg (n : ℤ) (o : circle.Orientation) (hn : n ≠ 0) :
    ∃ Λ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsPairPresentation circle o (fun _ => n) (fun _ => false)
          (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) Λ ∧
        ¬ IsPairPresentation circle o (fun _ => n) (fun _ => false)
          (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (-Manifold.sphereOrientation 3) Λ := by
  obtain ⟨Λ, h, h', -⟩ := WRT.BHMVPairSanity.isDiagram_sphere_orientation n o hn
  have hc : IsEmpty {a : circle.Component // (fun _ => false) a = true} :=
    ⟨fun a => Bool.noConfusion a.2⟩
  refine ⟨Λ, h.1, fun hD => h' ⟨hD, ?_⟩⟩
  exact Matrix.signature_of_isEmpty _

/-- Examples. As a surgery component, the round circle with the integer `1` or `-1` presents the
3-sphere, and with the integer `0` the manifold `S¹ × S²`, both with the empty link. -/
theorem isPairPresentation_circle (o : circle.Orientation)
    (oM : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsPairPresentation circle o (fun _ => 1) (fun _ => true)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
        (∅ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
      IsPairPresentation circle o (fun _ => -1) (fun _ => true)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
        (∅ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
      IsPairPresentation circle o (fun _ => 0) (fun _ => true)
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) oM ∅ :=
  ⟨⟨∅, Relation.EqvGen.refl _, (isPairDiagram_sphere_circle 1 o (Or.inl rfl)).1⟩,
    ⟨∅, Relation.EqvGen.refl _, (isPairDiagram_sphere_circle (-1) o (Or.inr rfl)).1⟩,
    ⟨∅, Relation.EqvGen.refl _, isPairDiagram_circle_prod_sphere oM o⟩⟩

/-- Example with both kinds of components. The Hopf link, with framing `0` on the surgery component,
presents an oriented manifold diffeomorphic to `S¹ × S²` with the band of a circle fibre. -/
theorem exists_isPairPresentation_fibre (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (oM : Manifold.Orientation (𝓡 3) M)
    (φ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (K : Knot.Link (𝓡 3) M 1) (TK : Knot.Tube K)
      (ψ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (f : LinkPoly.HomflyExample.hopf.Component → ℤ),
      (∀ (t : ℝ) (w : ℂ), φ (TK 0 (t, w)) = (Circle.exp t, ψ w)) ∧
        f (LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) = 0 ∧
        IsPairPresentation LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation f
          (fun a => decide
            (a = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)))) M oM
          (TK.band (Function.Embedding.refl (Fin 1))) := by
  obtain ⟨K, TK, ψ, f, h1, h2, h3⟩ := WRT.exists_isPairDiagram_circle_prod_sphere_fibre M oM φ
  exact ⟨K, TK, ψ, f, h1, h2, _, Relation.EqvGen.refl _, h3⟩

end Published3.PairPresentationSanity

import Canon.Bridge.Proofs.Braid.Closure
import Canon.Bridge.Proofs.Knot.Link
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Sphere
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Codes
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Code
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.EquivalentDiagram
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.MoveSound

/-!
# Chains of moves carry the knot along

* `VolumeConjecture.Expansion.SignedWord.equivalent_of_chainEnd?`: the checker is sound.
* `VolumeConjecture.Expansion.SignedWord.IsCodeOf.of_equivalent`: equivalent words are codes of
  the same knots.
* `VolumeConjecture.Expansion.SignedWord.IsCodeOf.isClosure`: a word whose diagram is equivalent
  to a closure diagram is a code of closures of that braid.
-/

open scoped Manifold

namespace VolumeConjecture.Expansion.SignedWord

open Canon

/-- One accepted step gives an equivalent planar word. -/
theorem equivalent_of_step? {W V : SignedWord} {m : Move} (h : W.step? m = some V)
    (hW : W.IsPlanarWord) : W.Equivalent V ∧ V.IsPlanarWord := by
  obtain ⟨hm, hV⟩ := Option.filter_eq_some_iff.1 h
  have hV : V.IsPlanarWord := of_decide_eq_true hV
  refine ⟨⟨hW.isPlanar_diagram, hV.isPlanar_diagram, ?_⟩, hV⟩
  rcases virtualStep_of_move? hW.1 hm hV.1 with e | e
  · refine LinkDiagram.reidemeisterEquiv_of_virtualStep hW.isPlanar_diagram
      hV.isPlanar_diagram ?_
    rwa [gaussDiagram_diagram, gaussDiagram_diagram]
  · refine .symm _ _ (LinkDiagram.reidemeisterEquiv_of_virtualStep hV.isPlanar_diagram
      hW.isPlanar_diagram ?_)
    rwa [gaussDiagram_diagram, gaussDiagram_diagram]

/-- **A checked chain joins equivalent words.** -/
theorem equivalent_of_chainEnd? {ms : List Move} {W V : SignedWord}
    (h : chainEnd? W ms = some V) (hW : W.IsPlanarWord) : W.Equivalent V ∧ V.IsPlanarWord := by
  induction ms generalizing W with
  | nil =>
    obtain rfl : W = V := by simpa [chainEnd?] using h
    exact ⟨⟨hW.isPlanar_diagram, hW.isPlanar_diagram, .refl _⟩, hW⟩
  | cons m ms ih =>
    rw [chainEnd?, Option.bind_eq_some_iff] at h
    obtain ⟨U, hU, hrest⟩ := h
    obtain ⟨hWU, hUp⟩ := equivalent_of_step? hU hW
    obtain ⟨hUV, hVp⟩ := ih hrest hUp
    exact ⟨hWU.trans hUV, hVp⟩

variable {W W' : SignedWord}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Equivalent words are codes of the same knots. -/
theorem IsCodeOf.of_equivalent (hK : W.IsCodeOf K) (h : W.Equivalent W') (hW' : W'.Valid) :
    W'.IsCodeOf K := by
  obtain ⟨-, L, hL, hLK⟩ := hK
  exact ⟨hW', L, represents_of_reidemeisterEquiv h.2.2 hL h.2.1, hLK⟩

/-- The checked chain of a code ends at a code of the same knot. -/
theorem IsCodeOf.of_chainEnd? {ms : List Move} (hK : W.IsCodeOf K) (hW : W.IsPlanarWord)
    (h : chainEnd? W ms = some W') : W'.IsCodeOf K :=
  have ⟨he, hp⟩ := equivalent_of_chainEnd? h hW
  hK.of_equivalent he hp.1

/-- Words whose crossings agree with the arrows of a Gauss diagram, number by number, have
isomorphic Gauss diagrams: a test for `decide +kernel`. -/
theorem isIso_gauss_of_forall {W : SignedWord} {G : GaussDiagram} (hn : W.size = G.numArrows)
    (h0 : W.size ≠ 0) (hG : G.numEmptyCircles = 0)
    (hs : ∀ a : Fin W.size, W.signs[a] = G.isPositive (Fin.cast hn a))
    (hx : ∀ x : Fin W.size × Bool,
      G.next (Prod.map (Fin.cast hn) id x) = Prod.map (Fin.cast hn) id (W.gauss.next x)) :
    W.gauss.IsIso G :=
  ⟨(if_neg h0).trans hG.symm, finCongr hn, fun a => (hs a).symm, hx⟩

/-- **A code with the Gauss diagram of a closure diagram is a code of the closed braid**: the knot
is, up to its direction, every closure of that braid, and there is one. -/
theorem IsCodeOf.isClosure (hK : W.IsCodeOf K) {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (hiso : W.gauss.IsIso (BraidWord.closureDiagram w).gaussDiagram)
    (hcyc : Braid.ClosedBraid.numCycles (Braid.strandPerm w) = 1) :
    ∃ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L₀ ∧
        (L₀.toSphere.IsotopicB K ∨ L₀.toSphere.reverse.IsotopicB K) := by
  obtain ⟨-, L, hL, hLK⟩ := hK
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosedBraid w L₀ := by
    have := Braid.ClosedBraid.exists_isClosedBraid w
    rwa [hcyc] at this
  have hc := Braid.ClosedBraid.isClosure_of_isClosedBraid hL₀
  have hR : W.diagram.ReidemeisterEquiv (BraidWord.closureDiagram w) :=
    .rel _ _ (Or.inl (LinkDiagram.isIso_of_gaussDiagram (by rwa [gaussDiagram_diagram])))
  have he : L₀.IsotopicB L := (Knot.Link.isIsotopic_toPeriodOne_iff.1
    (hR.isIsotopic_of_represents hL hc.closureDiagram_represents)).symm
  refine ⟨L₀, hc, ?_⟩
  rcases hLK with e | e
  · exact Or.inl (he.toSphere.trans e)
  · exact Or.inr (he.toSphere.reverse.trans e)

end VolumeConjecture.Expansion.SignedWord

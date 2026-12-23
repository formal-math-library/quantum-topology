import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Transfer

/-!
# Knots given by closed braids

* `VolumeConjecture.Expansion.IsClosureKnot`: a knot of the 3-sphere is, with one of its two
  directions, the closure of a braid word.
* `VolumeConjecture.Expansion.SignedWord.IsClosureTarget`: the decidable test that a word is,
  up to a turn, the word of a closure diagram with one cycle.
* `VolumeConjecture.Expansion.SignedWord.exists_isClosureKnot`: such words give such knots.
* `VolumeConjecture.Expansion.SignedWord.isClosureKnot_of_chainEnd?`: braid words with targets
  joined by a checked chain present the same knots.
-/

open scoped Manifold

namespace VolumeConjecture.Expansion

/-- The knot `K` of the 3-sphere is, with one of its two directions, the closure of the braid of
the word `x.2` on `x.1` strands. -/
def IsClosureKnot (x : Σ m : ℕ, List (Fin (m - 1) × Bool))
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∃ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
    Braid.IsClosure (Braid.BraidGroup.mk x.1 (FreeGroup.mk x.2)) L₀ ∧
      (L₀.toSphere.IsotopicB K ∨ L₀.toSphere.reverse.IsotopicB K)

namespace SignedWord

/-- The word of a closure diagram, the crossings numbered as the letters, read from the lower
visit of the first crossing on. -/
def closureWord {m : ℕ} (w : List (Fin (m - 1) × Bool)) : SignedWord where
  word :=
    if h : 0 < w.length then
      (List.iterate (Canon.BraidWord.closureDiagram w).gaussDiagram.next (⟨0, h⟩, false)
        (2 * w.length)).map visitCode
    else []
  signs := w.map Prod.snd

/-- The crossings of the word of a closure diagram are the letters. -/
theorem size_closureWord {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    (closureWord w).size = (Canon.BraidWord.closureDiagram w).gaussDiagram.numArrows :=
  List.length_map _

/-- What is checked of a target and its braid word: the closure is a knot, its word is planar,
follows the closure diagram, and turns into the target. -/
def IsClosureTarget (W : SignedWord) {m : ℕ} (w : List (Fin (m - 1) × Bool)) : Prop :=
  let U := closureWord w
  Braid.ClosedBraid.numCycles (Braid.strandPerm w) = 1 ∧ U.IsPlanarWord ∧ U.size ≠ 0 ∧
    (Canon.BraidWord.closureDiagram w).gaussDiagram.numEmptyCircles = 0 ∧
    (∀ a : Fin U.size, U.signs[a] =
      (Canon.BraidWord.closureDiagram w).gaussDiagram.isPositive
        (Fin.cast (size_closureWord w) a)) ∧
    (∀ x : Fin U.size × Bool,
      (Canon.BraidWord.closureDiagram w).gaussDiagram.next
          (Prod.map (Fin.cast (size_closureWord w)) id x) =
        Prod.map (Fin.cast (size_closureWord w)) id (U.gauss.next x)) ∧
    ∃ r < 2 * U.size, U.turned r = W ∧ W.IsPlanarWord

instance (W : SignedWord) {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    Decidable (IsClosureTarget W w) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- A word that passes the check is a code of the closures of its braid word alone. -/
theorem IsCodeOf.isClosure_of_isClosureTarget {W : SignedWord} {m : ℕ}
    {w : List (Fin (m - 1) × Bool)} (h : IsClosureTarget W w)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : W.IsCodeOf K) :
    IsClosureKnot ⟨m, w⟩ K := by
  obtain ⟨hcyc, hU, h0, hG, hs, hx, r, -, hr, hW⟩ := h
  have hchain : chainEnd? (closureWord w) [.turn r] = some W := by
    simp [chainEnd?, step?, move?, hr, hW]
  exact (hK.of_equivalent (equivalent_of_chainEnd? hchain hU).1.symm hU.1).isClosure
    (isIso_gauss_of_forall (size_closureWord w) h0 hG hs hx) hcyc

/-- A target is a planar word. -/
theorem IsClosureTarget.isPlanarWord {W : SignedWord} {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (h : IsClosureTarget W w) : W.IsPlanarWord :=
  let ⟨_, _, _, _, _, _, _, _, _, hW⟩ := h
  hW

/-- A target differs from the closure diagram of its braid word by Reidemeister moves. -/
theorem IsClosureTarget.reidemeisterEquiv {W : SignedWord} {m : ℕ}
    {w : List (Fin (m - 1) × Bool)} (h : IsClosureTarget W w) :
    (Canon.BraidWord.closureDiagram w).ReidemeisterEquiv W.diagram := by
  obtain ⟨-, hU, h0, hG, hs, hx, r, -, hr, hW⟩ := h
  have hchain : chainEnd? (closureWord w) [.turn r] = some W := by
    simp [chainEnd?, step?, move?, hr, hW]
  refine .trans _ (closureWord w).diagram _ (.symm _ _ (.rel _ _ (Or.inl
    (Canon.LinkDiagram.isIso_of_gaussDiagram ?_)))) (equivalent_of_chainEnd? hchain hU).1.2.2
  rw [gaussDiagram_diagram]
  exact isIso_gauss_of_forall (size_closureWord w) h0 hG hs hx

/-- The closures of a braid word have the word that passes the check as a code. -/
theorem IsClosureTarget.isCodeOf {W : SignedWord} {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (h : IsClosureTarget W w)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : IsClosureKnot ⟨m, w⟩ K) : W.IsCodeOf K :=
  let ⟨L₀, hc, hdir⟩ := hK
  ⟨h.isPlanarWord.1, L₀, represents_of_reidemeisterEquiv h.reidemeisterEquiv
    hc.closureDiagram_represents h.isPlanarWord.isPlanar_diagram, hdir⟩

/-- **Braid words with targets joined by a checked chain present the same knots.**  With the
empty chain this covers the cyclic changes of a word. -/
theorem isClosureKnot_of_chainEnd? {V V' : SignedWord} {ms : List Move}
    {m m' : ℕ} {w : List (Fin (m - 1) × Bool)} {w' : List (Fin (m' - 1) × Bool)}
    (h : IsClosureTarget V w) (h' : IsClosureTarget V' w') (hms : chainEnd? V ms = some V')
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : IsClosureKnot ⟨m, w⟩ K) : IsClosureKnot ⟨m', w'⟩ K :=
  ((h.isCodeOf hK).of_chainEnd? h.isPlanarWord hms)
    |>.isClosure_of_isClosureTarget h'

/-- A knot with a word among those of some closed braids is the closure of one of them. -/
theorem exists_isClosureKnot {targets : List SignedWord}
    {braids : List (Σ m : ℕ, List (Fin (m - 1) × Bool))}
    (h : List.Forall₂ (fun V x => IsClosureTarget V x.2) targets braids) {V : SignedWord}
    (hV : V ∈ targets) {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : V.IsCodeOf K) : ∃ x ∈ braids, IsClosureKnot x K := by
  induction h with
  | nil => exact absurd hV List.not_mem_nil
  | cons hx _ ih =>
    rcases List.mem_cons.1 hV with rfl | hV
    · exact ⟨_, List.mem_cons_self, hK.isClosure_of_isClosureTarget hx⟩
    · obtain ⟨x, hx', hxK⟩ := ih hV
      exact ⟨x, List.mem_cons_of_mem _ hx', hxK⟩

end SignedWord

end VolumeConjecture.Expansion

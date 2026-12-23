import Canon.Other.Proofs.Lemmas.Skein.Triangulation.Flip
import Canon.Other.Proofs.Lemmas.Skein.Triangulation.FlipCorners
import Canon.Other.Proofs.Lemmas.Skein.Triangulation.FlipMutation
import Canon.Other.Proofs.QuantumGroup.Cluster.XMutation

/-!
# Sequences of diagonal exchanges and sequences of mutations

A sequence of exchanges at edges of a set, starting from a gluing without corner cycles, gives a
sequence of mutations of the principal matrix on that set.
-/

namespace Canon.TriangleGluing

variable {E F F' : Type*} {G : TriangleGluing E F}

/-- The exchange matrix of a gluing restricted, in rows and columns, to a set of edges. -/
noncomputable def principalMatrix (G : TriangleGluing E F) (M : Finset E) : Matrix M M ℤ :=
  fun a b => -G.skewAdjacency a b

/-- An exchange at an edge of a set mutates the principal matrix on that set. -/
theorem IsFlip.principalMatrix_eq [DecidableEq E] [Finite F] {G' : TriangleGluing E F'}
    (hc : ∀ c, ¬ Relation.TransGen G.NextCorner c c) {M : Finset E} (i : M) (h : G.IsFlip G' i) :
    G'.principalMatrix M = mutateForm (G.principalMatrix M) i := by
  funext a b
  simp only [principalMatrix, mutateForm, mutateExchangeMatrix, h.skewAdjacency_eq hc,
    Subtype.ext_iff]
  split
  · rfl
  · simp only [abs_mul_add_mul_abs_ediv_two, neg_neg]
    ring

variable [DecidableEq E] [Finite F]

/-- A sequence of exchanges keeps the absence of corner cycles and gives a sequence of mutations
of the principal matrix. -/
theorem FlipPath.principalMatrix_reflTransGen {M : Finset E} {G' : TriangleGluing E F}
    (h : FlipPath (M : Set E) G G') (hc : ∀ c, ¬ Relation.TransGen G.NextCorner c c) :
    (∀ c, ¬ Relation.TransGen G'.NextCorner c c) ∧
      Relation.ReflTransGen (fun X Y => ∃ a, Y = mutateForm X a)
        (G.principalMatrix M) (G'.principalMatrix M) := by
  induction h with
  | refl => exact ⟨hc, .refl⟩
  | tail _ hstep ih =>
    obtain ⟨i, hi, hflip⟩ := hstep
    exact ⟨hflip.not_transGen_nextCorner ih.1,
      ih.2.tail ⟨⟨i, hi⟩, IsFlip.principalMatrix_eq ih.1 ⟨i, hi⟩ hflip⟩⟩

end Canon.TriangleGluing

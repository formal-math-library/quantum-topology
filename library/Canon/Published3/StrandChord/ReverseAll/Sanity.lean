import Canon.Lemmas.StrandChord.BraidWeight
import Canon.Lemmas.StrandChord.GlueAlgebra
import Canon.Lemmas.StrandChord.GlueSupport
import Canon.Published3.ChordDiagram.JacobiEquiv
import Canon.Published3.StrandChord.ReverseAll
import Canon.StrandChord.Completion
import Canon.StrandChord.SignChange

/-!
# Tests for the reversal of all strands

The map reverses products, is its own inverse, and on `p` lines it is the composite of the
operations `S_0, …, S_{p-1}` of the library.  In each degree it is the reversal of the algebra of
chord diagrams, without the completion.  On three strands it exchanges two different products of two
chords.
-/

noncomputable section

namespace Published3.StrandChord

namespace ReverseAllSanity

open _root_.StrandChord CompletedChordAlgebra

variable (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
theorem injective_self : Function.Injective fun s : ι => (s, 0) := fun _ _ h => (Prod.mk.inj h).1

/-- A product goes to the product in the other order. -/
theorem reverseAll_mul (x y : CompletedChordAlgebra R ι) :
    reverseAll R ι (x * y) = reverseAll R ι y * reverseAll R ι x :=
  glue_mul_of_last_turned injective_self (S := Set.univ)
    (fun _ _ => ⟨rfl, fun _ hab h => absurd h hab⟩) x
    fun _ => ChordAlgebra.mem_supportedOn_univ _

theorem reverseAll_one : reverseAll R ι 1 = 1 :=
  glue_one injective_self _

/-- Turning the strands upside down twice changes nothing. -/
theorem reverseAll_reverseAll (x : CompletedChordAlgebra R ι) :
    reverseAll R ι (reverseAll R ι x) = x :=
  (glue_glue R injective_self injective_self _ _ (q := fun s => (s, 0)) injective_self
    (t := fun _ => false) (fun _ => rfl) (fun _ _ _ h => absurd h (lt_irrefl _))
    (fun _ => rfl) x).trans (glue_self R (fun _ => 0) x)

/-- On `p` lines the map is the composite of the operations `S_0, …, S_{p-1}`, in each degree. -/
theorem component_reverseAll (p d : ℕ) (x : CompletedChordAlgebra R (Fin p)) :
    GradedCompletion.component _ d (reverseAll R (Fin p) x) =
      (List.finRange p).foldr (fun i y => signChange R p i y)
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin p)) d x) := by
  have h : ∀ (l : List (Fin p)) (y : ChordAlgebra R (Fin p)), l.Nodup →
      l.foldr (fun i y => signChange R p i y) y =
        ChordAlgebra.glue R (fun s => (s, 0)) (fun s => decide (s ∈ l)) y := by
    intro l y hl
    induction l with
    | nil =>
      simp only [List.foldr_nil, List.not_mem_nil, decide_false]
      exact (ChordAlgebra.glue_self R (fun _ => 0) y).symm
    | cons i l ih =>
      rw [List.foldr_cons, ih (List.nodup_cons.1 hl).2]
      refine (LinearMap.congr_fun (ChordAlgebra.liftLinear_turnLine R i) _).trans ?_
      refine ChordAlgebra.glue_glue R injective_self injective_self _ _ injective_self
        (fun _ => rfl) (fun _ _ _ h => absurd h (lt_irrefl _)) (fun s => ?_) y
      by_cases hs : s = i
      · subst hs
        simp [(List.nodup_cons.1 hl).1]
      · simp [hs]
  rw [h _ _ (List.nodup_finRange p)]
  simp only [List.mem_finRange, decide_true]
  exact component_glue R _ _ d x

/-- In each degree it is the reversal of all strands on the algebra of chord diagrams. -/
theorem component_reverseAll_eq_reverseStrands (X : Type) [DecidableEq X] (d : ℕ)
    (x : CompletedChordAlgebra R X) :
    GradedCompletion.component _ d (reverseAll R X x) = ChordDiagram.reverseStrands R X
      (GradedCompletion.component (ChordAlgebra.degreePart R X) d x) :=
  component_glue R _ _ d x

/-- The class of a diagram goes to the class of the diagram with all strands reversed: on a strand
with `k` end points, the end point at the height `h` moves to the height `k - 1 - h`. -/
theorem reverseAll_ofDiagram (D : Diagram ι) :
    reverseAll R ι (ofDiagram R D) = ofDiagram R (Diagram.ofRaw (D.chords.image
      (Sym2.map fun z => (z.1, D.count z.1 - 1 - z.2)))) := by
  have h1 : D.glue (fun s => (s, 0)) (fun _ => true) = Diagram.ofRaw (D.chords.image
      (Sym2.map fun z => (z.1, D.count z.1 - 1 - z.2))) := by
    rw [Diagram.glue_self_eq_ofRaw]
    simp only [if_true]
  have h2 : D.glueSign (fun _ => true) = 1 := by
    rw [Diagram.glueSign, Finset.filter_true_of_mem fun _ _ => rfl,
      D.card_points_eq_two_mul_degree, pow_mul, neg_one_sq, one_pow]
  rw [← h1]
  apply GradedCompletion.ext
  intro d
  rw [reverseAll, component_glue, ofDiagram, ofDiagram, GradedCompletion.component_ofHomogeneous,
    GradedCompletion.component_ofHomogeneous]
  by_cases hd : d = D.degree
  · rw [if_pos hd, if_pos (hd.trans (Diagram.degree_glue injective_self _ D).symm),
      ChordAlgebra.glue_of R injective_self, h2, one_smul]
  · rw [if_neg hd, if_neg fun h => hd (h.trans (Diagram.degree_glue injective_self _ D)), map_zero]

/-- On three strands the chord of the first two strands on top of the chord of the last two goes to
the same chords in the other order. -/
theorem reverseAll_two_chords :
    reverseAll ℚ (Fin 3) (ofDiagram ℚ (Diagram.chord 0 1 * Diagram.chord 1 2)) =
        ofDiagram ℚ (Diagram.chord 1 2 * Diagram.chord 0 1) := by
  rw [reverseAll_ofDiagram]
  congr 1
  decide

/-- So the map is not the identity. -/
theorem reverseAll_ne :
    reverseAll ℚ (Fin 3) (ofDiagram ℚ (Diagram.chord 0 1 * Diagram.chord 1 2)) ≠
      ofDiagram ℚ (Diagram.chord 0 1 * Diagram.chord 1 2) := by
  rw [reverseAll_two_chords]
  intro h
  have h1 := congrArg (fun x => ChordAlgebra.braidFunctional ℚ (GradedCompletion.component _ 2 x)) h
  simp only [ofDiagram, GradedCompletion.component_ofHomogeneous] at h1
  rw [if_pos (by decide), if_pos (by decide), ChordAlgebra.braidFunctional_of,
    ChordAlgebra.braidFunctional_of,
    show (Diagram.chord 1 2 * Diagram.chord 0 1 : Diagram (Fin 3)).braidWeight = 0 by decide,
    show (Diagram.chord 0 1 * Diagram.chord 1 2 : Diagram (Fin 3)).braidWeight = 1 by decide] at h1
  norm_num at h1

end ReverseAllSanity

end Published3.StrandChord

end

import Canon.Kontsevich.Combinatorial.Associator
import Canon.Lemmas.ChordDiagram.DegreeComponent
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Lemmas.StrandChord.CircleClosure
import Canon.Lemmas.StrandChord.ClosureBijective
import Canon.Lemmas.StrandChord.Completed
import Canon.Lemmas.StrandChord.Comul
import Canon.Published3.StrandChord.MirrorImage
import Mathlib.Data.Rat.Cast.CharZero

/-!
# Tests for the mirror image operation on chord diagrams

* Values: one chord changes its sign, a product of two chords is fixed, and `exp (u / 2)`, the value
  of a crossing, goes to `exp (-u / 2)`, the value of the opposite crossing.
* Properties: the operation is an involution, multiplies the terms of degree `d` by `(-1) ^ d`, and
  is compatible with the coproduct and with the cabling of strands.
* Links: on one strand, closed to a circle, it is the operation of the source, also after the
  diagrams with an isolated chord are set to zero, and an even associator is fixed.
-/

noncomputable section

namespace Published3.MirrorImageSanity

open StrandChord TensorProduct

variable (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι]

/-- Value. One chord changes its sign. -/
theorem chordMirror_chord (i j : ι) :
    chordMirror R ι (ChordAlgebra.of R ι (Diagram.chord i j)) =
      -ChordAlgebra.of R ι (Diagram.chord i j) := by
  rw [chordMirror_of, Diagram.degree_chord, pow_one, neg_one_smul]

/-- Value. The chord between two strands is not fixed. -/
theorem chordMirror_chord_ne :
    chordMirror ℚ (Fin 2) (ChordAlgebra.of ℚ (Fin 2) (Diagram.chord 0 1)) ≠
      ChordAlgebra.of ℚ (Fin 2) (Diagram.chord 0 1) := by
  rw [chordMirror_chord, Ne, neg_eq_iff_add_eq_zero, ← two_smul ℚ]
  exact smul_ne_zero two_ne_zero (ChordAlgebra.of_ne_zero ℚ (Fin 2) _)

/-- Value. A product of two chords is fixed. -/
theorem chordMirror_chord_mul_chord (i j k l : ι) :
    chordMirror R ι (ChordAlgebra.of R ι (Diagram.chord i j * Diagram.chord k l)) =
      ChordAlgebra.of R ι (Diagram.chord i j * Diagram.chord k l) := by
  rw [map_mul, map_mul, chordMirror_chord, chordMirror_chord, neg_mul_neg]

/-- Property. The operation is an involution. -/
theorem chordMirror_chordMirror (x : ChordAlgebra R ι) :
    chordMirror R ι (chordMirror R ι x) = x := by
  refine AlgHom.congr_fun (φ₁ := (chordMirror R ι).toAlgHom.comp (chordMirror R ι).toAlgHom)
    (φ₂ := AlgHom.id R _) (ChordAlgebra.algHom_ext R fun D => ?_) x
  change chordMirror R ι (chordMirror R ι (ChordAlgebra.of R ι D)) = ChordAlgebra.of R ι D
  rw [chordMirror_of, map_smul, chordMirror_of, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_smul]

/-- Property. The term of degree `d` of a series is multiplied by `(-1) ^ d`. -/
theorem component_completedChordMirror (d : ℕ) (x : CompletedChordAlgebra R ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) d (completedChordMirror R ι x) =
      (-1 : R) ^ d • GradedCompletion.component (ChordAlgebra.degreePart R ι) d x :=
  (GradedCompletion.component_map _ (chordMirror_mem_degreePart R ι) d x).trans
    (chordMirror_of_mem_degreePart (GradedCompletion.component_mem d x))

/-- Property. The operation on series extends the operation on diagrams. -/
theorem completedChordMirror_ofDiagram (D : Diagram ι) :
    completedChordMirror R ι (CompletedChordAlgebra.ofDiagram R D) =
      (-1 : R) ^ D.degree • CompletedChordAlgebra.ofDiagram R D :=
  GradedCompletion.ext fun d => by
    rw [component_completedChordMirror, map_smul, CompletedChordAlgebra.component_ofDiagram]
    split_ifs with h
    · rw [h]
    · rw [smul_zero, smul_zero]

/-- Value. The series with the one term given by a chord between two strands is not fixed. -/
theorem completedChordMirror_chord_ne :
    completedChordMirror ℚ (Fin 2) (CompletedChordAlgebra.ofDiagram ℚ (Diagram.chord 0 1)) ≠
      CompletedChordAlgebra.ofDiagram ℚ (Diagram.chord 0 1) := by
  intro h
  have h := congrArg (GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 2)) 1) h
  rw [component_completedChordMirror, CompletedChordAlgebra.component_ofDiagram,
    if_pos (Diagram.degree_chord _ _).symm, pow_one, neg_one_smul, neg_eq_iff_add_eq_zero,
    ← two_smul ℚ] at h
  exact smul_ne_zero two_ne_zero (ChordAlgebra.of_ne_zero ℚ (Fin 2) _) h

/-- Property. The operation on series is an involution. -/
theorem completedChordMirror_completedChordMirror (x : CompletedChordAlgebra R ι) :
    completedChordMirror R ι (completedChordMirror R ι x) = x :=
  GradedCompletion.ext fun d => by
    rw [component_completedChordMirror, component_completedChordMirror, smul_smul, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_smul]

/-- Value. The element `R = exp (u / 2)` of a crossing of the strands `i` and `j` goes to its
inverse `exp (-u / 2)`, the element of the opposite crossing. -/
theorem completedChordMirror_rMatrix [Algebra ℚ R] (i j : ι) :
    completedChordMirror R ι (CompletedChordAlgebra.rMatrix R i j).val =
      (CompletedChordAlgebra.rMatrix R i j).inv := by
  have h : completedChordMirror R ι (CompletedChordAlgebra.halfChord R i j) =
      -CompletedChordAlgebra.halfChord R i j := by
    rw [CompletedChordAlgebra.halfChord, map_smul, completedChordMirror_ofDiagram,
      Diagram.degree_chord, pow_one, neg_one_smul, smul_neg]
  exact (GradedCompletion.map_exp _ (chordMirror_mem_degreePart R ι) _).trans
    (congrArg GradedCompletion.exp h)

/-- Property. The operation is compatible with the coproduct. -/
theorem comul_chordMirror (x : ChordAlgebra R ι) :
    ChordAlgebra.comul R ι (chordMirror R ι x) =
      TensorProduct.map (chordMirror R ι).toLinearMap (chordMirror R ι).toLinearMap
        (ChordAlgebra.comul R ι x) := by
  refine LinearMap.congr_fun (f := (ChordAlgebra.comul R ι).comp (chordMirror R ι).toLinearMap)
    (g := (TensorProduct.map (chordMirror R ι).toLinearMap (chordMirror R ι).toLinearMap).comp
      (ChordAlgebra.comul R ι))
    (LinearMap.ext_on_range (ChordAlgebra.span_range_of R) fun D => ?_) x
  change ChordAlgebra.comul R ι (chordMirror R ι (ChordAlgebra.of R ι D)) =
    TensorProduct.map _ _ (ChordAlgebra.comul R ι (ChordAlgebra.of R ι D))
  rw [chordMirror_of, map_smul, ChordAlgebra.comul_of, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun C hC => ?_
  have hC := Finset.mem_powerset.mp hC
  rw [TensorProduct.map_tmul]
  change _ = chordMirror R ι _ ⊗ₜ chordMirror R ι _
  rw [chordMirror_of, chordMirror_of, TensorProduct.smul_tmul_smul, ← pow_add,
    Diagram.degree_ofRaw (D.isValid_chords.subset hC),
    Diagram.degree_ofRaw (D.isValid_chords.subset Finset.sdiff_subset), add_comm C.card,
    Finset.card_sdiff_add_card_eq_card hC]
  rfl

/-- Property. The operation commutes with the cabling of strands, and so with the deletion, the
doubling and the permutation of strands. -/
theorem chordMirror_pull {κ : Type*} [DecidableEq κ] [Fintype κ] (f : κ → Option ι)
    (x : ChordAlgebra R ι) :
    chordMirror R κ (ChordAlgebra.pull R f x) = ChordAlgebra.pull R f (chordMirror R ι x) := by
  refine AlgHom.congr_fun (φ₁ := (chordMirror R κ).toAlgHom.comp (ChordAlgebra.pull R f))
    (φ₂ := (ChordAlgebra.pull R f).comp (chordMirror R ι).toAlgHom)
    (ChordAlgebra.algHom_ext R fun D => ?_) x
  change chordMirror R κ (ChordAlgebra.pull R f (ChordAlgebra.of R ι D)) =
    ChordAlgebra.pull R f (chordMirror R ι (ChordAlgebra.of R ι D))
  rw [chordMirror_of, map_smul]
  exact chordMirror_of_mem_degreePart
    (ChordAlgebra.pull_mem_degreePart R f _ _ (ChordAlgebra.of_mem_degreePart R ι D))

/-- Link. On one circle, as in the source: closing the strand is a bijection from the diagrams on
one strand to the chord diagrams on a circle, and it carries the operation to the one that
multiplies a diagram with `m` chords by `(-1) ^ m`. -/
theorem closure_chordMirror (D : ChordDiagram.OnCircles 1) :
    ∃ x : ChordAlgebra R (Fin 1), ChordAlgebra.closure R [0] x = ChordDiagram.Space.of R D ∧
      (∀ y, ChordAlgebra.closure R [0] y = ChordDiagram.Space.of R D → y = x) ∧
      ChordAlgebra.closure R [0] (chordMirror R (Fin 1) x) =
        (-1 : R) ^ D.order • ChordDiagram.Space.of R D := by
  obtain ⟨x, hx⟩ := (ChordAlgebra.closure_single_bijective R).2 (ChordDiagram.Space.of R D)
  refine ⟨x, hx, fun y hy => (ChordAlgebra.closure_single_bijective R).1 (hy.trans hx.symm), ?_⟩
  have h (z : ChordAlgebra R (Fin 1)) : ∃ z' ∈ ChordAlgebra.degreePart R (Fin 1) D.order,
      ChordDiagram.Space.component R 1 D.order (ChordAlgebra.closure R [0] z) =
        ChordAlgebra.closure R [0] z' := by
    have hz : z ∈ Submodule.span R (Set.range (ChordAlgebra.of R (Fin 1))) := by
      rw [ChordAlgebra.span_range_of]
      exact Submodule.mem_top
    induction hz using Submodule.span_induction with
    | zero => exact ⟨0, Submodule.zero_mem _, by simp only [map_zero]⟩
    | add a b _ _ ha hb =>
      obtain ⟨a', ha', ha⟩ := ha
      obtain ⟨b', hb', hb⟩ := hb
      exact ⟨a' + b', Submodule.add_mem _ ha' hb', by simp only [map_add, ha, hb]⟩
    | smul c a _ ha =>
      obtain ⟨a', ha', ha⟩ := ha
      exact ⟨c • a', Submodule.smul_mem _ c ha', by simp only [map_smul, ha]⟩
    | mem a ha =>
      obtain ⟨E, rfl⟩ := ha
      have hE := ChordAlgebra.closure_mem_degree R [0] (ChordAlgebra.of_mem_degreePart R (Fin 1) E)
      by_cases hd : E.degree = D.order
      · exact ⟨_, hd ▸ ChordAlgebra.of_mem_degreePart R (Fin 1) E,
          ChordDiagram.Space.component_of_mem_degree (hd ▸ hE)⟩
      · exact ⟨0, Submodule.zero_mem _,
          (ChordDiagram.Space.component_of_mem_degree_ne hd hE).trans (map_zero _).symm⟩
  obtain ⟨x', hx', h⟩ := h x
  rw [hx, ChordDiagram.Space.component_of_of_order_eq rfl, ← hx] at h
  obtain rfl := (ChordAlgebra.closure_single_bijective R).1 h
  rw [chordMirror_of_mem_degreePart hx', map_smul, hx]

/-- Link. The operation of the source, whose space `A` is that of the diagrams on one circle with
the diagrams that have an isolated chord set to zero: if an element has there the class of a diagram
with `m` chords, the operation multiplies this class by `(-1) ^ m`. -/
theorem toReduced_closure_chordMirror (D : ChordDiagram.OnCircles 1) (x : ChordAlgebra R (Fin 1))
    (hx : ChordDiagram.Space.toReduced R 1 (ChordAlgebra.closure R [0] x) =
      ChordDiagram.ReducedSpace.of R D) :
    ChordDiagram.Space.toReduced R 1 (ChordAlgebra.closure R [0] (chordMirror R (Fin 1) x)) =
      (-1 : R) ^ D.order • ChordDiagram.ReducedSpace.of R D := by
  have key (b) (hb : b ∈ ChordDiagram.oneTerm R 1) : ∃ y : ChordAlgebra R (Fin 1),
      ChordAlgebra.closure R [0] y = Submodule.Quotient.mk b ∧
        ChordDiagram.Space.toReduced R 1
          (ChordAlgebra.closure R [0] (chordMirror R (Fin 1) y)) = 0 := by
    induction hb using Submodule.span_induction with
    | zero => exact ⟨0, map_zero _, by simp only [map_zero]⟩
    | add a b _ _ ha hb =>
      obtain ⟨a', ha', ha⟩ := ha
      obtain ⟨b', hb', hb⟩ := hb
      exact ⟨a' + b', (map_add _ a' b').trans (congrArg₂ (· + ·) ha' hb'),
        by simp only [map_add, ha, hb, add_zero]⟩
    | smul c a _ ha =>
      obtain ⟨a', ha', ha⟩ := ha
      exact ⟨c • a', (map_smul _ c a').trans (congrArg (c • ·) ha'),
        by simp only [map_smul, ha, smul_zero]⟩
    | mem b hb =>
      obtain ⟨E, hE, rfl⟩ := hb
      obtain ⟨y, hy, -, h⟩ := closure_chordMirror R E
      refine ⟨y, hy, ?_⟩
      rw [h, map_smul, ChordDiagram.Space.toReduced_of,
        ChordDiagram.ReducedSpace.of_eq_zero_of_hasIsolatedChord R hE, smul_zero]
  obtain ⟨x₀, hx₀, -, h₀⟩ := closure_chordMirror R D
  obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ (ChordAlgebra.closure R [0] (x - x₀))
  have hf0 : f ∈ ChordDiagram.fourTerm R 1 ⊔ ChordDiagram.oneTerm R 1 := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change ChordDiagram.Space.toReduced R 1 (Submodule.Quotient.mk f) = 0
    rw [hf, map_sub, map_sub, hx, hx₀, ChordDiagram.Space.toReduced_of, sub_self]
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf0
  obtain ⟨y, hy, hy'⟩ := key b hb
  rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).mpr ha, zero_add, ← hy] at hf
  obtain rfl := (ChordAlgebra.closure_single_bijective R).1 hf
  rw [map_sub, map_sub, map_sub, sub_eq_zero, h₀, map_smul, ChordDiagram.Space.toReduced_of] at hy'
  exact hy'

/-- Link. On series of diagrams on one circle the term of degree `d` is multiplied by `(-1) ^ d`. -/
theorem circleClosure_completedChordMirror (x : CompletedChordAlgebra R (Fin 1)) (d : ℕ) :
    (circleClosure R (completedChordMirror R (Fin 1) x) d : ChordDiagram.Space R 1) =
      (-1 : R) ^ d • (circleClosure R x d : ChordDiagram.Space R 1) := by
  rw [circleClosure_apply, circleClosure_apply, component_completedChordMirror, map_smul]

/-- Link. An even associator is fixed. -/
theorem completedChordMirror_evenAssociator [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}
    (h : IsEvenAssociator R Φ) : completedChordMirror R (Fin 3) Φ = Φ :=
  GradedCompletion.ext fun d => (component_completedChordMirror R d Φ).trans (h.even d)

end Published3.MirrorImageSanity

end

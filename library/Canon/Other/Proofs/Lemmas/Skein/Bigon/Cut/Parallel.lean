import Canon.Other.Proofs.Lemmas.Skein.Bigon.CanonicalBasis
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Cut.HalfCoord

/-!
# Parallel arcs cut along the middle arc

Each piece of a diagram of parallel arcs under the middle cut is again a diagram of parallel arcs.
The compatible states are the choices of one sign for each point over the cut, so the state sum is
the sum over `ν` of `α_{ην} ⊗ α_{νμ}`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff TensorProduct

namespace Canon.Skein.Bigon

variable {n : ℕ}

/-- The height at position `x` across the strip of the `i`-th of `n` parallel arcs. -/
def parallelHeight (n : ℕ) (x : ℝ) (i : Fin n) : ℝ :=
  endHeight n i false + x * (endHeight n i true - endHeight n i false)

/-- At each position across the strip the heights of parallel arcs increase upwards. -/
lemma parallelHeight_strictMono {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    StrictMono (parallelHeight n x) := fun i j h => by
  have h₀ := endHeight_strictMono n false h
  have h₁ := endHeight_strictMono n true h
  simp only [parallelHeight]
  rcases eq_or_lt_of_le hx.2 with e | e
  · rw [e]; linarith
  · nlinarith [mul_le_mul_of_nonneg_left h₁.le hx.1, mul_lt_mul_of_pos_left h₀ (sub_pos.2 e)]

/-- A half of the strip lies in the strip. -/
lemma halfPos_mem (k : Fin 2) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (x + (k : ℕ)) / 2 ∈ Icc (0 : ℝ) 1 := by
  fin_cases k <;> simp <;> constructor <;> linarith [hx.1, hx.2]

/-- Different parallel arcs have different positions along the strip. -/
lemma stripPos_arcPos_injective (n : ℕ) : Function.Injective fun i => stripPos (arcPos n i) :=
  StrictMono.injective fun i j h =>
    stripPos_lt (sq_arcPos_lt n i) (sq_arcPos_lt n j) (arcPos_strictMono n h)

/-- The chords of piece `k` of parallel arcs: the position is kept, the end heights are those
over the ends of the half. -/
lemma isChordData_piece (n : ℕ) (k : Fin 2) :
    IsChordData (fun i => stripPos (arcPos n i)) (parallelHeight n ((0 + (k : ℕ)) / 2))
      (parallelHeight n ((1 + (k : ℕ)) / 2)) where
  left_mem i := convex_mem_Ioo (endHeight_mem n i false) (endHeight_mem n i true)
    (halfPos_mem k (left_mem_Icc.2 zero_le_one))
  right_mem i := convex_mem_Ioo (endHeight_mem n i false) (endHeight_mem n i true)
    (halfPos_mem k (right_mem_Icc.2 zero_le_one))
  left_inj := (parallelHeight_strictMono (halfPos_mem k (left_mem_Icc.2 zero_le_one))).injective
  right_inj := (parallelHeight_strictMono (halfPos_mem k (right_mem_Icc.2 zero_le_one))).injective
  separated _ _ hij := .inl fun h => hij (stripPos_arcPos_injective n h)

/-- The inverse images of parallel arcs in the two halves. -/
def parallelPiece (n : ℕ) (k : Fin 2) : Tangle bigon.punctured :=
  (isStripTangle_chords isProfile_id (isChordData_piece n k)).tangle one_pos

/-- The coordinates of a vertically framed point. -/
lemma frameCoord_stripFrame {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y z : ℝ) :
    frameCoord (stripFrame x y z 1) = (((x, y, z) : Spot), ((0, 0, 1) : Spot)) := by
  have e : stripFrame x y z 1 = frameOf (((x, y, z) : Spot), ((0, 0, 1) : Spot)) :=
    congrArg (Bundle.TotalSpace.mk (spotPoint (x, y, z))) (pointDeriv_vertical hx 1).symm
  rw [e]
  exact frameCoord_frameOf (c := (((x, y, z) : Spot), ((0, 0, 1) : Spot))) hx

/-- The framed points of parallel arcs in coordinates. -/
lemma frameCoord_parallelTangle_arc (η μ : Fin n → ℤˣ) (i : Fin n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    frameCoord ((parallelTangle η μ).arc i t) =
      ((t, stripPos (arcPos n i), parallelHeight n t i), (0, 0, 1)) :=
  (congrArg frameCoord (arcBand_eq n (Equiv.refl _) i t)).trans (frameCoord_stripFrame ht _ _)

/-- The framed points of a piece in coordinates. -/
lemma frameCoord_parallelPiece_arc (k : Fin 2) (i : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    frameCoord ((parallelPiece n k).arc i t) =
      ((t, stripPos (arcPos n i), parallelHeight n ((t + (k : ℕ)) / 2) i), (0, 0, 1)) := by
  refine (frameCoord_stripFrame ht _ _).trans ?_
  simp only [chordCurve, id_eq, parallelHeight]
  ring_nf

/-- The projection of a piece on a vertically framed point in coordinates. -/
lemma halfCoord_vertical (k : Fin 2) (x y z : ℝ) :
    halfCoord k ((x, y, z), (0, 0, 1)) = (((x + (k : ℕ)) / 2, y, z), (0, 0, 1)) := by
  simp [halfCoord, halfMap, halfVec_apply]

/-- The pieces form the inverse image of the parallel arcs under the middle cut. -/
lemma isPreimage_parallelPiece (η μ : Fin n → ℤˣ) :
    middleCut.IsPreimage (parallelTangle η μ).toTangle (parallelPiece n) := by
  refine isPreimage_middleCut_iff.2 fun k => Set.ext fun c => ⟨?_, ?_⟩
  · rintro ⟨f, hf | hf, rfl⟩ <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hf
    · exact i.elim0
    obtain ⟨t, ht, rfl⟩ := hi
    refine ⟨frameCoord_mem_slab _, (parallelTangle η μ).arc i ((t + (k : ℕ)) / 2),
      .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ (halfPos_mem k ht)⟩), ?_⟩
    exact (frameCoord_parallelTangle_arc η μ i (halfPos_mem k ht)).trans
      ((congrArg (halfCoord k) (frameCoord_parallelPiece_arc k i ht)).trans
        (halfCoord_vertical _ _ _ _)).symm
  · rintro ⟨hc, f, hf | hf, e⟩ <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hf
    · exact i.elim0
    obtain ⟨t, ht, rfl⟩ := hi
    have e' := (frameCoord_parallelTangle_arc η μ i ht).symm.trans e
    obtain rfl : t = (c.1.1 + (k : ℕ)) / 2 := congrArg (fun d : Spot × Spot => d.1.1) e'
    exact ⟨(parallelPiece n k).arc i c.1.1, .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hc⟩),
      halfCoord_injective k (((congrArg (halfCoord k) (frameCoord_parallelPiece_arc k i hc)).trans
        (halfCoord_vertical _ _ _ _)).trans e')⟩

/-- The states of the pieces given by the signs `ν` over the cut. -/
def cutState (η μ ν : Fin n → ℤˣ) (k : Fin 2) : (parallelPiece n k).End → ℤˣ := fun p =>
  cond p.2 (if k = 0 then ν p.1 else μ p.1) (if k = 0 then η p.1 else ν p.1)

/-- The point below an end of a piece, in coordinates. -/
lemma spotOf_endPoint_piece (k : Fin 2) (p : Fin n × Bool) :
    spotOf (middleCut.thickProj k ((parallelPiece n k).endPoint p).proj) =
      ((endTime p.2 + (k : ℕ)) / 2, stripPos (arcPos n p.1),
        parallelHeight n ((endTime p.2 + (k : ℕ)) / 2) p.1) :=
  (spotOf_thickProj k _).trans (congrArg (halfMap k)
    (congrArg Prod.fst (frameCoord_parallelPiece_arc k p.1 (endTime_mem p.2))))

/-- An end of parallel arcs in coordinates. -/
lemma spotOf_endPoint_parallelTangle (η μ : Fin n → ℤˣ) (q : Fin n × Bool) :
    spotOf ((parallelTangle η μ).endPoint q).proj =
      (endTime q.2, stripPos (arcPos n q.1), parallelHeight n (endTime q.2) q.1) :=
  congrArg Prod.fst (frameCoord_parallelTangle_arc η μ q.1 (endTime_mem q.2))

/-- Two ends of the pieces lie over one point exactly when they belong to one arc and their
positions across the strip agree. -/
lemma thickProj_endPoint_piece_eq_iff (k k' : Fin 2) (p p' : Fin n × Bool) :
    middleCut.thickProj k ((parallelPiece n k).endPoint p).proj =
        middleCut.thickProj k' ((parallelPiece n k').endPoint p').proj ↔
      p.1 = p'.1 ∧ (endTime p.2 + (k : ℕ)) / 2 = (endTime p'.2 + (k' : ℕ)) / 2 := by
  refine ⟨fun e => ?_, fun ⟨hi, ht⟩ => spotOf_injective ((spotOf_endPoint_piece k p).trans
    (Eq.trans ?_ (spotOf_endPoint_piece k' p').symm))⟩
  · have e' := (spotOf_endPoint_piece k p).symm.trans
      ((congrArg spotOf e).trans (spotOf_endPoint_piece k' p'))
    simp only [Prod.mk.injEq] at e'
    exact ⟨stripPos_arcPos_injective n e'.2.1, e'.1⟩
  · rw [hi, ht]

/-- An end of a piece lies over an end of the parallel arcs exactly when they belong to one arc
and their positions across the strip agree. -/
lemma thickProj_endPoint_eq_iff (η μ : Fin n → ℤˣ) (k : Fin 2) (p q : Fin n × Bool) :
    middleCut.thickProj k ((parallelPiece n k).endPoint p).proj =
        ((parallelTangle η μ).endPoint q).proj ↔
      p.1 = q.1 ∧ (endTime p.2 + (k : ℕ)) / 2 = endTime q.2 := by
  refine ⟨fun e => ?_, fun ⟨hi, ht⟩ => spotOf_injective ((spotOf_endPoint_piece k p).trans
    (Eq.trans ?_ (spotOf_endPoint_parallelTangle η μ q).symm))⟩
  · have e' := (spotOf_endPoint_piece k p).symm.trans
      ((congrArg spotOf e).trans (spotOf_endPoint_parallelTangle η μ q))
    simp only [Prod.mk.injEq] at e'
    exact ⟨stripPos_arcPos_injective n e'.2.1, e'.1⟩
  · rw [hi, ht]

/-- The compatible states of the pieces are the choices of signs over the cut. -/
lemma mem_compatibleStates_parallelPiece_iff (η μ : Fin n → ℤˣ)
    (s : ∀ k, (parallelPiece n k).End → ℤˣ) :
    s ∈ middleCut.compatibleStates (parallelTangle η μ) (parallelPiece n) ↔
      ∃ ν, s = cutState η μ ν := by
  unfold SurfaceGluing.compatibleStates
  refine Iff.trans (@Finset.mem_filter _ _ (_) _ _) ((and_iff_right (Finset.mem_univ _)).trans ?_)
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun i => s (0 : Fin 2) (i, true), funext fun k => funext ?_⟩
    rintro ⟨i, b⟩
    fin_cases k <;> cases b
    · exact h₂ (0 : Fin 2) (i, false) (i, false)
        ((thickProj_endPoint_eq_iff η μ 0 (i, false) (i, false)).2 ⟨rfl, by simp [endTime]⟩)
    · rfl
    · exact h₁ (1 : Fin 2) (i, false) (0 : Fin 2) (i, true)
        ((thickProj_endPoint_piece_eq_iff 1 0 (i, false) (i, true)).2 ⟨rfl, by simp [endTime]⟩)
    · exact h₂ (1 : Fin 2) (i, true) (i, true)
        ((thickProj_endPoint_eq_iff η μ 1 (i, true) (i, true)).2
          ⟨rfl, by simp [endTime]⟩)
  · rintro ⟨ν, rfl⟩
    refine ⟨fun k p k' p' e => ?_, fun k p q e => ?_⟩
    · obtain ⟨i, b⟩ := p
      obtain ⟨j, c⟩ := p'
      obtain ⟨hij, ht⟩ := (thickProj_endPoint_piece_eq_iff k k' (i, b) (j, c)).1 e
      subst hij
      fin_cases k <;> fin_cases k' <;> cases b <;> cases c <;>
        first | rfl | (norm_num [endTime] at ht)
    · obtain ⟨i, b⟩ := p
      obtain ⟨j, c⟩ := q
      obtain ⟨hij, ht⟩ := (thickProj_endPoint_eq_iff η μ k (i, b) (j, c)).1 e
      subst hij
      fin_cases k <;> cases b <;> cases c <;>
        first | rfl | (norm_num [endTime] at ht)

/-- Different signs over the cut give different states. -/
lemma cutState_injective (η μ : Fin n → ℤˣ) : Function.Injective (cutState η μ) := fun ν ν' h =>
  funext fun i => by simpa [cutState] using congrFun (congrFun h 0) (i, true)

variable {R : Type*} [CommRing R] {u : Rˣ}

open BigonSkeinAlgebra

/-- A piece with signs `η'` on its left and `μ'` on its right is a diagram of parallel arcs. -/
lemma mk_parallelPiece (k : Fin 2) (η' μ' : Fin n → ℤˣ) (s : (parallelPiece n k).End → ℤˣ)
    (hs : ∀ p, s p = cond p.2 (μ' p.1) (η' p.1)) :
    StatedSkeinAlgebra.mk bigon.puncturedOrientation u ⟨parallelPiece n k, s⟩ =
      parallelArcs u η' μ' := by
  rw [show (⟨parallelPiece n k, s⟩ : StatedTangle bigon.punctured) =
    chordTangle isProfile_id (isChordData_piece n k) one_pos η' μ' from
      congrArg (fun s => (⟨parallelPiece n k, s⟩ : StatedTangle bigon.punctured)) (funext hs)]
  have hm : ∀ x ∈ Icc (0 : ℝ) 1, ∀ c, ∀ i j : Fin n, parallelHeight n x i < parallelHeight n x j →
      endHeight n ((Equiv.refl (Fin n)) i) c < endHeight n j c :=
    fun x hx c i j h => endHeight_strictMono n c ((parallelHeight_strictMono hx).lt_iff_lt.1 h)
  refine (mk_eq_of_isIsotopic (.trans _ _ _ (isIsotopic_chordTangle isProfile_id
    (isChordData_piece n k) (isChordData_horizontal n (Equiv.refl _)) one_pos one_pos η' μ'
    (hm _ (halfPos_mem k (left_mem_Icc.2 zero_le_one)) false)
    (hm _ (halfPos_mem k (right_mem_Icc.2 zero_le_one)) true) fun i j h h' => absurd
      ((parallelHeight_strictMono (halfPos_mem k (left_mem_Icc.2 zero_le_one))).lt_iff_lt.1 h)
      (lt_asymm ((parallelHeight_strictMono
        (halfPos_mem k (right_mem_Icc.2 zero_le_one))).lt_iff_lt.1 h')))
    (.symm _ _ (horizontalArcs_isIsotopic _ _ _))))

/-- The state sum of the pieces of parallel arcs is that of formula (37): the sum over the signs
`ν` on the cut points of `α_{ην} ⊗ α_{νμ}`. -/
theorem stateSum_parallelPiece (η μ : Fin n → ℤˣ) :
    ∑ s ∈ middleCut.compatibleStates (parallelTangle η μ) (parallelPiece n),
        StatedSkeinAlgebra.mk bigon.puncturedOrientation u ⟨parallelPiece n 0, s (0 : Fin 2)⟩ ⊗ₜ[R]
          StatedSkeinAlgebra.mk bigon.puncturedOrientation u ⟨parallelPiece n 1, s (1 : Fin 2)⟩ =
      ∑ ν : Fin n → ℤˣ, parallelArcs u η ν ⊗ₜ[R] parallelArcs u ν μ := by
  classical
  refine (Finset.sum_bij (fun ν _ => cutState η μ ν)
    (fun ν _ => (mem_compatibleStates_parallelPiece_iff η μ _).2 ⟨ν, rfl⟩)
    (fun ν _ ν' _ h => cutState_injective η μ h)
    (fun s hs => ?_) fun ν _ => ?_).symm
  · obtain ⟨ν, rfl⟩ := (mem_compatibleStates_parallelPiece_iff η μ s).1 hs
    exact ⟨ν, Finset.mem_univ _, rfl⟩
  · exact congrArg₂ (· ⊗ₜ[R] ·) (mk_parallelPiece 0 η ν _ fun p => rfl).symm
      (mk_parallelPiece 1 ν μ _ fun p => rfl).symm

end Canon.Skein.Bigon

end

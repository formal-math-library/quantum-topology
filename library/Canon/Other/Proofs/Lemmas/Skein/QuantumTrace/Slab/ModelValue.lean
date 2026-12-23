import Canon.Other.Proofs.Lemmas.Manifold.DiscTriangulation.Polygons
import Canon.Other.Proofs.Lemmas.Skein.Stated.EndEdge
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.FaceValue
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.StateSum
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.Front
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.FramedValue

/-!
# The value of a stated tangle over the model triangle

A stated tangle over the model triangle goes to a slab band with numbered ends. For weights of
the rows, the face functional of the matrix of this band at the signs of the ends is an element of
their algebra. It does not depend on the numbering chosen and is one for the empty tangle. With
the corner matrices for the side at the bottom it is a multiple of the monomial of the sums of
the signs over the sides.

## Main definitions

* `Canon.QuantumTrace.endSigns`: the signs of the ends, indexed as those of a slab band.
* `Canon.QuantumTrace.tangleSlab`: the slab band of a tangle over the model triangle.
* `Canon.QuantumTrace.modelValue`: the value of a stated tangle over the model triangle.
-/

noncomputable section

open Set Finset
open scoped Manifold

namespace Canon

variable {n m n' m' : ℕ} {ι κ : Type*} {top : ι → Bool} {X : ι → ℝ} {e : ι ≃ Fin n ⊕ Fin m}

/-- Two numberings of one family of ends have the same numbers of ends on the faces. -/
theorem IsEndNumbering.dims_eq {e' : ι ≃ Fin n' ⊕ Fin m'} (h : IsEndNumbering top X e)
    (h' : IsEndNumbering top X e') : n = n' ∧ m = m' := by
  have key : ∀ {a b c d : ℕ} (f : ι ≃ Fin a ⊕ Fin b) (g : ι ≃ Fin c ⊕ Fin d),
      (∀ p, (f p).isRight = (g p).isRight) → a ≤ c ∧ b ≤ d := by
    intro a b c d f g hfg
    have hl : ∀ j, ∃ k, g (f.symm (.inl j)) = .inl k := fun j => by
      have := hfg (f.symm (.inl j))
      rw [f.apply_symm_apply] at this
      exact Sum.isLeft_iff.1 (Sum.not_isRight.1 (by rw [← this]; simp))
    have hr : ∀ j, ∃ k, g (f.symm (.inr j)) = .inr k := fun j => by
      have := hfg (f.symm (.inr j))
      rw [f.apply_symm_apply] at this
      exact Sum.isRight_iff.1 (by rw [← this]; simp)
    choose u hu using hl
    choose w hw using hr
    constructor
    · simpa using Fintype.card_le_of_injective u fun i j hij => Sum.inl_injective
        (f.symm.injective (g.injective ((hu i).trans ((congrArg _ hij).trans (hu j).symm))))
    · simpa using Fintype.card_le_of_injective w fun i j hij => Sum.inr_injective
        (f.symm.injective (g.injective ((hw i).trans ((congrArg _ hij).trans (hw j).symm))))
  obtain ⟨h1, h2⟩ := key e e' fun p => (h.isRight_eq p).trans (h'.isRight_eq p).symm
  obtain ⟨h3, h4⟩ := key e' e fun p => (h'.isRight_eq p).trans (h.isRight_eq p).symm
  exact ⟨le_antisymm h1 h3, le_antisymm h2 h4⟩

/-- A numbering is carried along a bijection of the ends that keeps faces and coordinates. -/
theorem IsEndNumbering.comp (h : IsEndNumbering top X e) (π : κ ≃ ι) {top' : κ → Bool}
    {X' : κ → ℝ} (ht : ∀ p, top' p = top (π p)) (hX : ∀ p, X' p = X (π p)) :
    IsEndNumbering top' X' (π.trans e) := by
  refine ⟨fun p => by rw [ht]; exact h.isRight_eq _, fun j k hjk => ?_, fun j k hjk => ?_⟩ <;>
    simp only [hX, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  exacts [h.bottom_strictMono hjk, h.top_strictMono hjk]

namespace QuantumTrace

open Skein StripModel BasedQuantumTorus

/-- The signs of the ends of a stated tangle, indexed as the ends of its slab band. -/
def endSigns (α : StatedTangle (surface false).punctured)
    (p : Fin α.numArcs × Fin 2) : ℤˣ :=
  α.state (p.1, finTwoEquiv p.2)

/-- The slab band of a tangle over the model triangle: its curves and fields. -/
def tangleSlab (T : Skein.Tangle (surface false).punctured) :
    (Fin T.numArcs ⊕ Fin T.numLoops → ℝ → EuclideanSpace ℝ (Fin 3)) ×
      (Fin T.numArcs ⊕ Fin T.numLoops → ℝ → EuclideanSpace ℝ (Fin 3)) :=
  (slabCurve (bandOf T), slabField (bandOf T))

/-- The ends of a tangle over the model triangle are numbered by `e` as those of its slab band. -/
abbrev IsTangleNumbering (T : Skein.Tangle (surface false).punctured)
    (e : Fin T.numArcs × Fin 2 ≃ Fin n ⊕ Fin m) : Prop :=
  IsEndNumbering (slabTop (bandOf T)) (slabKey (bandOf T)) e

/-- The slab band of a tangle with numbered ends. -/
theorem IsTangleNumbering.isSlabBand {T : Skein.Tangle (surface false).punctured}
    {e : Fin T.numArcs × Fin 2 ≃ Fin n ⊕ Fin m} (he : IsTangleNumbering T e) :
    IsSlabBand e (tangleSlab T).1 (tangleSlab T).2 :=
  isSlabBand_slab (isBand_bandOf T) he

/-- The ends of every tangle over the model triangle have a numbering. -/
theorem exists_isTangleNumbering (T : Skein.Tangle (surface false).punctured) :
    ∃ (n m : ℕ) (e : Fin T.numArcs × Fin 2 ≃ Fin n ⊕ Fin m), IsTangleNumbering T e :=
  exists_isEndNumbering (slabKey_injective (isBand_bandOf T))

/-- Where an end is in strip coordinates. -/
def endCoord (T : Skein.Tangle (surface false).punctured) (p : Fin T.numArcs × Fin 2) :
    Bigon.Spot :=
  coordAt false (T.endPoint (p.1, finTwoEquiv p.2)).proj

/-- The face and the coordinate of an end depend only on its point. -/
theorem bandOf_inr_fst (T : Skein.Tangle (surface false).punctured) (p : Fin T.numArcs × Fin 2) :
    (bandOf T (.inr p.1) ((p.2 : ℕ) : ℝ)).1 = endCoord T p := by
  rw [natCast_fin_two]
  rfl

/-- Tangles whose ends are at the same points have matching faces, coordinates and flags. -/
theorem slabTop_slabKey_slabFlag_congr {T T' : Skein.Tangle (surface false).punctured}
    {p : Fin T.numArcs × Fin 2} {q : Fin T'.numArcs × Fin 2}
    (h : endCoord T p = endCoord T' q) :
    slabTop (bandOf T) p = slabTop (bandOf T') q ∧
      slabKey (bandOf T) p = slabKey (bandOf T') q ∧
        slabFlag (bandOf T) p = slabFlag (bandOf T') q := by
  simp [slabTop, slabKey, slabFlag, slabCurve, bandOf_inr_fst, h]

variable {R : Type*} [CommRing R] {ω : Rˣ} {A : Type*} [Ring A] [Algebra R A]
  (W : RowWeights ω A) (α β : StatedTangle (surface false).punctured)

/-- The value of a stated tangle over the model triangle for weights of the rows, the side at the
bottom carrying the signs of the rows: the face functional of the matrix of its slab band at the
signs of its ends. The numbering of the ends is chosen, and the value does not depend on it. -/
def modelValue : A :=
  let h := exists_isTangleNumbering α.toTangle
  let e := h.choose_spec.choose_spec.choose
  faceValue W (slabValue ω e (tangleSlab α.toTangle))
    (bottomSigns e (endSigns α)) (rowEnds e (slabFlag (bandOf α.toTangle)) (endSigns α))

variable {W α β}

/-- Every numbering of the ends gives the value. -/
theorem modelValue_eq {e : Fin α.numArcs × Fin 2 ≃ Fin n ⊕ Fin m}
    (he : IsTangleNumbering α.toTangle e) :
    modelValue W α = faceValue W (slabValue ω e (tangleSlab α.toTangle))
      (bottomSigns e (endSigns α)) (rowEnds e (slabFlag (bandOf α.toTangle)) (endSigns α)) := by
  have h := exists_isTangleNumbering α.toTangle
  have key : ∀ {n' m' : ℕ} {e' : Fin α.numArcs × Fin 2 ≃ Fin n' ⊕ Fin m'},
      IsTangleNumbering α.toTangle e' →
      faceValue W (slabValue ω e' (tangleSlab α.toTangle))
        (bottomSigns e' (endSigns α)) (rowEnds e' (slabFlag (bandOf α.toTangle)) (endSigns α)) =
      faceValue W (slabValue ω e (tangleSlab α.toTangle))
        (bottomSigns e (endSigns α)) (rowEnds e (slabFlag (bandOf α.toTangle)) (endSigns α)) := by
    intro n' m' e' he'
    obtain ⟨rfl, rfl⟩ := he.dims_eq he'
    rw [he.unique he']
  exact key h.choose_spec.choose_spec.choose_spec

/-- When the ends of two stated tangles are at the same points with the same signs, a numbering of
the one gives a numbering of the other with the same signs and flags along it. -/
theorem IsTangleNumbering.comp_of_ends {e : Fin α.numArcs × Fin 2 ≃ Fin n ⊕ Fin m}
    (he : IsTangleNumbering α.toTangle e) (π : Fin β.numArcs × Fin 2 ≃ Fin α.numArcs × Fin 2)
    (hπ : ∀ p, endCoord β.toTangle p = endCoord α.toTangle (π p))
    (hs : ∀ p, endSigns β p = endSigns α (π p)) :
    IsTangleNumbering β.toTangle (π.trans e) ∧
      bottomSigns (π.trans e) (endSigns β) = bottomSigns e (endSigns α) ∧
      rowEnds (π.trans e) (slabFlag (bandOf β.toTangle)) (endSigns β) =
        rowEnds e (slabFlag (bandOf α.toTangle)) (endSigns α) := by
  have hc := fun p => slabTop_slabKey_slabFlag_congr (hπ p)
  refine ⟨IsEndNumbering.comp he π (fun p => (hc p).1) fun p => (hc p).2.1, ?_, ?_⟩ <;> funext j
  · simp [bottomSigns, hs]
  · simp [rowEnds, hs, (hc _).2.2]

/-- Stated tangles with the same signed ends have their ends matched. -/
theorem exists_endEquiv_of_statedEnds_eq (h : α.statedEnds = β.statedEnds) :
    ∃ π : Fin β.numArcs × Fin 2 ≃ Fin α.numArcs × Fin 2,
      (∀ p, endCoord β.toTangle p = endCoord α.toTangle (π p)) ∧
        ∀ p, endSigns β p = endSigns α (π p) := by
  have key : ∀ {γ δ : StatedTangle (surface false).punctured}, γ.statedEnds = δ.statedEnds →
      ∀ p : Fin δ.numArcs × Fin 2, ∃ q : Fin γ.numArcs × Fin 2,
        (γ.endPoint (q.1, finTwoEquiv q.2)).proj = (δ.endPoint (p.1, finTwoEquiv p.2)).proj ∧
          endSigns γ q = endSigns δ p := by
    intro γ δ hγ p
    obtain ⟨q, hq⟩ : ((δ.endPoint (p.1, finTwoEquiv p.2)).proj, endSigns δ p) ∈ γ.statedEnds :=
      hγ ▸ mem_range_self (p.1, finTwoEquiv p.2)
    exact ⟨(q.1, finTwoEquiv.symm q.2), by simpa [endSigns] using Prod.ext_iff.1 hq⟩
  have inj : ∀ {γ : StatedTangle (surface false).punctured} {q q' : Fin γ.numArcs × Fin 2},
      (γ.endPoint (q.1, finTwoEquiv q.2)).proj = (γ.endPoint (q'.1, finTwoEquiv q'.2)).proj →
        q = q' := fun {γ q q'} hqq => by
    have := γ.toTangle.endPoint_injective hqq
    exact Prod.ext (congrArg (·.1) this) (finTwoEquiv.injective (congrArg (·.2) this))
  choose f hf hfs using key h
  choose g hg _ using key h.symm
  refine ⟨⟨f, g, fun p => inj ((hg _).trans (hf p)), fun q => inj ((hf _).trans (hg q))⟩,
    fun p => (congrArg (coordAt false) (hf p)).symm, fun p => (hfs p).symm⟩

/-! ### The edges under the ends and the monomial -/

/-- The edge under an end is the side of the triangle given by its face and flag. -/
theorem endEdge_eq_ite (T : Skein.Tangle (surface false).punctured)
    (p : Fin T.numArcs × Fin 2) :
    triangleTriangulation.endEdge T (p.1, finTwoEquiv p.2) =
      if slabTop (bandOf T) p then endSide 0 (slabFlag (bandOf T) p) else 0 := by
  refine (triangleTriangulation.endEdge_eq_iff (α := T)).2 ?_
  obtain ⟨i, hi⟩ := triangleTriangulation.exists_endOnEdge T (p.1, finTwoEquiv p.2)
  suffices hside : ∀ i : Fin 3,
      (T.endPoint (p.1, finTwoEquiv p.2)).proj.1.1 ∈ triangleSide i →
        (if slabTop (bandOf T) p then endSide 0 (slabFlag (bandOf T) p) else 0) = i by
    rw [hside i ((inner_triangleEdge i).subset hi)]
    exact hi
  set q := T.endPoint (p.1, finTwoEquiv p.2) with hq
  have hm := coordAt_mem (b := false) q.proj
  have hval : SmoothDisc.val q.proj.1.1 = Canon.planePoint
      ((coordAt false q.proj).2.1 * Bigon.stripScale (coordAt false q.proj).2.1)
      ((2 * (coordAt false q.proj).1 - 1) * Bigon.stripScale (coordAt false q.proj).2.1) := by
    rw [← val_discSwap_stripPoint hm.1, ← pointAt_fst_val hm, pointAt_coordAt]
  have hs := Bigon.stripScale_pos (coordAt false q.proj).2.1
  intro i hi
  rcases slabKey_cases (isBand_bandOf T) p with ⟨h0, hx, -⟩ | ⟨h0, hx, hy, -⟩ <;>
    rw [bandOf_inr_fst] at hx <;> simp only [h0, endCoord, ← hq] at hx ⊢
  · fin_cases i <;> change _ ∧ _ at hi <;> rw [hval] at hi <;> simp [hx] at hi ⊢ <;> linarith [hi.1]
  · rw [bandOf_inr_fst, endCoord, ← hq] at hy
    simp only [slabFlag, bandOf_inr_fst, endCoord, ← hq, endSide]
    rcases lt_or_gt_of_ne hy with h | h
    · have : ¬ 0 < (coordAt false q.proj).2.1 * Bigon.stripScale (coordAt false q.proj).2.1 :=
        fun h' => absurd h' (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg h.le hs.le))
      fin_cases i <;> change _ ∧ _ at hi <;> rw [hval] at hi <;> simp [hx, h] at hi ⊢ <;>
        linarith [hi.1, hi.2]
    · have : ¬ (coordAt false q.proj).2.1 * Bigon.stripScale (coordAt false q.proj).2.1 < 0 :=
        fun h' => absurd h' (not_lt.2 (mul_pos h hs).le)
      fin_cases i <;> change _ ∧ _ at hi <;> rw [hval] at hi <;>
        simp [hx, not_lt.2 h.le] at hi ⊢ <;> linarith [hi.1, hi.2]

/-- The value is a multiple of the monomial of the sums of the signs over the sides. -/
theorem modelValue_mem_span (α : StatedTangle (surface false).punctured) :
    modelValue (cornerWeights ω 0) α ∈ Submodule.span R {monomial ω faceMatrix fun k =>
      signSum (triangleTriangulation.endEdge α.toTangle) α.state
        (triangleTriangulation.gluing.side (0 : Fin 1) k)} := by
  obtain ⟨n, m, e, he⟩ := exists_isTangleNumbering α.toTangle
  rw [modelValue_eq he]
  convert faceValue_mem_span_monomial ω 0 (fun s t h => slabValue_eq_zero ω h)
    (bottomSigns e (endSigns α)) (rowEnds e (slabFlag (bandOf α.toTangle)) (endSigns α)) using 4
  funext k
  let g : Fin n ⊕ Fin m ≃ α.End := e.symm.trans ((Equiv.refl _).prodCongr finTwoEquiv)
  have hg : ∀ x, triangleTriangulation.endEdge α.toTangle (g x) =
      if x.isRight then endSide 0 (slabFlag (bandOf α.toTangle) (e.symm x)) else 0 := fun x => by
    show triangleTriangulation.endEdge α.toTangle ((e.symm x).1, finTwoEquiv (e.symm x).2) = _
    rw [endEdge_eq_ite, ← he.isRight_eq, e.apply_symm_apply]
  show signSum (triangleTriangulation.endEdge α.toTangle) α.state k = _
  unfold signSum
  rw [Finset.sum_filter, ← g.sum_comp, Fintype.sum_sum_type, Pi.add_apply, add_comm]
  congr 1
  · rw [rowExponent, List.map_ofFn, List.sum_ofFn, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [rowEnds, Function.comp_apply, Pi.single_apply]
    by_cases h : endSide 0 (slabFlag (bandOf α.toTangle) (e.symm (.inr j))) = k
    · exact (if_pos ((hg (.inr j)).trans h)).trans (if_pos h.symm).symm
    · exact (if_neg fun h' => h ((hg (.inr j)).symm.trans h')).trans
        (if_neg fun h' => h h'.symm).symm
  · rw [Pi.single_apply]
    have hl : ∀ j, triangleTriangulation.endEdge α.toTangle (g (.inl j)) = (0 : Fin 3) :=
      fun j => (hg (.inl j)).trans rfl
    by_cases hk : k = 0
    · subst hk
      simp only [if_true]
      exact Finset.sum_congr rfl fun j _ => if_pos (hl j)
    · rw [if_neg hk]
      exact Finset.sum_eq_zero fun j _ => if_neg fun h => hk (h.symm.trans (hl j))

/-! ### The empty tangle -/

/-- A slab band without components has the matrix one. -/
theorem slabValue_eq_one {e : Fin 0 × Fin 2 ≃ Fin 0 ⊕ Fin 0}
    {γ W : Fin 0 ⊕ Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsSlabBand e γ W) :
    slabValue ω e (γ, W) = 1 := by
  obtain ⟨⟨D, F⟩, hx⟩ := h.exists_isSlabCode
  rw [hx.slabValue_eq ω]
  obtain ⟨γ', W', h', -, hD, f, -, hf⟩ := hx
  have hF : F = 0 := by
    dsimp only at hf
    rw [← hf]
    exact Finset.sum_eq_zero fun c _ => by rcases c with i | i <;> exact Fin.elim0 i
  obtain ⟨-, strand, -, -, -, -, -, hfree⟩ := hD
  have hc : D.numCrossings = 0 := by
    by_contra hne
    rcases (strand (⟨0, Nat.pos_of_ne_zero hne⟩, true)).1 with i | i <;> exact Fin.elim0 i
  have hfree' : D.numFreeCircles = 0 := by
    rw [hfree]
    have : IsEmpty (Fin h'.tangle.numCircles) := show IsEmpty (Fin 0) from inferInstance
    exact Nat.card_of_isEmpty
  subst hF
  simp only [zpow_zero, Units.val_one, one_smul]
  rw [← PlanarMatching.weightMatrix_id (cupWeight ω) (capWeight ω) 0,
    ← biangleMatrix_ofMatching ω]
  refine biangleMatrix_eq_of_isIso ω ?_
  refine ⟨hfree', finCongr hc, fun _ => false, ?_⟩
  intro φ x
  rcases x with y | i
  exacts [Fin.elim0 (Fin.cast hc y.1), Fin.elim0 i]

/-- The empty tangle has the value one. -/
theorem modelValue_empty : modelValue W (StatedTangle.empty (surface false).punctured) = 1 := by
  obtain ⟨n, m, e, he⟩ :=
    exists_isTangleNumbering (StatedTangle.empty (surface false).punctured).toTangle
  have hn : n = 0 := by
    by_contra hne
    exact Fin.elim0 (e.symm (.inl ⟨0, Nat.pos_of_ne_zero hne⟩)).1
  have hm : m = 0 := by
    by_contra hne
    exact Fin.elim0 (e.symm (.inr ⟨0, Nat.pos_of_ne_zero hne⟩)).1
  subst hn hm
  have h1 : slabValue ω e (tangleSlab (StatedTangle.empty _).toTangle) = 1 :=
    slabValue_eq_one he.isSlabBand
  rw [modelValue_eq he, h1, faceValue]
  simp [topState, Matrix.one_apply, Subsingleton.elim (bottomSigns e _) (fun i => i.elim0)]
  exact fun h => absurd (Subsingleton.elim _ _) h

end QuantumTrace

end Canon

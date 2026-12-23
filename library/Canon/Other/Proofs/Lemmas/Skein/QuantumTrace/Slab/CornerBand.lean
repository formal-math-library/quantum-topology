import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.ModelValue
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.VerticalArc
import Canon.Other.Proofs.Skein.QuantumTrace.Axioms

/-!
# The value of a corner arc of the model triangle

A vertically framed arc of the model triangle goes to a slab band whose projection to the last two
coordinates is injective and whose field points along the first. So its value is the weight of the
end on the top at the sign of the end at the bottom when it joins the bottom to another side, and
the value of a minimum of the row when it joins the two sides on the top. For the corner weights
both are the corner matrix of its corner.

## Main results

* `Canon.QuantumTrace.modelValue_eq_mat`
* `Canon.QuantumTrace.modelValue_eq_turn`
* `Canon.QuantumTrace.modelValue_eq_cornerMatrix`
-/

noncomputable section

open Set

namespace Canon.QuantumTrace

open Skein StripModel PlanarMatching

variable {n m : ℕ} {α : StatedTangle (surface false).punctured}

/-- The slab band of a vertical arc is framed along the first coordinate, and its projection to
the other two is injective. -/
theorem tangleSlab_vertical (hα : α.IsVerticalArc) (i : Fin α.numArcs) :
    (∀ t ∈ Icc (0 : ℝ) 1, ∃ k > (0 : ℝ), (tangleSlab α.toTangle).2 (.inl i) t = !₂[k, 0, 0]) ∧
      InjOn (fun t => ((tangleSlab α.toTangle).1 (.inl i) t 1,
        (tangleSlab α.toTangle).1 (.inl i) t 2)) (Icc 0 1) := by
  obtain ⟨hinj, hv⟩ := hα.2.2 i
  refine ⟨fun t ht => ?_, fun s hs t ht he => hinj hs ht ?_⟩
  · obtain ⟨c, hc, he⟩ := hv t ht
    have hm := coordAt_mem (b := false) (α.arc i t).proj
    have hfield : coordDeriv false (α.arc i t).proj (α.arc i t).2 = (0, 0, c) :=
      pointDeriv_injective hm (by
        rw [pointDeriv_vertical hm]
        exact (pointDeriv_coordDeriv _ _).trans he)
    refine ⟨c / 2, half_pos hc, ?_⟩
    ext j
    fin_cases j <;>
      simp [tangleSlab, slabField, slabVector, bandOf, frameCoord, hfield, Prod.mk_zero_zero]
  · have h1 : (coordAt false (α.arc i s).proj).2.1 = (coordAt false (α.arc i t).proj).2.1 := by
      simpa [tangleSlab, slabCurve, slabPoint, bandOf, frameCoord] using (Prod.ext_iff.1 he).1
    have h2 : (coordAt false (α.arc i s).proj).1 = (coordAt false (α.arc i t).proj).1 := by
      simpa [tangleSlab, slabCurve, slabPoint, bandOf, frameCoord] using (Prod.ext_iff.1 he).2
    have key : ∀ u, (α.arc i u).proj.1.1 = discSwap
        (Bigon.stripPoint (coordAt false (α.arc i u).proj).1
          (coordAt false (α.arc i u).proj).2.1).1 := fun u =>
      (congrArg (fun q : (surface false).punctured × ℝ => q.1.1)
        (pointAt_coordAt (α.arc i u).proj)).symm.trans (pointAt_fst_val (coordAt_mem _))
    exact Subtype.ext (by rw [key s, key t, h1, h2])

/-- The two ends of a vertical arc are all of its ends. -/
theorem eq_or_eq_of_isVerticalArc (hα : α.IsVerticalArc) {p q : Fin α.numArcs × Fin 2} (hpq : p ≠ q)
    (r : Fin α.numArcs × Fin 2) : r = p ∨ r = q := by
  have hone : ∀ i j : Fin α.numArcs, i = j := fun i j => Fin.ext (by
    have hi := i.isLt
    have hj := j.isLt
    have := hα.2.1
    omega)
  obtain ⟨i, b⟩ := p
  obtain ⟨j, c⟩ := q
  obtain ⟨k, d⟩ := r
  obtain rfl := hone i j
  obtain rfl := hone k i
  revert hpq
  fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

variable {R : Type*} [CommRing R] {ω : Rˣ} {A : Type*} [Ring A] [Algebra R A]
  {W : RowWeights ω A}

/-- A vertical arc from the bottom to another side has the weight of its end there at the sign of
its end at the bottom. -/
theorem modelValue_eq_mat (hα : α.IsVerticalArc) {p q : Fin α.numArcs × Fin 2}
    (hp : slabTop (bandOf α.toTangle) p = false) (hq : slabTop (bandOf α.toTangle) q = true) :
    modelValue W α = W.mat (slabFlag (bandOf α.toTangle) q, endSigns α q) (endSigns α p) := by
  obtain ⟨n, m, e, he⟩ := exists_isTangleNumbering α.toTangle
  have hpq : p ≠ q := fun h => by rw [h, hq] at hp; cases hp
  obtain ⟨j, hj⟩ : ∃ j, e p = .inl j :=
    Sum.isLeft_iff.1 (Sum.not_isRight.1 (by rw [he.isRight_eq]; simp [hp]))
  obtain ⟨k, hk⟩ : ∃ k, e q = .inr k := Sum.isRight_iff.1 (by rw [he.isRight_eq, hq])
  have hall := eq_or_eq_of_isVerticalArc hα hpq
  obtain rfl : n = 1 := by
    have : ∀ i, i = j := fun i => by
      have h := hall (e.symm (.inl i))
      rcases h with h | h <;> rw [e.symm_apply_eq] at h
      · exact Sum.inl_injective (h.trans hj)
      · rw [hk] at h; cases h
    have := Fintype.card_eq_one_iff.2 ⟨j, this⟩
    simpa using this
  obtain rfl : m = 1 := by
    have : ∀ i, i = k := fun i => by
      have h := hall (e.symm (.inr i))
      rcases h with h | h <;> rw [e.symm_apply_eq] at h
      · rw [hj] at h; cases h
      · exact Sum.inr_injective (h.trans hk)
    have := Fintype.card_eq_one_iff.2 ⟨k, this⟩
    simpa using this
  have hs : bottomSigns e (endSigns α) = ![endSigns α p] := funext fun i => by
    rw [Subsingleton.elim i j, bottomSigns, e.symm_apply_eq.2 hj.symm]
    simp [Subsingleton.elim j 0]
  have hr : rowEnds e (slabFlag (bandOf α.toTangle)) (endSigns α) =
      ![(slabFlag (bandOf α.toTangle) q, endSigns α q)] := funext fun i => by
    rw [Subsingleton.elim i k, rowEnds, e.symm_apply_eq.2 hk.symm]
    simp [Subsingleton.elim k 0]
  have h1 : slabValue ω e (tangleSlab α.toTangle) = 1 :=
    slabValue_eq_one_of_vertical ω hα.2.1 hα.1 he.isSlabBand
      (fun i => (tangleSlab_vertical hα i).1) fun i => (tangleSlab_vertical hα i).2
  rw [modelValue_eq he, h1, hs, hr, faceValue_one]

/-- A vertical arc between the two sides on the top has the value of a minimum of the row, the end
on the lower side first. -/
theorem modelValue_eq_turn (hα : α.IsVerticalArc) {p q : Fin α.numArcs × Fin 2}
    (hp : slabTop (bandOf α.toTangle) p = true) (hq : slabTop (bandOf α.toTangle) q = true)
    (hfp : slabFlag (bandOf α.toTangle) p = true) (hfq : slabFlag (bandOf α.toTangle) q = false) :
    modelValue W α = faceValue W (weightMatrix (cupWeight ω) (capWeight ω) (cupAt (0 : Fin 1)))
      ![] ![(true, endSigns α p), (false, endSigns α q)] := by
  obtain ⟨n, m, e, he⟩ := exists_isTangleNumbering α.toTangle
  have hpq : p ≠ q := fun h => by rw [h, hfq] at hfp; cases hfp
  obtain ⟨j, hj⟩ : ∃ j, e p = .inr j := Sum.isRight_iff.1 (by rw [he.isRight_eq, hp])
  obtain ⟨k, hk⟩ : ∃ k, e q = .inr k := Sum.isRight_iff.1 (by rw [he.isRight_eq, hq])
  have hall := eq_or_eq_of_isVerticalArc hα hpq
  obtain rfl : n = 0 := by
    by_contra hn
    rcases hall (e.symm (.inl ⟨0, Nat.pos_of_ne_zero hn⟩)) with h | h <;>
      rw [e.symm_apply_eq] at h
    · rw [hj] at h
      cases h
    · rw [hk] at h
      cases h
  obtain rfl : m = 2 := by
    have h := Fintype.card_congr e
    simp [hα.2.1] at h
    omega
  have hband := isBand_bandOf α.toTangle
  have hy : ∀ r, slabTop (bandOf α.toTangle) r = true →
      slabKey (bandOf α.toTangle) r = ((bandOf α.toTangle (.inr r.1) ((r.2 : ℕ) : ℝ)).1.2.2 +
        if slabFlag (bandOf α.toTangle) r then 0 else 1) / 2 ∧
      (bandOf α.toTangle (.inr r.1) ((r.2 : ℕ) : ℝ)).1.2.1 ≠ 0 := fun r hr => by
    rcases slabKey_cases hband r with ⟨h0, -⟩ | ⟨-, -, hy, hkey⟩
    · rw [hr] at h0; cases h0
    · exact ⟨hkey, hy⟩
  have hlt : slabKey (bandOf α.toTangle) p < slabKey (bandOf α.toTangle) q := by
    rw [(hy p hp).1, (hy q hq).1, hfp, hfq]
    have h1 := hband.height (.inr p.1) _ (natCast_fin_two_mem p.2)
    have h2 := hband.height (.inr q.1) _ (natCast_fin_two_mem q.2)
    simp
    linarith [h1.2, h2.1]
  have hjk : j < k := he.top_strictMono.lt_iff_lt.1 (by
    simpa [e.symm_apply_eq.2 hj.symm, e.symm_apply_eq.2 hk.symm] using hlt)
  obtain rfl : j = 0 := by omega
  obtain rfl : k = 1 := by omega
  have hs : bottomSigns e (endSigns α) = ![] := funext fun i => i.elim0
  have hr : rowEnds e (slabFlag (bandOf α.toTangle)) (endSigns α) =
      ![(true, endSigns α p), (false, endSigns α q)] := funext fun i => by
    fin_cases i <;> simp [rowEnds, e.symm_apply_eq.2 hj.symm, e.symm_apply_eq.2 hk.symm, hfp, hfq]
  have hord : (tangleSlab α.toTangle).1 (.inl (e.symm (.inr 0)).1)
        (((e.symm (.inr 0)).2 : ℕ) : ℝ) 1 <
      (tangleSlab α.toTangle).1 (.inl (e.symm (.inr 1)).1)
        (((e.symm (.inr 1)).2 : ℕ) : ℝ) 1 := by
    rw [e.symm_apply_eq.2 hj.symm, e.symm_apply_eq.2 hk.symm]
    have h1 : (bandOf α.toTangle (.inr p.1) ((p.2 : ℕ) : ℝ)).1.2.1 < 0 := by
      simpa [slabFlag] using hfp
    have h2 : 0 < (bandOf α.toTangle (.inr q.1) ((q.2 : ℕ) : ℝ)).1.2.1 :=
      lt_of_le_of_ne (by simpa [slabFlag] using hfq) (hy q hq).2.symm
    simpa [tangleSlab, slabCurve, slabPoint] using h1.trans h2
  have h1 := slabValue_eq_cupAt_of_vertical ω hα.2.1 hα.1 he.isSlabBand
    (fun i => (tangleSlab_vertical hα i).1) (fun i => (tangleSlab_vertical hα i).2) hord
  rw [modelValue_eq he, show slabValue ω e (tangleSlab α.toTangle) = _ from h1, hs, hr]

/-- A corner arc of the model triangle has the corner matrix as its value. -/
theorem modelValue_eq_cornerMatrix (hα : α.IsVerticalArc) {p q : α.End} {n : Fin 3}
    (hp : triangleTriangulation.EndOnEdge α.toTangle p
      (triangleTriangulation.gluing.side (0 : Fin 1) (n + 1)))
    (hq : triangleTriangulation.EndOnEdge α.toTangle q
      (triangleTriangulation.gluing.side (0 : Fin 1) n)) :
    modelValue (cornerWeights ω 0) α = cornerMatrix ω n (α.state p) (α.state q) := by
  set p' : Fin α.numArcs × Fin 2 := (p.1, finTwoEquiv.symm p.2) with hp'
  set q' : Fin α.numArcs × Fin 2 := (q.1, finTwoEquiv.symm q.2) with hq'
  have hside : ∀ (r : Fin α.numArcs × Fin 2) (i : Fin 3),
      triangleTriangulation.EndOnEdge α.toTangle (r.1, finTwoEquiv r.2) i →
        (if slabTop (bandOf α.toTangle) r then endSide 0 (slabFlag (bandOf α.toTangle) r) else 0) =
          i := fun r i hr => by
    rw [← endEdge_eq_ite]
    exact (triangleTriangulation.endEdge_eq_iff (α := α.toTangle)).2 hr
  have hpe : ((p'.1, finTwoEquiv p'.2) : α.End) = p := by simp [hp']
  have hqe : ((q'.1, finTwoEquiv q'.2) : α.End) = q := by simp [hq']
  have hP := hside p' (n + 1) (by rw [hpe]; exact hp)
  have hQ := hside q' n (by rw [hqe]; exact hq)
  have hsp : endSigns α p' = α.state p := by simp [hp', endSigns]
  have hsq : endSigns α q' = α.state q := by simp [hq', endSigns]
  rw [← hsp, ← hsq]
  cases hpt : slabTop (bandOf α.toTangle) p' <;> cases hqt : slabTop (bandOf α.toTangle) q' <;>
    simp only [hpt, hqt, if_true, if_false, Bool.false_eq_true] at hP hQ
  · subst hQ
    exact absurd hP (by decide)
  · rw [modelValue_eq_mat hα hpt hqt, cornerWeights_mat, endMatrix]
    cases hf : slabFlag (bandOf α.toTangle) q' <;> simp only [hf, endSide] at hQ ⊢ <;>
      subst hQ <;> simp at hP ⊢
  · rw [modelValue_eq_mat hα hqt hpt, cornerWeights_mat, endMatrix]
    cases hf : slabFlag (bandOf α.toTangle) p' <;> simp only [hf, endSide] at hP ⊢ <;>
      subst hQ <;> simp at hP ⊢
  · cases hf : slabFlag (bandOf α.toTangle) p' <;> cases hf' : slabFlag (bandOf α.toTangle) q' <;>
      simp only [hf, hf', endSide] at hP hQ <;> subst hQ <;> simp at hP
    rw [modelValue_eq_turn hα hpt hqt hf hf', faceValue_turn]
    rfl

end Canon.QuantumTrace

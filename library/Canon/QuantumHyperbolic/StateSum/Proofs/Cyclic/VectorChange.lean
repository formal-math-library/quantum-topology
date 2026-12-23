/-
Charges passing when all the vectors of a decoration change.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.GenericVectors
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Passes
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.VertexVector

/-!
# Changing the vectors of a decoration

If charges pass whenever one vector of a full decoration changes to one independent of it with a
full result, they pass between any two full decorations with the same values: one goes through
vectors in general position to both, changing one vertex at a time.

## Main results

* `SpineCalculus.TetComplex.Decoration.passes_of_mixed`: when all mixtures are full.
* `SpineCalculus.TetComplex.Decoration.passes_of_value_eq`: between full decorations with equal
  values.
-/

noncomputable section

open QuantumHyperbolic
open scoped Classical

namespace SpineCalculus.TetComplex.Decoration

variable {K : TetComplex} {N : ℕ} [NeZero N]

/-- Charges pass from one choice of vectors to another when they pass along every change of one
vector and every mixture of the two choices is full. -/
theorem passes_of_mixed (hN : Odd N)
    (hV : ∀ (D : K.Decoration) (v : K.Vertex) (y : Fin 2 → ℂ), D.IsFull →
      (D.setPoint v y).IsFull → det2 (D.point v) y ≠ 0 → Passes N D (D.setPoint v y))
    (D : K.Decoration) (w : K.Vertex → Fin 2 → ℂ) (hdet : ∀ v, det2 (D.point v) (w v) ≠ 0)
    (hfull : ∀ q : K.Vertex → Fin 2 → ℂ, (∀ v, q v = D.point v ∨ q v = w v) →
      ({ D with point := q } : K.Decoration).IsFull) :
    Passes N D { D with point := w } := by
  have hD : D.IsFull := hfull D.point fun v => Or.inl rfl
  suffices h : ∀ S : Finset K.Vertex,
      Passes N D { D with point := S.piecewise w D.point } by
    simpa using h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact passes_of_sqBracket_eq hN hD fun e => by simp
  | insert v S hv ih =>
    have hmix : ∀ T : Finset K.Vertex,
        ({ D with point := T.piecewise w D.point } : K.Decoration).IsFull := fun T =>
      hfull _ fun x => by by_cases hx : x ∈ T <;> simp [hx]
    have hstep := hV { D with point := S.piecewise w D.point } v (w v) (hmix S) (by
      simpa [setPoint, Finset.piecewise_insert] using hmix (insert v S))
      (by simpa [hv] using hdet v)
    refine ih.trans ?_
    simpa [setPoint, Finset.piecewise_insert] using hstep

/-- The bracket of vectors at the ends of an edge, from the value seen from one of them. -/
theorem sqBracket_point (D : K.Decoration) (q : K.Vertex → Fin 2 → ℂ) {e : K.Edge}
    {u v : K.Vertex} (h : K.ends e = s(u, v)) :
    ({ D with point := q } : K.Decoration).sqBracket e =
      det2 (q u) (moveVec (D.value e u) (q v)) ^ 2 :=
  ({ D with point := q } : K.Decoration).sqBracket_eq h

/-- Charges pass between full decorations with the same values, if they pass along every change
of one vector. -/
theorem passes_of_value_eq (hN : Odd N) (hne : ∀ v : K.Vertex, ∃ t i, K.vertex t i = v)
    (hV : ∀ (D : K.Decoration) (v : K.Vertex) (y : Fin 2 → ℂ), D.IsFull →
      (D.setPoint v y).IsFull → det2 (D.point v) y ≠ 0 → Passes N D (D.setPoint v y))
    {D D' : K.Decoration} (hval : D'.value = D.value) (hD : D.IsFull) (hD' : D'.IsFull) :
    Passes N D D' := by
  let a : K.Edge → K.Vertex := fun e => (K.ends e).out.1
  let b : K.Edge → K.Vertex := fun e => (K.ends e).out.2
  have hends : ∀ e, K.ends e = s(a e, b e) := fun e => (Quot.out_eq _).symm
  have hdist : ∀ e, a e ≠ b e := fun e heq => by
    obtain ⟨t, i, j, hij, rfl⟩ := K.exists_edge_eq e
    have h := (K.ends_edge t i j hij).symm.trans (hends (K.edge t i j))
    rw [heq] at h
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact hij (K.vertex_injective t (h1.trans h2.symm))
  have hpt : ∀ {E : K.Decoration}, E.IsFull → ∀ v, E.point v ≠ 0 := fun {E} hE v h0 => by
    obtain ⟨t, i, rfl⟩ := hne v
    obtain ⟨j, hj⟩ := exists_ne i
    refine hE (K.edge t i j) ?_
    rw [E.sqBracket_eq (K.ends_edge t i j hj.symm), h0]
    simp [det2]
  have hmove : ∀ (g : PSL2) {x : Fin 2 → ℂ}, x ≠ 0 → moveVec g x ≠ 0 := fun g x hx h0 => by
    refine hx (funext fun i => ?_)
    have h1 := det2_moveVec g x ![1, 0]
    have h2 := det2_moveVec g x ![0, 1]
    rw [h0] at h1 h2
    simp [det2] at h1 h2
    fin_cases i
    · exact h2.symm
    · simpa using h1
  -- the vectors to avoid: the old ones, and their translates to the other end of each edge
  let old : Bool → K.Vertex → Fin 2 → ℂ := fun s => cond s D.point D'.point
  have hold : ∀ s v, old s v ≠ 0 := fun s v => by cases s <;> [exact hpt hD' v; exact hpt hD v]
  obtain ⟨w, hww, hwc⟩ := exists_vectors_det2_ne_zero_avoiding a b hdist
    (fun e => D.value e (a e))
    (Sum.elim Prod.snd (Sum.elim (fun p : Bool × K.Edge => a p.2) fun p : Bool × K.Edge => b p.2))
    (Sum.elim (fun p => old p.1 p.2)
      (Sum.elim (fun p => moveVec (D.value p.2 (a p.2)) (old p.1 (b p.2)))
        fun p => moveVec (D.value p.2 (b p.2)) (old p.1 (a p.2))))
    (by rintro (p | p | p) <;> first | exact hold _ _ | exact hmove _ (hold _ _))
  have hfull : ∀ s (q : K.Vertex → Fin 2 → ℂ), (∀ v, q v = old s v ∨ q v = w v) →
      ({ D with point := q } : K.Decoration).IsFull := by
    intro s q hq e
    rw [sqBracket_point D q (hends e)]
    refine pow_ne_zero 2 ?_
    rcases hq (a e) with ha | ha <;> rcases hq (b e) with hb | hb <;> rw [ha, hb]
    · have : ({ D with point := old s } : K.Decoration).sqBracket e ≠ 0 := by
        cases s
        · rw [show ({ D with point := old false } : K.Decoration).sqBracket e = D'.sqBracket e by
            rw [sqBracket_point D _ (hends e), D'.sqBracket_eq (hends e), hval]; rfl]
          exact hD' e
        · exact hD e
      rw [sqBracket_point D _ (hends e)] at this
      exact fun h => this (by rw [h]; ring)
    · intro h
      refine hwc (.inr (.inr (s, e))) ?_
      simp only [Sum.elim_inr]
      rw [D.value_inv e _ _ (hends e), det2_comm]
      refine neg_eq_zero.2 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
      rw [sq_det2_moveVec_inv, h]
      ring
    · intro h
      refine hwc (.inr (.inl (s, e))) ?_
      simp only [Sum.elim_inr, Sum.elim_inl]
      rw [det2_comm, h, neg_zero]
    · exact hww e
  have h1 : Passes N D { D with point := w } :=
    passes_of_mixed hN hV D w (fun v => hwc (.inl (true, v))) (fun q hq => hfull true q hq)
  have hD'eq : ({ D with point := D'.point } : K.Decoration) = D' := by
    cases D
    cases D'
    subst hval
    rfl
  have h2 : Passes N { D with point := w } D' := by
    rw [← hD'eq]
    refine passes_of_mixed hN hV { D with point := w } D'.point
      (fun v h => hwc (.inl (false, v)) ?_) fun q hq => hfull false q fun v => (hq v).symm
    show det2 (D'.point v) (w v) = 0
    rw [det2_comm, h, neg_zero]
  exact h1.trans h2

end SpineCalculus.TetComplex.Decoration

end

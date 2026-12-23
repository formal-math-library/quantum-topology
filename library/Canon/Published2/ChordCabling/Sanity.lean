/-
Tests for the connected cabling of chord diagrams.
-/
import Canon.Lemmas.ChordDiagram.Product
import Canon.Lemmas.Links2.ChordCoverClosure
import Canon.Published2.ChordCabling

/-!
# Tests for `Published2.ChordCabling.connectedCabling`

* The value on a diagram is the sum over the lifts of any of its Gauss codes.
* The two values of `ψ²` on diagrams with two chords that are computed in the source.
* `ψ¹` is the identity, `ψ⁰` kills the diagrams with a chord end on the circle, and the number of
  chords does not change.
* `ψ^p ∘ ψ^q = ψ^(pq)`.
* For the closure of a strand, `ψ^p` replaces the strand by `p` parallel copies, which are closed up
  to one circle.
-/

namespace Published2.ChordCablingSanity

open ChordDiagram Published2.ChordCabling

variable (R : Type*) [CommRing R] {k : ℕ}

/-- The value on the diagram of a Gauss code is the sum over the lifts of this code. -/
theorem apply_of (i : Fin k) (p : ℕ) {w : Fin k → List ℕ} (hw : IsCode w) :
    connectedCabling R i p (Space.of R (OnCircles.mk w hw))
      = ∑ s : Fin (w i).length → Fin p,
        Space.ofWords R (Function.update w i (coverWord (w i) s)) :=
  connectedCabling_of R i p hw

/-- The diagram with two chords on a circle that do not cross. -/
def parallel : OnCircles 1 := OnCircles.mk (fun _ => [0, 0, 1, 1]) (by decide)

/-- The diagram with two chords on a circle that cross. -/
def crossed : OnCircles 1 := OnCircles.mk (fun _ => [0, 1, 0, 1]) (by decide)

/-- The sum of the classes of words of two chords, `m` of which give the first diagram and `n` the
second. -/
theorem sum_ofWords {ι : Type*} [Fintype ι] (W : ι → Fin 1 → List ℕ) (m n : ℕ)
    (h : ∀ s, IsCode (W s) ∧ (codes (W s) = crossed.1 ∨ codes (W s) = parallel.1))
    (hm : (Finset.univ.filter fun s => ¬ codes (W s) = crossed.1).card = m)
    (hn : (Finset.univ.filter fun s => codes (W s) = crossed.1).card = n) :
    ∑ s, Space.ofWords R (W s) = m • Space.of R parallel + n • Space.of R crossed := by
  have h1 : ∀ s, Space.ofWords R (W s)
      = if codes (W s) = crossed.1 then Space.of R crossed else Space.of R parallel := fun s => by
    rw [Space.ofWords_of_isCode R (h s).1]
    split_ifs with hc
    · exact congrArg _ (Subtype.ext hc)
    · exact congrArg _ (Subtype.ext ((h s).2.resolve_left hc))
  rw [Fintype.sum_congr _ _ h1, Finset.sum_ite, Finset.sum_const, Finset.sum_const, hm, hn,
    add_comm]

/-- `ψ²` of two chords that do not cross. -/
theorem two_parallel : connectedCabling R 0 2 (Space.of R parallel)
    = 12 • Space.of R parallel + 4 • Space.of R crossed :=
  (apply_of R 0 2 _).trans (sum_ofWords R _ 12 4 (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

/-- `ψ²` of two chords that cross. -/
theorem two_crossed : connectedCabling R 0 2 (Space.of R crossed)
    = 8 • Space.of R parallel + 8 • Space.of R crossed :=
  (apply_of R 0 2 _).trans (sum_ofWords R _ 8 8 (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

/-- The `1`-sheeted covering changes nothing. -/
theorem one (i : Fin k) : connectedCabling R i 1 = LinearMap.id := by
  refine Space.hom_ext fun D => ?_
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  have h : ∀ s : Fin (w i).length → Fin 1, coverWord (w i) s = w i := fun s => by
    simp [coverWord, List.range_succ, Fin.val_eq_zero, ← List.ofFn_eq_map]
  simp [apply_of, h, Space.ofWords_of_isCode R hw]

/-- A circle without chord ends may be replaced by any covering. -/
theorem apply_of_nil (i : Fin k) (p : ℕ) {w : Fin k → List ℕ} (hw : IsCode w) (h : w i = []) :
    connectedCabling R i p (Space.of R (OnCircles.mk w hw)) = Space.of R (OnCircles.mk w hw) := by
  rw [apply_of]
  show coverSum R i p w = _
  rw [coverSum_eq, h, liftSum_nil, ← Space.ofWords_of_isCode R hw]
  refine congrArg _ (Function.update_eq_self_iff.2 ?_)
  simp [sheetWord, h]

/-- A diagram with a chord end on the circle has no lift to the empty covering. -/
theorem zero (i : Fin k) {w : Fin k → List ℕ} (hw : IsCode w) (h : w i ≠ []) :
    connectedCabling R i 0 (Space.of R (OnCircles.mk w hw)) = 0 := by
  rw [apply_of]
  have : IsEmpty (Fin (w i).length → Fin 0) :=
    ⟨fun s => (s ⟨0, List.length_pos_iff.2 h⟩).elim0⟩
  exact Fintype.sum_empty _

/-- The number of chords does not change. -/
theorem map_degree_le (i : Fin k) (p n : ℕ) :
    (Space.degree R k n).map (connectedCabling R i p) ≤ Space.degree R k n := by
  rw [Space.degree, Submodule.map_span_le]
  rintro _ ⟨D, rfl, rfl⟩
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [apply_of]
  refine Submodule.sum_mem _ fun s _ => ?_
  have hl := perm_coverWord (w i) s
  rw [Space.ofWords_of_isCode R (isCode_update i hw hl)]
  refine Submodule.subset_span ⟨_, ?_, rfl⟩
  show OnCircles.order _ = OnCircles.order _
  rw [OnCircles.order_mk, OnCircles.order_mk]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rcases eq_or_ne c i with rfl | hc
  · rw [Function.update_self, hl.length_eq]
  · rw [Function.update_of_ne hc]

/-- On the closure of a strand the operation replaces the strand by `p` parallel copies, which are
run through one after the other. -/
theorem closure (p : ℕ) (x : StrandChord.ChordAlgebra R (Fin 1)) :
    connectedCabling R 0 p (StrandChord.ChordAlgebra.closure R [0] x)
      = StrandChord.ChordAlgebra.closure R (List.finRange p)
        (StrandChord.ChordAlgebra.pull R (fun _ : Fin p => some (0 : Fin 1)) x) :=
  connectedCabling_closure R p x

section Composition

variable {p q : ℕ}

theorem flatMap_range_mul {α : Type*} (f : ℕ → List α) (p q : ℕ) : (List.range (p * q)).flatMap f
    = (List.range p).flatMap fun a => (List.range q).flatMap fun b => f (b + q * a) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.range_succ, List.flatMap_append, ← ih, Nat.succ_mul, List.range_add,
      List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
    simp only [mul_comm q p, add_comm (p * q)]

/-- A trip around the `p`-sheeted covering of the `q`-sheeted covering is a trip around the
`p * q`-sheeted covering. -/
theorem sheetWord_sheetWord {τ : Type*} (T : List τ) (s : τ → Fin q) (r : τ → Fin p) :
    sheetWord ((sheetWord (T.map fun x => (x, s x))).map fun x => (x, r x))
      = sheetWord (T.map fun x => (x, finProdFinEquiv (r x, s x))) := by
  rw [sheetWord_map_mk, sheetWord_map_mk, sheetWord_map_mk, flatMap_range_mul]
  refine congrArg (fun f => (List.range p).flatMap f) (funext fun a => ?_)
  rw [List.filter_flatMap]
  refine List.flatMap_congr fun b hb => ?_
  rw [List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  have h1 := List.mem_range.1 hb
  have h2 := (s x).2
  rw [finProdFinEquiv_apply_val, ← Bool.decide_and, decide_eq_decide]
  constructor
  · rintro ⟨h, h'⟩
    simp [h, h']
  · intro h
    have h3 := congrArg (· % q) h
    have h4 := congrArg (· / q) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2,
      Nat.add_mul_div_left _ _ ((Nat.zero_le _).trans_lt h1), Nat.div_eq_of_lt h1,
      Nat.div_eq_of_lt h2, zero_add] at h3 h4
    exact ⟨h4, h3⟩

/-- The operations for `p` and `q` sheets compose to the one for `p * q` sheets. -/
theorem comp (i : Fin k) (p q : ℕ) :
    connectedCabling R i p ∘ₗ connectedCabling R i q = connectedCabling R i (p * q) := by
  refine Space.hom_ext fun D => ?_
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  set l := w i with hl
  have hcover : ∀ (r : ℕ) (s : Fin l.length → Fin r), coverWord l s
      = (sheetWord ((List.finRange l.length).map fun t => (t, s t))).map l.get := fun r s => by
    rw [coverWord_eq, ← sheetWord_map, List.map_map, ← List.ofFn_eq_map]
    rfl
  have hterm : ∀ s : Fin l.length → Fin q,
      connectedCabling R i p (Space.ofWords R (Function.update w i (coverWord l s)))
        = ∑ r : Fin l.length → Fin p, Space.ofWords R (Function.update w i
          (coverWord l fun t => finProdFinEquiv (r t, s t))) := fun s => by
    have hT := perm_sheetWord ((List.finRange l.length).map fun t => (t, s t))
    rw [List.map_map, show Prod.fst ∘ (fun t => (t, s t)) = id from rfl, List.map_id] at hT
    rw [Space.ofWords_of_isCode R (isCode_update i hw (perm_coverWord l s)), apply_of]
    show coverSum R i p _ = _
    rw [coverSum_eq, Function.update_self, hcover, liftSum_map,
      liftSum_of_nodup (hT.nodup_iff.2 (List.nodup_finRange _))
        fun x => hT.mem_iff.2 (List.mem_finRange x)]
    refine Fintype.sum_congr _ _ fun r => ?_
    rw [Function.update_idem, sheetWord_map, sheetWord_sheetWord, hcover]
  rw [LinearMap.comp_apply, apply_of, apply_of, map_sum, Fintype.sum_congr _ _ hterm,
    Finset.sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Equiv.arrowProdEquivProdArrow _ _ _).symm.trans
    ((Equiv.refl _).arrowCongr finProdFinEquiv)) _ _ fun s => rfl

end Composition

end Published2.ChordCablingSanity

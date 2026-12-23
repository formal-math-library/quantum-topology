/-
An order on the strands of one closed curve in the triangles, kept by the gluing of the sides.
-/
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Main
import Canon.Lemmas.GroupTheory.MagnusOrder

/-!
# An order on the strands of a closed curve

A normal closed curve crosses the triangles of a triangulation in strands. From each strand the
curve, run once, gives a reduced word in the edges that it crosses. The Magnus order of the free
group compares these words. It is invariant under multiplication on both sides, and the word at the
next strand is a conjugate by the letter of the edge between. So two strands that cross one edge are
in the same order on both sides of the edge, and different strands have different words.

## Main definitions

* `FurtherProofs.sideLetter`: the letter of a side, inverse letters for the two sides of an edge.
* `FurtherProofs.strandWord`: the word of a walk along a strand.

## Main results

* `FurtherProofs.exists_strandRank`: ranks of the strands of one closed curve, in the same order
  on both sides of each edge.
-/

noncomputable section

open Function Canon Canon.TriangleGluing

namespace FurtherProofs

variable {E F : Type*} {G : TriangleGluing E F} {c : F × Fin 3 → ℕ}

open scoped Classical in
/-- The letter of a side: its edge, with a sign that tells apart the two sides of the edge. -/
def sideLetter (G : TriangleGluing E F) (h : F × Fin 3) : E × Bool :=
  (G.side h.1 h.2, decide (h = (G.exists_side_eq (G.side h.1 h.2)).choose))

/-- Different sides have different letters. -/
theorem sideLetter_injective : Injective (sideLetter G) := fun s t h => by
  classical
  have e : G.side s.1 s.2 = G.side t.1 t.2 := congrArg Prod.fst h
  have hd := congrArg Prod.snd h
  simp only [sideLetter, e, decide_eq_decide] at hd
  set t₀ := (G.exists_side_eq (G.side t.1 t.2)).choose with ht₀
  have ht : G.side t₀.1 t₀.2 = G.side t.1 t.2 := (G.exists_side_eq (G.side t.1 t.2)).choose_spec
  by_cases hs : s = t₀
  · exact hs.trans (hd.1 hs).symm
  · rcases incidences_eq_or_eq_or_eq (G := G) (a := s) rfl e.symm (ht.trans e.symm) with
      h' | h' | h'
    · exact h'
    · exact absurd h' hs
    · exact absurd h' fun h'' => hs (hd.2 h'')

/-- The two sides of an edge have inverse letters. -/
theorem sideLetter_glueSide {h : F × Fin 3} (hh : G.glueSide h ≠ h) :
    sideLetter G (G.glueSide h) = ((sideLetter G h).1, !(sideLetter G h).2) := by
  have e : (sideLetter G (G.glueSide h)).1 = (sideLetter G h).1 := side_glueSide h
  have hne : sideLetter G (G.glueSide h) ≠ sideLetter G h := fun h' => hh (sideLetter_injective h')
  refine Prod.ext e (Bool.eq_not.2 fun h' => hne (Prod.ext e h'))

/-- A strand joins two different sides. -/
theorem otherEnd_fst_ne (q : Spot c) : (otherEnd c q).1 ≠ q.1 := by
  obtain ⟨⟨k, b⟩, rfl⟩ := (bijective_strandEnd c).2 q
  rw [otherEnd_strandEnd]
  cases b <;> simp [strandEnd, nextSide, Prod.ext_iff]

variable (hc : G.IsCornerData fun k => (c k : ℤ))

/-- The letters of the sides over which a walk of `N` steps leaves the triangles. -/
def strandWord (N : ℕ) (q : Spot c) : List (E × Bool) :=
  (List.range N).map fun i => sideLetter G (otherEnd c ((strandStep hc)^[i] q)).1

/-- The word from the next strand of a closed walk is conjugate by the letter of the edge between
them. -/
theorem mk_strandWord_strandStep {N : ℕ} {q : Spot c} (hN : (strandStep hc)^[N] q = q) :
    FreeGroup.mk (strandWord hc N (strandStep hc q)) =
      (FreeGroup.mk [sideLetter G (otherEnd c q).1])⁻¹ * FreeGroup.mk (strandWord hc N q) *
        FreeGroup.mk [sideLetter G (otherEnd c q).1] := by
  have h₁ : strandWord hc (N + 1) q =
      [sideLetter G (otherEnd c q).1] ++ strandWord hc N (strandStep hc q) := by
    simp [strandWord, List.range_succ_eq_map, Function.comp_def]
  have h₂ : strandWord hc (N + 1) q =
      strandWord hc N q ++ [sideLetter G (otherEnd c q).1] := by
    simp [strandWord, List.range_succ, hN]
  rw [mul_assoc, FreeGroup.mul_mk, ← h₂, h₁, ← FreeGroup.mul_mk, inv_mul_cancel_left]

variable [Finite F] (hint : ∀ q : Spot c, ¬G.IsBoundarySide q.1)

include hint

/-- The words of a curve off the boundary are reduced. -/
theorem isReduced_strandWord (N : ℕ) (q : Spot c) : FreeGroup.IsReduced (strandWord hc N q) := by
  rw [FreeGroup.IsReduced, strandWord, List.isChain_map, List.isChain_range]
  intro i _ e
  set p := (strandStep hc)^[i] q
  have hp : (strandStep hc)^[i.succ] q = strandStep hc p := iterate_succ_apply' _ i q
  rw [hp] at e ⊢
  have hs : (strandStep hc p).1 = G.glueSide (otherEnd c p).1 := glueSpot_fst hc _
  have hne : G.glueSide (otherEnd c p).1 ≠ (otherEnd c p).1 := fun h =>
    hint _ (glueSide_eq_self_iff.1 h)
  rcases incidences_eq_or_eq_or_eq (G := G) (a := (otherEnd c p).1) rfl
    (side_glueSide (G := G) (otherEnd c p).1) (b := G.glueSide (otherEnd c p).1)
    (show G.side (otherEnd c (strandStep hc p)).1.1 (otherEnd c (strandStep hc p)).1.2 = _ from
      e.symm) with h | h | h
  · exact absurd h.symm hne
  · rw [h]
  · exact absurd (hs.trans h).symm (otherEnd_fst_ne _)

/-- Closed walks with one word run through the same sides. -/
theorem fst_iterate_eq_of_mk_strandWord_eq {N : ℕ} (hN : 0 < N) {p q : Spot c}
    (hp : (strandStep hc)^[N] p = p) (hq : (strandStep hc)^[N] q = q)
    (h : FreeGroup.mk (strandWord hc N p) = FreeGroup.mk (strandWord hc N q)) (i : ℕ) :
    ((strandStep hc)^[i] p).1 = ((strandStep hc)^[i] q).1 := by
  classical
  have hw : strandWord hc N p = strandWord hc N q := by
    rw [← (isReduced_strandWord hc hint N p).reduce_eq,
      ← (isReduced_strandWord hc hint N q).reduce_eq]
    exact FreeGroup.reduce.sound h
  have hexit : ∀ j, (otherEnd c ((strandStep hc)^[j] p)).1 =
      (otherEnd c ((strandStep hc)^[j] q)).1 := fun j => by
    rw [← IsPeriodicPt.iterate_mod_apply hp j, ← IsPeriodicPt.iterate_mod_apply hq j]
    exact sideLetter_injective (List.map_inj_left.1 hw (j % N) (List.mem_range.2 (Nat.mod_lt _ hN)))
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [← hp, ← hq, ← iterate_add_apply, ← iterate_add_apply, Nat.add_succ, iterate_succ_apply',
    iterate_succ_apply', strandStep, strandStep, glueSpot_fst, glueSpot_fst, hexit]

/-- A closed walk that runs along itself has come back. -/
theorem iterate_eq_self_of_fst_eq {p : Spot c} {m : ℕ}
    (h : ∀ i, ((strandStep hc)^[i + m] p).1 = ((strandStep hc)^[i] p).1) :
    (strandStep hc)^[m] p = p := by
  set σ := strandStep hc with hσ
  -- the walk from `σ^[m] p` keeps its distance from the walk from `p`
  let place : ℕ → ℤ := fun i => turnPlace true (σ^[i] p)
  have hexit : ∀ r : Spot c, shearExit (shearPlace c r) = (otherEnd c r).1 := fun r =>
    (congrArg Prod.fst (shearPlace_otherEnd c r)).symm
  have hstep : ∀ i, place (i + 1 + m) - place (i + 1) = place (i + m) - place i := fun i => by
    have e := h (i + 1)
    simp only [place]
    rw [Nat.add_right_comm, iterate_succ_apply', iterate_succ_apply'] at e ⊢
    refine (turnPlace_strandStep hc (h i) ?_ ?_).2
    · rw [hexit, hexit]
      rw [hσ, strandStep, strandStep, glueSpot_fst, glueSpot_fst] at e
      exact involutive_glueSide.injective e
    · rw [hexit]
      exact hint _
  have hdist : ∀ i, place (i + m) - place i = place (0 + m) - place 0 :=
    Nat.rec rfl fun i ih => (hstep i).trans ih
  -- in a whole number of rounds these distances add up to nothing
  obtain ⟨N, hN, hNp⟩ := exists_iterate_strandStep_eq hc p
  have hsum := Finset.sum_range_sub (fun j => place (j * m)) N
  simp only [Nat.succ_mul, hdist, Finset.sum_const, Finset.card_range, zero_mul] at hsum
  have hround : place (N * m) = place 0 :=
    congrArg (turnPlace true) (IsPeriodicPt.mul_const hNp m)
  rw [hround, sub_self, smul_eq_zero, sub_eq_zero] at hsum
  rw [zero_add] at hsum
  exact eq_of_turnPlace_eq (b := true) (by simpa using h 0) (hsum.resolve_left hN.ne')

/-- **Ranks of the strands of a closed curve.** The strands of one closed curve off the boundary
have ranks, different for different strands, such that two strands that cross one edge are in the
same order on both sides of it. -/
theorem exists_strandRank (hconn : ∀ p q : Spot c, IsAlongStrand hc p q) :
    ∃ R : Spot c → ℕ, (∀ q, R (otherEnd c q) = R q) ∧
      (∀ p q, p.1 = q.1 → R p < R q → R (glueSpot hc p) < R (glueSpot hc q)) ∧
      ∀ p q, R p = R q → q = p ∨ q = otherEnd c p := by
  classical
  let _ : LinearOrder E := linearOrderOfSTO WellOrderingRel
  have : Finite (Spot c) := inferInstance
  let _ : Fintype (Spot c) := Fintype.ofFinite _
  rcases isEmpty_or_nonempty (Spot c) with hemp | ⟨⟨q₀⟩⟩
  · exact ⟨fun _ => 0, fun q => isEmptyElim q, fun p => isEmptyElim p, fun p => isEmptyElim p⟩
  set σ := strandStep hc with hσ
  obtain ⟨N, hN, hper⟩ := exists_iterate_strandStep_eq hc q₀
  -- the spots at which one run of the curve enters the triangles
  let O : Set (Spot c) := {q | ∃ i, σ^[i] q₀ = q}
  have hO : ∀ q, q ∈ O ∨ otherEnd c q ∈ O := fun q => by
    obtain ⟨i, h | h⟩ := hconn q₀ q
    exacts [.inl ⟨i, h⟩, .inr ⟨i, h⟩]
  have hnot : ∀ q ∈ O, otherEnd c q ∉ O := by
    rintro _ ⟨j, rfl⟩ ⟨i, h⟩
    exact iterate_ne_otherEnd_iterate hc (fun i => hint _) i j h
  have hstep : ∀ q ∈ O, σ q ∈ O := by
    rintro _ ⟨j, rfl⟩
    exact ⟨j + 1, iterate_succ_apply' σ j q₀⟩
  have hperO : ∀ q ∈ O, σ^[N] q = q := by
    rintro _ ⟨j, rfl⟩
    rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply, hper]
  -- the word of a strand, from the spot at which the run enters
  let e : Spot c → Spot c := fun q => if q ∈ O then q else otherEnd c q
  have heO : ∀ q, e q ∈ O := fun q => by
    by_cases h : q ∈ O
    · simp [e, h]
    · simpa [e, h] using (hO q).resolve_left h
  have heother : ∀ q, e (otherEnd c q) = e q := fun q => by
    by_cases h : q ∈ O
    · simp [e, h, hnot q h, involutive_otherEnd c q]
    · simp [e, h, (hO q).resolve_left h]
  let r : Spot c → FreeGroup E := fun q => FreeGroup.mk (strandWord hc N (e q))
  have hglue : ∀ q, r (glueSpot hc q) = (FreeGroup.mk [sideLetter G q.1])⁻¹ * r q *
      FreeGroup.mk [sideLetter G q.1] := fun q => by
    by_cases h : q ∈ O
    · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ O, σ p = q := by
        obtain ⟨j, rfl⟩ := h
        refine ⟨σ^[j + (N - 1)] q₀, ⟨_, rfl⟩, ?_⟩
        rw [← iterate_succ_apply' σ, show (j + (N - 1)).succ = j + N by omega, iterate_add_apply,
          hper]
      have h₁ : e (σ p) = σ p := if_pos h
      have h₂ : e (glueSpot hc (σ p)) = p := by
        rw [hσ, strandStep, involutive_glueSpot hc, heother]
        exact if_pos hp
      have hne : G.glueSide (otherEnd c p).1 ≠ (otherEnd c p).1 := fun h =>
        hint _ (glueSide_eq_self_iff.1 h)
      have hl : FreeGroup.mk [sideLetter G (σ p).1] =
          (FreeGroup.mk [sideLetter G (otherEnd c p).1])⁻¹ := by
        rw [show (σ p).1 = G.glueSide (otherEnd c p).1 from glueSpot_fst hc _,
          sideLetter_glueSide hne, FreeGroup.inv_mk]
        rfl
      simp only [r, h₁, h₂, hl]
      rw [mk_strandWord_strandStep hc (hperO p hp)]
      group
    · have hp := (hO q).resolve_left h
      have h₁ : e q = otherEnd c q := if_neg h
      have h₂ : glueSpot hc q = σ (otherEnd c q) := by
        rw [hσ, strandStep, involutive_otherEnd c q]
      have h₃ : e (σ (otherEnd c q)) = σ (otherEnd c q) := if_pos (hstep _ hp)
      simp only [r, h₁, h₂, h₃]
      rw [mk_strandWord_strandStep hc (hperO _ hp), involutive_otherEnd c q]
  -- different strands have different words
  have hinj : ∀ p q, r p = r q → e q = e p := fun p q h => by
    obtain ⟨i, hi⟩ := heO p
    obtain ⟨j, hj⟩ := heO q
    have hpar := fst_iterate_eq_of_mk_strandWord_eq hc hint hN (hperO _ (heO p)) (hperO _ (heO q)) h
    have hm : σ^[j + i * (N - 1)] (e p) = e q := by
      rw [← hi, ← iterate_add_apply, show j + i * (N - 1) + i = j + i * N by
        rw [add_assoc, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hN],
        iterate_add_apply, show σ^[i * N] q₀ = q₀ from IsPeriodicPt.const_mul hper i, hj]
    rw [← hm]
    exact iterate_eq_self_of_fst_eq hc hint fun k => by
      rw [iterate_add_apply, hm, hpar]
  let lt : Spot c → Spot c → Prop := fun p q =>
    FreeGroup.SeriesLT (FreeGroup.magnus ℤ E (r p)).val (FreeGroup.magnus ℤ E (r q)).val
  let R : Spot c → ℕ := fun q => (Finset.univ.filter fun p => lt p q).card
  have hlt : ∀ p q, lt p q → R p < R q := fun p q h =>
    Finset.card_lt_card <| (Finset.ssubset_iff_of_subset fun s hs => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact hs.trans h).2 ⟨p, by simpa using h, by simpa using FreeGroup.seriesLT_irrefl _⟩
  have htri := fun p q => FreeGroup.magnus_seriesLT_trichotomy (r p) (r q)
  refine ⟨R, fun q => ?_, fun p q hpq h => hlt _ _ ?_, fun p q h => ?_⟩
  · simp only [R, lt, r, heother]
  · have hl : lt p q := by
      rcases htri p q with h' | h' | h'
      · exact h'
      · exact absurd h (by simp [R, lt, h'])
      · exact absurd (hlt _ _ h') h.not_gt
    show FreeGroup.SeriesLT _ _
    rw [hglue, hglue, hpq]
    exact FreeGroup.magnus_seriesLT_mul_right _ (FreeGroup.magnus_seriesLT_mul_left _ hl)
  · have he : e q = e p := hinj p q <| by
      rcases htri p q with h' | h' | h'
      · exact absurd h (hlt _ _ h').ne
      · exact h'
      · exact absurd h (hlt _ _ h').ne'
    by_cases hq : q ∈ O <;> by_cases hp : p ∈ O <;> simp only [e, hq, hp, if_true, if_false] at he
    · exact .inl he
    · exact .inr he
    · exact .inr (by rw [← he, involutive_otherEnd c q])
    · exact .inl ((involutive_otherEnd c).injective he)

end FurtherProofs

end

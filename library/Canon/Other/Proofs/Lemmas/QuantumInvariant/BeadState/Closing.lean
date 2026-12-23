import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Steps

/-!
# Closing pairs of points beside a line

`BeadState.closePairs` joins pairs of points that lie beside a line, each pair through a bead of
its own. Beads, minima and maxima on the line commute with it, so pairs of open bottom points can be
closed before
or after the diagram above them is read.
-/

noncomputable section

open scoped TensorProduct
open Function

namespace Canon.BeadCalculus

open SlicedTangle BeadState

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The line of the pairs `P`, in each pair the end of an arc first and then the start of one. -/
def pairsLine (P : List (ℕ × ℕ)) : NamedLine := P.flatMap fun e => [(e.1, true), (e.2, false)]

@[simp] lemma pairsLine_nil : pairsLine [] = [] := rfl

@[simp] lemma pairsLine_cons (e : ℕ × ℕ) (P : List (ℕ × ℕ)) :
    pairsLine (e :: P) = (e.1, true) :: (e.2, false) :: pairsLine P := rfl

namespace BeadState

variable (μ : H →ₗ[k] k) (c : ℕ → H)

/-- The state after the two points of each pair `(x, y)` have been joined through the bead `c x`. -/
def closePairs : List (ℕ × ℕ) → BeadState k H → BeadState k H
  | [], st => st
  | e :: P, st => closePairs P (st.join μ e.1 e.2 (c e.1))

variable {μ c} {L : NamedLine} {st st' : BeadState k H} {P : List (ℕ × ℕ)}

lemma append_pairsLine_cons_perm (L : NamedLine) (e : ℕ × ℕ) (P : List (ℕ × ℕ)) :
    (L ++ pairsLine (e :: P)).Perm ((e.1, true) :: (e.2, false) :: (L ++ pairsLine P)) :=
  List.perm_middle.trans (List.perm_middle.cons _)

/-- Joining the pairs leaves a well-formed state on the line. -/
lemma IsWellFormed.closePairs (h : IsWellFormed (L ++ pairsLine P) st) :
    IsWellFormed L (st.closePairs μ c P) := by
  induction P generalizing st with
  | nil => simpa [BeadState.closePairs] using h
  | cons e P ih => exact ih ((h.of_perm (append_pairsLine_cons_perm L e P)).join (μ := μ) (c e.1))

/-- States that agree still agree after the pairs are joined. -/
lemma AgreesOn.closePairs (hw : IsWellFormed (L ++ pairsLine P) st)
    (h : AgreesOn (L ++ pairsLine P) st st') :
    AgreesOn L (st.closePairs μ c P) (st'.closePairs μ c P) := by
  induction P generalizing st st' with
  | nil => simpa [BeadState.closePairs] using h
  | cons e P ih =>
    have hp := append_pairsLine_cons_perm L e P
    have key := Agrees.join (μ := μ) (AgreesOn.of_perm h hp) (hw.of_perm hp) (c e.1)
    rw [List.map_congr_left (g := _root_.id) (by simp), List.map_id] at key
    exact ih ((hw.of_perm hp).join (c e.1)) key

/-- A bead on the line commutes with the joins beside it. -/
lemma agreesOn_closePairs_bead : ∀ {P : List (ℕ × ℕ)} {st : BeadState k H},
    IsWellFormed (L ++ pairsLine P) st → ∀ {p : ℕ × Bool}, p ∈ L → ∀ h : H,
      AgreesOn L ((st.closePairs μ c P).bead p h) ((st.bead p h).closePairs μ c P)
  | [], _, _, _, _, _ => AgreesOn.refl
  | e :: P, st, hw, p, hp, h => by
    have hperm := append_pairsLine_cons_perm L e P
    have hj := (hw.of_perm hperm).join (μ := μ) (c e.1)
    refine (agreesOn_closePairs_bead hj hp h).trans
      (AgreesOn.closePairs (hj.bead p h) ?_)
    exact agreesOn_join_bead μ (hw.of_perm hperm) (List.mem_append_left _ hp) (c e.1) h

/-- A minimum on the line commutes with the joins beside it. -/
lemma agreesOn_closePairs_cup : ∀ {P : List (ℕ × ℕ)} {st : BeadState k H},
    IsWellFormed (L ++ pairsLine P) st → ∀ {x y : ℕ}, x ∉ (L ++ pairsLine P).map Prod.fst →
      y ∉ (L ++ pairsLine P).map Prod.fst → x ≠ y → ∀ d : H,
      AgreesOn ((x, true) :: (y, false) :: L) ((st.closePairs μ c P).cup x y d)
        ((st.cup x y d).closePairs μ c P)
  | [], _, _, _, _, _, _, _, _ => AgreesOn.refl
  | e :: P, st, hw, x, y, hx, hy, hxy, d => by
    have hperm := append_pairsLine_cons_perm L e P
    have hx' : x ∉ (L ++ pairsLine P).map Prod.fst := fun hm => hx
      ((hperm.map Prod.fst).mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
    have hy' : y ∉ (L ++ pairsLine P).map Prod.fst := fun hm => hy
      ((hperm.map Prod.fst).mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
    have hj := (hw.of_perm hperm).join (μ := μ) (c e.1)
    refine (agreesOn_closePairs_cup hj hx' hy' hxy d).trans (AgreesOn.closePairs
      (L := (x, true) :: (y, false) :: L) (hj.cup hx' hy' hxy d) ?_)
    exact agreesOn_join_cup μ (hw.of_perm hperm) (fun hm => hx ((hperm.map _).mem_iff.2 hm))
      (fun hm => hy ((hperm.map _).mem_iff.2 hm)) (c e.1) d _

/-- A maximum on the line commutes with the joins beside it. -/
lemma agreesOn_closePairs_join (hμ : ∀ a b : H, μ (a * b) = μ (b * a)) :
    ∀ {P : List (ℕ × ℕ)} {st : BeadState k H} {x y : ℕ},
      IsWellFormed ((x, true) :: (y, false) :: L ++ pairsLine P) st → ∀ d : H,
      AgreesOn L ((st.closePairs μ c P).join μ x y d) ((st.join μ x y d).closePairs μ c P)
  | [], _, _, _, _, _ => AgreesOn.refl
  | e :: P, st, x, y, hw, d => by
    have hperm := append_pairsLine_cons_perm ((x, true) :: (y, false) :: L) e P
    have hj := (hw.of_perm hperm).join (μ := μ) (c e.1)
    refine (agreesOn_closePairs_join hμ hj d).trans (AgreesOn.closePairs (hj.join d) ?_)
    exact agreesOn_join_join μ hμ (hw.of_perm hperm) (c e.1) d

/-- Joins that all close a circle only multiply the scalar. -/
lemma scalar_closePairs : ∀ {P : List (ℕ × ℕ)} {st : BeadState k H},
    (∀ e ∈ P, st.partner e.1 = e.2) →
      (st.closePairs μ c P).scalar =
        st.scalar * (P.map fun e => μ (st.word e.2 * c e.1)).prod
  | [], _, _ => (mul_one _).symm
  | e :: P, st, h => by
    rw [BeadState.closePairs, join_closed μ (h e List.mem_cons_self)]
    refine (scalar_closePairs (st := { st with scalar := st.scalar * μ (st.word e.2 * c e.1) })
      fun e' he' => h e' (List.mem_cons_of_mem _ he')).trans ?_
    simp [mul_assoc]

end BeadState

variable {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v) {μ : H →ₗ[k] k} {c : ℕ → H}

/-- The legs of a crossing commute with the joins beside it. -/
lemma BeadState.agreesOn_closePairs_crossState {L : NamedLine} {P : List (ℕ × ℕ)}
    {st : BeadState k H} (hw : IsWellFormed (L ++ pairsLine P) st) (o : Bool) {x y : ℕ × Bool}
    (hx : x ∈ L) (hy : y ∈ L) (e : H × H) :
    AgreesOn L (crossState o x y e (st.closePairs μ c P))
      ((crossState o x y e st).closePairs μ c P) := by
  unfold BeadCalculus.crossState
  cases o
  · exact AgreesOn.trans (Agrees.bead (agreesOn_closePairs_bead hw hy _)
        ((hw.closePairs).bead _ _) hx _)
      (agreesOn_closePairs_bead (hw.bead _ _) hx _)
  · exact AgreesOn.trans (Agrees.bead (agreesOn_closePairs_bead hw hx _)
        ((hw.closePairs).bead _ _) hy _)
      (agreesOn_closePairs_bead (hw.bead _ _) hy _)

/-- The bead and joins of a maximum commute with the joins beside it. -/
lemma BeadState.agreesOn_closePairs_capState (hμ : ∀ a b : H, μ (a * b) = μ (b * a))
    {A B : NamedLine} {x y : ℕ × Bool} {P : List (ℕ × ℕ)} {st : BeadState k H}
    (hw : IsWellFormed (A ++ x :: y :: B ++ pairsLine P) st) (hxy : y.2 = !x.2) :
    AgreesOn (A ++ B) (capState hv μ x y (st.closePairs μ c P))
      ((capState hv μ x y st).closePairs μ c P) := by
  have e : (A ++ x :: y :: B ++ pairsLine P).Perm (x :: y :: (A ++ B) ++ pairsLine P) :=
    (List.perm_middle.trans (List.perm_middle.cons _)).append_right _
  unfold BeadCalculus.capState
  rcases x with ⟨x, _ | _⟩ <;> rcases y with ⟨y, _ | _⟩ <;> simp at hxy ⊢
  · exact agreesOn_closePairs_join hμ (hw.of_perm (e.trans (List.Perm.swap _ _ _))) _
  · exact agreesOn_closePairs_join hμ (hw.of_perm e) _

/-- A minimum commutes with the joins beside it. -/
lemma BeadState.agreesOn_closePairs_cupState {A B : NamedLine} {P : List (ℕ × ℕ)}
    {st : BeadState k H} (hw : IsWellFormed (A ++ B ++ pairsLine P) st) {p q : ℕ}
    (hp : p ∉ (A ++ B ++ pairsLine P).map Prod.fst)
    (hq : q ∉ (A ++ B ++ pairsLine P).map Prod.fst) (hpq : p ≠ q) (up : Bool) :
    AgreesOn (A ++ (p, up) :: (q, !up) :: B) (cupState hv up p q (st.closePairs μ c P))
      ((cupState hv up p q st).closePairs μ c P) := by
  have e : ∀ a b : ℕ × Bool, (a :: b :: (A ++ B)).Perm (A ++ a :: b :: B) := fun a b =>
    (List.perm_middle.trans (List.perm_middle.cons _)).symm
  unfold BeadCalculus.cupState
  cases up
  · exact (agreesOn_closePairs_cup hw hq hp hpq.symm _).of_perm
      ((List.Perm.swap _ _ _).trans (e (p, false) (q, true)))
  · exact (agreesOn_closePairs_cup hw hp hq hpq _).of_perm (e (p, true) (q, false))

end Canon.BeadCalculus

end

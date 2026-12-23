import Canon.Khovanov.ArcAlgebra.Closure.Sanity
import Canon.Published3.Khovanov.MatchingDiagonal
import Canon.Published3.Khovanov.MatchingParity

/-!
# Tests for the diagonals of crossingless matchings

The intersection of two diagonals is a power of the space with one factor for each circle of the
closed one-manifold `W(b) a`, and so one diagonal is a power with `n` factors; for two and for four
points the spaces are written out; the antipode at every second place exchanges the diagonals and
the antidiagonals.
-/

namespace Published3.MatchingDiagonalSanity

open KhovanovArc TangleB

variable {n : ℕ} {X : Type*}

/-- The state of the code of vertical segments, which has no crossings. -/
abbrev noState (n : ℕ) : (vertical n).State := fun k => k.elim0

/-- The place of a point that is followed to find the circles of `W(b) a`. -/
def place : Point (vertical n) → Fin (2 * n) :=
  Sum.elim (Sum.elim (fun x => x.1.elim0) (Sum.elim id id)) fun l => l.elim0

/-- The bottom end point at a place. -/
def foot (i : Fin (2 * n)) : Point (vertical n) :=
  Sum.inl (Sum.inr (Sum.inl i))

/-- The top end point at a place. -/
def top (i : Fin (2 * n)) : Point (vertical n) :=
  Sum.inl (Sum.inr (Sum.inr i))

/-- Points of one circle have equal values. -/
theorem apply_place_eq {a b : Matching n} {x : Fin (2 * n) → X} (ha : x ∈ matchingDiagonal X a)
    (hb : x ∈ matchingDiagonal X b) {p q : Point (vertical n)}
    (h : circleSetoid (vertical n) (closing (vertical n) (noState n) a b) p q) :
    x (place p) = x (place q) := by
  induction h with
  | rel p q hpq =>
    rcases p with (p | i | i) | p <;> rcases q with (q | j | j) | q <;>
      first
        | exact p.1.elim0 | exact q.1.elim0 | exact p.elim0 | exact q.elim0 | skip
    all_goals rcases hpq with hpq | hpq
    all_goals simp [vertical, closing, TemperleyLiebB.idPartner] at hpq
    all_goals subst hpq
    · exact (ha i).symm
    · rfl
    · rfl
    · exact (hb i).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Every point that is followed lies on the circle of the bottom end point at its place. -/
theorem related_foot (a b : Matching n) (p : Point (vertical n)) :
    circleSetoid (vertical n) (closing (vertical n) (noState n) a b) (foot (place p)) p := by
  rcases p with (p | i | i) | p
  · exact p.1.elim0
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
  · exact p.elim0

/-- The two top ends of an arc of `W(b)` lie on one circle. -/
theorem related_top (a b : Matching n) (i : Fin (2 * n)) :
    circleSetoid (vertical n) (closing (vertical n) (noState n) a b) (top (b.partner i)) (top i) :=
  Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl))

/-- **The intersection `S_a ∩ S_b` is a power of the space with one factor for each circle of
`W(b) a`.** -/
def interHomeomorph [TopologicalSpace X] (a b : Matching n) :
    ↥(matchingDiagonal X a ∩ matchingDiagonal X b) ≃ₜ
      (Circle (vertical n) (noState n) a b → X) where
  toFun x := Quotient.lift (fun p => x.1 (place p)) fun _ _ h => apply_place_eq x.2.1 x.2.2 h
  invFun g := ⟨fun i => g (Quotient.mk _ (foot i)),
    fun i => congrArg g (Quotient.sound (Relation.EqvGen.symm _ _
      (Relation.EqvGen.rel _ _ (Or.inr rfl)))),
    fun i => congrArg g (Quotient.sound (Setoid.trans' _ (related_foot a b (top (b.partner i)))
      (Setoid.trans' _ (related_top a b i) (Setoid.symm' _ (related_foot a b (top i))))))⟩
  left_inv x := rfl
  right_inv g := by
    funext c
    induction c using Quotient.inductionOn with
    | h p => exact congrArg g (Quotient.sound (related_foot a b p))
  continuous_toFun := continuous_pi fun c => by
    induction c using Quotient.inductionOn with
    | h p => exact (continuous_apply (place p)).comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun i => continuous_apply _) _

/-- **The diagonal `S_a` is a product of `n` copies of the space**, one for each arc. -/
theorem nonempty_homeomorph [TopologicalSpace X] (a : Matching n) :
    Nonempty (matchingDiagonal X a ≃ₜ (Fin n → X)) := by
  have e : Circle (vertical n) (noState n) a a ≃ Fin n :=
    Fintype.equivFinOfCardEq (ClosureSanity.card_circle_self n a)
  exact ⟨(Homeomorph.setCongr (Set.inter_self _).symm).trans
    ((interHomeomorph a a).trans (Homeomorph.piCongrLeft (Y := fun _ => X) e))⟩

/-- For the two matchings of four points the diagonals are two copies of `X × X` in `X⁴`. -/
theorem mem_matchingDiagonal_two (x : Fin 4 → X) :
    (x ∈ matchingDiagonal X ClosureSanity.sideMatching ↔ x 0 = x 1 ∧ x 2 = x 3) ∧
      (x ∈ matchingDiagonal X ClosureSanity.nestMatching ↔ x 0 = x 3 ∧ x 1 = x 2) := by
  constructor
  · constructor
    · intro h
      exact ⟨(h 0).symm, (h 2).symm⟩
    · rintro ⟨h, h'⟩ i
      fin_cases i
      exacts [h.symm, h, h'.symm, h']
  · constructor
    · intro h
      exact ⟨(h 0).symm, (h 1).symm⟩
    · rintro ⟨h, h'⟩ i
      fin_cases i
      exacts [h.symm, h'.symm, h', h]

/-- The only matchings of four points are the one with two arcs side by side and the one with two
nested arcs. -/
theorem eq_side_or_nest (a : Matching 2) :
    a = ClosureSanity.sideMatching ∨ a = ClosureSanity.nestMatching := by
  revert a
  decide +kernel

/-- **The space `S̃` for four points**: two copies of the product of two spheres. -/
theorem mem_sphereDiagonals_two (x : Fin 4 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    x ∈ sphereDiagonals 2 ↔ x 0 = x 1 ∧ x 2 = x 3 ∨ x 0 = x 3 ∧ x 1 = x 2 := by
  rw [← (mem_matchingDiagonal_two x).1, ← (mem_matchingDiagonal_two x).2]
  simp only [sphereDiagonals, matchingDiagonals, Set.mem_iUnion, Set.mem_univ, exists_const]
  constructor
  · rintro ⟨a, ha⟩
    rcases eq_side_or_nest a with rfl | rfl
    exacts [Or.inl ha, Or.inr ha]
  · rintro (h | h)
    exacts [⟨_, h⟩, ⟨_, h⟩]

/-- The two copies are glued along their diagonals: they meet in the constant sequences. -/
theorem mem_inter_two (x : Fin 4 → X) :
    x ∈ matchingDiagonal X ClosureSanity.sideMatching ∩
        matchingDiagonal X ClosureSanity.nestMatching ↔ ∀ i, x i = x 0 := by
  rw [Set.mem_inter_iff, (mem_matchingDiagonal_two x).1, (mem_matchingDiagonal_two x).2]
  constructor
  · rintro ⟨⟨h, h'⟩, h'', -⟩ i
    fin_cases i
    exacts [rfl, h.symm, h'.trans h''.symm, h''.symm]
  · intro h
    exact ⟨⟨(h 1).symm, (h 2).trans (h 3).symm⟩, (h 3).symm, (h 1).trans (h 2).symm⟩

/-- A sequence that agrees at the first and third place and at the second and fourth one, with
different values, is not in `S̃`: these arcs would cross. -/
theorem not_mem_sphereDiagonals_two {p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : p ≠ q) : ![p, q, p, q] ∉ sphereDiagonals 2 := by
  rw [mem_sphereDiagonals_two]
  rintro (⟨h', -⟩ | ⟨h', -⟩)
  exacts [h h', h h']

/-- For two points `S̃` is the diagonal, a two-sphere, and without points it is a point. -/
theorem sphereDiagonals_one_zero :
    sphereDiagonals 1 = {x : Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | x 0 = x 1} ∧
      sphereDiagonals 0 = Set.univ := by
  constructor
  · ext x
    simp only [sphereDiagonals, matchingDiagonals, Set.mem_iUnion, Set.mem_univ, exists_const,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, ha⟩
      have h0 := ha 0
      have h : a.partner 0 = 1 := Fin.eq_one_of_ne_zero _ (a.partner_ne 0)
      rw [h] at h0
      exact h0.symm
    · intro h
      refine ⟨ClosureSanity.cupMatching, fun i => ?_⟩
      fin_cases i
      exacts [h.symm, h]
  · refine Set.eq_univ_of_forall fun x => Set.mem_biUnion (Set.mem_univ ?_) fun i => ?_
    · exact (Fintype.card_pos_iff.1 (by
        rw [ClosureSanity.card_matching_values.1]; exact one_pos)).some
    · exact absurd i.2 (by simp)

/-- `S̃` is compact. -/
theorem isCompact_sphereDiagonals (n : ℕ) : IsCompact (sphereDiagonals n) := by
  refine IsClosed.isCompact ?_
  have hfin : (Set.univ : Set (Matching n)).Finite := Set.finite_univ
  refine hfin.isClosed_biUnion fun a _ => ?_
  simp only [matchingDiagonal, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_eq (continuous_apply _) (continuous_apply _)

/-- The union over a set of matchings grows with the set, is empty for the empty set and is one
diagonal for one matching. -/
theorem matchingDiagonals_properties (X : Type*) :
    (∀ B B' : Set (Matching n), B ⊆ B' → matchingDiagonals X B ⊆ matchingDiagonals X B') ∧
      matchingDiagonals X (∅ : Set (Matching n)) = ∅ ∧
      ∀ a : Matching n, matchingDiagonals X {a} = matchingDiagonal X a :=
  ⟨fun _ _ h => Set.biUnion_subset_biUnion_left h, by simp [matchingDiagonals],
    fun a => by simp [matchingDiagonals]⟩

/-- The antipode at every second place. -/
def alternate [InvolutiveNeg X] (x : Fin (2 * n) → X) : Fin (2 * n) → X :=
  fun i => if Even (i : ℕ) then x i else -x i

/-- **The antipode at every second place exchanges diagonal and antidiagonal.** -/
theorem alternate_mem_iff [InvolutiveNeg X] (a : Matching n) (x : Fin (2 * n) → X) :
    alternate x ∈ matchingDiagonal X a ↔ x ∈ matchingAntidiagonal X a := by
  refine forall_congr' fun i => ?_
  have h := even_partner_iff a i
  by_cases hi : Even (i : ℕ)
  · simp only [alternate, if_pos hi, if_neg (h.not.2 (not_not.2 hi))]
    exact neg_eq_iff_eq_neg
  · simp only [alternate, if_neg hi, if_pos (h.2 hi)]

/-- The antipode at every second place carries the union of the antidiagonals to `S̃`. -/
theorem alternate_mem_sphereDiagonals_iff
    (x : Fin (2 * n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    alternate x ∈ sphereDiagonals n ↔ x ∈ sphereAntidiagonals n := by
  simp only [sphereDiagonals, matchingDiagonals, sphereAntidiagonals, Set.mem_iUnion, Set.mem_univ,
    exists_const, alternate_mem_iff]

/-- For four points the antidiagonals consist of the sequences `(z, -z, w, -w)` and
`(z, -w, w, -z)`. -/
theorem mem_sphereAntidiagonals_two (x : Fin 4 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    x ∈ sphereAntidiagonals 2 ↔ ∃ z w, x = ![z, -z, w, -w] ∨ x = ![z, -w, w, -z] := by
  have h : alternate (n := 2) x = ![x 0, -x 1, x 2, -x 3] := by
    funext i
    fin_cases i <;> simp [alternate, Nat.even_iff]
  rw [← alternate_mem_sphereDiagonals_iff, mem_sphereDiagonals_two, h]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨x 0, x 2, Or.inl (funext fun i => ?_)⟩
      have h1' : x 0 = -x 1 := h1
      have h2' : x 2 = -x 3 := h2
      fin_cases i <;> simp [h1', h2']
    · refine ⟨x 0, x 2, Or.inr (funext fun i => ?_)⟩
      have h1' : x 0 = -x 3 := h1
      have h2' : -x 1 = x 2 := h2
      fin_cases i <;> simp [h1', ← h2']
  · rintro ⟨z, w, rfl | rfl⟩
    · exact Or.inl ⟨by simp, by simp⟩
    · exact Or.inr ⟨by simp, by simp⟩

/-- **The coordinates of odd number are free** on an antidiagonal, and determine the others. These
are the even places, which are numbered from `0`. So an orientation of the space gives one of the
antidiagonal. -/
def oddHomeomorph [TopologicalSpace X] [InvolutiveNeg X] [ContinuousNeg X] (a : Matching n) :
    matchingAntidiagonal X a ≃ₜ ({i : Fin (2 * n) // Even (i : ℕ)} → X) where
  toFun x i := x.1 i
  invFun y :=
    ⟨fun i => if h : Even (i : ℕ) then y ⟨i, h⟩
      else -y ⟨a.partner i, (even_partner_iff a i).2 h⟩, fun i => by
        beta_reduce
        by_cases h : Even (i : ℕ)
        · rw [dif_pos h, dif_neg ((even_partner_iff a i).not.2 (not_not.2 h))]
          simp only [a.partner_partner]
        · rw [dif_neg h, dif_pos ((even_partner_iff a i).2 h), neg_neg]⟩
  left_inv x := Subtype.ext <| funext fun i => by
    by_cases h : Even (i : ℕ)
    · exact dif_pos h
    · exact (dif_neg h).trans (neg_eq_iff_eq_neg.2 (x.2 i))
  right_inv y := funext fun i => dif_pos i.2
  continuous_toFun := continuous_pi fun i => (continuous_apply _).comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun i => by
    by_cases h : Even (i : ℕ)
    · simp only [dif_pos h]
      exact continuous_apply _
    · simp only [dif_neg h]
      exact (continuous_apply _).neg) _

/-- The sequences `(z, -z, z, -z, …)` lie in all antidiagonals. -/
theorem small_mem_matchingAntidiagonal [InvolutiveNeg X] (a : Matching n) (z : X) :
    (fun i : Fin (2 * n) => if Even (i : ℕ) then z else -z) ∈ matchingAntidiagonal X a :=
  (alternate_mem_iff a _).1 fun i => by
    have h : ∀ j : Fin (2 * n),
        alternate (fun i : Fin (2 * n) => if Even (i : ℕ) then z else -z) j = z := by
      intro j
      by_cases hj : Even (j : ℕ) <;> simp [alternate, hj]
    rw [h, h]

end Published3.MatchingDiagonalSanity

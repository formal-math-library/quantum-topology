import Canon.Other.Proofs.Lemmas.Topology.FacetComplex.Moves

/-!
# Lists of starrings at rational points

A list of starrings at points with given rational barycentric coordinates gives one homeomorphism,
which keeps every affine function whose values at the new vertices are the interpolated ones.
-/

noncomputable section

open Set Finset

namespace Canon.FacetComplex

variable {N w : ℕ} {L L' : List ℕ}

/-- The vertices of a list of weighted vertices. -/
def supportList (sc : List (ℕ × ℚ)) : List ℕ := sc.map Prod.fst

/-- The proportions given by a list of weighted vertices. -/
def proportions (sc : List (ℕ × ℚ)) (i : ℕ) : ℝ :=
  (sc.map fun e => if e.1 = i then (e.2 : ℝ) else 0).sum

/-- Starring at the weighted vertices `sc` is allowed. -/
def canStarAt (N w : ℕ) (sc : List (ℕ × ℚ)) (L : List ℕ) : Bool :=
  canStar N w (supportList sc) L && sc.all (fun e => decide (0 < e.2)) &&
    decide ((sc.map Prod.snd).sum = 1)

/-- The list after starrings at rational points, if they are allowed. -/
def applyStars (N : ℕ) : List (ℕ × List (ℕ × ℚ)) → List ℕ → Option (List ℕ)
  | [], L => some L
  | (w, sc) :: ops, L =>
    if canStarAt N w sc L then applyStars N ops (star w (supportList sc) L) else none

/-- The value at each new vertex is the interpolated one. -/
def Interpolates (ops : List (ℕ × List (ℕ × ℚ))) (p : ℕ → ℝ) : Prop :=
  ∀ o ∈ ops, p o.1 = (o.2.map fun e => (e.2 : ℝ) * p e.1).sum

/-- A vertex not in the list has proportion zero. -/
theorem proportions_eq_zero {sc : List (ℕ × ℚ)} {i : ℕ} (h : i ∉ supportList sc) :
    proportions sc i = 0 := by
  induction sc with
  | nil => rfl
  | cons e sc ih =>
    simp only [supportList, List.map_cons, List.mem_cons, not_or] at h
    simp only [proportions, List.map_cons, List.sum_cons, if_neg (Ne.symm h.1), zero_add]
    exact ih h.2

/-- The proportions are positive on the list. -/
theorem proportions_pos {sc : List (ℕ × ℚ)} (hpos : ∀ e ∈ sc, 0 < e.2) {i : ℕ}
    (hi : i ∈ supportList sc) : 0 < proportions sc i := by
  induction sc with
  | nil => simp [supportList] at hi
  | cons e sc ih =>
    have he : (0 : ℝ) < e.2 := by exact_mod_cast hpos e List.mem_cons_self
    have hnn : 0 ≤ proportions sc i := by
      by_cases h : i ∈ supportList sc
      · exact (ih (fun e he => hpos e (List.mem_cons_of_mem _ he)) h).le
      · exact (proportions_eq_zero h).ge
    change 0 < (if e.1 = i then (e.2 : ℝ) else 0) + proportions sc i
    split_ifs with h
    · linarith
    · simp only [supportList, List.map_cons, List.mem_cons] at hi
      rw [zero_add]
      exact ih (fun e he => hpos e (List.mem_cons_of_mem _ he)) (hi.resolve_left (Ne.symm h))

/-- The pairing with the proportions is the weighted sum over the list. -/
theorem pairing_proportions (p : ℕ → ℝ) {sc : List (ℕ × ℚ)} (h : ∀ e ∈ sc, e.1 < N) :
    pairing N p (proportions sc) = (sc.map fun e => (e.2 : ℝ) * p e.1).sum := by
  induction sc with
  | nil => simp [pairing, proportions]
  | cons e sc ih =>
    have := ih fun e he => h e (List.mem_cons_of_mem _ he)
    simp only [pairing, proportions, List.map_cons, List.sum_cons, mul_add, sum_add_distrib,
      mul_ite, mul_zero, sum_ite_eq, Finset.mem_range, h e List.mem_cons_self, if_true] at this ⊢
    rw [this, mul_comm]

/-- An allowed starring at a rational point is a starring. -/
theorem isStarring_of_canStarAt {sc : List (ℕ × ℚ)} (h : canStarAt N w sc L = true) :
    IsStarring N w (supportList sc) (proportions sc) L := by
  simp only [canStarAt, Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hb := isStarring_of_canStar h1
  refine ⟨hb.lt, hb.lt_of_mem, hb.not_mem, hb.ne_nil, hb.fresh,
    fun _ hi => proportions_pos h2 hi, fun _ hi => proportions_eq_zero hi, ?_⟩
  have := pairing_proportions (N := N) (fun _ => (1 : ℝ)) (sc := sc)
    fun e he => hb.lt_of_mem e.1 (List.mem_map.2 ⟨e, he, rfl⟩)
  simp only [pairing, one_mul, mul_one] at this
  rw [this, show (sc.map fun e => (e.2 : ℝ)) = (sc.map Prod.snd).map (Rat.castHom ℝ) by simp,
    ← map_list_sum, h3, map_one]

/-- Starrings at rational points give one homeomorphism keeping every interpolated pairing. -/
theorem exists_homeomorph_of_applyStars {ops : List (ℕ × List (ℕ × ℚ))}
    (h : applyStars N ops L = some L') :
    ∃ e : realization N L' ≃ₜ realization N L, ∀ p : ℕ → ℝ, Interpolates ops p →
      ∀ x, pairing N p (e x : ℕ → ℝ) = pairing N p (x : ℕ → ℝ) := by
  induction ops generalizing L with
  | nil =>
    simp only [applyStars, Option.some.injEq] at h
    subst h
    exact ⟨Homeomorph.refl _, fun _ _ _ => rfl⟩
  | cons o ops ih =>
    obtain ⟨w, sc⟩ := o
    simp only [applyStars] at h
    split_ifs at h with hc
    have hs := isStarring_of_canStarAt hc
    obtain ⟨e, he⟩ := ih h
    refine ⟨e.trans (starHomeo hs), fun p hp x => ?_⟩
    have hw : p w = pairing N p (proportions sc) := by
      rw [pairing_proportions p fun e he => hs.lt_of_mem e.1 (List.mem_map.2 ⟨e, he, rfl⟩)]
      exact hp (w, sc) List.mem_cons_self
    rw [Homeomorph.trans_apply, coe_starHomeo, pairing_starMap hs hw,
      he p fun o ho => hp o (List.mem_cons_of_mem _ ho)]

end Canon.FacetComplex

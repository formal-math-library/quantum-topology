import Canon.Other.Proofs.Lemmas.Topology.FacetComplex.Stellar

/-!
# Checked lists of stellar moves

A move stars a face at its barycentre or undoes such a starring. When a list of moves leads by
computation from one pair of complexes to another, the realised pairs are homeomorphic.
-/

noncomputable section

open Set Finset

namespace Canon.FacetComplex

variable {N w : ℕ} {σ L L' K K' : List ℕ}

/-! ### Pairs -/

/-- The realised pairs `(L, K)` and `(L', K')` are homeomorphic. -/
def IsPairHomeomorphic (N : ℕ) (L K L' K' : List ℕ) : Prop :=
  ∃ h : realization N L ≃ₜ realization N L',
    ∀ x, (h x : ℕ → ℝ) ∈ realization N K' ↔ (x : ℕ → ℝ) ∈ realization N K

/-- A pair is homeomorphic to itself. -/
theorem IsPairHomeomorphic.refl (N : ℕ) (L K : List ℕ) : IsPairHomeomorphic N L K L K :=
  ⟨Homeomorph.refl _, fun _ => Iff.rfl⟩

/-- Homeomorphy of pairs is symmetric. -/
theorem IsPairHomeomorphic.symm (h : IsPairHomeomorphic N L K L' K') :
    IsPairHomeomorphic N L' K' L K :=
  let ⟨e, he⟩ := h
  ⟨e.symm, fun x => by simpa using (he (e.symm x)).symm⟩

/-- Homeomorphy of pairs is transitive. -/
theorem IsPairHomeomorphic.trans {L'' K'' : List ℕ} (h : IsPairHomeomorphic N L K L' K')
    (h' : IsPairHomeomorphic N L' K' L'' K'') : IsPairHomeomorphic N L K L'' K'' :=
  let ⟨e, he⟩ := h
  let ⟨e', he'⟩ := h'
  ⟨e.trans e', fun x => (he' (e x)).trans (he x)⟩

/-- Lists with the same members give the same pairs. -/
theorem isPairHomeomorphic_of_mem (hL : ∀ t, t ∈ L ↔ t ∈ L') (hK : ∀ t, t ∈ K ↔ t ∈ K') :
    IsPairHomeomorphic N L K L' K' :=
  ⟨Homeomorph.setCongr (realization_congr hL), fun x => by
    rw [← realization_congr (N := N) hK]; rfl⟩

/-- Removing the second member of a pair, the complements are homeomorphic. -/
theorem IsPairHomeomorphic.nonempty_homeomorph_diff (h : IsPairHomeomorphic N L K L' K') :
    Nonempty ((realization N L \ realization N K : Set (ℕ → ℝ)) ≃ₜ
      (realization N L' \ realization N K' : Set (ℕ → ℝ))) := by
  obtain ⟨e, he⟩ := h
  refine ⟨{
    toFun := fun x => ⟨e ⟨x.1, x.2.1⟩, (e ⟨x.1, x.2.1⟩).2, fun hx => x.2.2 ((he ⟨x.1, x.2.1⟩).1 hx)⟩
    invFun := fun y => ⟨e.symm ⟨y.1, y.2.1⟩, (e.symm ⟨y.1, y.2.1⟩).2, fun hy => y.2.2 <| by
      simpa using (he (e.symm ⟨y.1, y.2.1⟩)).2 hy⟩
    left_inv := fun x => Subtype.ext (congrArg Subtype.val (e.symm_apply_apply ⟨x.1, x.2.1⟩) :)
    right_inv := fun y => Subtype.ext (congrArg Subtype.val (e.apply_symm_apply ⟨y.1, y.2.1⟩) :)
    continuous_toFun := ?_
    continuous_invFun := ?_ }⟩
  · exact ((continuous_subtype_val.comp e.continuous).comp
      (continuous_subtype_val.subtype_mk fun x => x.2.1)).subtype_mk _
  · exact ((continuous_subtype_val.comp e.symm.continuous).comp
      (continuous_subtype_val.subtype_mk fun y => y.2.1)).subtype_mk _

/-! ### Moves -/

/-- A move: star the face with the given vertices at the new vertex `w`, or undo this. -/
inductive Move
  /-- Star a face. -/
  | up (w : ℕ) (σ : List ℕ)
  /-- Undo the starring of a face. -/
  | down (w : ℕ) (σ : List ℕ)

/-- Starring `σ` at `w` is allowed on a list. -/
def canStar (N w : ℕ) (σ L : List ℕ) : Bool :=
  decide (w < N) && σ.all (fun i => decide (i < N) && i != w) && decide σ.Nodup && !σ.isEmpty &&
    L.all fun t => !t.testBit w

/-- The facets at `w` before it was created on the face `σ`. -/
def collapsed (w : ℕ) (σ L : List ℕ) : List ℕ :=
  ((L.filter (·.testBit w)).map fun t => (t ^^^ 2 ^ w) ||| maskOf σ).dedup

/-- The list before the vertex `w` was created on the face `σ`, with a check. -/
def unstar (N w : ℕ) (σ L : List ℕ) : Option (List ℕ) :=
  let old := collapsed w σ L
  let rest := L.filter fun t => !t.testBit w
  let new := star w σ old
  let near := L.filter (·.testBit w)
  if canStar N w σ (old ++ rest) && (rest.all fun t => maskOf σ &&& t != maskOf σ) &&
      (near.all (new.contains ·)) && (new.all (near.contains ·)) then some (old ++ rest)
  else none

/-- The list after a move, if the move is allowed. -/
def Move.apply (N : ℕ) : Move → List ℕ → Option (List ℕ)
  | .up w σ, L => if canStar N w σ L then some (star w σ L) else none
  | .down w σ, L => unstar N w σ L

/-- The pair after a list of moves, if they are allowed. -/
def applyMoves (N : ℕ) : List Move → List ℕ × List ℕ → Option (List ℕ × List ℕ)
  | [], p => some p
  | m :: ms, p =>
    match m.apply N p.1, m.apply N p.2 with
    | some L, some K => applyMoves N ms (L, K)
    | _, _ => none

/-- The proportions of a barycentre. -/
def barycentre (σ : List ℕ) (i : ℕ) : ℝ := if i ∈ σ then ((σ.length : ℝ))⁻¹ else 0

/-- An allowed starring is a starring at the barycentre. -/
theorem isStarring_of_canStar (h : canStar N w σ L = true) :
    IsStarring N w σ (barycentre σ) L := by
  simp only [canStar, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true, bne_iff_ne,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨⟨hw, hσ⟩, hnd⟩, hne⟩, hf⟩ := h
  have hlen : (σ.length : ℝ) ≠ 0 := by simpa using hne
  refine ⟨hw, fun i hi => (hσ i hi).1, fun hm => (hσ w hm).2 rfl, hne, hf, fun i hi => ?_,
    fun i hi => if_neg hi, ?_⟩
  · rw [barycentre, if_pos hi]
    exact inv_pos.2 (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hlen))
  · simp only [barycentre, sum_ite_mem, ← List.mem_toFinset]
    rw [Finset.inter_eq_right.2 fun i hi => Finset.mem_range.2 (hσ i (List.mem_toFinset.1 hi)).1,
      sum_const, List.toFinset_card_of_nodup hnd, nsmul_eq_mul, mul_inv_cancel₀ hlen]

/-- An allowed starring gives homeomorphic pairs. -/
theorem isPairHomeomorphic_star (hL : canStar N w σ L = true) (hK : canStar N w σ K = true) :
    IsPairHomeomorphic N (star w σ L) (star w σ K) L K :=
  ⟨starHomeo (isStarring_of_canStar hL),
    starHomeo_mem_iff (isStarring_of_canStar hL) (isStarring_of_canStar hK)⟩

/-- A checked removal undoes a starring. -/
theorem unstar_spec (h : unstar N w σ L = some L') :
    canStar N w σ L' = true ∧ ∀ t, t ∈ star w σ L' ↔ t ∈ L := by
  unfold unstar at h
  simp only [] at h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  subst h
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, List.contains_iff_mem] at hc
  obtain ⟨⟨⟨hs, hrest⟩, hnear⟩, hnew⟩ := hc
  refine ⟨hs, fun t => ?_⟩
  set rest := L.filter fun t => !t.testBit w with hrest'
  have hr : star w σ rest = rest := by
    rw [star]
    conv_rhs => rw [← List.flatMap_singleton' rest]
    rw [List.flatMap_congr]
    intro u hu
    rw [starFacet, if_neg]
    simpa [beq_iff_eq] using hrest u hu
  rw [star, List.flatMap_append, ← star, ← star, hr, List.mem_append]
  constructor
  · rintro (ht | ht)
    · exact (List.mem_filter.1 (hnew t ht)).1
    · exact (List.mem_filter.1 ht).1
  · intro ht
    cases hb : t.testBit w
    · exact Or.inr (List.mem_filter.2 ⟨ht, by simp [hb]⟩)
    · exact Or.inl (hnear t (List.mem_filter.2 ⟨ht, hb⟩))

/-- An allowed move gives homeomorphic pairs. -/
theorem Move.isPairHomeomorphic {m : Move} (hL : m.apply N L = some L')
    (hK : m.apply N K = some K') : IsPairHomeomorphic N L' K' L K := by
  cases m with
  | up w σ =>
    simp only [Move.apply, Option.ite_none_right_eq_some, Option.some.injEq] at hL hK
    obtain ⟨h1, rfl⟩ := hL
    obtain ⟨h2, rfl⟩ := hK
    exact isPairHomeomorphic_star h1 h2
  | down w σ =>
    obtain ⟨h1, e1⟩ := unstar_spec hL
    obtain ⟨h2, e2⟩ := unstar_spec hK
    exact (isPairHomeomorphic_star h1 h2).symm.trans (isPairHomeomorphic_of_mem e1 e2)

/-- A computed list of moves gives homeomorphic pairs. -/
theorem isPairHomeomorphic_of_applyMoves {ms : List Move}
    (h : applyMoves N ms (L, K) = some (L', K')) : IsPairHomeomorphic N L' K' L K := by
  induction ms generalizing L K with
  | nil =>
    simp only [applyMoves, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .refl N L K
  | cons m ms ih =>
    rw [applyMoves] at h
    split at h
    · next L₁ K₁ h1 h2 => exact (ih h).trans (m.isPairHomeomorphic h1 h2)
    · exact absurd h (by simp)

end Canon.FacetComplex

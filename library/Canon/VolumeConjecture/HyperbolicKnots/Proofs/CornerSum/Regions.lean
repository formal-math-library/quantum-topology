/-
The corner sum of a diagram as a sum over the colours of its regions.
-/
import Canon.Lemmas.Diagram.GroupPotential
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.CornerSum.Crossing
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The regions of a diagram and the corner sum

A state of the corner sum for the integer `n` and an arc puts a number at each of the four corners
of every crossing: at every crossing and in every region the numbers have the sum `n - 1`, but in
the two regions beside the arc they vanish.  The conditions in the regions come from a sum over the
characters of `ZMod n` for all other regions.  The two numbers of regions and crossings differ by
two, so that a sum which is right modulo `n` in every region is right.

## Main definitions

* `KashaevVolumeConjecture.CornerSum.Region`: the regions of a diagram.
* `KashaevVolumeConjecture.CornerSum.cornerStates`: the states of the corner sum.

## Main results

* `KashaevVolumeConjecture.CornerSum.exists_potential`: a function on the darts without sources is a
  gradient.
* `KashaevVolumeConjecture.CornerSum.sum_crossingSum`: the sum over the colours of the regions.
-/

noncomputable section

open Finset Diagram Diagram.PD Equiv.Perm

namespace KashaevVolumeConjecture.CornerSum

variable {D : PD}

/-- The regions of a diagram. -/
def Region (D : PD) : Type := Quotient (SameCycle.setoid D.nextCorner)

noncomputable instance : Fintype (Region D) :=
  have : Finite (Region D) := inferInstanceAs (Finite (Quotient _))
  Fintype.ofFinite _

noncomputable instance : DecidableEq (Region D) := Classical.decEq _

/-- The region of a corner. -/
def region (d : D.Dart) : Region D := Quotient.mk _ d

/-- Two corners are in the same region if one comes from the other along the boundary. -/
theorem region_eq_iff {d e : D.Dart} : region d = region e ↔ D.nextCorner.SameCycle d e :=
  Quotient.eq

theorem region_nextCorner (d : D.Dart) : region (D.nextCorner d) = region d :=
  (region_eq_iff.2 ⟨1, rfl⟩).symm

/-- The region on the other side of a dart. -/
theorem region_edge (d : D.Dart) : region (D.edge d) = region (D.rot d) := by
  refine region_eq_iff.2 ⟨1, ?_⟩
  rw [zpow_one]
  exact congrArg D.rot (D.edge_edge d)

/-- A function on the darts without sources is a gradient on the regions. -/
theorem exists_potential (hc : D.IsConnected) {G : Type*} [AddCommGroup G] (M : D.Dart → G)
    (hedge : ∀ d, M (D.edge d) = -M d) (hcross : ∀ c, ∑ i : ZMod 4, M (c, i) = 0) (d₀ : D.Dart) :
    ∃ Y : Region D → G, Y (region d₀) = 0 ∧ ∀ d, Y (region d) = M d + Y (region (D.rot d)) := by
  obtain ⟨Y, h0, hnext, hY⟩ := exists_groupPotential hc (fun d => Multiplicative.ofAdd (M d))
    (fun d => by rw [hedge, ofAdd_neg]) (fun ⟨c, i⟩ => by
      have h := hcross c
      rw [sum_zmod_four _ i] at h
      simp only [← ofAdd_add, rot, add_assoc, one_add_one_eq_two, two_add_one_eq_three] at h ⊢
      rw [h, ofAdd_zero]) d₀
  have h : ∀ {d e : D.Dart}, D.nextCorner.SameCycle d e → Y d = Y e := fun h => by
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', mul_apply, hnext]; exact ih ⟨k, by simp⟩
  exact ⟨fun r => r.lift (fun d => (Y d).toAdd) fun d e h' => congrArg _ (h h'), h0, hY⟩

/-- A potential is determined by its gradient and one value. -/
theorem potential_unique (hc : D.IsConnected) {G : Type*} [AddCommGroup G] {Y Y' : Region D → G}
    {d₀ : D.Dart} (h0 : Y (region d₀) = Y' (region d₀))
    (h : ∀ d, Y (region d) - Y (region (D.rot d)) = Y' (region d) - Y' (region (D.rot d))) :
    Y = Y' := by
  funext r
  induction reflTransGen_regions hc d₀ r with
  | refl => exact h0
  | tail _ hab ih =>
    obtain ⟨x, -, rfl, rfl⟩ := hab
    have h1 := h x
    rw [← region_edge] at h1
    change Y (region (D.edge x)) = Y' (region (D.edge x)) at ih
    rwa [ih, sub_left_inj] at h1

/-- A connected diagram has two more regions than crossings. -/
theorem card_region (hc : D.IsConnected) (v : D.Dart) :
    Fintype.card (Region D) = D.numCrossings + 2 := by
  have h1 : D.numFaces = Nat.card (Region D) := numCycles_eq_natCard_sameCycle D.nextCorner
  have h2 := D.isConnected_iff_numPieces_add_loops.1 hc
  have h3 := D.numPieces_pos_iff.2 v.1.pos
  have h4 := D.numFaces_eq
  rw [Nat.card_eq_fintype_card] at h1
  omega

/-- The states of the corner sum for the integer `n` and the arc of `v`. -/
def cornerStates (D : PD) (n : ℕ) (v : D.Dart) : Finset (D.Dart → ℕ) :=
  (Fintype.piFinset fun _ => range n).filter fun l =>
    (∀ c, ∑ i : ZMod 4, l (c, i) + 1 = n) ∧
      ∀ d, if D.nextCorner.SameCycle v d ∨ D.nextCorner.SameCycle (D.edge v) d then l d = 0
        else ∑ e with D.nextCorner.SameCycle d e, l e + 1 = n

/-- The sum of the numbers at the corners of a region. -/
def regionSum (l : D.Dart → ℕ) (r : Region D) : ℕ := ∑ d with region d = r, l d

/-- The conditions on the states, by regions. -/
theorem mem_cornerStates {N : ℕ} {v : D.Dart} {l : D.Dart → ℕ} : l ∈ cornerStates D (N + 1) v ↔
    (∀ c, ∑ i : ZMod 4, l (c, i) = N) ∧ ∀ r, regionSum l r =
      if r = region v ∨ r = region (D.edge v) then 0 else N := by
  have h1 : ∀ d, ∑ e with D.nextCorner.SameCycle d e, l e = regionSum l (region d) := fun d =>
    sum_congr (filter_congr fun e _ => by rw [region_eq_iff, sameCycle_comm]) fun _ _ => rfl
  simp only [cornerStates, mem_filter, Fintype.mem_piFinset, mem_range, add_left_inj, h1]
  simp only [← region_eq_iff]
  constructor
  · rintro ⟨-, hc, hr⟩
    refine ⟨hc, fun r => ?_⟩
    obtain ⟨d, rfl⟩ : ∃ d, region d = r := Quotient.exists_rep r
    split_ifs with h
    · refine sum_eq_zero fun e he => ?_
      have he : region e = region d := (mem_filter.1 he).2
      have := hr e
      rwa [he, if_pos (h.imp Eq.symm Eq.symm)] at this
    · have := hr d
      rwa [if_neg fun h' => h (h'.imp Eq.symm Eq.symm)] at this
  · rintro ⟨hc, hr⟩
    refine ⟨fun d => ?_, hc, fun d => ?_⟩
    · have h2 := single_le_sum (f := fun i : ZMod 4 => l (d.1, i)) (fun _ _ => Nat.zero_le _)
        (mem_univ d.2)
      exact Nat.lt_succ_of_le (h2.trans (hc d.1).le)
    · have h2 := hr (region d)
      split_ifs with h
      · rw [if_pos (h.imp Eq.symm Eq.symm)] at h2
        exact sum_eq_zero_iff.1 h2 d (by simp)
      · rwa [if_neg fun h' => h (h'.imp Eq.symm Eq.symm)] at h2

/-- Numbers with the right residues on the regions have the right sums. -/
theorem mem_cornerStates_of_dvd (hc : D.IsConnected) {v : D.Dart}
    (hv : region v ≠ region (D.edge v)) {N : ℕ} {l : D.Dart → ℕ}
    (hl : ∀ c, ∑ i : ZMod 4, l (c, i) = N)
    (h : ∀ r, r ≠ region v → r ≠ region (D.edge v) → ((N + 1 : ℕ) : ℤ) ∣ regionSum l r - N) :
    l ∈ cornerStates D (N + 1) v := by
  refine mem_cornerStates.2 ⟨hl, ?_⟩
  have h1 : ∀ r, r ∈ ({region v, region (D.edge v)} : Finset (Region D))ᶜ → N ≤ regionSum l r := by
    intro r hr
    simp only [mem_compl, mem_insert, mem_singleton, not_or] at hr
    obtain ⟨k, hk⟩ := h r hr.1 hr.2
    by_contra hN
    have h2 : (regionSum l r : ℤ) < N := by exact_mod_cast not_le.1 hN
    have h3 : k < 0 := by
      by_contra hk'
      push_cast at hk
      nlinarith
    push_cast at hk
    nlinarith [Int.natCast_nonneg (regionSum l r), Int.natCast_nonneg N]
  have h2 : ∑ r, regionSum l r = D.numCrossings * N := by
    simp only [regionSum]
    rw [sum_fiberwise, Fintype.sum_prod_type, sum_congr rfl fun c _ => hl c, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul]
  have h3 : (({region v, region (D.edge v)} : Finset (Region D))ᶜ).card = D.numCrossings := by
    rw [card_compl, card_region hc v, card_pair hv, Nat.add_sub_cancel]
  have h4 : _ ≤ ∑ r ∈ ({region v, region (D.edge v)} : Finset (Region D))ᶜ, regionSum l r :=
    card_nsmul_le_sum _ _ _ h1
  rw [← sum_compl_add_sum {region v, region (D.edge v)}, sum_pair hv] at h2
  rw [h3, smul_eq_mul] at h4
  have h5 := (sum_eq_sum_iff_of_le h1).1 (by rw [sum_const, h3, smul_eq_mul]; omega)
  intro r
  split_ifs with hr
  · rcases hr with rfl | rfl <;> omega
  · exact (h5 r (by simpa using hr)).symm

/-- **Summing over the characters** of all regions but the two beside an arc selects the states of
the corner sum. -/
theorem sum_characters (hc : D.IsConnected) {v : D.Dart} (hv : region v ≠ region (D.edge v)) {N : ℕ}
    (b : Region D → ℂ) {l : D.Dart → ℕ} (hl : ∀ c, ∑ i : ZMod 4, l (c, i) = N) :
    ∑ X ∈ Fintype.piFinset fun r : Region D =>
        if r = region v ∨ r = region (D.edge v) then {0} else (univ : Finset (ZMod (N + 1))),
      ∏ r, (b r * ZMod.stdAddChar (X r)) ^ ((regionSum l r : ℤ) - N) =
    if l ∈ cornerStates D (N + 1) v then
      ((N + 1 : ℕ) : ℂ) ^ D.numCrossings * (b (region v) * b (region (D.edge v))) ^ (-N : ℤ)
    else 0 := by
  refine (prod_univ_sum _
    fun r x => (b r * ZMod.stdAddChar x) ^ ((regionSum l r : ℤ) - N)).symm.trans ?_
  have h1 : ∀ r, ∑ x : ZMod (N + 1), (b r * ZMod.stdAddChar x) ^ ((regionSum l r : ℤ) - N) =
      if ((N + 1 : ℕ) : ℤ) ∣ regionSum l r - N then
        b r ^ ((regionSum l r : ℤ) - N) * ((N + 1 : ℕ) : ℂ) else 0 := by
    intro r
    have h2 := AddChar.sum_mulShift (((regionSum l r : ℤ) - N : ℤ) : ZMod (N + 1))
      (ZMod.isPrimitive_stdAddChar (N + 1))
    have h3 : ∀ x : ZMod (N + 1), (b r * ZMod.stdAddChar x) ^ ((regionSum l r : ℤ) - N) =
        b r ^ ((regionSum l r : ℤ) - N) *
          ZMod.stdAddChar (x * (((regionSum l r : ℤ) - N : ℤ) : ZMod (N + 1))) := fun x => by
      rw [mul_zpow, ← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, mul_comm x]
    rw [sum_congr rfl fun x _ => h3 x, ← mul_sum, h2, ZMod.card]
    by_cases h : ((N + 1 : ℕ) : ℤ) ∣ regionSum l r - N
    · rw [if_pos h, if_pos ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h)]
    · rw [if_neg h, if_neg fun h' => h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h'),
        Nat.cast_zero, mul_zero]
  split_ifs with h
  · have h2 := (mem_cornerStates.1 h).2
    have h3 : (({region v, region (D.edge v)} : Finset (Region D))ᶜ).card = D.numCrossings := by
      rw [card_compl, card_region hc v, card_pair hv, Nat.add_sub_cancel]
    rw [← prod_compl_mul_prod {region v, region (D.edge v)}, prod_pair hv, ← h3, ← prod_const]
    have h4 : ∀ r, r = region v ∨ r = region (D.edge v) →
        ∑ x ∈ (if r = region v ∨ r = region (D.edge v) then {0} else
          (univ : Finset (ZMod (N + 1)))), (b r * ZMod.stdAddChar x) ^ ((regionSum l r : ℤ) - N) =
        b r ^ (-N : ℤ) := fun r hr => by
      rw [if_pos hr, sum_singleton, h2, if_pos hr, AddChar.map_zero_eq_one, mul_one, Nat.cast_zero,
        zero_sub]
    rw [h4 _ (Or.inl rfl), h4 _ (Or.inr rfl), mul_zpow]
    congr 1
    refine prod_congr rfl fun r hr => ?_
    have hr' : ¬(r = region v ∨ r = region (D.edge v)) := by simpa using hr
    rw [if_neg hr', h1, h2, if_neg hr', sub_self, if_pos (dvd_zero _), zpow_zero, one_mul]
  · have h2 : ∃ r, r ≠ region v ∧ r ≠ region (D.edge v) ∧
        ¬((N + 1 : ℕ) : ℤ) ∣ regionSum l r - N := by
      by_contra! h2
      exact h (mem_cornerStates_of_dvd hc hv hl h2)
    obtain ⟨r, hr, hr', hr2⟩ := h2
    refine prod_eq_zero (mem_univ r) ?_
    rw [if_neg (by tauto), h1, if_neg hr2]

/-- The product of the sums over the corners of the crossings is a sum over all corners. -/
theorem prod_crossingSum (N : ℕ) (u : Region D → ℂ) :
    ∏ c, crossingSum N (fun i => D.isOver (c, i)) (fun i => u (region (c, i))) =
      ∑ l ∈ (Fintype.piFinset fun _ : D.Dart => range (N + 1)).filter
        (fun l => ∀ c, ∑ i : ZMod 4, l (c, i) = N),
        (∏ d, cornerFactor (N + 1) (D.isOver d) (l d)) * ∏ r, u r ^ regionSum l r := by
  simp only [crossingSum]
  rw [prod_univ_sum]
  refine sum_nbij' (fun p d => p d.1 d.2) (fun l c i => l (c, i)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Fintype.mem_piFinset, mem_piAntidiag] at hp
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun d => mem_range.2 (Nat.lt_succ_of_le ?_),
      fun c => (hp c).1⟩
    exact (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ d.2)).trans (hp d.1).1.le
  · intro l hl
    simp only [Fintype.mem_piFinset, mem_piAntidiag]
    exact fun c => ⟨(mem_filter.1 hl).2 c, fun _ _ => mem_univ _⟩
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · intro p _
    have h : ∀ l : D.Dart → ℕ, ∏ d, u (region d) ^ l d = ∏ r, u r ^ regionSum l r := fun l => by
      rw [← prod_fiberwise univ region]
      refine prod_congr rfl fun r _ => ?_
      rw [regionSum, ← prod_pow_eq_pow_sum]
      exact prod_congr rfl fun d hd => by rw [(mem_filter.1 hd).2]
    rw [← h, mul_comm, ← prod_mul_distrib, Fintype.prod_prod_type]

/-- **The corner sum as a sum over the colours of the regions.** -/
theorem sum_crossingSum (hc : D.IsConnected) {v : D.Dart} (hv : region v ≠ region (D.edge v))
    (N : ℕ) {b : Region D → ℂ} (hb : ∀ r, b r ≠ 0) :
    ∑ X ∈ Fintype.piFinset fun r : Region D =>
        if r = region v ∨ r = region (D.edge v) then {0} else (univ : Finset (ZMod (N + 1))),
      (∏ r, (b r * ZMod.stdAddChar (X r)) ^ (-N : ℤ)) * ∏ c, crossingSum N
        (fun i => D.isOver (c, i))
        (fun i => b (region (c, i)) * ZMod.stdAddChar (X (region (c, i)))) =
    ((N + 1 : ℕ) : ℂ) ^ D.numCrossings * (b (region v) * b (region (D.edge v))) ^ (-N : ℤ) *
      ∑ l ∈ cornerStates D (N + 1) v, ∏ d, cornerFactor (N + 1) (D.isOver d) (l d) := by
  have h1 : ∀ X : Region D → ZMod (N + 1), ∀ l : D.Dart → ℕ,
      (∏ r, (b r * ZMod.stdAddChar (X r)) ^ (-N : ℤ)) *
        ((∏ d, cornerFactor (N + 1) (D.isOver d) (l d)) *
          ∏ r, (b r * ZMod.stdAddChar (X r)) ^ regionSum l r) =
      (∏ d, cornerFactor (N + 1) (D.isOver d) (l d)) *
        ∏ r, (b r * ZMod.stdAddChar (X r)) ^ ((regionSum l r : ℤ) - N) := fun X l => by
    rw [mul_left_comm, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun r _ => ?_
    rw [← zpow_natCast, ← zpow_add₀ (mul_ne_zero (hb r) (AddChar.val_isUnit _ _).ne_zero),
      neg_add_eq_sub]
  simp only [fun X : Region D → ZMod (N + 1) => prod_crossingSum N
    fun r => b r * ZMod.stdAddChar (X r), mul_sum, h1]
  rw [sum_comm]
  have h2 : ∀ l ∈ (Fintype.piFinset fun _ : D.Dart => range (N + 1)).filter
      (fun l => ∀ c, ∑ i : ZMod 4, l (c, i) = N), ∑ X ∈ Fintype.piFinset fun r : Region D =>
        if r = region v ∨ r = region (D.edge v) then {0} else (univ : Finset (ZMod (N + 1))),
      (∏ d, cornerFactor (N + 1) (D.isOver d) (l d)) *
        ∏ r, (b r * ZMod.stdAddChar (X r)) ^ ((regionSum l r : ℤ) - N) =
      if l ∈ cornerStates D (N + 1) v then
        ((N + 1 : ℕ) : ℂ) ^ D.numCrossings * (b (region v) * b (region (D.edge v))) ^ (-N : ℤ) *
          ∏ d, cornerFactor (N + 1) (D.isOver d) (l d) else 0 := fun l hl => by
    rw [← mul_sum, sum_characters hc hv b (mem_filter.1 hl).2, mul_ite, mul_zero, mul_comm]
  rw [sum_congr rfl h2, ← sum_filter]
  congr 1
  ext l
  simp only [mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  exact fun h => ⟨fun d => mem_range.1 (Fintype.mem_piFinset.1 (mem_filter.1 h).1 d),
    (mem_cornerStates.1 h).1⟩

end KashaevVolumeConjecture.CornerSum

import Canon.Lemmas.Braid.PureGenerators
import Canon.Lemmas.Links3.Braid.KeepStrandsMul
import Canon.Published3.Braid.KeepStrands
import Canon.Published3.Braid.Shift

/-!
# Tests of forgetting strands of a braid

Products, all strands, a block of strands, the permutation and the numbers of the strands that are
left, and a Brunnian braid. On pure braids, forgetting strands is the homomorphism that keeps the
twists of the other strands around each other; on all braids it is no homomorphism.
-/

namespace Published3.Braid.KeepStrandsSanity

open _root_.Braid BraidGroup Combing Finset
open _root_.Braid.PureBraidGroup (A)

variable {m n k l : ℕ}

/-- When all strands are kept, the braid does not change. -/
theorem keepStrands_univ (β : BraidGroup n) : keepStrands univ (card_fin n) β = β := by
  have hi (i : Fin (n - 1)) : keptCrossing n univ i = σ i := by
    rw [keptCrossing, if_pos ⟨mem_univ _, mem_univ _⟩, Fin.card_filter_val_lt,
      Nat.min_eq_right (by omega), gen_val]
  have hm (i : Fin (n - 1)) : movedPlaces univ i = univ := by simp [movedPlaces]
  induction β using gen_induction with
  | one => exact keepStrands_one _
  | mul_gen g i hi' ih =>
    rw [keepStrands_mul _ (card_fin n) _ _ (by simp), ih, gen_of_lt hi', keepStrands_σ, hi]
  | mul_gen_inv g i hi' ih =>
    rw [keepStrands_mul _ (card_fin n) _ _ (by simp), ih, gen_of_lt hi', keepStrands_σ_inv, hm, hi]

/-- The number of elements of a set below its `j`-th element is `j`. -/
private theorem card_lt_orderEmbOfFin {S : Finset (Fin n)} (hS : S.card = k) (j : Fin k) :
    #{x ∈ S | x.val < (S.orderEmbOfFin hS j).val} = j.val := by
  have h : {x ∈ S | x.val < (S.orderEmbOfFin hS j).val} =
      (univ.filter fun l : Fin k => l.val < j.val).map (S.orderEmbOfFin hS).toEmbedding := by
    ext x
    simp only [mem_filter, mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨hx, hlt⟩
      obtain ⟨l, rfl⟩ : x ∈ Set.range (S.orderEmbOfFin hS) := by
        rwa [range_orderEmbOfFin, mem_coe]
      exact ⟨l, (S.orderEmbOfFin hS).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨orderEmbOfFin_mem S hS l, (S.orderEmbOfFin hS).lt_iff_lt.2 hl⟩
  rw [h, card_map, Fin.card_filter_val_lt, Nat.min_eq_right j.isLt.le]

/-- The permutation of the strands that are left of one crossing. -/
private theorem toPerm_keptCrossing {S T : Finset (Fin n)} (hS : S.card = k) (hT : T.card = k)
    (i : Fin (n - 1)) (h : ∀ a, a ∈ T ↔ adjSwap n i a ∈ S) (j : Fin k) :
    S.orderEmbOfFin hS (toPerm k (keptCrossing k S i) j) = adjSwap n i (T.orderEmbOfFin hT j) := by
  obtain ⟨a, ha⟩ : ∃ a : Fin n, a.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin n, b.val = i.val + 1 := ⟨⟨i.val + 1, by omega⟩, rfl⟩
  have hab : adjSwap n i = Equiv.swap a b := by
    have ea : (⟨i.val, by omega⟩ : Fin n) = a := Fin.ext ha.symm
    have eb : (⟨i.val + 1, by omega⟩ : Fin n) = b := Fin.ext hb.symm
    rw [adjSwap, ea, eb]
  rw [keptCrossing_eq ha hb Iff.rfl Iff.rfl rfl]
  split_ifs with hm
  · -- both strands are kept
    obtain rfl : T = S := Finset.ext fun c => by
      rw [h, hab, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1]; exact iff_of_true hm.2 hm.1
      · rw [h2]; exact iff_of_true hm.1 hm.2
      · rfl
    obtain ⟨x, hx⟩ : a ∈ Set.range (T.orderEmbOfFin hS) := by
      rw [range_orderEmbOfFin, mem_coe]
      exact hm.1
    obtain ⟨y, hy⟩ : b ∈ Set.range (T.orderEmbOfFin hS) := by
      rw [range_orderEmbOfFin, mem_coe]
      exact hm.2
    have hxc := card_lt_orderEmbOfFin hS x
    have hyc := card_lt_orderEmbOfFin hS y
    rw [hx, ha] at hxc
    rw [hy, hb, ← ha, card_lt_succ a, if_pos hm.1, ha, hxc] at hyc
    have hk : x.val < k - 1 := by omega
    have ex : (⟨x.val, by omega⟩ : Fin k) = x := rfl
    have ey : (⟨x.val + 1, by omega⟩ : Fin k) = y := Fin.ext hyc
    rw [hxc, toPerm_gen hk, ex, ey, hab, ← hx, ← hy]
    exact (T.orderEmbOfFin hS).injective.map_swap x y j
  · -- the places move in their order
    rw [map_one, Equiv.Perm.one_apply, hab]
    refine (congrFun (orderEmbOfFin_unique hS (f := fun j => Equiv.swap a b (T.orderEmbOfFin hT j))
      (fun j => ?_) fun x y hxy => ?_) j).symm
    · rw [← hab, ← h]
      exact orderEmbOfFin_mem T hT j
    · have hlt : (T.orderEmbOfFin hT x).val < (T.orderEmbOfFin hT y).val :=
        (T.orderEmbOfFin hT).lt_iff_lt.2 hxy
      have hnot : ¬(T.orderEmbOfFin hT x = a ∧ T.orderEmbOfFin hT y = b) := by
        rintro ⟨h1, h2⟩
        refine hm ⟨?_, ?_⟩
        · have := (h b).1 (h2 ▸ orderEmbOfFin_mem T hT y)
          rwa [hab, Equiv.swap_apply_right] at this
        · have := (h a).1 (h1 ▸ orderEmbOfFin_mem T hT x)
          rwa [hab, Equiv.swap_apply_left] at this
      rw [Fin.ext_iff, Fin.ext_iff] at hnot
      change (Equiv.swap a b _).val < (Equiv.swap a b _).val
      rw [← hab, val_adjSwap_apply, val_adjSwap_apply]
      split_ifs <;> omega

/-- The permutation of the kept strands: when the kept strands end at the places in `T`, the strand
that ends at the `j`-th of these places starts at the place in `S` that the permutation of the
braid says. -/
theorem toPerm_keepStrands {S T : Finset (Fin n)} (hS : S.card = k) (hT : T.card = k)
    (β : BraidGroup n) (h : ∀ a, a ∈ T ↔ toPerm n β a ∈ S) (j : Fin k) :
    S.orderEmbOfFin hS (toPerm k (keepStrands S hS β) j) = toPerm n β (T.orderEmbOfFin hT j) := by
  induction β using induction_σ generalizing S T j with
  | one =>
    obtain rfl : T = S := Finset.ext fun a => by simpa using h a
    simp [keepStrands_one]
  | gen i =>
    have hσ : toPerm n (σ i) = adjSwap n i := lift_σ _ _ _ i
    rw [hσ] at h ⊢
    rw [keepStrands_σ]
    exact toPerm_keptCrossing hS hT i h j
  | mul x y hx hy =>
    let U := ((keepHom n k x).unop (⟨S, hS⟩, 1)).1
    have hU : ∀ a, a ∈ U.1 ↔ toPerm n x a ∈ S := mem_unop_keepHom x _
    rw [keepStrands_mul hS U.2 x y hU, map_mul, map_mul, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, hx hS U.2 hU,
      hy U.2 hT fun a => (h a).trans (by rw [map_mul, Equiv.Perm.mul_apply, hU])]
  | inv x hx =>
    have hTS : ∀ a, a ∈ S ↔ toPerm n x a ∈ T := fun a => by
      rw [h, map_inv]
      simp
    have hk : keepStrands S hS x⁻¹ = (keepStrands T hT x)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← keepStrands_mul hS hT x⁻¹ x h, inv_mul_cancel, keepStrands_one]
    rw [hk, map_inv, map_inv, Equiv.Perm.eq_inv_iff_eq, ← hx hT hS hTS]
    simp

/-- What is left of a pure braid is pure. -/
theorem keepStrands_mem_pure {S : Finset (Fin n)} (hS : S.card = k) {β : BraidGroup n}
    (hβ : β ∈ PureBraidGroup n) : keepStrands S hS β ∈ PureBraidGroup k := by
  have h1 : toPerm n β = 1 := hβ
  refine Equiv.ext fun j => (S.orderEmbOfFin hS).injective ?_
  rw [toPerm_keepStrands hS hS β (by simp [h1]), h1]
  rfl

/-- On pure braids, forgetting strands is a homomorphism. -/
theorem keepStrands_mul_of_pure {S : Finset (Fin n)} (hS : S.card = k) {β : BraidGroup n}
    (hβ : β ∈ PureBraidGroup n) (γ : BraidGroup n) :
    keepStrands S hS (β * γ) = keepStrands S hS β * keepStrands S hS γ :=
  keepStrands_mul hS hS β γ fun a => by
    rw [show toPerm n β = 1 from hβ, Equiv.Perm.one_apply]

/-- The kept places after a crossing are as many as before. -/
private theorem movedPlaces_card {S : Finset (Fin n)} (hS : S.card = k) (i : Fin (n - 1)) :
    (movedPlaces S i).card = k :=
  (card_map _).trans hS

/-- The numbers of two neighbouring kept strands. -/
private theorem val_eq_of_orderEmbOfFin {S : Finset (Fin n)} (hS : S.card = k) {i j : Fin k}
    (h : (S.orderEmbOfFin hS j).val = (S.orderEmbOfFin hS i).val + 1) : j.val = i.val + 1 := by
  have h1 := card_lt_succ (S := S) (S.orderEmbOfFin hS i)
  rw [← h, card_lt_orderEmbOfFin, card_lt_orderEmbOfFin, if_pos (orderEmbOfFin_mem S hS i)] at h1
  exact h1

/-- What is kept of a pure braid `A s t`, for `s < t`. -/
private theorem keepStrands_A_of_lt {s t : Fin n} (h : s < t) :
    A s t ∈ PureBraidGroup n ∧ ∀ (S : Finset (Fin n)) (hS : S.card = k),
      (∀ i j : Fin k, S.orderEmbOfFin hS i = s → S.orderEmbOfFin hS j = t →
        keepStrands S hS (A s t) = A i j) ∧
      (¬(s ∈ S ∧ t ∈ S) → keepStrands S hS (A s t) = 1) := by
  refine PureBraidGroup.A_induction (C := fun s t x => x ∈ PureBraidGroup n ∧
    ∀ (S : Finset (Fin n)) (hS : S.card = k),
      (∀ i j : Fin k, S.orderEmbOfFin hS i = s → S.orderEmbOfFin hS j = t →
        keepStrands S hS x = A i j) ∧
      (¬(s ∈ S ∧ t ∈ S) → keepStrands S hS x = 1)) (fun c => ?_) ?_ h
  · refine ⟨PureBraidGroup.σ_sq_mem _, fun S hS => ?_⟩
    have hmul : keepStrands S hS (σ c ^ 2) =
        keptCrossing k S c * keptCrossing k (movedPlaces S c) c := by
      rw [pow_two, keepStrands_mul hS (movedPlaces_card hS c) _ _
        (fun a => by rw [mem_movedPlaces, toPerm, lift_σ]), keepStrands_σ, keepStrands_σ]
    have h1 (T : Finset (Fin n)) := keptCrossing_eq (k := k) (S := T) (i := c)
      (a := ⟨c.val, by omega⟩) (b := ⟨c.val + 1, by omega⟩) rfl rfl Iff.rfl Iff.rfl rfl
    rw [hmul, h1, h1, card_movedPlaces (Or.inl le_rfl)]
    simp only [mem_movedPlaces_left (S := S) (i := c) (a := ⟨c.val, by omega⟩)
      (b := ⟨c.val + 1, by omega⟩) rfl rfl, mem_movedPlaces_right (S := S) (i := c)
      (a := ⟨c.val, by omega⟩) (b := ⟨c.val + 1, by omega⟩) rfl rfl]
    refine ⟨fun i j hi hj => ?_, fun hn => ?_⟩
    · have hij := val_eq_of_orderEmbOfFin hS (i := i) (j := j) (by rw [hi, hj])
      have hc := card_lt_orderEmbOfFin hS i
      rw [hi] at hc
      have h1 := PureBraidGroup.A_adjacent (n := k) ⟨i.val, by omega⟩
      rw [if_pos ⟨hi ▸ orderEmbOfFin_mem S hS i, hj ▸ orderEmbOfFin_mem S hS j⟩,
        if_pos ⟨hj ▸ orderEmbOfFin_mem S hS j, hi ▸ orderEmbOfFin_mem S hS i⟩, hc, ← pow_two,
        gen_of_lt (by omega), ← h1]
      exact congrArg (A i) (Fin.ext hij.symm)
    · rw [if_neg hn, if_neg fun h => hn h.symm, one_mul]
  · rintro s t hst ht x ⟨hx, ih⟩
    have hst' : s.val < t.val := hst
    refine ⟨(PureBraidGroup.instNormal n).conj_mem x hx _, fun S hS => ?_⟩
    generalize hc : (⟨t.val, by omega⟩ : Fin (n - 1)) = c
    have hc' : t.val = c.val := by rw [← hc]
    have hT := movedPlaces_card hS c
    have hmul : keepStrands S hS (σ c * x * (σ c)⁻¹) = keptCrossing k S c *
        keepStrands (movedPlaces S c) hT x * (keptCrossing k S c)⁻¹ := by
      have h1 : toPerm n x = 1 := hx
      rw [mul_assoc, keepStrands_mul hS hT _ _ (fun a => by rw [mem_movedPlaces, toPerm, lift_σ]),
        keepStrands_mul hT hT x _ (by simp [h1]), keepStrands_σ, keepStrands_σ_inv,
        movedPlaces_movedPlaces, mul_assoc]
    have hs : s ∈ movedPlaces S c ↔ s ∈ S := mem_movedPlaces_of_ne (by omega) (by omega)
    have ht1 : t ∈ movedPlaces S c ↔ ⟨t.val + 1, ht⟩ ∈ S :=
      mem_movedPlaces_left hc' (by simp only [hc'])
    have ht2 : ⟨t.val + 1, ht⟩ ∈ movedPlaces S c ↔ t ∈ S :=
      mem_movedPlaces_right hc' (by simp only [hc'])
    refine ⟨fun i j hi hj => ?_, fun hn => ?_⟩
    · have hj' : ⟨t.val + 1, ht⟩ ∈ S := hj ▸ orderEmbOfFin_mem S hS j
      have hσ := toPerm_keptCrossing hS hT c fun a => mem_movedPlaces
      have hk := keptCrossing_eq (k := k) hc' (b := ⟨t.val + 1, ht⟩) (by simp only [hc'])
        (S := S) Iff.rfl Iff.rfl rfl
      rw [hmul]
      by_cases htS : t ∈ S
      · have hTS : movedPlaces S c = S := Finset.ext fun a => by
          by_cases h1 : a = t
          · rw [h1, ht1]
            exact iff_of_true hj' htS
          by_cases h2 : a = ⟨t.val + 1, ht⟩
          · rw [h2, ht2]
            exact iff_of_true htS hj'
          · rw [Fin.ext_iff] at h1 h2
            exact mem_movedPlaces_of_ne (by omega) (by simp only at h2; omega)
        obtain ⟨l, hl⟩ : t ∈ Set.range (S.orderEmbOfFin hS) := by
          rwa [range_orderEmbOfFin, mem_coe]
        have hlj := val_eq_of_orderEmbOfFin hS (i := l) (j := j) (by rw [hj, hl])
        have hil : i < l := (S.orderEmbOfFin hS).lt_iff_lt.1 (by rwa [hi, hl])
        have hx' : keepStrands (movedPlaces S c) hT x = A i l := by
          generalize movedPlaces S c = T at hTS hT
          subst hTS
          exact (ih T hT).1 i l hi hl
        have hl' := card_lt_orderEmbOfFin hS l
        rw [hl, hc'] at hl'
        rw [if_pos ⟨htS, hj'⟩, hl', gen_of_lt (by omega)] at hk
        rw [hx', hk, ← PureBraidGroup.A_succ_right hil (by omega)]
        exact congrArg (A i) (Fin.ext hlj.symm)
      · rw [if_neg fun h => htS h.1] at hk
        rw [hk, one_mul, inv_one, mul_one]
        simp only [hk, map_one, Equiv.Perm.one_apply] at hσ
        refine (ih _ hT).1 i j ((adjSwap n c).injective ?_) ((adjSwap n c).injective ?_)
        · rw [← hσ, hi]
          exact Fin.ext (by rw [val_adjSwap_apply]; split_ifs <;> omega)
        · rw [← hσ, hj]
          exact Fin.ext (by rw [val_adjSwap_apply, if_pos hc', ← hc'])
    · rw [hmul, (ih _ hT).2 (by rwa [hs, ht1]), mul_one, mul_inv_cancel]

/-- The twist of two kept strands around each other is kept. -/
theorem keepStrands_twist {S : Finset (Fin n)} (hS : S.card = k) (i j : Fin k) :
    keepStrands S hS (A (S.orderEmbOfFin hS i) (S.orderEmbOfFin hS j)) = A i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact ((keepStrands_A_of_lt ((S.orderEmbOfFin hS).lt_iff_lt.2 h)).2 S hS).1 i j rfl rfl
  · rw [PureBraidGroup.A_self, PureBraidGroup.A_self, keepStrands_one]
  · rw [PureBraidGroup.A_symm, PureBraidGroup.A_symm i j]
    exact ((keepStrands_A_of_lt ((S.orderEmbOfFin hS).lt_iff_lt.2 h)).2 S hS).1 j i rfl rfl

/-- The twist of two strands disappears with one of them. -/
theorem keepStrands_twist_of_notMem {S : Finset (Fin n)} (hS : S.card = k) {s : Fin n} (h : s ∉ S)
    (t : Fin n) : keepStrands S hS (A s t) = 1 := by
  rcases lt_trichotomy s t with hst | rfl | hst
  · exact ((keepStrands_A_of_lt hst).2 S hS).2 fun h' => h h'.1
  · rw [PureBraidGroup.A_self, keepStrands_one]
  · rw [PureBraidGroup.A_symm]
    exact ((keepStrands_A_of_lt hst).2 S hS).2 fun h' => h h'.2

/-- On pure braids, forgetting strands is the only homomorphism with these values. -/
theorem eq_keepStrands {S : Finset (Fin n)} (hS : S.card = k)
    (f : ↥(PureBraidGroup n) →* BraidGroup k)
    (h : ∀ i j, f ⟨A (S.orderEmbOfFin hS i) (S.orderEmbOfFin hS j), PureBraidGroup.A_mem _ _⟩ =
      A i j)
    (h' : ∀ s ∉ S, ∀ t, f ⟨A s t, PureBraidGroup.A_mem _ _⟩ = 1) (β : ↥(PureBraidGroup n)) :
    f β = keepStrands S hS β.1 := by
  let g : ↥(PureBraidGroup n) →* BraidGroup k :=
    { toFun β := keepStrands S hS β.1
      map_one' := keepStrands_one hS
      map_mul' β γ := keepStrands_mul_of_pure hS β.2 γ.1 }
  obtain ⟨β, hβ⟩ := β
  change f ⟨β, hβ⟩ = g ⟨β, hβ⟩
  have hc := hβ
  rw [← PureBraidGroup.closure_A_of_lt] at hc
  induction hc using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨s, t, -, rfl⟩ := hx
    by_cases hs : s ∈ S
    · by_cases ht : t ∈ S
      · rw [← mem_coe, ← range_orderEmbOfFin S hS] at hs ht
        obtain ⟨i, rfl⟩ := hs
        obtain ⟨j, rfl⟩ := ht
        exact (h i j).trans (keepStrands_twist hS i j).symm
      · have e : (⟨A s t, hβ⟩ : ↥(PureBraidGroup n)) = ⟨A t s, PureBraidGroup.A_mem _ _⟩ :=
          Subtype.ext (PureBraidGroup.A_symm _ _)
        rw [e]
        exact (h' t ht s).trans (keepStrands_twist_of_notMem hS ht s).symm
    · exact (h' s hs t).trans (keepStrands_twist_of_notMem hS hs t).symm
  | one => exact (map_one f).trans (map_one g).symm
  | mul x y hx hy hx' hy' =>
    rw [PureBraidGroup.closure_A_of_lt] at hx hy
    exact (map_mul f ⟨x, hx⟩ ⟨y, hy⟩).trans
      ((congrArg₂ (· * ·) (hx' hx) (hy' hy)).trans (map_mul g ⟨x, hx⟩ ⟨y, hy⟩).symm)
  | inv x hx hx' =>
    rw [PureBraidGroup.closure_A_of_lt] at hx
    exact (map_inv f ⟨x, hx⟩).trans
      ((congrArg (·⁻¹) (hx' hx)).trans (map_inv g ⟨x, hx⟩).symm)

/-- Keeping the strands of a block on which a braid was performed gives back this braid. -/
theorem keepStrands_shift (h : l + m ≤ n) (hc : #{a : Fin n | l ≤ a.val ∧ a.val < l + m} = m)
    (β : BraidGroup m) :
    keepStrands {a : Fin n | l ≤ a.val ∧ a.val < l + m} hc (shift l h β) = β := by
  set S : Finset (Fin n) := {a : Fin n | l ≤ a.val ∧ a.val < l + m} with hS
  have hmem (x : BraidGroup m) (a : Fin n) : a ∈ S ↔ toPerm n (shift l h x) a ∈ S := by
    rw [hS, mem_filter, mem_filter]
    refine and_congr (by simp) ?_
    by_cases ha : l ≤ a.val ∧ a.val < l + m
    · refine iff_of_true ha ?_
      have h1 := toPerm_shiftHom_apply_of_mem h x a ha
      change _ ≤ (toPerm n (shiftHom l h x) a).val ∧ (toPerm n (shiftHom l h x) a).val < _
      omega
    · have h1 := toPerm_shiftHom_apply_of_notMem h x a (by omega)
      change _ ↔ _ ≤ (toPerm n (shiftHom l h x) a).val ∧ (toPerm n (shiftHom l h x) a).val < _
      rw [h1]
  induction β using induction_σ with
  | one => rw [map_one, keepStrands_one]
  | gen i =>
    have hcard : #{a ∈ S | a.val < l + i.val} = i.val := by
      have h1 : univ.filter (fun a : Fin n => a.val < l + i.val) =
          univ.filter (fun a : Fin n => a.val < l) ∪ {a ∈ S | a.val < l + i.val} := by
        ext a
        simp only [hS, mem_union, mem_filter, mem_univ, true_and]
        omega
      have h2 := congrArg card h1
      rw [card_union_of_disjoint, Fin.card_filter_val_lt, Fin.card_filter_val_lt] at h2
      · omega
      · rw [disjoint_left]
        intro a ha ha'
        simp only [hS, mem_filter, mem_univ, true_and] at ha ha'
        omega
    have e : shift l h (σ i) = σ ⟨l + i.val, by omega⟩ := shiftHom_σ l h i
    rw [e, keepStrands_σ, keptCrossing, if_pos]
    · exact (congrArg (gen m) hcard).trans (gen_val i)
    · simp only [mem_filter, mem_univ, true_and]
      omega
  | mul x y hx hy => rw [map_mul, keepStrands_mul hc hc _ _ (hmem x), hx, hy]
  | inv x hx =>
    have h1 := keepStrands_mul hc hc (shift l h x) (shift l h x⁻¹) (hmem x)
    rw [← map_mul, mul_inv_cancel, map_one, keepStrands_one, hx] at h1
    exact (inv_eq_of_mul_eq_one_right h1.symm).symm

/-- The set `S` says where the kept strands start: in `σ₀ σ₁` the strands that start at the places
`0` and `1` cross, and those that end there do not. -/
theorem keepStrands_start :
    (∀ h : #({0, 1} : Finset (Fin 3)) = 2, keepStrands {0, 1} h (σ 0 * σ 1) = σ 0) ∧
      ∀ h : #({1, 2} : Finset (Fin 3)) = 2, keepStrands {1, 2} h (σ 0 * σ 1) = 1 := by
  have h0 : toPerm 3 (σ 0) = adjSwap 3 0 := lift_σ _ _ _ 0
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : keptCrossing 2 {0, 1} (0 : Fin (3 - 1)) = gen 2 0 :=
      (if_pos (by decide)).trans (congrArg (gen 2) (by decide))
    have h2 : keptCrossing 2 {0, 1} (1 : Fin (3 - 1)) = 1 := if_neg (by decide)
    rw [keepStrands_mul h h _ _ (by rw [h0]; decide), keepStrands_σ, keepStrands_σ, h1, h2, mul_one]
    exact gen_val 0
  · have h1 : keptCrossing 2 {1, 2} (0 : Fin (3 - 1)) = 1 := if_neg (by decide)
    have h2 : keptCrossing 2 {0, 2} (1 : Fin (3 - 1)) = 1 := if_neg (by decide)
    rw [keepStrands_mul (T := {0, 2}) h (card_pair (by decide)) _ _ (by rw [h0]; decide),
      keepStrands_σ, keepStrands_σ, h1, h2, mul_one]

/-- On all braids, forgetting a strand does not respect products. -/
theorem keepStrands_mul_ne (h : #({1, 2} : Finset (Fin 3)) = 2) :
    keepStrands {1, 2} h (σ 0 * σ 1) ≠ keepStrands {1, 2} h (σ 0) * keepStrands {1, 2} h (σ 1) := by
  have h1 : keptCrossing 2 {1, 2} (0 : Fin (3 - 1)) = 1 := if_neg (by decide)
  have h2 : keptCrossing 2 {1, 2} (1 : Fin (3 - 1)) = gen 2 0 :=
    (if_pos (by decide)).trans (congrArg (gen 2) (by decide))
  rw [keepStrands_start.2 h, keepStrands_σ, keepStrands_σ, h1, h2, one_mul]
  exact fun h => BraidGroup.toPerm_σ_ne_one (n := 2) 0
    ((congrArg (toPerm 2) ((gen_val 0).symm.trans h.symm)).trans (map_one _))

/-- The braid `(σ₀ σ₁⁻¹)³`, whose closure is the Borromean rings, is Brunnian: it is not trivial,
but any two of its three strands form the trivial braid. -/
theorem brunnian : ((σ 0 * (σ 1)⁻¹) ^ 3 : BraidGroup 3) ≠ 1 ∧
    ∀ (S : Finset (Fin 3)) (h : S.card = 2), keepStrands S h ((σ 0 * (σ 1)⁻¹) ^ 3) = 1 := by
  constructor
  · -- the images of the generators in `SL₂(ℤ)`
    intro h
    let f : Fin (3 - 1) → Matrix.SpecialLinearGroup (Fin 2) ℤ :=
      ![⟨!![1, 1; 0, 1], by decide⟩, ⟨!![1, 0; -1, 1], by decide⟩]
    have h1 := congrArg (lift f (fun i j hij => absurd hij (by omega)) (by decide)) h
    rw [map_pow, map_mul, map_inv, map_one, lift_σ, lift_σ] at h1
    exact absurd h1 (by decide)
  · -- the kept strands take the places `{0, 1}`, `{0, 2}`, `{1, 2}` in turn
    have hkeep (S T : Finset (Fin 3)) (hS : S.card = 2) (hT : T.card = 2)
        (h : ∀ a, a ∈ T ↔ adjSwap 3 0 a ∈ S) : keepStrands S hS (σ 0 * (σ 1)⁻¹) =
          keptCrossing 2 S 0 * (keptCrossing 2 (movedPlaces T 1) 1)⁻¹ := by
      rw [keepStrands_mul hS hT, keepStrands_σ, keepStrands_σ_inv]
      rw [toPerm, lift_σ]
      exact h
    have h01 : keepStrands (n := 3) (k := 2) {0, 1} rfl (σ 0 * (σ 1)⁻¹) = gen 2 0 := by
      rw [hkeep {0, 1} {0, 1} rfl rfl (by decide), keptCrossing, if_pos (by decide), keptCrossing,
        if_neg (by decide), inv_one, mul_one]
      exact congrArg (gen 2) (by decide)
    have h02 : keepStrands (n := 3) (k := 2) {0, 2} rfl (σ 0 * (σ 1)⁻¹) = (gen 2 0)⁻¹ := by
      rw [hkeep {0, 2} {1, 2} rfl rfl (by decide), keptCrossing, if_neg (by decide), keptCrossing,
        if_pos (by decide), one_mul]
      exact congrArg (fun c => (gen 2 c)⁻¹) (by decide)
    have h12 : keepStrands (n := 3) (k := 2) {1, 2} rfl (σ 0 * (σ 1)⁻¹) = 1 := by
      rw [hkeep {1, 2} {0, 2} rfl rfl (by decide), keptCrossing, if_neg (by decide), keptCrossing,
        if_neg (by decide), inv_one, mul_one]
    have hp : toPerm 3 (σ 0 * (σ 1)⁻¹) = adjSwap 3 0 * (adjSwap 3 1)⁻¹ := by
      rw [map_mul, map_inv, toPerm, lift_σ, lift_σ]
    have h3 (S T U : Finset (Fin 3)) (hS : S.card = 2) (hT : T.card = 2) (hU : U.card = 2)
        (hST : ∀ a, a ∈ T ↔ (adjSwap 3 0 * (adjSwap 3 1)⁻¹) a ∈ S)
        (hTU : ∀ a, a ∈ U ↔ (adjSwap 3 0 * (adjSwap 3 1)⁻¹) a ∈ T) :
        keepStrands S hS ((σ 0 * (σ 1)⁻¹) ^ 3) = keepStrands S hS (σ 0 * (σ 1)⁻¹) *
          (keepStrands T hT (σ 0 * (σ 1)⁻¹) * keepStrands U hU (σ 0 * (σ 1)⁻¹)) := by
      rw [← hp] at hST hTU
      rw [pow_succ', pow_two, keepStrands_mul hS hT _ _ hST, keepStrands_mul hT hU _ _ hTU]
    intro S hS
    have hcases : S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2} := by
      revert S
      decide
    rcases hcases with rfl | rfl | rfl
    · rw [h3 {0, 1} {0, 2} {1, 2} rfl rfl rfl (by decide) (by decide), h01, h02, h12, mul_one,
        mul_inv_cancel]
    · rw [h3 {0, 2} {1, 2} {0, 1} rfl rfl rfl (by decide) (by decide), h01, h02, h12, one_mul,
        inv_mul_cancel]
    · rw [h3 {1, 2} {0, 1} {0, 2} rfl rfl rfl (by decide) (by decide), h01, h02, h12, one_mul,
        mul_inv_cancel]

end Published3.Braid.KeepStrandsSanity

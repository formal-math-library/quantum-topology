import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.KernelChecker

/-!
# Checking fast in the kernel that a table has all shadows

The pairings are visited depth first.  A complete one is left out when it is not least, and a
choice of senses when some loop sum does not vanish, the shadow is not planar or not prime; all
others are looked up among the keys of the table.

* `VolumeConjecture.Expansion.SignedWord.KernelChecker.covers`: the test.
* `VolumeConjecture.Expansion.SignedWord.KernelChecker.subset_of_covers`: what it says.
-/

noncomputable section

namespace VolumeConjecture.Expansion.SignedWord.KernelChecker

/-- `nextPartners`, by the recursors. -/
def partners (m : ℕ) (acc : List ℕ) : List ℕ :=
  forceNat (count acc) fun k =>
  cond (occurs acc k) [position acc k]
    (keep (fun j => cond
      (cond (Nat.blt k j) (cond (Nat.beq (Nat.mod j 2) (Nat.mod k 2)) false
        (cond (Nat.beq (Nat.mod (Nat.add j 1) m) k) false
          (!Nat.beq (Nat.mod (Nat.add k 1) m) j))) false)
      (!occurs acc j) false) (below m))

/-- `movedPairing`, by the recursors. -/
def moved (p : List ℕ) (m r : ℕ) (backwards : Bool) : List ℕ :=
  image (fun k => cond backwards
    (Nat.mod (Nat.sub (Nat.add r m) (natAt p (Nat.mod (Nat.sub (Nat.add r m) k) m))) m)
    (Nat.mod (Nat.sub (Nat.add (natAt p (Nat.mod (Nat.add k r) m)) m) r) m)) (below m)

/-- Whether a list comes before another in the lexicographical order, by the recursors. -/
def comesBefore (l : List ℕ) : List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool)
    (fun m => List.rec (motive := fun _ => Bool) false (fun _ _ _ => true) m)
    (fun a _ r m => List.rec (motive := fun _ => Bool) false
      (fun b m _ => cond (Nat.blt a b) true (cond (Nat.beq a b) (r m) false)) m) l

/-- Whether some moving of a pairing comes before it, by the recursors. -/
def notLeast (p : List ℕ) : Bool :=
  forceNat (count p) fun m =>
  any (fun r => cond (comesBefore (moved p m r false) p) true (comesBefore (moved p m r true) p))
    (below m)

/-- For every first visit the crossings between its two loops, each with the side on which it
is first met. -/
def loopRows (p : List ℕ) : List (List ℕ) :=
  image (fun k => image (fun i => Nat.add (Nat.mul 2 (chordAt p i)) (bit (Nat.blt i (natAt p i))))
      (keep (fun i => cond (cond (Nat.blt k i) (Nat.blt i (natAt p k)) false)
        (cond (Nat.blt (natAt p i) k) true (Nat.blt (natAt p k) (natAt p i))) false)
        (below (count p))))
    (keep (fun k => Nat.blt k (natAt p k)) (below (count p)))

/-- Whether all loop sums vanish for given senses, by the recursors. -/
def balanced (p : List ℕ) (t : List Bool) : Bool :=
  every (fun row => Nat.beq (Nat.mul 2 (count
      (keep (fun e => sameBool (Nat.beq (Nat.mod e 2) 1) (boolAt t (Nat.div e 2))) row)))
    (count row)) (loopRows p)

/-- Planarity of a shadow, by the recursors. -/
def planarShadow (p : List ℕ) (t : List Bool) : Bool :=
  forceNat (count p) fun m => forceNat (packed p) fun P =>
  forceNat (packed (image (fun k => bit (sameBool (Nat.blt k (natAt p k))
    (boolAt t (chordAt p k)))) (below m))) fun A =>
  forceNat (packed (image (stepAt P A m) (below (Nat.mul 2 m)))) fun N =>
  Nat.beq (Nat.mul 2 (facesOf N m)) (Nat.add m 4)

/-- A list with one more entry at the end, by the recursor. -/
def snoc (l : List ℕ) (j : ℕ) : List ℕ := List.rec [j] (fun a _ r => a :: r) l

/-- The test of a complete pairing. -/
def pairingTest (n : ℕ) (keys : List (List ℕ × List Bool)) (p : List ℕ) : Bool :=
  evalNats p fun p => forceNat (count p) fun m =>
  cond (cond (Nat.ble m 32) (every (fun a => Nat.blt a m) p) false)
    (cond (notLeast p) true
      (every (fun t => cond (balanced p t)
        (cond (planarShadow p t)
          (cond (any (fun q => cond (sameNats q.1 p) (sameBools q.2 t) false) keys) true
            (!decide (IsPrimeShadow p t))) true) true) (boolLists n)))
    false

/-- Whether every shadow whose pairing begins with `acc`, with `k` positions to come, has a key
among `keys`. -/
def covers (n : ℕ) (keys : List (List ℕ × List Bool)) (k : ℕ) (acc : List ℕ) : Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool) (pairingTest n keys)
    (fun _ r acc => every (fun j => evalNats (snoc acc j) r) (partners (Nat.mul 2 n) acc)) k acc

/-- `snoc` appends one entry. -/
theorem snoc_eq : ∀ (l : List ℕ) (j : ℕ), snoc l j = l ++ [j]
  | [], _ => rfl
  | a :: l, j => congrArg (a :: ·) (snoc_eq l j)

/-- `partners` is `nextPartners`. -/
theorem partners_eq (m : ℕ) (acc : List ℕ) : partners m acc = nextPartners m acc := by
  simp only [partners, forceNat_eq, count_eq, occurs_eq, position_eq, keep_eq, below_eq,
    nextPartners, blt_eq_decide, beq_eq_decide, Bool.cond_eq_ite]
  split_ifs with h
  · rfl
  refine List.filter_congr fun j _ => ?_
  rw [Bool.eq_iff_iff]
  simp only [show ∀ a b : ℕ, Nat.mod a b = a % b from fun _ _ => rfl,
    show ∀ a b : ℕ, Nat.add a b = a + b from fun _ _ => rfl]
  split_ifs <;> simp_all

/-- `moved` is `movedPairing`. -/
theorem moved_eq (p : List ℕ) (r : ℕ) (b : Bool) :
    moved p p.length r b = movedPairing p r b := by
  rw [moved, image_eq, below_eq, movedPairing]
  refine List.map_congr_left fun k _ => ?_
  cases b <;> simp [natAt_eq] <;> rfl

/-- The test of the lexicographical order is correct. -/
theorem lt_of_comesBefore : ∀ l m : List ℕ, comesBefore l m = true → l < m
  | [], [], h => by simp [comesBefore] at h
  | [], b :: m, _ => List.nil_lt_cons b m
  | _ :: _, [], h => by simp [comesBefore] at h
  | a :: l, b :: m, h => by
    change cond (Nat.blt a b) true (cond (Nat.beq a b) (comesBefore l m) false) = true at h
    rw [blt_eq_decide, beq_eq_decide] at h
    simp only [Bool.cond_true_left, Bool.cond_false_right, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rw [List.cons_lt_cons_iff]
    exact h.imp id fun h => ⟨h.1, lt_of_comesBefore l m h.2⟩

/-- A smaller moving refutes leastness. -/
theorem not_isLeastPairing_of_notLeast {p : List ℕ} (h : notLeast p = true) :
    ¬IsLeastPairing p := by
  intro hl
  simp only [notLeast, forceNat_eq, count_eq, any_eq, below_eq, moved_eq, List.any_eq_true,
    List.mem_range, Bool.cond_true_left, Bool.or_eq_true] at h
  obtain ⟨r, hr, h | h⟩ := h
  · exact (hl r hr).1 (lt_of_comesBefore _ _ h)
  · exact (hl r hr).2 (lt_of_comesBefore _ _ h)

/-- A sum of signs counts the positive ones twice. -/
theorem sum_map_signs {α : Type} (f : α → Bool) : ∀ l : List α,
    (l.map fun i => if f i = true then (1 : ℤ) else -1).sum = 2 * l.countP f - l.length
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.sum_cons, sum_map_signs f l, List.countP_cons, List.length_cons]
    cases f a <;> push_cast <;> simp <;> ring

/-- Balanced senses pass the test. -/
theorem balanced_of_isBalanced {p : List ℕ} {t : List Bool} (h : IsBalanced p t) :
    balanced p t = true := by
  simp only [balanced, loopRows, every_eq, image_eq, keep_eq, below_eq, count_eq, List.all_map,
    List.all_eq_true, List.mem_filter, List.mem_range, Function.comp_apply, List.length_map,
    List.filter_map]
  rintro k ⟨hk, hkp⟩
  rw [natAt_eq, blt_eq_decide, decide_eq_true_eq] at hkp
  have h0 := h k hk hkp
  rw [loopSum, sum_map_signs, sub_eq_zero] at h0
  rw [beq_eq_decide, decide_eq_true_eq]
  refine Nat.cast_injective (R := ℤ) ?_
  rw [show ∀ a b : ℕ, Nat.mul a b = a * b from fun _ _ => rfl, Nat.cast_mul, Nat.cast_ofNat]
  have hfilter : ∀ i, (cond (cond (Nat.blt k i) (Nat.blt i (natAt p k)) false)
      (cond (Nat.blt (natAt p i) k) true (Nat.blt (natAt p k) (natAt p i))) false) =
      (decide (k < i ∧ i < p.getD k 0) && decide (p.getD i 0 < k ∨ p.getD k 0 < p.getD i 0)) :=
    fun i => by
      simp only [natAt_eq, blt_eq_decide, Bool.cond_true_left, Bool.cond_false_right,
        Bool.decide_and, Bool.decide_or]
  have hagree : ∀ i, sameBool
      (Nat.beq (Nat.mod (Nat.add (Nat.mul 2 (chordAt p i)) (bit (Nat.blt i (natAt p i)))) 2) 1)
      (boolAt t (Nat.div (Nat.add (Nat.mul 2 (chordAt p i)) (bit (Nat.blt i (natAt p i)))) 2)) =
      (decide (i < p.getD i 0) == t.getD (chordIndex p i) false) := fun i => by
    have := bit_lt (decide (i < p.getD i 0))
    rw [chordAt_eq, natAt_eq, blt_eq_decide, sameBool_eq, boolAt_eq, beq_eq_decide,
      show Nat.mod (Nat.add (Nat.mul 2 (chordIndex p i)) (bit (decide (i < p.getD i 0)))) 2 =
        bit (decide (i < p.getD i 0)) from show (2 * chordIndex p i + _) % 2 = _ by omega,
      show Nat.div (Nat.add (Nat.mul 2 (chordIndex p i)) (bit (decide (i < p.getD i 0)))) 2 =
        chordIndex p i from show (2 * chordIndex p i + _) / 2 = _ by omega]
    cases decide (i < p.getD i 0) <;> simp [bit]
  simp only [Function.comp_def, hagree, hfilter, ← List.countP_eq_length_filter]
  simp only [← List.countP_eq_length_filter] at h0
  exact_mod_cast h0

/-- A planar shadow passes the test. -/
theorem planarShadow_of_isPlanarShadow {p : List ℕ} {t : List Bool} (hp : p.length ≤ 32)
    (hlt : ∀ k < p.length, p.getD k 0 < p.length) (h : IsPlanarShadow p t) :
    planarShadow p t = true := by
  simp only [planarShadow, forceNat_eq, count_eq, beq_eq_decide, decide_eq_true_eq]
  refine Eq.trans ?_ h
  rw [shadowFaces_eq_facesOf (P := packed p) (A := packed (image (fun k => bit (sameBool
    (Nat.blt k (natAt p k)) (boolAt t (chordAt p k)))) (below p.length))) hp hlt
    (fun k hk => ?_) fun k hk => ?_]
  · rfl
  · refine entry_packed _ _ fun a ha => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have := hlt i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
    omega
  · rw [entry_packed _ _ (by
      simp only [image_eq, List.mem_map]
      rintro a ⟨b, -, rfl⟩
      exact (bit_lt _).trans (by norm_num))]
    simp [image_eq, below_eq, hk, chordAt_eq, natAt_eq, boolAt_eq, sameBool_eq, blt_eq_decide]

/-- A tested pairing has all its shadows among the keys. -/
theorem mem_of_pairingTest {n : ℕ} {keys : List (List ℕ × List Bool)} {p : List ℕ}
    {t : List Bool} (h : pairingTest n keys p = true) (hl : IsLeastPairing p)
    (ht : t ∈ boolLists n) (hb : IsBalanced p t) (hplanar : IsPlanarShadow p t)
    (hprime : IsPrimeShadow p t) : (p, t) ∈ keys := by
  simp only [pairingTest, evalNats_eq, forceNat_eq, count_eq, Bool.cond_false_right,
    Bool.cond_true_left, Bool.and_eq_true, Bool.or_eq_true, every_eq, List.all_eq_true] at h
  obtain ⟨⟨hm, hlt⟩, h | h⟩ := h
  · exact absurd hl (not_isLeastPairing_of_notLeast h)
  rw [Nat.ble_eq] at hm
  have hlt' : ∀ k < p.length, p.getD k 0 < p.length := fun k hk => by
    have := hlt (p.getD k 0) (by simp [List.getD_eq_getElem?_getD, hk])
    rwa [blt_eq_decide, decide_eq_true_eq] at this
  have := h t ht
  rw [balanced_of_isBalanced hb, cond_true, planarShadow_of_isPlanarShadow hm hlt' hplanar,
    cond_true, decide_eq_true hprime, Bool.not_true, any_eq, Bool.or_false, List.any_eq_true]
    at this
  obtain ⟨⟨p', t'⟩, hq, he⟩ := this
  rw [Bool.and_eq_true, sameNats_iff, sameBools_iff] at he
  obtain ⟨rfl, rfl⟩ := he
  exact hq

/-- **Covered beginnings give all shadows covered.** -/
theorem subset_of_covers {n : ℕ} {keys : List (List ℕ × List Bool)} :
    ∀ (k a : ℕ), a + k = 2 * n → (∀ acc ∈ pairingPrefixes (2 * n) a, covers n keys k acc = true) →
      ∀ s ∈ shadows n, s ∈ keys
  | 0, a, ha, h, (p, t), hs => by
    simp only [shadows, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq, Prod.mk.injEq] at hs
    obtain ⟨p, ⟨hp, hl⟩, t, ⟨ht, hb, hplanar, hprime⟩, rfl, rfl⟩ := hs
    exact mem_of_pairingTest (h p (ha ▸ hp)) hl ht hb hplanar hprime
  | k + 1, a, ha, h, s, hs => by
    refine subset_of_covers k (a + 1) (by omega) (fun acc hacc => ?_) s hs
    simp only [pairingPrefixes, List.mem_flatMap, List.mem_map] at hacc
    obtain ⟨acc₀, h₀, j, hj, rfl⟩ := hacc
    have h' : every (fun j => evalNats (snoc acc₀ j) (covers n keys k))
        (partners (2 * n) acc₀) = true := h acc₀ h₀
    rw [every_eq, List.all_eq_true, partners_eq] at h'
    simpa [evalNats_eq, snoc_eq] using h' j hj

end VolumeConjecture.Expansion.SignedWord.KernelChecker

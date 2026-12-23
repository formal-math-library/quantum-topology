import Canon.Other.Proofs.Lemmas.Skein.QuarterTwist.Additive
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.Max

/-!
# Offsets of discs and the corrected degree

For a set of ports an offset of the discs makes the parity of the rank, shifted by the offset,
change along every strand and agree at the two ends of every free place of a band. It is a
colouring of the complement of the diagram, so it exists exactly if the diagram meets every loop
of the bands evenly. Offsets add up when diagrams are put above one another. The degree, corrected
by the offset and the inversions of the strands, then adds up too.
-/

namespace Canon.ChordCalculus

variable {β : Type*} {pos disc : β × Bool → ℕ}

/-- The parity of the rank of a port among a list of ports, shifted by the offset of its disc. -/
def portParity (pos disc : β × Bool → ℕ) (c : ℕ → ZMod 2) (S : List (Port β)) (a : Port β) :
    ZMod 2 :=
  (numBelow (S.map (key pos)) (key pos a) : ZMod 2) + c (disc (side a))

/-- The shifted parity changes along the strands of the ports and agrees at the two ends of every
other place. -/
structure IsOffset (pos disc : β × Bool → ℕ) (c : ℕ → ZMod 2) (S : List (Port β)) : Prop where
  mem : ∀ a ∈ S, portParity pos disc c S a + portParity pos disc c S (partner a) = 1
  notMem : ∀ a ∉ S, portParity pos disc c S a + portParity pos disc c S (partner a) = 0

/-- The two ends of every chord have different shifted parity. -/
def IsAlternating (pos disc : β × Bool → ℕ) (c : ℕ → ZMod 2) (l : List (Port β × Port β)) : Prop :=
  ∀ x ∈ l, portParity pos disc c (ends l) x.1 + portParity pos disc c (ends l) x.2 = 1

/-- The first ends of the strands of a diagram. -/
noncomputable def firstEnds (l : List (Port β × Port β)) : Finset (Port β) :=
  open scoped Classical in (ends l).toFinset.filter fun p => p.2 = false

/-- The pairs of strands whose two ends come in opposite orders. -/
noncomputable def strandInversions (pos : β × Bool → ℕ) (l : List (Port β × Port β)) : ZMod 2 :=
  ∑ r ∈ firstEnds l, ∑ r' ∈ firstEnds l,
    if key pos r < key pos r' ∧ key pos (partner r') < key pos (partner r) then 1 else 0

/-- The correction of the degree: inversions of strands, offsets at the chords and offsets at the
second ends of the strands. -/
noncomputable def offsetShift (pos disc : β × Bool → ℕ) (c : ℕ → ZMod 2)
    (l : List (Port β × Port β)) : ZMod 2 :=
  strandInversions pos l + (l.map fun x => c (disc (side x.1))).sum +
    ∑ r ∈ firstEnds l, c (disc (side (partner r)))

/-- The doubling from parities to classes modulo four. -/
def doubleParity : ZMod 2 →+ ZMod 4 where
  toFun x := 2 * (x.val : ZMod 4)
  map_zero' := rfl
  map_add' x y := by revert x y; decide

/-- The corrected degree of a diagram. -/
noncomputable def offsetDegree (pos disc : β × Bool → ℕ) (c : ℕ → ZMod 2)
    (l : List (Port β × Port β)) : ZMod 4 :=
  twistDegree (l.map (Prod.map (key pos) (key pos))) + doubleParity (offsetShift pos disc c l)

lemma doubleParity_natCast (n : ℕ) : doubleParity (n : ZMod 2) = 2 * (n : ZMod 4) := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; rw [map_add, ih, mul_add]; rfl

lemma partner_partner (p : Port β) : partner (partner p) = p := by simp [partner]

lemma ends_map_key (pos : β × Bool → ℕ) (k : List (Port β × Port β)) :
    ends (k.map (Prod.map (key pos) (key pos))) = (ends k).map (key pos) := by
  simp [ends, List.map_flatMap, List.flatMap_map]

variable [DecidableEq β]

lemma firstEnds_eq (l : List (Port β × Port β)) :
    firstEnds l = (ends l).toFinset.filter fun p => p.2 = false := by
  ext; simp [firstEnds]

/-- The ports at the first ends and their other ends are all ports. -/
lemma IsState.sum_ports {l : List (Port β × Port β)} (hl : IsState disc l) {M : Type*}
    [AddCommMonoid M] (h : Port β → M) :
    ∑ t ∈ (ends l).toFinset, h t = ∑ t ∈ firstEnds l, (h t + h (partner t)) := by
  rw [firstEnds_eq, Finset.sum_add_distrib,
    ← Finset.sum_filter_add_sum_filter_not _ (fun p => p.2 = false)]
  congr 1
  refine Finset.sum_nbij' partner partner ?_ ?_ (fun _ _ => partner_partner _)
    (fun _ _ => partner_partner _) (fun t _ => by rw [partner_partner]) <;>
    intro t ht <;> simp only [Finset.mem_filter, List.mem_toFinset] at ht ⊢ <;>
    refine ⟨hl.partner_mem t ht.1, ?_⟩ <;> simpa [partner] using ht.2

omit [DecidableEq β] in
/-- A sum over all ports is a sum over the chords. -/
lemma sum_map_ends {M : Type*} [AddCommMonoid M] (l : List (Port β × Port β)) (f : Port β → M) :
    ((ends l).map f).sum = (l.map fun x => f x.1 + f x.2).sum := by
  induction l with
  | nil => rfl
  | cons x r ih => simp [ih, add_assoc]

omit [DecidableEq β] in
/-- Offsets add up. -/
theorem IsOffset.add {l m : List (Port β × Port β)} {c c' : ℕ → ZMod 2}
    (hlm : (ends (l ++ m)).Nodup) (h : IsOffset pos disc c (ends l))
    (h' : IsOffset pos disc c' (ends m)) : IsOffset pos disc (c + c') (ends (l ++ m)) := by
  have e : ∀ a, portParity pos disc (c + c') (ends (l ++ m)) a =
      portParity pos disc c (ends l) a + portParity pos disc c' (ends m) a := fun a => by
    simp [portParity, numBelow_append, add_add_add_comm]
  rw [ends_append] at hlm
  constructor <;> intro a ha <;> rw [e, e, add_add_add_comm]
  · rw [ends_append, List.mem_append] at ha
    rcases ha with ha | ha
    · rw [h.mem a ha, h'.notMem a fun h2 => (List.nodup_append.1 hlm).2.2 a ha a h2 rfl, add_zero]
    · rw [h'.mem a ha, h.notMem a fun h2 => (List.nodup_append.1 hlm).2.2 a h2 a ha rfl, zero_add]
  · rw [ends_append, List.mem_append, not_or] at ha
    rw [h.notMem a ha.1, h'.notMem a ha.2, add_zero]

omit [DecidableEq β] in
/-- The correction depends on the ports alone. -/
theorem offsetShift_congr {l l' : List (Port β × Port β)} (hl : IsState disc l)
    (hl' : IsState disc l') (h : (ends l).Perm (ends l')) (c : ℕ → ZMod 2) :
    offsetShift pos disc c l = offsetShift pos disc c l' := by
  classical
  have hF : firstEnds l = firstEnds l' := by
    simp only [firstEnds_eq, List.toFinset_eq_of_perm _ _ h]
  have key : ∀ {k : List (Port β × Port β)}, IsState disc k →
      ((ends k).map fun p => (c (disc (side p))).val).sum =
        2 * (k.map fun x => (c (disc (side x.1))).val).sum := fun {k} hk => by
    rw [sum_map_ends, ← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun x hx => by rw [← hk.disc_eq x hx, two_mul])
  have hn := (key hl).symm.trans ((h.map _).sum_eq.trans (key hl'))
  have hcast : ∀ k : List (Port β × Port β), (k.map fun x => c (disc (side x.1))).sum =
      (((k.map fun x => (c (disc (side x.1))).val).sum : ℕ) : ZMod 2) := fun k => by
    rw [Nat.cast_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun x _ => (ZMod.natCast_zmod_val _).symm)
  simp only [offsetShift, strandInversions, hF, hcast, Nat.eq_of_mul_eq_mul_left two_pos hn]

omit [DecidableEq β] in
/-- In a finite set of a linear order the ranks add up to the number of pairs. -/
lemma two_mul_sum_card_lt {α : Type*} [LinearOrder α] (P : Finset α) :
    2 * (∑ b ∈ P, (P.filter (· < b)).card) + P.card = P.card * P.card := by
  induction P using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hmax a h)
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Finset.filter_insert,
      if_neg (lt_irrefl a), Finset.filter_true_of_mem hmax,
      Finset.sum_congr rfl fun b hb => by rw [Finset.filter_insert, if_neg (hmax b hb).not_gt]]
    linarith

/-- The sign of a port. -/
def portSign (pos disc : β × Bool → ℕ) (c : ℕ → ZMod 2) (S : List (Port β)) (a : Port β) :
    ZMod 4 :=
  1 - doubleParity (portParity pos disc c S a)

/-- A parity as a class modulo four. -/
def parityLift (x : ZMod 2) : ZMod 4 := (x.val : ZMod 4)

/-- The signs of the ports below a place. -/
theorem sum_portSign_lt (hpos : Function.Injective pos)
    (hmono : ∀ s t, pos s ≤ pos t → disc s ≤ disc t) {m : List (Port β × Port β)}
    (hm : IsState disc m) (c : ℕ → ZMod 2) (a : Port β) :
    ∑ b ∈ (ends m).toFinset.filter (fun b => key pos b < key pos a),
        portSign pos disc c (ends m) b =
      parityLift (portParity pos disc c (ends m) a) - parityLift (c (disc (side a))) := by
  set P := (ends m).toFinset.filter fun b => key pos b < key pos a with hP
  set v := disc (side a)
  have hrank : ∀ b : Port β, numBelow ((ends m).map (key pos)) (key pos b) =
      ((ends m).toFinset.filter fun s => key pos s < key pos b).card := fun b => by
    rw [numBelow, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (hm.nodup.filter _), List.toFinset_filter]
    congr 1
    ext s
    simp
  have hN : numBelow ((ends m).map (key pos)) (key pos a) = P.card := hrank a
  -- the ranks below add up to the pairs
  have hin : (∑ b ∈ P, numBelow ((ends m).map (key pos)) (key pos b)) * 2 + P.card =
      P.card * P.card := by
    have hkey : (P.image (key pos)).card = P.card :=
      Finset.card_image_of_injective _ (key_injective hpos)
    rw [mul_comm _ 2, ← hkey, ← two_mul_sum_card_lt, hkey,
      Finset.sum_image fun x _ y _ => (key_injective hpos).eq_iff.1]
    congr 2
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [hrank, Finset.filter_image, Finset.card_image_of_injective _ (key_injective hpos), hP,
      Finset.filter_filter]
    refine congrArg Finset.card (Finset.filter_congr fun s _ => ?_)
    exact ⟨fun h => ⟨h.trans (Finset.mem_filter.1 hb).2, h⟩, fun h => h.2⟩
  -- the offsets below
  have hc : ∑ b ∈ P, c (disc (side b)) = (P.card : ZMod 2) * c v := by
    have hle : ∀ b ∈ P, disc (side b) ≤ v := fun b hb => by
      have := (Finset.mem_filter.1 hb).2
      simp only [key, Prod.Lex.toLex_lt_toLex] at this
      exact hmono _ _ (by omega)
    have hsplit : ∀ b ∈ P, c (disc (side b)) =
        c v + (if disc (side b) < v then c (disc (side b)) + c v else 0) := fun b hb => by
      split_ifs with h
      · rw [← add_assoc, add_comm (c v), add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · rw [le_antisymm (hle b hb) (not_lt.1 h), add_zero]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      add_eq_left]
    rw [hP, Finset.sum_filter, ← List.sum_toFinset _ hm.nodup |>.symm, sum_map_ends]
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have hd := hm.disc_eq x hx
    have hlow : ∀ b : Port β, disc (side b) < v → key pos b < key pos a := fun b hb => by
      have : ¬pos (side a) ≤ pos (side b) := fun h => (hmono _ _ h).not_gt hb
      simp only [key, Prod.Lex.toLex_lt_toLex]
      omega
    by_cases h : disc (side x.1) < v
    · rw [if_pos (hlow _ h), if_pos h, if_pos (hlow _ (hd ▸ h)), if_pos (hd ▸ h), ← hd,
        CharTwo.add_self_eq_zero]
    · simp [h, hd ▸ h]
  simp only [portSign, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← map_sum, portParity, Finset.sum_add_distrib, hc, hN]
  rw [← Nat.cast_sum, map_add, doubleParity_natCast]
  have h4 := congrArg (Nat.cast : ℕ → ZMod 4) hin
  push_cast at h4 ⊢
  have key : ∀ (N : ℕ) (z : ZMod 2), (N : ZMod 4) - ((N : ZMod 4) * N - N) - doubleParity (N * z) =
      parityLift (N + z) - parityLift z := by
    intro N
    have : ((N : ZMod 4) : ZMod 4).val % 2 = ((N : ZMod 2)).val := by
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by norm_num)]
    generalize (N : ZMod 4) = n, (N : ZMod 2) = n2 at this ⊢
    revert n n2
    decide
  linear_combination key P.card (c v) - h4

omit [DecidableEq β] in
/-- The signs of a chord or strand with ends of different parity cancel. -/
lemma portSign_add {c : ℕ → ZMod 2} {S : List (Port β)} {a b : Port β}
    (h : portParity pos disc c S a + portParity pos disc c S b = 1) :
    portSign pos disc c S a + portSign pos disc c S b = 0 := by
  rw [portSign, portSign, sub_add_sub_comm, ← map_add, h]
  decide

/-- The pairs of an end of one balanced diagram below an end of another, modulo four. -/
theorem pairsBelow_eq (hpos : Function.Injective pos)
    (hmono : ∀ s t, pos s ≤ pos t → disc s ≤ disc t) {l m : List (Port β × Port β)}
    (hl : IsState disc l) (hm : IsState disc m) (hlm : (ends (l ++ m)).Nodup) {c c' : ℕ → ZMod 2}
    (hc : IsOffset pos disc c (ends l)) (hc' : IsOffset pos disc c' (ends m))
    (bl : IsAlternating pos disc c l) :
    (pairsBelow ((ends l).map (key pos)) ((ends m).map (key pos)) : ZMod 4) =
      doubleParity (∑ a ∈ (ends l).toFinset,
          portParity pos disc c (ends l) a *
              (numBelow ((ends m).map (key pos)) (key pos a) : ZMod 2) +
        ∑ b ∈ (ends m).toFinset,
          portParity pos disc c' (ends m) b *
              (numBelow ((ends l).map (key pos)) (key pos b) : ZMod 2)) := by
  rw [ends_append] at hlm
  set U := (ends l).toFinset with hU
  set T := (ends m).toFinset with hT
  have hne : ∀ a ∈ U, a ∉ ends m := fun a ha hb =>
    (List.nodup_append.1 hlm).2.2 a (List.mem_toFinset.1 ha) a hb rfl
  have hrank : ∀ {k : List (Port β × Port β)}, IsState disc k → ∀ b : Port β,
      numBelow ((ends k).map (key pos)) (key pos b) =
        ∑ s ∈ (ends k).toFinset, if key pos s < key pos b then 1 else 0 := fun {k} hk b => by
    rw [numBelow, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (hk.nodup.filter _), List.toFinset_filter, Finset.sum_boole]
    push_cast
    congr 1
    ext s
    simp
  have hS : pairsBelow ((ends l).map (key pos)) ((ends m).map (key pos)) =
      ∑ b ∈ T, ∑ a ∈ U, if key pos a < key pos b then 1 else 0 := by
    rw [pairsBelow, List.map_map, ← List.sum_toFinset _ hm.nodup]
    exact Finset.sum_congr rfl fun b _ => hrank hl b
  set q := portParity pos disc c (ends l)
  set q' := portParity pos disc c' (ends m)
  -- the signed count vanishes
  have hzero : ∑ a ∈ U, ∑ b ∈ T, (portSign pos disc c (ends l) a *
      portSign pos disc c' (ends m) b * if key pos a < key pos b then (1 : ZMod 4) else 0) = 0 := by
    have htot : ∑ b ∈ T, portSign pos disc c' (ends m) b = 0 := by
      rw [hT, hm.sum_ports]
      exact Finset.sum_eq_zero fun t ht => portSign_add
        (hc'.mem t (List.mem_toFinset.1
            (by rw [firstEnds_eq] at ht; exact (Finset.mem_filter.1 ht).1)))
    have hG : ∀ a ∈ U, ∑ b ∈ T, (portSign pos disc c' (ends m) b *
        if key pos a < key pos b then (1 : ZMod 4) else 0) =
        parityLift (c' (disc (side a))) - parityLift (q' a) := by
      intro a ha
      have h1 : ∑ b ∈ T, (portSign pos disc c' (ends m) b *
          if key pos a < key pos b then (1 : ZMod 4) else 0) +
          ∑ b ∈ T.filter (fun b => key pos b < key pos a), portSign pos disc c' (ends m) b = 0 := by
        rw [Finset.sum_filter, ← Finset.sum_add_distrib]
        refine (Finset.sum_congr rfl fun b hb => ?_).trans htot
        rcases lt_or_gt_of_ne (show key pos a ≠ key pos b from fun e => hne a ha
          ((key_injective hpos e).symm ▸ List.mem_toFinset.1 hb)) with h | h <;> simp [h, h.not_gt]
      rw [eq_neg_of_add_eq_zero_left h1, hT, sum_portSign_lt hpos hmono hm c' a, neg_sub]
    calc _ = ∑ a ∈ U, portSign pos disc c (ends l) a *
          (parityLift (c' (disc (side a))) - parityLift (q' a)) :=
          Finset.sum_congr rfl fun a ha => by
            rw [← hG a ha, Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
      _ = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        refine sub_eq_zero.2 (Eq.trans ?_ (Eq.symm ?_) (b := 0))
        · rw [hU, ← List.sum_toFinset _ hl.nodup |>.symm, sum_map_ends]
          refine List.sum_eq_zero fun y hy => ?_
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
          rw [← hl.disc_eq x hx, ← add_mul, portSign_add (bl x hx), zero_mul]
        · rw [hU, hl.sum_ports]
          refine Finset.sum_eq_zero fun t ht => ?_
          rw [firstEnds_eq, Finset.mem_filter] at ht
          have e : q' (partner t) = q' t := by
            have := hc'.notMem t (hne t ht.1)
            rwa [CharTwo.add_eq_zero, eq_comm] at this
          rw [e, ← add_mul, portSign_add (hc.mem t (List.mem_toFinset.1 ht.1)), zero_mul]
  -- parities instead of signs
  have hexp : ∀ x y : ZMod 2, (1 - doubleParity x) * (1 - doubleParity y) = 1 - doubleParity x -
      doubleParity y := by decide
  simp only [portSign, hexp, sub_mul, one_mul, Finset.sum_sub_distrib] at hzero
  have h1 : ∑ a ∈ U, ∑ b ∈ T, doubleParity (q a) *
      (if key pos a < key pos b then (1 : ZMod 4) else 0) =
      doubleParity (∑ a ∈ U, q a * (numBelow ((ends m).map (key pos)) (key pos a) : ZMod 2)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hpar : (∑ b ∈ T, if key pos a < key pos b then (1 : ZMod 2) else 0) =
        (numBelow ((ends m).map (key pos)) (key pos a) : ZMod 2) := by
      rw [hrank hm a, ← CharTwo.add_eq_zero, Nat.cast_sum, ← Finset.sum_add_distrib]
      calc _ = ∑ b ∈ T, (1 : ZMod 2) := Finset.sum_congr rfl fun b hb => by
            rcases lt_or_gt_of_ne (show key pos a ≠ key pos b from fun e => hne a ha
              ((key_injective hpos e).symm ▸ List.mem_toFinset.1 hb)) with h | h <;> simp
                  [h, h.not_gt]
        _ = 0 := by
            rw [Finset.sum_const, nsmul_one, hT, List.toFinset_card_of_nodup hm.nodup, length_ends]
            push_cast
            rw [CharTwo.two_eq_zero (R := ZMod 2), zero_mul]
    rw [← hpar, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  have h2 : ∑ a ∈ U, ∑ b ∈ T, doubleParity (q' b) *
      (if key pos a < key pos b then (1 : ZMod 4) else 0) =
      doubleParity (∑ b ∈ T, q' b * (numBelow ((ends l).map (key pos)) (key pos b) : ZMod 2)) := by
    rw [Finset.sum_comm, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hrank hl b, Nat.cast_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  rw [hS, map_add, ← h1, ← h2, Finset.sum_comm]
  push_cast
  linear_combination hzero

omit [DecidableEq β] in
/-- The corrected degree of one balanced diagram above another is the sum. -/
theorem offsetDegree_append (hpos : Function.Injective pos)
    (hmono : ∀ s t, pos s ≤ pos t → disc s ≤ disc t) {l m : List (Port β × Port β)}
    (hl : IsState disc l) (hm : IsState disc m) (hlm : (ends (l ++ m)).Nodup) {c c' : ℕ → ZMod 2}
    (hc : IsOffset pos disc c (ends l)) (hc' : IsOffset pos disc c' (ends m))
    (bl : IsAlternating pos disc c l) (bm : IsAlternating pos disc c' m) :
    offsetDegree pos disc (c + c') (l ++ m) =
      offsetDegree pos disc c l + offsetDegree pos disc c' m := by
  classical
  have hn : (ends ((l ++ m).map (Prod.map (key pos) (key pos)))).Nodup := by
    rw [ends_map_key]
    exact hlm.map (key_injective hpos)
  rw [List.map_append] at hn
  simp only [offsetDegree, List.map_append, twistDegree_append hn, ends_map_key,
    pairsBelow_eq hpos hmono hl hm hlm hc hc' bl]
  suffices h : (∑ a ∈ (ends l).toFinset,
        portParity pos disc c (ends l) a * (numBelow ((ends m).map (key pos)) (key pos a) : ZMod 2)
            +
      ∑ b ∈ (ends m).toFinset,
        portParity pos disc c' (ends m) b *
            (numBelow ((ends l).map (key pos)) (key pos b) : ZMod 2)) +
      offsetShift pos disc (c + c') (l ++ m) =
      offsetShift pos disc c l + offsetShift pos disc c' m by
    have h' := congrArg doubleParity h
    simp only [map_add] at h' ⊢
    linear_combination h'
  set U := (ends l).toFinset with hU
  set T := (ends m).toFinset with hT
  rw [ends_append] at hlm
  have hne : ∀ a ∈ U, a ∉ ends m := fun a ha hb =>
    (List.nodup_append.1 hlm).2.2 a (List.mem_toFinset.1 ha) a hb rfl
  have hmemF : ∀ {k : List (Port β × Port β)} {r : Port β}, r ∈ firstEnds k → r ∈ ends k :=
    fun {k r} hr => by rw [firstEnds_eq] at hr; exact List.mem_toFinset.1 (Finset.mem_filter.1 hr).1
  have hrank : ∀ {k : List (Port β × Port β)}, IsState disc k → ∀ a : Port β,
      (numBelow ((ends k).map (key pos)) (key pos a) : ZMod 2) = ∑ s ∈ firstEnds k,
        ((if key pos s < key pos a then 1 else 0) +
          if key pos (partner s) < key pos a then 1 else 0) := fun {k} hk a => by
    rw [← hk.sum_ports fun s => if key pos s < key pos a then (1 : ZMod 2) else 0, numBelow,
      List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (hk.nodup.filter _), List.toFinset_filter, Finset.sum_boole]
    congr 2
    ext s
    simp
  -- a weight that is the same at both ends of the chords adds up to zero
  have hpair : ∀ {k : List (Port β × Port β)}, IsState disc k → ∀ d : ℕ → ZMod 2,
      ∑ r ∈ firstEnds k, (d (disc (side r)) + d (disc (side (partner r)))) = 0 := by
    intro k hk d
    rw [← hk.sum_ports fun r => d (disc (side r)), ← List.sum_toFinset _ hk.nodup |>.symm,
      sum_map_ends]
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    rw [hk.disc_eq x hx, CharTwo.add_self_eq_zero]
  -- the ranks at the ports of one diagram, weighted by its parities
  have hq : ∀ {k k' : List (Port β × Port β)} {d d' : ℕ → ZMod 2}, IsState disc k →
      IsOffset pos disc d (ends k) → IsOffset pos disc d' (ends k') → IsAlternating pos disc d k →
      (∀ a ∈ (ends k).toFinset, a ∉ ends k') →
      ∑ a ∈ (ends k).toFinset,
          portParity pos disc d (ends k) a *
              (numBelow ((ends k').map (key pos)) (key pos a) : ZMod 2) =
        ∑ r ∈ firstEnds k, portParity pos disc d' (ends k') r +
          (k.map fun x => d' (disc (side x.1))).sum := by
    intro k k' d d' hk hd hd' hb hout
    have e : ∀ a : Port β, (numBelow ((ends k').map (key pos)) (key pos a) : ZMod 2) =
        portParity pos disc d' (ends k') a + d' (disc (side a)) := fun a => by
      rw [portParity, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    simp only [e, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [hk.sum_ports]
      refine Finset.sum_congr rfl fun r hr => ?_
      have h' := hd'.notMem r (hout r (List.mem_toFinset.2 (hmemF hr)))
      rw [CharTwo.add_eq_zero] at h'
      rw [← h', ← add_mul, hd.mem r (hmemF hr), one_mul]
    · rw [← List.sum_toFinset _ hk.nodup |>.symm, sum_map_ends]
      refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
      rw [← hk.disc_eq x hx, ← add_mul, hb x hx, one_mul]
  have hsecond : ∑ r ∈ firstEnds m, portParity pos disc c (ends l) r =
      ∑ r ∈ firstEnds m, portParity pos disc c (ends l) (partner r) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have h' := hc.notMem r fun h' => hne r (List.mem_toFinset.2 h') (hmemF hr)
    rwa [CharTwo.add_eq_zero] at h'
  rw [hq hl hc hc' bl hne, hq hm hc' hc bm fun a ha hb => hne a (List.mem_toFinset.2 hb)
    (List.mem_toFinset.1 ha), hsecond]
  have hF : firstEnds (l ++ m) = firstEnds l ∪ firstEnds m := by
    simp only [firstEnds_eq, ends_append, List.toFinset_append, Finset.filter_union]
  have hFd : Disjoint (firstEnds l) (firstEnds m) :=
    Finset.disjoint_left.2 fun r hr hr' => hne r (List.mem_toFinset.2 (hmemF hr)) (hmemF hr')
  have hcross : ∑ r ∈ firstEnds l, ∑ r' ∈ firstEnds m,
      ((if key pos r < key pos r' ∧ key pos (partner r') < key pos (partner r) then (1 : ZMod 2)
          else 0) +
        if key pos r' < key pos r ∧ key pos (partner r) < key pos (partner r') then 1 else 0) =
      ∑ r ∈ firstEnds l, (numBelow ((ends m).map (key pos)) (key pos r) : ZMod 2) +
        ∑ r' ∈ firstEnds m, (numBelow ((ends l).map (key pos)) (key pos (partner r')) : ZMod 2) :=
            by
    simp only [hrank hl, hrank hm]
    rw [Finset.sum_comm (s := firstEnds m), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r' hr' => ?_
    have n1 : key pos r ≠ key pos r' := fun e => hne r (List.mem_toFinset.2 (hmemF hr))
      ((key_injective hpos e).symm ▸ hmemF hr')
    have n2 : key pos (partner r) ≠ key pos (partner r') := fun e =>
      n1 (congrArg (key pos)
          (by simpa [partner_partner] using congrArg partner (key_injective hpos e)))
    have n3 : key pos r ≠ key pos (partner r') := fun e => hne r (List.mem_toFinset.2 (hmemF hr))
      ((key_injective hpos e).symm ▸ hm.partner_mem _ (hmemF hr'))
    rcases lt_or_gt_of_ne n1 with a₁ | a₁ <;> rcases lt_or_gt_of_ne n2 with a₂ | a₂ <;>
      rcases lt_or_gt_of_ne n3 with a₃ | a₃ <;>
      simp [a₁, a₁.not_gt, a₂, a₂.not_gt, a₃, a₃.not_gt] <;> decide
  have hinv : strandInversions pos (l ++ m) = strandInversions pos l + strandInversions pos m +
      ∑ r ∈ firstEnds l, ∑ r' ∈ firstEnds m,
        ((if key pos r < key pos r' ∧ key pos (partner r') < key pos (partner r) then (1 : ZMod 2)
            else 0) +
          if key pos r' < key pos r ∧ key pos (partner r) < key pos (partner r') then 1 else 0) :=
              by
    simp only [strandInversions, hF, Finset.sum_union hFd, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := firstEnds m) (t := firstEnds l)]
    ring
  have p1 := hpair hl c'
  have p2 := hpair hm c
  rw [Finset.sum_add_distrib] at p1 p2
  simp only [offsetShift]
  rw [hinv, hcross]
  simp only [hF, Finset.sum_union hFd, portParity,
    Finset.sum_add_distrib, List.map_append, List.sum_append, Pi.add_apply, List.sum_map_add]
  linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero (R := ZMod 2)])) p1

end Canon.ChordCalculus

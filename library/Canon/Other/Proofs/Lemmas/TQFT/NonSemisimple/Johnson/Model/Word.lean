import Canon.Other.Proofs.Lemmas.QuantumInvariant.Encircling.Diagram
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Pieces

/-!
# The sliced word of the model graph

Read upwards, the model graph is: the two lower coupons; what is put round the legs through the
points; their maxima, the innermost first; for each hole below the pair a circle round the middle
pair of strands and the maxima of its loop and of the mirror of the loop; the circle of the pair and
the two upper coupons; the same handles for the holes above.

## Main definitions

* `Canon.JohnsonModel.holes`: holes between two bounds, from the top.
* `Canon.JohnsonModel.Colouring.rowEnds`: the strands of some holes and their mirror.
* `Canon.JohnsonModel.word`: the slices.

## Main results

* `Canon.JohnsonModel.isPath_word`: they compose to a closed diagram.
-/

noncomputable section

namespace Canon.JohnsonModel

open SlicedTangle

universe u v

/-! ### Holes from the top -/

/-- The holes `i` with `a ≤ i < b`, the highest first. -/
def holes (l : Layout) (a b : ℕ) : List (Fin l.genus) :=
  ((List.finRange l.genus).filter fun i : Fin l.genus => decide (a ≤ i.1 ∧ i.1 < b)).reverse

variable {l : Layout} {a b : ℕ}

@[simp] lemma mem_holes {i : Fin l.genus} : i ∈ holes l a b ↔ a ≤ i.1 ∧ i.1 < b := by
  simp [holes]

lemma pairwise_holes : (holes l a b).Pairwise fun i j => j < i := by
  rw [holes, List.pairwise_reverse]
  exact (List.pairwise_lt_finRange _).filter _

lemma holes_eq_nil (h : b ≤ a) : holes l a b = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun i hi => by
    have := mem_holes.1 hi
    omega

/-- Decreasing lists with the same holes are equal. -/
lemma eq_holes {s : List (Fin l.genus)} (hs : s.Pairwise fun i j => j < i)
    (hm : ∀ i, i ∈ s ↔ a ≤ i.1 ∧ i.1 < b) : s = holes l a b := by
  refine List.Perm.eq_of_pairwise (le := fun i j => j < i)
    (fun i j _ _ h h' => absurd h h'.asymm) hs pairwise_holes
    ((List.perm_ext_iff_of_nodup (hs.imp fun h => h.ne') (pairwise_holes.imp fun h => h.ne')).2
      fun i => by rw [hm, mem_holes])

lemma holes_eq_append_singleton (hab : a < b) (ha : a < l.genus) :
    holes l a b = holes l (a + 1) b ++ [⟨a, ha⟩] := by
  refine (eq_holes (List.pairwise_append.2
    ⟨pairwise_holes, List.pairwise_singleton _ _, fun i hi j hj => ?_⟩) fun i => ?_).symm
  · obtain rfl := List.mem_singleton.1 hj
    exact Fin.lt_def.2 (mem_holes.1 hi).1
  · simp only [List.mem_append, mem_holes, List.mem_singleton, Fin.ext_iff]
    omega

lemma holes_eq_ofFn (hb : b ≤ l.genus) :
    holes l a b = List.ofFn fun j : Fin (b - a) => (⟨b - 1 - j, by omega⟩ : Fin l.genus) := by
  refine (eq_holes (List.pairwise_ofFn.2 fun i j h => Fin.lt_def.2 ?_) fun i => ?_).symm
  · have := i.2; have := j.2; have : i.1 < j.1 := h
    simp only
    omega
  · simp only [List.mem_ofFn, Fin.ext_iff]
    exact ⟨fun ⟨j, hj⟩ => by have := j.2; omega,
      fun h => ⟨⟨b - 1 - i.1, by omega⟩, by simp only; omega⟩⟩

/-! ### Rows -/

namespace Colouring

variable {κ : Type u} (C : Colouring l κ)

/-- The two legs of each hole of a list. -/
def legPairs (s : List (Fin l.genus)) : List (TangleEnd κ) :=
  s.flatMap fun i => [C.legEnd i false, C.legEnd i true]

/-- A row of strands followed by its mirror. -/
def rowEnds (s : List (TangleEnd κ)) : List (TangleEnd κ) := s ++ mirrorEnds s

/-- The strands of the spine below the maxima of the points from `k` on. -/
def pointRow (k : ℕ) : List (TangleEnd κ) :=
  C.legPairs (holes l 0 (l.pair + 1)) ++ (List.ofFn C.point).take k

lemma legPairs_holes (hab : a < b) (ha : a < l.genus) :
    C.legPairs (holes l a b) =
      C.legPairs (holes l (a + 1) b) ++ [C.legEnd ⟨a, ha⟩ false, C.legEnd ⟨a, ha⟩ true] := by
  rw [holes_eq_append_singleton hab ha]
  simp [legPairs]

lemma legPairs_eq_ofFn (hb : b ≤ l.genus) :
    C.legPairs (holes l a b) = List.ofFn fun j : Fin (2 * (b - a)) =>
      C.legEnd ⟨b - 1 - j / 2, by omega⟩ (j.1 % 2 == 1) := by
  have h : ∀ (m : ℕ) (f : ℕ → Bool → TangleEnd κ),
      (List.range m).flatMap (fun j => [f j false, f j true]) =
        (List.range (2 * m)).map fun j => f (j / 2) (j % 2 == 1) := fun m f => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ,
        show 2 * m + 2 = 2 * m + 1 + 1 from rfl, List.range_succ (n := 2 * m + 1),
        List.range_succ (n := 2 * m)]
      simp [show (2 * m + 1) / 2 = m by omega]
  let f : ℕ → Bool → TangleEnd κ := fun j s =>
    if hj : b - 1 - j < l.genus then C.legEnd ⟨b - 1 - j, hj⟩ s else C.right
  have e1 : C.legPairs (holes l a b) =
      (List.range (b - a)).flatMap fun j => [f j false, f j true] := by
    rw [legPairs, holes_eq_ofFn hb, ← List.map_coe_finRange_eq_range, List.flatMap_map,
      List.ofFn_eq_map, List.flatMap_map]
    refine List.flatMap_congr fun j _ => ?_
    have := j.2
    simp [f, show b - 1 - j.1 < l.genus by omega]
  rw [e1, h, ← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
  refine List.map_congr_left fun j _ => ?_
  have := j.2
  simp [f, show b - 1 - j.1 / 2 < l.genus by omega]

lemma lowerEnds_eq : C.lowerEnds = C.pointRow l.points := by
  rw [pointRow, List.take_of_length_le (by simp), lowerEnds,
    C.legPairs_eq_ofFn (show l.pair + 1 ≤ l.genus from l.pair_lt),
    List.ofFn_congr (show 2 * l.pair + 2 = 2 * (l.pair + 1 - 0) by omega)]
  simp only [Nat.add_sub_cancel]
  rfl

lemma middleEnds_eq : C.middleEnds = C.legPairs (holes l l.pair (l.pair + 1)) := by
  rw [legPairs_holes C (Nat.lt_succ_self _) l.pair_lt, holes_eq_nil le_rfl]
  rfl

lemma upperEnds_eq : C.upperEnds = C.legPairs (holes l (l.pair + 1) l.genus) := by
  rw [upperEnds, C.legPairs_eq_ofFn le_rfl,
    List.ofFn_congr (show 2 * (l.genus - 1 - l.pair) = 2 * (l.genus - (l.pair + 1)) by omega)]
  rfl

lemma pointRow_zero : C.pointRow 0 = C.legPairs (holes l 0 (l.pair + 1)) := by
  simp [pointRow]

lemma pointRow_succ {k : ℕ} (hk : k < l.points) :
    C.pointRow (k + 1) = C.pointRow k ++ [C.point ⟨k, hk⟩] := by
  simp [pointRow, List.take_add_one, hk]

end Colouring

/-! ### The word -/

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  (C : Colouring l κ)

/-- The maxima of the points below `k`, the innermost first. -/
def pointCaps : ℕ → List (Slice κ Coupon)
  | 0 => []
  | k + 1 =>
    (if h : k < l.points then
      [⟨C.pointRow k, .cap (C.point ⟨k, h⟩), Colouring.mirrorEnds (C.pointRow k)⟩] else []) ++
      pointCaps k

/-- The circle round the right leg of hole `i` and its mirror, between the strands `s` and the left
leg on the one side and their mirror on the other. -/
def circleWord (i : Fin l.genus) (s : List (TangleEnd κ)) : List (Slice κ Coupon) :=
  (encirclingWord true [C.legEnd i true, (C.legEnd i true).flip] (C.circle i)).map
    (Slice.whisker · (s ++ [C.left i]) (Colouring.mirrorEnds (s ++ [C.left i])))

/-- The circle of hole `i` and the maxima of its loop and of the mirror, between the strands `s` and
their mirror. -/
def handleWord (i : Fin l.genus) (s : List (TangleEnd κ)) : List (Slice κ Coupon) :=
  circleWord C i s ++
    [⟨s, .cap (C.left i), [C.left i, (C.left i).flip] ++ Colouring.mirrorEnds s⟩,
      ⟨s, .cap (C.left i), Colouring.mirrorEnds s⟩]

/-- The handles of the holes from `a` on below `b`, among those below `top`. -/
def handlesWord (a top : ℕ) : ℕ → List (Slice κ Coupon)
  | 0 => []
  | b + 1 =>
    if h : a ≤ b ∧ b < l.genus then
      handlesWord a top b ++ handleWord C ⟨b, h.2⟩ (C.legPairs (holes l (b + 1) top))
    else []

variable (B : Boxes C Coupon)

/-- The slices of the model graph, with the slices `mid` between the lower coupons and the maxima
of the points. -/
def word (mid : List (Slice κ Coupon)) : List (Slice κ Coupon) :=
  [⟨[], .coupon B.lower, []⟩, ⟨C.lowerEnds, .coupon B.lowerMirror, []⟩] ++ mid ++
    pointCaps C l.points ++ handlesWord C 0 (l.pair + 1) l.pair ++
      circleWord C ⟨l.pair, l.pair_lt⟩ [] ++
        [⟨[], .coupon B.upper, Colouring.mirrorEnds C.middleEnds⟩,
          ⟨C.upperEnds, .coupon B.upperMirror, []⟩] ++
          handlesWord C (l.pair + 1) l.genus l.genus

lemma isPath_pointCaps : ∀ k ≤ l.points,
    IsPath (Coupon := Coupon) (Colouring.rowEnds (C.pointRow k)) (pointCaps C k)
      (Colouring.rowEnds (C.pointRow 0))
  | 0, _ => rfl
  | k + 1, hk => by
    have hk' : k < l.points := hk
    rw [pointCaps, dif_pos hk']
    refine ⟨?_, ?_⟩
    · simp [Slice.src, Generator.src, Colouring.rowEnds, C.pointRow_succ hk',
        Colouring.mirrorEnds]
    · simpa [Slice.tgt, Generator.tgt, Colouring.rowEnds] using isPath_pointCaps k hk'.le

lemma isPath_circleWord (i : Fin l.genus) (s : List (TangleEnd κ)) :
    IsPath (Coupon := Coupon)
      (Colouring.rowEnds (s ++ [C.legEnd i false, C.legEnd i true])) (circleWord C i s)
      (Colouring.rowEnds (s ++ [C.legEnd i false, C.legEnd i true])) := by
  have e : Colouring.rowEnds (s ++ [C.legEnd i false, C.legEnd i true]) = (s ++ [C.left i]) ++
      ([C.legEnd i true, (C.legEnd i true).flip] ++
        Colouring.mirrorEnds (s ++ [C.left i])) := by
    simp [Colouring.rowEnds, Colouring.mirrorEnds, Colouring.legEnd]
  rw [e]
  exact (isPath_encirclingWord true _ (C.circle i)).whisker _ _

lemma isPath_handleWord {i : Fin l.genus} (hi : i.1 ≠ l.pair) (s : List (TangleEnd κ)) :
    IsPath (Coupon := Coupon)
      (Colouring.rowEnds (s ++ [C.legEnd i false, C.legEnd i true])) (handleWord C i s)
      (Colouring.rowEnds s) := by
  refine (isPath_circleWord C i s).append ⟨?_, ?_, ?_⟩ <;>
    simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt, Colouring.rowEnds,
      Colouring.mirrorEnds, hi, Colouring.legEnd, IsPath]

lemma isPath_handlesWord {top : ℕ} : ∀ {b : ℕ}, a ≤ b → b ≤ top → top ≤ l.genus →
    (∀ i, a ≤ i → i < b → i ≠ l.pair) →
    IsPath (Coupon := Coupon) (Colouring.rowEnds (C.legPairs (holes l a top)))
      (handlesWord C a top b) (Colouring.rowEnds (C.legPairs (holes l b top)))
  | 0, hab, _, _, _ => by
    obtain rfl : a = 0 := by omega
    rfl
  | b + 1, hab, hb, htop, hne => by
    rcases hab.eq_or_lt with rfl | hab
    · rw [handlesWord, dif_neg (by omega)]
      rfl
    · have hb' : b < l.genus := by omega
      rw [handlesWord, dif_pos ⟨by omega, hb'⟩]
      refine (isPath_handlesWord (by omega) (by omega) htop fun i h h' =>
        hne i h (by omega)).append ?_
      rw [C.legPairs_holes (show b < top by omega) hb']
      exact isPath_handleWord C (hne b (by omega) (Nat.lt_succ_self b)) _

/-- The word is a closed diagram. -/
theorem isPath_word {mid : List (Slice κ Coupon)}
    (hmid : IsPath (Colouring.rowEnds C.lowerEnds) mid (Colouring.rowEnds C.lowerEnds)) :
    IsPath [] (word C B mid) [] := by
  have hg : l.pair + 1 ≤ l.genus := l.pair_lt
  refine IsPath.append (t := Colouring.rowEnds (C.legPairs (holes l (l.pair + 1) l.genus))) ?_ ?_
  · refine IsPath.append (t := Colouring.rowEnds (C.legPairs (holes l l.pair (l.pair + 1)))) ?_ ?_
    · refine IsPath.append (t := Colouring.rowEnds (C.legPairs (holes l l.pair (l.pair + 1)))) ?_ ?_
      · refine IsPath.append (t := Colouring.rowEnds (C.legPairs (holes l 0 (l.pair + 1)))) ?_
          (isPath_handlesWord C (Nat.zero_le _) (Nat.le_succ _) hg fun i _ h => h.ne)
        rw [← C.pointRow_zero]
        refine IsPath.append (IsPath.append (t := Colouring.rowEnds C.lowerEnds) ⟨?_, ?_,
          ?_⟩ hmid) ?_
        · simp [Slice.src, Generator.src]
        · simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt]
        · simp [Slice.tgt, Generator.tgt, IsPath, Colouring.rowEnds]
        · rw [C.lowerEnds_eq]
          exact isPath_pointCaps C _ le_rfl
      · have := isPath_circleWord (Coupon := Coupon) C ⟨l.pair, l.pair_lt⟩ []
        rwa [C.legPairs_holes (Nat.lt_succ_self _) l.pair_lt, holes_eq_nil le_rfl]
    · refine ⟨?_, ?_, ?_⟩ <;>
        simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt, Colouring.rowEnds,
          ← C.middleEnds_eq, ← C.upperEnds_eq, IsPath]
  · have := isPath_handlesWord (Coupon := Coupon) C (a := l.pair + 1) (top := l.genus)
      hg le_rfl le_rfl fun i h _ => by omega
    simpa [holes_eq_nil le_rfl, Colouring.legPairs, Colouring.rowEnds, Colouring.mirrorEnds]
      using this

/-- The diagram of the model graph. -/
def diagram : SlicedTangle κ Coupon [] [] := ⟨word C B [], isPath_word C B rfl⟩

end Canon.JohnsonModel

end

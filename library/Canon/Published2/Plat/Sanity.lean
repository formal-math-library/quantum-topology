import Canon.Braid.Plat.Sanity
import Canon.Lemmas.Braid.Basic
import Canon.Published2.LayeredTangle.Braid
import Canon.Published2.Plat
import Canon.Published2.SlicedTangle.Sanity

/-!
# Tests of plats and of the Hilden subgroup

* The rows of a braid word are those of its layered diagram with directed strands.
* Words of one braid have isotopic half plats, so whether a braid lies in the Hilden subgroup can be
  seen on any word of it, below any other braid.
* The generators of Hilden and Birman lie in the Hilden subgroup, the middle generator on four
  strands does not, and on two strands the subgroup is the whole braid group.
* For links the diagrams in plat form are the plat closures of braid words, and they do not change
  when braids of the Hilden subgroup are added below.
* Two circles and a strand are presented by plats; a diagram that is not in plat form, and a plat
  that does not present a circle.
-/

namespace Published2.Plat

namespace Test

open Diagram Diagram.Sliced SlicedTangle SlicedTangle.Test Braid

variable {N n : ℕ}

/-- The rows of the word `σ₀ σ₂⁻¹` on four strands. -/
theorem braidRows_example : braidRows (N := 4) [(0, true), (2, false)] =
    [[.crossPos, .id, .id], [.id, .id, .crossNeg]] :=
  rfl

/-- The half plat of the word `σ₀ σ₁⁻¹` on four strands: the first letter is at the top. -/
theorem halfPlat_example : (halfPlat (n := 2) [(0, true), (1, false)]).1 =
    [[.crossPos, .id, .id], [.id, .crossNeg, .id], [.min, .min]] :=
  rfl

/-- The rows of a braid word are the rows of its layered diagram, whatever the directions of the
strands are. -/
theorem rows_braid (t : Fin N → Bool) (w : List (Fin (N - 1) × Bool)) :
    rows (LayeredTangle.braid t w) = braidRows w := by
  induction w generalizing t with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨i, o⟩ := x
    have hi : min i.1 N = i := by omega
    have hi' : N - (i.1 + 2) = N - 2 - i := by omega
    simp only [LayeredTangle.braid, rows_append, ih]
    cases o <;> simp [rows, braidRows, CautisKamnitzer.layerRow, Sliced.pad, hi, hi',
      CautisKamnitzer.elementaryPiece, Layered.Piece.cross]

/-! ### Braid words of one braid -/

theorem isSliced_braidRows : ∀ w : List (Fin (N - 1) × Bool), IsSliced (braidRows w) N N
  | [] => rfl
  | x :: w => by
    have h : ∀ c, simpleEnds (Sliced.pad x.1 (N - 2 - x.1)
        [if x.2 then .crossPos else .crossNeg]) c = N := by
      intro c
      have := x.1.2
      rw [ends_pad]
      obtain ⟨i, _ | _⟩ := x <;> simp [simpleEnds, Elementary.ends] <;> omega
    exact ⟨h true, (h false).symm ▸ isSliced_braidRows w⟩

/-- The tangle of a braid word. -/
def tangle (w : List (Fin (N - 1) × Bool)) : StripTangle N :=
  .mk (braidRows w) (isSliced_braidRows w)

theorem tangle_append (v w : List (Fin (N - 1) × Bool)) :
    tangle (v ++ w) = tangle v * tangle w := by
  simp only [tangle, braidRows, List.map_append]
  rfl

theorem tangle_eq_of_regularEq {v w : List (Fin (N - 1) × Bool)}
    (h : RegularEq N N (braidRows v) (braidRows w)) : tangle v = tangle w :=
  h.sameTangle.2.2

/-- The row of a crossing between `l` strands on the left and `r` strands on the right. -/
theorem braidRows_cons {l r : ℕ} (h : l < l + 2 + r - 1) (o : Bool)
    (w : List (Fin (l + 2 + r - 1) × Bool)) : braidRows ((⟨l, h⟩, o) :: w) =
      Sliced.pad l r [if o then .crossPos else .crossNeg] :: braidRows w := by
  have : l + 2 + r - 2 - l = r := by omega
  simp [braidRows, this]

theorem tangle_cancel (i : Fin (N - 1)) (o : Bool) : tangle [(i, o)] * tangle [(i, !o)] = 1 := by
  obtain ⟨l, hl⟩ := i
  obtain ⟨r, rfl⟩ : ∃ r, N = l + 2 + r := ⟨N - 2 - l, by omega⟩
  have h : Sliced.pad l r [.id, .id] = List.replicate (l + 2 + r) Elementary.id := by
    simp [Sliced.pad, List.replicate_add]
  rw [← tangle_append]
  refine tangle_eq_of_regularEq (w := []) (.trans ?_ (regularEq_strands _))
  have h₁ := isSliced_braidRows [(⟨l, hl⟩, o), (⟨l, hl⟩, !o)]
  simp only [List.singleton_append, braidRows_cons] at h₁ ⊢
  rw [← h]
  exact regularEq_of_local (L := [[if o then .crossPos else .crossNeg],
    [if !o then .crossPos else .crossNeg]]) (M := [[.id, .id]])
    (Or.inl (by cases o <;> decide)) l r h₁
    (by simpa [h] using StripTangleSanity.isSliced_replicate_id (l + 2 + r))

/-- Crossings of different strands commute. -/
theorem tangle_comm (i j : Fin (N - 1)) (h : i.1 + 2 ≤ j.1) (o o' : Bool) :
    tangle [(i, o)] * tangle [(j, o')] = tangle [(j, o')] * tangle [(i, o)] := by
  obtain ⟨l, hl⟩ := i
  obtain ⟨j, hj⟩ := j
  simp only at h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨r, rfl⟩ : ∃ r, N = l + 2 + k + 2 + r := ⟨N - 2 - (l + 2 + k), by omega⟩
  simp only [← tangle_append]
  refine tangle_eq_of_regularEq ?_
  have e₁ : l + 2 + k + 2 + r - 2 - l = k + 2 + r := by omega
  have e₂ : l + 2 + k + 2 + r - 2 - (l + 2 + k) = r := by omega
  have h := regularEq_exchange l k r (if o then .crossPos else .crossNeg)
    (if o' then .crossPos else .crossNeg)
  have e : ∀ (o b : Bool), (if o then Elementary.crossPos else .crossNeg).ends b = 2 := by decide
  simpa [braidRows, e, e₁, e₂] using h

/-- The braid relation. -/
theorem tangle_braid (i j : Fin (N - 1)) (h : i.1 + 1 = j.1) :
    tangle [(i, true)] * tangle [(j, true)] * tangle [(i, true)] =
      tangle [(j, true)] * tangle [(i, true)] * tangle [(j, true)] := by
  obtain ⟨l, hl⟩ := i
  obtain ⟨j, hj⟩ := j
  simp only at h
  subst h
  obtain ⟨r, rfl⟩ : ∃ r, N = l + 3 + r := ⟨N - 3 - l, by omega⟩
  simp only [← tangle_append]
  refine tangle_eq_of_regularEq ?_
  have e₁ : l + 3 + r - 2 - l = r + 1 := by omega
  have e₂ : l + 3 + r - 2 - (l + 1) = r := by omega
  have h := isSliced_braidRows [(⟨l, hl⟩, true), (⟨l + 1, hj⟩, true), (⟨l, hl⟩, true)]
  have h' := isSliced_braidRows [(⟨l + 1, hj⟩, true), (⟨l, hl⟩, true), (⟨l + 1, hj⟩, true)]
  have p₁ : Sliced.pad l (r + 1) [Elementary.crossPos] = Sliced.pad l r [.crossPos, .id] := by
    simp [Sliced.pad, List.replicate_succ]
  have p₂ : Sliced.pad (l + 1) r [Elementary.crossPos] = Sliced.pad l r [.id, .crossPos] := by
    simp [Sliced.pad, List.replicate_succ']
  simp only [braidRows, List.map_cons, List.map_nil, e₁, e₂, p₁, p₂, if_true, List.cons_append,
    List.nil_append] at h h' ⊢
  exact regularEq_of_local (L := [[.crossPos, .id], [.id, .crossPos], [.crossPos, .id]])
    (M := [[.id, .crossPos], [.crossPos, .id], [.id, .crossPos]]) (Or.inl (by decide)) l r h h'

/-- A crossing as an invertible tangle. -/
def crossUnit (i : Fin (N - 1)) : (StripTangle N)ˣ :=
  ⟨tangle [(i, true)], tangle [(i, false)], tangle_cancel i true, tangle_cancel i false⟩

/-- The tangle of a braid. -/
def tangleHom (N : ℕ) : BraidGroup N →* (StripTangle N)ˣ :=
  BraidGroup.lift crossUnit (fun i j h => Units.ext (tangle_comm i j h true true))
    fun i j h => Units.ext (tangle_braid i j h)

theorem tangleHom_mk (w : List (Fin (N - 1) × Bool)) :
    (tangleHom N (BraidGroup.mk N (FreeGroup.mk w))).1 = tangle w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have h : (tangleHom N (BraidGroup.mk N (FreeGroup.mk [x]))).1 = tangle [x] := by
      obtain ⟨i, _ | _⟩ := x <;> simp [tangleHom, crossUnit, FreeGroup.lift_mk]
    rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul, map_mul, Units.val_mul, ih, h,
      tangle_append]

/-- The row of `n` minima. -/
theorem isSliced_minima (n : ℕ) : IsSliced [List.replicate n .min] 0 (2 * n) :=
  (halfPlat (n := n) []).2

/-- The half plat depends only on the braid: words of one braid have isotopic half plats. -/
theorem isIsotopic_halfPlat {v w : List (Fin (2 * n - 1) × Bool)}
    (h : BraidGroup.mk (2 * n) (FreeGroup.mk v) = BraidGroup.mk (2 * n) (FreeGroup.mk w)) :
    IsIsotopic (halfPlat v) (halfPlat w) := by
  have h' : tangle v = tangle w := by rw [← tangleHom_mk, ← tangleHom_mk, h]
  exact stack (of_regular (Quotient.exact h')) (.refl ⟨_, isSliced_minima n⟩)

/-! ### The Hilden subgroup -/

/-- Whether a braid lies in the Hilden subgroup can be seen on any word of it. -/
theorem mem_hildenSubgroup_iff (w : List (Fin (2 * n - 1) × Bool)) :
    BraidGroup.mk (2 * n) (FreeGroup.mk w) ∈ hildenSubgroup n ↔
      IsIsotopic (halfPlat w) (halfPlat []) :=
  ⟨fun ⟨_, hv, h⟩ => (isIsotopic_halfPlat hv.symm).trans _ _ _ h, fun h => ⟨w, rfl, h⟩⟩

/-- The Hilden subgroup consists of the braids that can be added at the lower end of every braid
without changing its half plat. -/
theorem mem_hildenSubgroup_iff_forall (w : List (Fin (2 * n - 1) × Bool)) :
    BraidGroup.mk (2 * n) (FreeGroup.mk w) ∈ hildenSubgroup n ↔
      ∀ v, IsIsotopic (halfPlat (v ++ w)) (halfPlat v) := by
  rw [mem_hildenSubgroup_iff]
  refine ⟨fun h v => ?_, fun h => h []⟩
  simpa [halfPlat, braidRows] using stack (.refl ⟨_, isSliced_braidRows v⟩) h

/-- A crossing of the two middle strands of four is not in the Hilden subgroup: it changes which
ends are joined. -/
theorem σ_not_mem : BraidGroup.σ (n := 2 * 2) 1 ∉ hildenSubgroup 2 := fun h =>
  absurd (colourings_eq (K := ZMod 3) ((mem_hildenSubgroup_iff (n := 2) [(1, true)]).1 h)
    (fun _ => 1) (x := [0, 0, 1, 1]) rfl) (by decide +kernel)

/-! ### Generators of the Hilden subgroup -/

theorem simpleEnds_minima (m : ℕ) :
    simpleEnds (List.replicate m .min) true = 2 * m ∧
      simpleEnds (List.replicate m .min) false = 0 := by
  simp [simpleEnds, Elementary.ends, Nat.mul_comm]

/-- Some neighbouring minima of a row can be drawn above the others. -/
theorem exists_minima (l m r : ℕ) : ∃ D, Same 0 (2 * (l + m + r)) [List.replicate (l + m + r) .min]
    (Sliced.pad (2 * l) (2 * r) (List.replicate m .min) :: D) := by
  have e := simpleEnds_minima
  have e' := Sliced.simpleEnds_replicate_id
  have h₁ := Same.move (b := 0) (t := 2 * (l + m + r))
    (StripTangleSanity.isLocalRegularMove_heights (List.replicate (l + m) .min)
      (List.replicate r .min)).1
    (by simp [IsSliced, e, mul_add]) (by simp [IsSliced, simpleEnds_append_row, e, e', mul_add])
  have h₂ := Same.move (b := 0) (t := 2 * (l + m))
    (StripTangleSanity.isLocalRegularMove_heights (List.replicate l .min) (List.replicate m .min)).2
    (by simp [IsSliced, e, mul_add]) (by simp [IsSliced, simpleEnds_append_row, e, e', mul_add])
  have h₃ := h₂.inside [] [List.replicate r .min] 0 (2 * r) (b' := 0) (t' := 2 * (l + m + r)) rfl
    rfl (by simp [IsSliced, mul_add]) (by simp [IsSliced, e])
  simp only [e] at h₁ h₃
  exact ⟨[List.replicate l .min ++ List.replicate (2 * r) .id, List.replicate r .min],
    .trans (by simpa using h₁) (by simpa [Sliced.pad] using h₃)⟩

/-- Rows that can be removed above `m` minima can be removed above `n` minima when they stand over
`m` neighbouring ones. -/
theorem same_minima {L : List (List Elementary)} {m : ℕ}
    (h : Same 0 (2 * m) (L ++ [List.replicate m .min]) [List.replicate m .min]) (l r : ℕ)
    (hL : IsSliced L (2 * m) (2 * m)) :
    Same 0 (2 * (l + m + r))
      (L.map (Sliced.pad (2 * l) (2 * r)) ++ [List.replicate (l + m + r) .min])
      [List.replicate (l + m + r) .min] := by
  obtain ⟨D, hD⟩ := exists_minima l m r
  have e : 2 * l + 2 * m + 2 * r = 2 * (l + m + r) := by ring
  have e₀ : Sliced.pad 0 0 = id := funext pad_zero_zero
  have hL' := e ▸ isSliced_padded hL (2 * l) (2 * r)
  have hD' := hD.2.1.2
  rw [ends_pad, (simpleEnds_minima m).2] at hD'
  have h₁ := hD.inside (L.map (Sliced.pad (2 * l) (2 * r))) [] 0 0 rfl rfl (by simpa using hL') rfl
  have h₂ := h.inside [] D (2 * l) (2 * r) rfl rfl e hD'
  simp only [e₀, List.map_id, List.append_nil, List.map_append, List.map_cons, List.map_nil,
    List.nil_append, List.append_assoc, List.singleton_append] at h₁ h₂
  exact (h₁.trans h₂).trans hD.symm

/-- A strand that passes a minimum on the same side of both of its legs. -/
theorem pass (o : Bool) :
    Same 1 3 [[.id, crossing o], [crossing o, .id], [.id, .min]] [[.min, .id]] :=
  .trans ((turn_min o).inside [[.id, crossing o]] [] 0 0
    (w' := [[.id, crossing o], [.id, crossing (!o)], [.min, .id]]))
    ((second o).inside [] [[.min, .id]] 1 0)

theorem pass' (o : Bool) :
    Same 1 3 [[crossing o, .id], [.id, crossing o], [.min, .id]] [[.id, .min]] :=
  .trans (Same.inside (by simpa using (turn_min (!o)).symm :
      Same 1 3 [[.id, crossing o], [.min, .id]] [[crossing (!o), .id], [.id, .min]])
    [[crossing o, .id]] [] 0 0 (w' := [[crossing o, .id], [crossing (!o), .id], [.id, .min]]))
    ((second o).inside [] [[.id, .min]] 0 1)

/-- Two minima side by side, the left one or the right one drawn above the other. -/
theorem two_minima : Same 0 4 [[.min, .min]] [[.min, .id, .id], [.min]] ∧
    Same 0 4 [[.min, .min]] [[.id, .id, .min], [.min]] :=
  ⟨.move (StripTangleSanity.isLocalRegularMove_heights [.min] [.min]).1,
    .move (StripTangleSanity.isLocalRegularMove_heights [.min] [.min]).2⟩

/-- A leg of the second minimum turns once around the first minimum. -/
theorem turn_leg : Same 0 4 [[.id, .crossPos, .id], [.crossPos, .id, .id], [.crossPos, .id, .id],
    [.id, .crossPos, .id], [.min, .min]] [[.min, .min]] := by
  refine .trans (two_minima.1.inside [[.id, .crossPos, .id], [.crossPos, .id, .id],
    [.crossPos, .id, .id], [.id, .crossPos, .id]] [] 0 0 (w' := [[.id, .crossPos, .id],
      [.crossPos, .id, .id], [.crossPos, .id, .id], [.id, .crossPos, .id], [.min, .id, .id],
      [.min]])) ?_
  refine .trans ((pass' true).inside [[.id, .crossPos, .id], [.crossPos, .id, .id]] [[.min]] 0 1
    (w' := [[.id, .crossPos, .id], [.crossPos, .id, .id], [.id, .min, .id], [.min]])) ?_
  exact .trans ((pass true).inside [] [[.min]] 0 1) two_minima.1.symm

/-- A minimum passes in front of the next one. -/
theorem exchange_minima : Same 0 4 [[.id, .crossPos, .id], [.crossPos, .id, .id],
    [.id, .id, .crossPos], [.id, .crossPos, .id], [.min, .min]] [[.min, .min]] := by
  refine .trans (two_minima.1.inside [[.id, .crossPos, .id], [.crossPos, .id, .id],
    [.id, .id, .crossPos], [.id, .crossPos, .id]] [] 0 0 (w' := [[.id, .crossPos, .id],
      [.crossPos, .id, .id], [.id, .id, .crossPos], [.id, .crossPos, .id], [.min, .id, .id],
      [.min]])) ?_
  refine .trans ((Same.exchange [.crossPos] [.crossPos]).inside [[.id, .crossPos, .id]]
    [[.id, .crossPos, .id], [.min, .id, .id], [.min]] 0 0 (w' := [[.id, .crossPos, .id],
      [.id, .id, .crossPos], [.crossPos, .id, .id], [.id, .crossPos, .id], [.min, .id, .id],
      [.min]])) ?_
  refine .trans ((pass' true).inside [[.id, .crossPos, .id], [.id, .id, .crossPos]] [[.min]] 0 1
    (w' := [[.id, .crossPos, .id], [.id, .id, .crossPos], [.id, .min, .id], [.min]])) ?_
  exact .trans ((pass' true).inside [] [[.min]] 1 0) two_minima.2.symm

/-- A half twist of a minimum can be undone. -/
theorem twist_minimum : Same 0 4 [[.crossPos, .id, .id], [.min, .min]] [[.min, .min]] := by
  refine .trans (two_minima.1.inside [[.crossPos, .id, .id]] [] 0 0
    (w' := [[.crossPos, .id, .id], [.min, .id, .id], [.min]])) ?_
  exact .trans ((same_curl_min true).inside [] [[.min]] 0 2) two_minima.1.symm

/-- The generators of the Hilden subgroup named by Hilden and Birman lie in it: half twists of a
pair of strands, the turn of a strand around the pair before it, and exchanges of neighbouring
pairs. -/
theorem generators_mem {i j k : Fin (2 * n - 1)} {l : ℕ} (hi : i.1 = 2 * l) (hj : j.1 = 2 * l + 1)
    (hk : k.1 = 2 * l + 2) :
    BraidGroup.σ i ∈ hildenSubgroup n ∧
      BraidGroup.σ j * BraidGroup.σ i * BraidGroup.σ i * BraidGroup.σ j ∈ hildenSubgroup n ∧
      BraidGroup.σ j * BraidGroup.σ i * BraidGroup.σ k * BraidGroup.σ j ∈ hildenSubgroup n := by
  obtain ⟨r, rfl⟩ : ∃ r, n = l + 2 + r := ⟨n - l - 2, by omega⟩
  have key {L : List (List Elementary)} (h : Same 0 4 (L ++ [[.min, .min]]) [[.min, .min]])
      (hL : IsSliced L 4 4) (w : List (Fin (2 * (l + 2 + r) - 1) × Bool))
      (hw : braidRows w = L.map (Sliced.pad (2 * l) (2 * r))) :
      BraidGroup.mk _ (FreeGroup.mk w) ∈ hildenSubgroup (l + 2 + r) := by
    have h' := same_minima (m := 2) h l r hL
    rw [← hw] at h'
    exact (mem_hildenSubgroup_iff w).2 h'.2.2
  have e₁ : 2 * (l + 2 + r) - 2 - 2 * l = 2 + 2 * r := by omega
  have e₂ : 2 * (l + 2 + r) - 2 - (2 * l + 1) = 1 + 2 * r := by omega
  have e₃ : 2 * (l + 2 + r) - 2 - (2 * l + 2) = 2 * r := by omega
  refine ⟨key (L := [[.crossPos, .id, .id]]) twist_minimum (by decide) [(i, true)] ?_,
    key (L := [[.id, .crossPos, .id], [.crossPos, .id, .id], [.crossPos, .id, .id],
      [.id, .crossPos, .id]]) turn_leg (by decide) [(j, true), (i, true), (i, true), (j, true)] ?_,
    key (L := [[.id, .crossPos, .id], [.crossPos, .id, .id], [.id, .id, .crossPos],
      [.id, .crossPos, .id]]) exchange_minima (by decide)
      [(j, true), (i, true), (k, true), (j, true)] ?_⟩ <;>
  simp [braidRows, hi, hj, hk, e₁, e₂, e₃, Sliced.pad, List.replicate_add]

/-- Every braid on two strands keeps the one minimum below it. -/
theorem hildenSubgroup_one : hildenSubgroup 1 = ⊤ := by
  rw [eq_top_iff, ← BraidGroup.closure_range_σ, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
  exact (mem_hildenSubgroup_iff (n := 1) [(0, true)]).2 (same_curl_min true).2.2

/-! ### Plats -/

/-- Below the rows of a braid word on `N` strands there are as many ends as above them, and `N` of
them unless the word is empty. -/
theorem ends_of_isSliced {s : List Elementary} : ∀ (w : List (Fin (N - 1) × Bool)) {b t : ℕ},
    IsSliced (braidRows w ++ [s]) b t →
      simpleEnds s true = t ∧ simpleEnds s false = b ∧ (w = [] ∨ N = t)
  | [], _, _, h => ⟨h.1, h.2.symm, .inl rfl⟩
  | x :: w, _, _, h => by
    have hx := isSliced_braidRows [x]
    have h₁ := hx.1.symm.trans h.1
    have h₂ := ends_of_isSliced w (hx.2.symm ▸ h.2)
    exact ⟨h₂.1.trans h₁, h₂.2.1, .inr h₁⟩

/-- The diagrams of links in plat form are the plat closures of braid words on an even number of
strands, whose codes are `Braid.platClosure`, see `Braid.PlatSanity.platClosure_sliced`. -/
theorem isPlat_iff_of_link {D : List (List Elementary)} (hD : IsSliced D 0 0) :
    IsPlat D ↔ ∃ (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)),
      D = PlatSanity.slicedPlat n (PlatSanity.braidRows n w) := by
  have e (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)) : PlatSanity.braidRows n w = braidRows w := by
    simp [braidRows, PlatSanity.braidRows, Sliced.pad]
  constructor
  · rintro ⟨N, w, s, s', hs, hs', rfl⟩
    obtain ⟨h₁, h₂⟩ := hD
    obtain ⟨h₃, h₄, h₅⟩ := ends_of_isSliced w h₂
    obtain ⟨k, rfl⟩ : ∃ k, s = List.replicate k .max :=
      ⟨_, List.eq_replicate_iff.2 ⟨rfl, fun x hx =>
      (hs x hx).resolve_left fun hx' => absurd (List.sum_eq_zero_iff.1 h₁ 1
        (List.mem_map.2 ⟨x, hx, hx' ▸ rfl⟩)) one_ne_zero⟩⟩
    obtain ⟨m, rfl⟩ : ∃ m, s' = List.replicate m .min :=
      ⟨_, List.eq_replicate_iff.2 ⟨rfl, fun x hx =>
      (hs' x hx).resolve_left fun hx' => absurd (List.sum_eq_zero_iff.1 h₄ 1
        (List.mem_map.2 ⟨x, hx, hx' ▸ rfl⟩)) one_ne_zero⟩⟩
    have h₆ : simpleEnds (List.replicate k .max) false = 2 * k := by
      simp [simpleEnds, Elementary.ends, Nat.mul_comm]
    rw [h₆] at h₅
    rw [h₆, (simpleEnds_minima m).1] at h₃
    obtain rfl : m = k := by omega
    rcases h₅ with rfl | rfl
    · exact ⟨m, [], rfl⟩
    · exact ⟨m, w, by rw [e]; rfl⟩
  · rintro ⟨n, w, rfl⟩
    exact ⟨2 * n, w, List.replicate n .max, List.replicate n .min,
      fun x hx => .inr (List.eq_of_mem_replicate hx),
      fun x hx => .inr (List.eq_of_mem_replicate hx),
      by rw [e]; rfl⟩

/-- Two circles, one above the other, are presented by two circles side by side, the plat closure of
the trivial braid on four strands. They are not in plat form themselves. -/
theorem two_circles :
    IsPlatPresentation (b := 0) (t := 0) ⟨[[.max, .max], [.min, .min]], by decide⟩
        ⟨[[.max], [.min], [.max], [.min]], by decide⟩ ∧
      ¬ IsPlat [[.max], [.min], [.max], [.min]] := by
  refine ⟨⟨(isPlat_iff_of_link (by decide)).2 ⟨2, [], rfl⟩, ?_⟩, ?_⟩
  · have h₁ : Same 0 0 [[.max, .max], [.min, .min]] [[.max], [.id, .id, .max], [.min, .min]] :=
      (Same.move (StripTangleSanity.isLocalRegularMove_heights [.max] [.max]).1 :
        Same 4 0 [[.max, .max]] [[.max], [.id, .id, .max]]).inside [] [[.min, .min]] 0 0
    have h₂ : Same 0 0 [[.max], [.id, .id, .max], [.min, .min]]
        [[.max], [.id, .id, .max], [.min, .id, .id], [.min]] :=
      two_minima.1.inside [[.max], [.id, .id, .max]] [] 0 0
    have h₃ : Same 0 0 [[.max], [.id, .id, .max], [.min, .id, .id], [.min]]
        [[.max], [.min], [.max], [.min]] :=
      (Same.exchange [.min] [.max]).symm.inside [[.max]] [[.min]] 0 0
    exact (h₁.trans (h₂.trans h₃)).2.2
  · rintro ⟨N, w, s, s', -, -, h⟩
    obtain _ | ⟨⟨i, o⟩, w⟩ := w
    · simp [braidRows] at h
    · have h' : (if o then Elementary.crossPos else .crossNeg) ∈ [Elementary.min] := by
        rw [(List.cons.inj (List.cons.inj h).2).1]
        simp [Sliced.pad]
      cases o <;> simp at h'

/-- The plat closure of the cube of the middle generator on four strands, a trefoil. -/
def trefoilPlat : {w : List (List Elementary) // IsSliced w 0 0} :=
  ⟨PlatSanity.slicedPlat 2 (PlatSanity.braidRows 2 [(1, true), (1, true), (1, true)]), by decide⟩

/-- The trefoil in plat form does not present a circle. -/
theorem trefoil_not_circle : IsPlat trefoilPlat.1 ∧
    ¬ IsPlatPresentation trefoilPlat ⟨[[.max], [.min]], by decide⟩ :=
  ⟨(isPlat_iff_of_link trefoilPlat.2).2 ⟨2, _, rfl⟩, fun h =>
    absurd (colourings_eq (K := ZMod 3) h.2 (fun _ => 1) (x := []) rfl) (by decide +kernel)⟩

/-- A strand with a maximum and a minimum is presented by a vertical strand, the plat of the braid
on one strand. -/
theorem strand : IsPlatPresentation (b := 1) (t := 1) ⟨[[.id], [.id]], by decide⟩
    ⟨[[.id, .max], [.min, .id]], by decide⟩ :=
  ⟨⟨1, [], [.id], [.id], by simp, by simp, rfl⟩,
    (((Same.strands 1).inside [] [[.id]] 0 0).trans ((Same.strands 1).trans Same.zigzag.symm)).2.2⟩

/-- Braids of the Hilden subgroup can be added below a braid without changing its plat closure. -/
theorem isIsotopic_plat {w : List (Fin (2 * n - 1) × Bool)}
    (hw : BraidGroup.mk (2 * n) (FreeGroup.mk w) ∈ hildenSubgroup n)
    (v : List (Fin (2 * n - 1) × Bool)) :
    Same 0 0 (List.replicate n .max :: (halfPlat (v ++ w)).1)
      (List.replicate n .max :: (halfPlat v).1) := by
  have h : Same 0 (2 * n) (halfPlat (v ++ w)).1 (halfPlat v).1 :=
    ⟨_, _, (mem_hildenSubgroup_iff_forall w).1 hw v⟩
  have e : Sliced.pad 0 0 = id := funext pad_zero_zero
  refine h.inside [List.replicate n .max] [] 0 0 (by simp [e]) (by simp [e]) ?_ rfl
  simp [IsSliced, simpleEnds, Elementary.ends, Nat.mul_comm]

end Test

end Published2.Plat

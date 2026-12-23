import Canon.Other.Proofs.Lemmas.GroupTheory.CyclicOrderWords
import Canon.Other.Proofs.Lemmas.Topology.ArcCycles
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Separated
import Mathlib.Data.Nat.Find

/-!
# The free rim of a separated polygon

In a separated polygon the glued sides come in a cyclic order and the free sides between two of
them form a run. A run begins at the corner glued to the beginning of a glued side and ends at
the beginning of the next one, so the free rim of the glued surface consists of arcs in cycles:
the cycles of the face turn of the cyclic order of the glued sides.

## Main definitions

* `Canon.PolygonScheme.GluedLabel`, `Canon.PolygonScheme.freeRim`
* `Canon.PolygonScheme.IsSeparated.gluedOrder`: the cyclic order of the glued sides.
* `Canon.PolygonScheme.IsSeparated.runs`: the arcs of the free rim.
-/

noncomputable section

open Set Metric Function
open scoped unitInterval

namespace Canon.PolygonScheme

variable {α G : Type*} (P : PolygonScheme Unit α G)

/-- The labels that are on a side in each sense. -/
abbrev GluedLabel : Type _ := {x : α // (x, true) ∈ P.word () ∧ (x, false) ∈ P.word ()}

instance : Finite P.GluedLabel :=
  ((P.word ()).map Prod.fst).finite_toSet.subset
    (fun x (h : (x, true) ∈ P.word () ∧ (x, false) ∈ P.word ()) => List.mem_map.2 ⟨_, h.1, rfl⟩)
    |>.to_subtype

/-- The side in a place, counted round the polygon, is glued. -/
def GluedAt (k : ℕ) : Prop :=
  ∃ a, P.IsSide () (k % (P.word ()).length) a ∧ flipSide a ∈ P.word ()

theorem gluedAt_mod (k : ℕ) : P.GluedAt (k % (P.word ()).length) ↔ P.GluedAt k := by
  rw [GluedAt, GluedAt, Nat.mod_mod]

theorem gluedAt_add_mul (k m : ℕ) : P.GluedAt (k + m * (P.word ()).length) ↔ P.GluedAt k := by
  rw [GluedAt, GluedAt, Nat.add_mul_mod_self_right]

/-- The free rim: the sides that are not glued, with their corners. -/
def freeRim : Set P.unshift.Realisation :=
  {x | ∃ k : ℕ, ¬ P.GluedAt k ∧ ∃ t ∈ Icc (k : ℝ) (k + 1),
    P.unshift.pt 1 () (polygonPoint (P.word ()).length t) = x}

/-- A glued side. -/
def gluedSide (l : P.GluedLabel × Bool) : α × Bool := (l.1.1, l.2)

theorem gluedSide_mem (l : P.GluedLabel × Bool) : P.gluedSide l ∈ P.word () := by
  obtain ⟨⟨x, h₁, h₂⟩, _ | _⟩ := l
  exacts [h₂, h₁]

open scoped Classical in
/-- The place of a glued side. -/
def place (l : P.GluedLabel × Bool) : ℕ := (P.word ()).idxOf (P.gluedSide l)

theorem place_lt (l : P.GluedLabel × Bool) : P.place l < (P.word ()).length := by
  classical exact List.idxOf_lt_length_iff.2 (P.gluedSide_mem l)

theorem isSide_place (l : P.GluedLabel × Bool) : P.IsSide () (P.place l) (P.gluedSide l) := by
  classical
  rw [IsSide, place, List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 (P.gluedSide_mem l)),
    List.getElem_idxOf]

theorem flipSide_gluedSide (l : P.GluedLabel × Bool) :
    flipSide (P.gluedSide l) = P.gluedSide (l.1, !l.2) := rfl

theorem gluedAt_place (l : P.GluedLabel × Bool) : P.GluedAt (P.place l) := by
  refine ⟨P.gluedSide l, ?_, ?_⟩
  · rw [Nat.mod_eq_of_lt (P.place_lt l)]
    exact P.isSide_place l
  · rw [flipSide_gluedSide]
    exact P.gluedSide_mem _

theorem exists_letter {k : ℕ} (h : P.GluedAt k) :
    ∃ l : P.GluedLabel × Bool, P.IsSide () (k % (P.word ()).length) (P.gluedSide l) := by
  obtain ⟨⟨x, s⟩, hk, hx⟩ := h
  have hmem : (x, s) ∈ P.word () := List.mem_of_getElem? hk
  cases s
  · exact ⟨(⟨x, hx, hmem⟩, false), hk⟩
  · exact ⟨(⟨x, hmem, hx⟩, true), hk⟩

variable {P}

theorem place_injective : Injective P.place := fun l l' h => by
  have e : P.gluedSide l = P.gluedSide l' :=
    Option.some_injective _ ((P.isSide_place l).symm.trans (h ▸ P.isSide_place l'))
  obtain ⟨⟨x, hx⟩, s⟩ := l
  obtain ⟨⟨y, hy⟩, t⟩ := l'
  simp only [gluedSide, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rfl

namespace IsSeparated

variable (hP : P.IsSeparated)
include hP

theorem length_pos : 0 < (P.word ()).length := by
  have := hP.two_le
  omega

theorem not_gluedAt_succ {k : ℕ} (h : P.GluedAt k) : ¬ P.GluedAt (k + 1) := by
  rintro ⟨b, hb, hb'⟩
  obtain ⟨a, ha, ha'⟩ := h
  refine hP.separated ha (b := b) ?_ ha' hb'
  rwa [Nat.mod_add_mod]

theorem exists_place_eq {k : ℕ} (h : P.GluedAt k) :
    ∃ l, P.place l = k % (P.word ()).length :=
  let ⟨l, hl⟩ := P.exists_letter h
  ⟨l, hP.eq_of_isSide (P.isSide_place l) hl⟩

theorem exists_gluedAt_after (l : P.GluedLabel × Bool) (k : ℕ) :
    ∃ d, 0 < d ∧ P.GluedAt (k + d) := by
  refine ⟨(k + 1) * (P.word ()).length + P.place l - k, ?_, ?_⟩
  · have := hP.length_pos
    have : k + 1 ≤ (k + 1) * (P.word ()).length := Nat.le_mul_of_pos_right _ hP.length_pos
    omega
  · have : k + 1 ≤ (k + 1) * (P.word ()).length := Nat.le_mul_of_pos_right _ hP.length_pos
    rw [show k + ((k + 1) * (P.word ()).length + P.place l - k) =
      P.place l + (k + 1) * (P.word ()).length by omega, gluedAt_add_mul]
    exact P.gluedAt_place l

open scoped Classical in
/-- The number of places from a glued side to the next one. -/
def gap (l : P.GluedLabel × Bool) : ℕ := Nat.find (hP.exists_gluedAt_after l (P.place l))

theorem gluedAt_gap (l : P.GluedLabel × Bool) : P.GluedAt (P.place l + hP.gap l) := by
  classical
  exact (Nat.find_spec (hP.exists_gluedAt_after l (P.place l))).2

theorem not_gluedAt_lt_gap (l : P.GluedLabel × Bool) {k : ℕ} (h : P.place l < k)
    (h' : k < P.place l + hP.gap l) : ¬ P.GluedAt k := by
  classical
  intro hk
  refine Nat.find_min (hP.exists_gluedAt_after l (P.place l)) (m := k - P.place l)
    (show k - P.place l < Nat.find _ by rw [gap] at h'; omega) ⟨by omega, ?_⟩
  rwa [show P.place l + (k - P.place l) = k by omega]

theorem one_lt_gap (l : P.GluedLabel × Bool) : 1 < hP.gap l := by
  classical
  have h0 : 0 < hP.gap l := (Nat.find_spec (hP.exists_gluedAt_after l (P.place l))).1
  have h1 := hP.gluedAt_gap l
  by_contra hle
  rw [show hP.gap l = 1 by omega] at h1
  exact hP.not_gluedAt_succ (P.gluedAt_place l) h1

/-- The next glued side. -/
def next (l : P.GluedLabel × Bool) : P.GluedLabel × Bool :=
  (hP.exists_place_eq (hP.gluedAt_gap l)).choose

theorem place_next (l : P.GluedLabel × Bool) :
    P.place (hP.next l) = (P.place l + hP.gap l) % (P.word ()).length :=
  (hP.exists_place_eq (hP.gluedAt_gap l)).choose_spec

/-- Going from glued side to glued side reaches every one later on. -/
theorem exists_iterate_next (l : P.GluedLabel × Bool) (m : ℕ) (h : P.place l < m)
    (hm : P.GluedAt m) :
    ∃ j, 0 < j ∧ P.place (hP.next^[j] l) = m % (P.word ()).length := by
  induction hd : m - P.place l using Nat.strong_induction_on generalizing l m with
  | _ d ih =>
    have hle : P.place l + hP.gap l ≤ m :=
      not_lt.1 fun hlt => hP.not_gluedAt_lt_gap l h hlt hm
    rcases hle.lt_or_eq with hlt | heq
    · set n := (P.word ()).length
      set q := (P.place l + hP.gap l) / n
      have hq : P.place (hP.next l) + q * n = P.place l + hP.gap l := by
        rw [hP.place_next]
        exact Nat.mod_add_div' _ _
      have h1 := hP.one_lt_gap l
      obtain ⟨j, -, hj⟩ := ih (m - q * n - P.place (hP.next l)) (by omega) (hP.next l) (m - q * n)
        (by omega) (by rwa [← gluedAt_add_mul P _ q, Nat.sub_add_cancel (by omega)]) rfl
      refine ⟨j + 1, Nat.succ_pos _, ?_⟩
      rw [iterate_succ_apply, hj]
      conv_rhs => rw [← Nat.sub_add_cancel (show q * n ≤ m by omega), Nat.add_mul_mod_self_right]
    · refine ⟨1, one_pos, ?_⟩
      rw [iterate_one, hP.place_next, heq]

theorem exists_next_iterate_eq (l l' : P.GluedLabel × Bool) :
    ∃ j, 0 < j ∧ hP.next^[j] l = l' := by
  obtain ⟨j, hj, e⟩ := hP.exists_iterate_next l (P.place l' + (P.word ()).length)
    (by have := P.place_lt l; omega)
    (by simpa using (P.gluedAt_add_mul (P.place l') 1).2 (P.gluedAt_place l'))
  refine ⟨j, hj, P.place_injective (e.trans ?_)⟩
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (P.place_lt l')]

/-- The cyclic order of the glued sides. -/
def gluedOrder : Equiv.Perm (P.GluedLabel × Bool) :=
  Equiv.ofBijective hP.next (Finite.surjective_iff_bijective.1 fun l => by
    obtain ⟨j, hj, e⟩ := hP.exists_next_iterate_eq l l
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact ⟨hP.next^[j] l, (iterate_succ_apply' hP.next j l).symm.trans e⟩)

theorem sameCycle_gluedOrder (a b : P.GluedLabel × Bool) : hP.gluedOrder.SameCycle a b := by
  obtain ⟨j, -, e⟩ := hP.exists_next_iterate_eq a b
  refine ⟨j, ?_⟩
  rw [zpow_natCast, Equiv.Perm.coe_pow]
  exact e

/-- The parameter on the rim of the run after the reverse of a glued side. -/
def runParam (l : P.GluedLabel × Bool) (t : ℝ) : ℝ :=
  P.place (l.1, !l.2) + 1 + t * (hP.gap (l.1, !l.2) - 1 : ℕ)

/-- The run stays on free sides. -/
theorem exists_not_gluedAt_runParam (l : P.GluedLabel × Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ k : ℕ, ¬ P.GluedAt k ∧ hP.runParam l t ∈ Icc (k : ℝ) (k + 1) ∧
      (t < 1 → hP.runParam l t < k + 1) := by
  set m := (l.1, !l.2)
  have hg := hP.one_lt_gap m
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = t * ((hP.gap m - 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := hx ▸ mul_nonneg ht.1 (Nat.cast_nonneg _)
  have hgpos : (0 : ℝ) < ((hP.gap m - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hx1 : x ≤ ((hP.gap m - 1 : ℕ) : ℝ) := hx ▸ mul_le_of_le_one_left hgpos.le ht.2
  obtain ⟨j, hj, hjx⟩ : ∃ j < hP.gap m - 1, x ∈ Icc (j : ℝ) (j + 1) ∧ (t < 1 → x < j + 1) := by
    rcases hx1.lt_or_eq with h | h
    · exact ⟨⌊x⌋₊, (Nat.floor_lt hx0).2 h,
        ⟨Nat.floor_le hx0, (Nat.lt_floor_add_one x).le⟩, fun _ => Nat.lt_floor_add_one x⟩
    · refine ⟨hP.gap m - 2, by omega, ?_, fun ht1 => ?_⟩
      · rw [h, show hP.gap m - 1 = hP.gap m - 2 + 1 by omega, Nat.cast_succ]
        exact ⟨by linarith, le_rfl⟩
      · rw [hx] at h
        nlinarith
  refine ⟨P.place m + 1 + j, hP.not_gluedAt_lt_gap m (by omega) (by omega), ?_⟩
  simp only [runParam, Nat.cast_add, Nat.cast_one, mem_Icc]
  rw [← hx]
  refine ⟨⟨?_, ?_⟩, fun ht1 => ?_⟩
  · linarith [hjx.1.1]
  · linarith [hjx.1.2]
  · linarith [hjx.2 ht1]

/-- The beginning of a glued side in the glued surface. -/
def corner (l : P.GluedLabel × Bool) : P.freeRim :=
  ⟨P.unshift.pt 1 () (polygonPoint (P.word ()).length
      (P.place (l.1, !l.2) + 1 : ℕ)), P.place (l.1, !l.2) + 1,
    hP.not_gluedAt_succ (P.gluedAt_place _), _, ⟨le_rfl, by linarith⟩, rfl⟩

theorem coe_corner (l : P.GluedLabel × Bool) :
    (hP.corner l : P.unshift.Realisation) =
      P.unshift.pt 1 () (polygonPoint (P.word ()).length (P.place l)) := by
  have h := P.unshift.pt_eq_of_isSide (i := ()) (j := ()) (P.isSide_place (l.1, !l.2))
    (show P.IsSide () (P.place l) (flipSide (P.gluedSide (l.1, !l.2))) by
      rw [flipSide_gluedSide, Bool.not_not]; exact P.isSide_place l)
    (s := 1) ⟨zero_le_one, le_rfl⟩ 1
  refine Eq.trans ?_ (h.trans ?_)
  · simp [corner]
    rfl
  · simp
    rfl

/-- The run after the reverse of a glued side, from its beginning to that of the next. -/
def runPath (l : P.GluedLabel × Bool) :
    Path (hP.corner l) (hP.corner (CyclicOrder.faceTurn hP.gluedOrder l)) where
  toFun t := ⟨P.unshift.pt 1 () (polygonPoint (P.word ()).length (hP.runParam l t)),
    let ⟨k, hk, hkt, _⟩ := hP.exists_not_gluedAt_runParam l t.2
    ⟨k, hk, _, hkt, rfl⟩⟩
  continuous_toFun := Continuous.subtype_mk ((P.unshift.continuous_pt 1 ()).comp
    ((continuous_polygonPoint _).comp (by unfold runParam; fun_prop))) _
  source' := Subtype.ext (by simp [runParam, corner])
  target' := Subtype.ext <| by
    rw [hP.coe_corner]
    refine congrArg (P.unshift.pt 1 ()) ((polygonPoint_eq_polygonPoint_iff hP.length_pos.ne').2
      ⟨((P.place (l.1, !l.2) + hP.gap (l.1, !l.2)) / (P.word ()).length : ℕ), ?_⟩)
    have h1 := hP.one_lt_gap (l.1, !l.2)
    have h2 : P.place (CyclicOrder.faceTurn hP.gluedOrder l) =
        (P.place (l.1, !l.2) + hP.gap (l.1, !l.2)) % (P.word ()).length := hP.place_next _
    rw [h2, runParam, Icc.coe_one, one_mul, Int.cast_natCast, add_assoc,
      ← Nat.cast_one (R := ℝ), ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_add,
      Nat.mod_add_div']
    congr 1
    omega

/-- Parameters of two runs at the same place of the rim, short of the ends, are the same. -/
theorem eq_of_runParam {l l' : P.GluedLabel × Bool} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs1 : s < 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (ht1 : t < 1)
    (h : polygonPoint (P.word ()).length (hP.runParam l s) =
      polygonPoint (P.word ()).length (hP.runParam l' t)) : l = l' ∧ s = t := by
  obtain ⟨z, hz⟩ := (polygonPoint_eq_polygonPoint_iff hP.length_pos.ne').1 h
  -- it suffices to treat a non-negative number of turns
  wlog hz0 : 0 ≤ z generalizing l l' s t z
  · obtain ⟨h1, h2⟩ := this ht ht1 hs hs1 h.symm (-z) (by push_cast; linarith) (by omega)
    exact ⟨h1.symm, h2.symm⟩
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
  simp only [runParam, Int.cast_natCast] at hz
  set n := (P.word ()).length
  set j := (l.1, !l.2)
  set j' := (l'.1, !l'.2)
  have hj := P.place_lt j
  have hj' := P.place_lt j'
  have hg := hP.one_lt_gap j
  have hg' := hP.one_lt_gap j'
  have hs' : s * ((hP.gap j - 1 : ℕ) : ℝ) < ((hP.gap j - 1 : ℕ) : ℝ) :=
    mul_lt_of_lt_one_left (Nat.cast_pos.2 (by omega)) hs1
  have ht' : t * ((hP.gap j' - 1 : ℕ) : ℝ) < ((hP.gap j' - 1 : ℕ) : ℝ) :=
    mul_lt_of_lt_one_left (Nat.cast_pos.2 (by omega)) ht1
  have hs0 : 0 ≤ s * ((hP.gap j - 1 : ℕ) : ℝ) := mul_nonneg hs.1 (Nat.cast_nonneg _)
  have ht0 : 0 ≤ t * ((hP.gap j' - 1 : ℕ) : ℝ) := mul_nonneg ht.1 (Nat.cast_nonneg _)
  have hjg : ((hP.gap j - 1 : ℕ) : ℝ) + 1 = hP.gap j := by
    rw [← Nat.cast_succ]; congr 1; omega
  have hjg' : ((hP.gap j' - 1 : ℕ) : ℝ) + 1 = hP.gap j' := by
    rw [← Nat.cast_succ]; congr 1; omega
  have h1 : P.place j < P.place j' + m * n + hP.gap j' := by
    have : ((P.place j : ℕ) : ℝ) < ((P.place j' + m * n + hP.gap j' : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  have h2 : P.place j' + m * n < P.place j + hP.gap j := by
    have : ((P.place j' + m * n : ℕ) : ℝ) < ((P.place j + hP.gap j : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  -- a glued side inside a run is impossible
  have hle : P.place j' + m * n ≤ P.place j := not_lt.1 fun hlt =>
    hP.not_gluedAt_lt_gap j hlt h2 ((P.gluedAt_add_mul _ m).2 (P.gluedAt_place j'))
  have hm : m = 0 := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact h0
    · have : n ≤ m * n := Nat.le_mul_of_pos_left n h0
      omega
  subst hm
  rw [Nat.zero_mul, Nat.add_zero] at hle h1
  have hge : P.place j ≤ P.place j' := not_lt.1 fun hlt =>
    hP.not_gluedAt_lt_gap j' hlt h1 (P.gluedAt_place j)
  have e : j = j' := P.place_injective (le_antisymm hge hle)
  obtain rfl : l = l' := by
    simp only [j, j', Prod.ext_iff, Bool.not_inj_iff] at e
    exact Prod.ext e.1 e.2
  refine ⟨rfl, ?_⟩
  rw [show j' = j from rfl, Nat.cast_zero, zero_mul, add_zero] at hz
  exact mul_right_cancel₀ (Nat.cast_ne_zero.2 (show hP.gap j - 1 ≠ 0 by omega))
    (add_left_cancel hz)

/-- A point of a run short of its end is on no glued side that goes on. -/
theorem polygonPoint_runParam_ne (l : P.GluedLabel × Bool) {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht1 : t < 1) {k : ℕ} {a : α × Bool} (hk : P.IsSide () k a) (ha : flipSide a ∈ P.word ())
    (hu : u ∈ Ico (0 : ℝ) 1) :
    polygonPoint (P.word ()).length (hP.runParam l t) ≠ polygonPoint (P.word ()).length
      (k + u) := by
  intro h
  obtain ⟨j, hj, hjt, hjt1⟩ := hP.exists_not_gluedAt_runParam l ht
  obtain ⟨z, hz⟩ := (polygonPoint_eq_polygonPoint_iff hP.length_pos.ne').1 h
  have h1 : ((j : ℤ) : ℝ) < ((k + z * (P.word ()).length + 1 : ℤ) : ℝ) := by
    push_cast; linarith [hjt.1, hu.2]
  have h2 : ((k + z * (P.word ()).length : ℤ) : ℝ) < ((j + 1 : ℤ) : ℝ) := by
    push_cast; linarith [hjt1 ht1, hu.1]
  have e : (j : ℤ) = k + z * (P.word ()).length := by
    have h1' := Int.cast_lt.1 h1
    have h2' := Int.cast_lt.1 h2
    omega
  refine hj ((P.gluedAt_mod j).1 ⟨a, ?_, ha⟩)
  have hkn : k < (P.word ()).length := hk.lt_length
  have hmod : ((j % (P.word ()).length : ℕ) : ℤ) = k := by
    push_cast
    rw [e, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [Nat.mod_mod, Int.ofNat.inj hmod]
  exact hk

/-- Two points of runs short of the ends are equal only if the runs and parameters are. -/
theorem eq_of_runPath {l l' : P.GluedLabel × Bool} {s t : I} (hs : (s : ℝ) < 1) (ht : (t : ℝ) < 1)
    (h : hP.runPath l s = hP.runPath l' t) : l = l' ∧ s = t := by
  have e : P.unshift.pt 1 () (polygonPoint (P.word ()).length (hP.runParam l s)) =
      P.unshift.pt 1 () (polygonPoint (P.word ()).length (hP.runParam l' t)) :=
        congrArg Subtype.val h
  rcases hP.unshift.pt_eq_pt_iff.1 e with ⟨-, e⟩ | ⟨g, ⟨⟩, ⟨⟩, k, k', a, u, hk, hk', hu, hx, hy⟩
  · obtain ⟨h1, h2⟩ := hP.eq_of_runParam s.2 hs t.2 ht e
    exact ⟨h1, Subtype.ext h2⟩
  rcases hu.2.lt_or_eq with h1 | h1
  · exact absurd (congrArg (fun p => p.2) hx)
      (hP.polygonPoint_runParam_ne l s.2 hs hk hk'.mem ⟨hu.1, h1⟩)
  · exact absurd (congrArg (fun p => p.2) hy) (hP.polygonPoint_runParam_ne l' t.2 ht hk'
      (by rw [flipSide_flipSide]; exact hk.mem) ⟨by linarith, by linarith⟩)

/-- A free side is inside a run. -/
theorem exists_mem_run (hne : Nonempty (P.GluedLabel × Bool)) {k : ℕ} (hk : ¬ P.GluedAt k) :
    ∃ l m : ℕ, ∃ j, P.place j + m * (P.word ()).length = l ∧ l < k + (P.word ()).length ∧
      k + (P.word ()).length < l + hP.gap j := by
  classical
  obtain ⟨j₀⟩ := hne
  have hj₀ := P.place_lt j₀
  set n := (P.word ()).length
  set K := k + n
  set l := Nat.findGreatest P.GluedAt K
  have hl : P.GluedAt l := Nat.findGreatest_spec (m := P.place j₀) (by omega) (P.gluedAt_place j₀)
  have hK : ¬ P.GluedAt K := by
    rw [show K = k + 1 * n by simp [K], gluedAt_add_mul]
    exact hk
  have hlK : l < K := lt_of_le_of_ne (Nat.findGreatest_le K) fun e => hK (e ▸ hl)
  obtain ⟨j, hj⟩ := hP.exists_place_eq hl
  refine ⟨l, l / n, j, by rw [hj]; exact Nat.mod_add_div' _ _, hlK, ?_⟩
  by_contra hle
  have hg := hP.gluedAt_gap j
  have hdiv : P.place j + l / n * n = l := by rw [hj]; exact Nat.mod_add_div' _ _
  have hg' : P.GluedAt (l + hP.gap j) := by
    rw [show l + hP.gap j = P.place j + hP.gap j + l / n * n by omega, gluedAt_add_mul]
    exact hg
  have := hP.one_lt_gap j
  exact Nat.findGreatest_is_greatest (show l < l + hP.gap j by omega) (not_lt.1 hle) hg'

/-- The free rim is made of the runs, in the cycles of the face turn. -/
def runs (hne : Nonempty (P.GluedLabel × Bool)) :
    ArcCycles (CyclicOrder.faceTurn hP.gluedOrder) P.freeRim where
  point := hP.corner
  arc := hP.runPath
  eq_of_eq _ _ _ _ hs ht h := hP.eq_of_runPath hs ht h
  exists_eq := by
    rintro ⟨_, k, hk, x, hx, rfl⟩
    obtain ⟨l, m, j, hjl, hlk, hkl⟩ := hP.exists_mem_run hne hk
    set n := (P.word ()).length
    have hg := hP.one_lt_gap j
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((hP.gap j - 1 : ℕ) : ℝ) := ⟨_, rfl⟩
    have hc0 : 0 < c := hc ▸ Nat.cast_pos.2 (by omega)
    have h1 : (l : ℝ) + 1 ≤ k + n := by exact_mod_cast hlk
    have h2 : (k : ℝ) + n + 1 ≤ l + c + 1 := by
      rw [hc]
      exact_mod_cast (show k + n + 1 ≤ l + (hP.gap j - 1) + 1 by omega)
    have hl : (l : ℝ) = P.place j + m * n := by exact_mod_cast hjl.symm
    refine ⟨(j.1, !j.2), ⟨(x + n - l - 1) / c, div_nonneg (by linarith [hx.1]) hc0.le,
      (div_le_one hc0).2 (by linarith [hx.2])⟩, Subtype.ext ?_⟩
    refine congrArg (P.unshift.pt 1 ()) ((polygonPoint_eq_polygonPoint_iff hP.length_pos.ne').2
      ⟨1 - m, ?_⟩)
    simp only [runParam, Bool.not_not, Prod.mk.eta]
    rw [← hc, div_mul_cancel₀ _ hc0.ne', hl]
    push_cast
    ring

end IsSeparated

end Canon.PolygonScheme

import Canon.Topology.Knot.Polynomial.Existence.ReadOff
import Canon.Topology.Knot.Polynomial.Existence.TangencyLayered

/-!
# Erasing the crossings over a region

Let `K` be a closed region and `D` a diagram with no crossing over `K`. If an isotopy that stays
in the cylinder over `K` takes `D` to `D'`, then erasing the crossings of `D'` over `K` from its
oriented code gives back the oriented code of `D` (`nonempty_oIso_erase_of_isotopicIn`).

There are two steps.

* Combinatorics: let `S` be a set of crossings of `D'`. Suppose the passes of `D` are matched with
  the passes of `D'` outside `S`, respecting over, partners and signs, and that only passes of `S`
  are skipped between successors. Then the codes agree after erasing `S`
  (`nonempty_oIso_erase_of_passEquiv`).
* Geometry: such a matching is obtained from the isotopy (`Agreement.keptPass`).
-/

open Set

namespace Khovanov.PlaneDiagram

open Code LinkCode

variable {D D' : PlaneDiagram}

/-! ### Passes along one component -/

/-- The gap from a pass to itself is one full turn. -/
lemma gap_self (x : Pass D) : gap x x = 1 := by
  unfold gap
  simp

/-- Gaps subtract: when `z` is met before `y` on the way from `x`, the gap from `z` to `y` is what
remains of the gap from `x` to `y`. -/
lemma gap_eq_sub {x y z : Pass D} (hz : gap x z < gap x y) :
    gap z y = gap x y - gap x z := by
  have toZ := fract_add_gap (r := z) (fract_t x)
  have toY := fract_add_gap (r := y) (fract_t x)
  have hgap := gap_of_lifts toZ toY (by linarith) (by linarith [gap_pos x z, gap_le_one x y])
  linarith

/-- If `w` lies between `x` and `y`, then whatever is met before `y` from `w` is also met before
`y` from `x`. -/
lemma gap_lt_trans {x w y z : Pass D} (hw : gap x w < gap x y)
    (hz : gap w z < gap w y) : gap x z < gap x y := by
  have hrest := gap_eq_sub hw
  have toW := fract_add_gap (r := w) (fract_t x)
  have toZ := fract_add_gap (r := z) toW
  have hgap := gap_of_lifts (fract_t x) toZ (by linarith [gap_pos x w, gap_pos w z])
    (by linarith [gap_le_one x y])
  linarith

/-- Iterating the successor from `x` leads to any pass `y` on the same component, and all passes
met before arriving lie strictly between `x` and `y`. -/
theorem exists_succ_pow (Q : Pass D → Prop) {x y : Pass D} (hy : y.comp = x.comp)
    (hQ : ∀ z, z.comp = x.comp → gap x z < gap x y → Q z) :
    ∃ m, (succ D ^ (m + 1)) x = y ∧ ∀ i < m, Q ((succ D ^ (i + 1)) x) := by
  -- the passes strictly between a given pass and `y`
  obtain ⟨ahead, mem_ahead⟩ : ∃ F : Pass D → Finset (Pass D),
      ∀ a z, z ∈ F a ↔ z.comp = a.comp ∧ gap a z < gap a y :=
    ⟨fun a => Finset.univ.filter fun z : Pass D => z.comp = a.comp ∧ gap a z < gap a y,
      fun a z => by simp⟩
  -- induct on a strict bound for their number
  obtain ⟨N, hN⟩ : ∃ N, (ahead x).card < N := ⟨_, Nat.lt_succ_self _⟩
  induction N generalizing x with
  | zero => exact (Nat.not_lt_zero _ hN).elim
  | succ N step =>
    rcases eq_or_ne (succ D x) y with hxy | hxy
    · refine ⟨0, ?_, fun i hi => (Nat.not_lt_zero i hi).elim⟩
      simpa using hxy
    have hnext : gap x (succ D x) ≤ gap x y := (eq_succ_iff_min.1 rfl).2 y hy
    have hcloser := hnext.lt_of_ne fun e => hxy (eq_of_gap_eq (by rw [succ_comp, hy]) e)
    have hfewer : (ahead (succ D x)).card < (ahead x).card := by
      have hsub : ahead (succ D x) ⊆ ahead x := by
        intro z hz
        have ⟨hc, hg⟩ := (mem_ahead _ _).1 hz
        exact (mem_ahead _ _).2 ⟨hc.trans (succ_comp x), gap_lt_trans hcloser hg⟩
      have hnot : succ D x ∉ ahead (succ D x) := by
        intro hmem
        have hg := ((mem_ahead _ _).1 hmem).2
        linarith [gap_self (succ D x), gap_le_one (succ D x) y]
      exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
        ⟨succ D x, (mem_ahead _ _).2 ⟨succ_comp x, hcloser⟩, hnot⟩)
    obtain ⟨m, hm, hmid⟩ := step (hy.trans (succ_comp x).symm)
      (fun z hz hzy => hQ z (hz.trans (succ_comp x)) (gap_lt_trans hcloser hzy))
      (hfewer.trans_le (Nat.le_of_lt_succ hN))
    have shift : ∀ i : ℕ, (succ D ^ (i + 1)) x = (succ D ^ i) (succ D x) :=
      fun i => by rw [pow_succ, Equiv.Perm.mul_apply]
    refine ⟨m + 1, (shift _).trans hm, fun i hi => ?_⟩
    cases i with
    | zero => simpa using hQ _ (succ_comp x) hcloser
    | succ i =>
      rw [shift]
      exact hmid i (by omega)

/-- Two passes lie on one cycle of the successor exactly when they lie on one component. -/
theorem sameCycle_succ_iff {x y : Pass D} :
    Equiv.Perm.SameCycle (succ D) x y ↔ y.comp = x.comp := by
  have stay : ∀ m : ℕ, ((succ D ^ m) x).comp = x.comp := by
    intro m
    induction m with
    | zero => rfl
    | succ m prev =>
      rw [pow_succ', Equiv.Perm.mul_apply, succ_comp]
      exact prev
  refine ⟨fun hxy => ?_, fun hxy => ?_⟩
  · obtain ⟨m, rfl⟩ := hxy.exists_nat_pow_eq
    exact stay m
  · obtain ⟨m, hm, -⟩ := exists_succ_pow (fun _ => True) hxy fun _ _ _ => trivial
    refine ⟨((m + 1 : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast]
    exact hm

/-- If the component `i` is at the point of a pass at time `s`, then the pass is on `i`, and its
time is the fractional part of `s`. -/
lemma Pass.eq_of_toFun_eq {x : Pass D} {i : Fin D.n} {s : ℝ}
    (hs : D.toFun i s = x.pt) : x.comp = i ∧ Int.fract s = x.t := by
  have hcr : (D.toFun i s).1 ∈ D.crossings := by
    rw [hs]
    exact x.2.2
  have hx : x = Pass.mk' i s hcr := Pass.eq_of_pt_eq (by rw [Pass.pt_mk', hs])
  subst hx
  exact ⟨rfl, rfl⟩

/-- If a component runs from one pass to another within a single turn and meets no double point
strictly in between, the second pass is the successor of the first. -/
lemma succ_eq_of_no_crossing {x y : Pass D} {i : Fin D.n} {a b : ℝ}
    (hx : D.toFun i a = x.pt) (hy : D.toFun i b = y.pt) (hab : a < b) (hturn : b ≤ a + 1)
    (hfree : ∀ w ∈ Ioo a b, (D.toFun i w).1 ∉ D.crossings) :
    succ D x = y := by
  have ⟨hxi, hxa⟩ := Pass.eq_of_toFun_eq hx
  have ⟨hyi, hyb⟩ := Pass.eq_of_toFun_eq hy
  refine Eq.symm (eq_succ_iff.2 ⟨hyi.trans hxi.symm, a, b, hxa, hyb, hab, hturn, ?_⟩)
  intro z hz w hw hmem
  refine hfree w hmem ?_
  have hzi : z.comp = i := hz.trans hxi
  rw [← hzi, ← Pass.toFun_fract, hw]
  exact pass_comp_crossings z

/-! ### Legs, and the walk straight through a set of crossings -/

/-- The pass underlying a leg at `c` goes through `c`. -/
lemma leg_cross (c : D.crossings) (j : ZMod 4) : (leg c j).1.cross = c := by
  have hback := (legEquiv D).symm_apply_apply (c, j)
  exact congrArg Prod.fst hback

/-- Turning by two legs keeps the pass and reverses the direction. -/
lemma leg_add_two (c : D.crossings) (j : ZMod 4) :
    leg c (j + 2) = ((leg c j).1, !(leg c j).2) := by
  have e₁ : (1 : ZMod 4) + 2 = 3 := by decide
  have e₂ : (2 : ZMod 4) + 2 = 0 := by decide
  have e₃ : (3 : ZMod 4) + 2 = 1 := by decide
  rcases zmod4_cases j with rfl | rfl | rfl | rfl <;> simp [e₁, e₂, e₃]

/-- The crossing of a leg of the code is the crossing of the corresponding pass. -/
lemma fst_eq_cross (l : (code D).C × ZMod 4) : l.1 = (legEquiv D l).1.cross := by
  rcases l with ⟨c, j⟩
  exact (leg_cross c j).symm

/-- In terms of passes, the edge involution of the code is `germα`. -/
lemma legEquiv_α (l : (code D).C × ZMod 4) :
    legEquiv D ((code D).α l) = germα (legEquiv D l) :=
  (legEquiv D).apply_symm_apply _

/-- The walk that follows edges and crosses straight over at every crossing in `X`. -/
noncomputable abbrev straightWalk (X : Finset (code D).C) : Equiv.Perm ((code D).C × ZMod 4) :=
  (code D).walk X fun l => (l.1, l.2 + 2)

/-- One step along the component in the direction of a leg: to the successor for an incoming leg,
to the predecessor for an outgoing one. -/
noncomputable def onward :
    Bool → Equiv.Perm (Pass D)
  | false => succ D
  | true => (succ D).symm

/-- In either direction, the cycles of `onward` are the components. -/
lemma sameCycle_onward_iff {b : Bool} {x y : Pass D} :
    (onward b).SameCycle x y ↔ y.comp = x.comp := by
  cases b with
  | false => exact sameCycle_succ_iff
  | true => exact (Equiv.Perm.sameCycle_inv (f := succ D)).trans sameCycle_succ_iff

variable {S : Finset (code D).C}

/-- At a crossing outside `S` the walk just takes the edge. -/
lemma straightWalk_of_not_mem {l : (code D).C × ZMod 4} {x : Pass D} {o : Bool}
    (hl : legEquiv D l = (x, o)) (hx : x.cross ∉ S) :
    legEquiv D (straightWalk S l) = germα (x, o) := by
  have hout : l.1 ∉ S := by
    rw [fst_eq_cross l, hl]
    exact hx
  rw [straightWalk, walk_apply, effConn_of_not_mem _ _ _ _ hout, legEquiv_α, hl]

/-- At a crossing of `S` the walk advances by one pass without changing direction. -/
lemma straightWalk_of_mem {l : (code D).C × ZMod 4} {x : Pass D} {o : Bool}
    (hl : legEquiv D l = (x, o)) (hx : x.cross ∈ S) :
    legEquiv D (straightWalk S l) = (onward o x, o) := by
  have hin : l.1 ∈ S := by
    rw [fst_eq_cross l, hl]
    exact hx
  have hhere : leg l.1 l.2 = (x, o) := hl
  have hacross : legEquiv D ((l.1, l.2 + 2) : (code D).C × ZMod 4) = (x, !o) :=
    (leg_add_two l.1 l.2).trans (by rw [hhere])
  rw [straightWalk, walk_apply, effConn_of_mem _ _ _ (connOK_erase _ _) _ hin, legEquiv_α,
    hacross]
  cases o <;> simp [germα, onward]

/-- As long as the crossings met are in `S`, the walk follows a component in a fixed direction. -/
lemma straightWalk_pow {l : (code D).C × ZMod 4} {x : Pass D} {o : Bool}
    (hl : legEquiv D l = (x, o)) (m : ℕ)
    (hin : ∀ i < m, ((onward o ^ i) x).cross ∈ S) :
    legEquiv D ((straightWalk S ^ m) l) = ((onward o ^ m) x, o) := by
  induction m with
  | zero => exact hl
  | succ m prev =>
    have hsofar := prev fun i hi => hin i (by omega)
    have hnow := straightWalk_of_mem hsofar (hin m m.lt_succ_self)
    rw [pow_succ', Equiv.Perm.mul_apply, hnow, pow_succ', Equiv.Perm.mul_apply]

/-- The walk from a leg never leaves `S` exactly when every pass on the component of that leg is at
a crossing of `S`. -/
lemma forall_sameCycle_mem_iff {l : (code D).C × ZMod 4} :
    (∀ l', (straightWalk S).SameCycle l l' → l'.1 ∈ S) ↔
      ∀ z : Pass D, z.comp = (legEquiv D l).1.comp → z.cross ∈ S := by
  rcases hl : legEquiv D l with ⟨x, o⟩
  refine ⟨fun hwalk z hz => ?_, fun hcomp l' hl' => ?_⟩
  · have hall : ∀ i : ℕ, ((onward o ^ i) x).cross ∈ S := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i prev =>
        have hi := hwalk ((straightWalk S ^ i) l) ⟨(i : ℤ), by rw [zpow_natCast]⟩
        rwa [fst_eq_cross, straightWalk_pow hl i prev] at hi
    obtain ⟨i, rfl⟩ := ((sameCycle_onward_iff (b := o)).2 hz).exists_nat_pow_eq
    exact hall i
  · have stay : ∀ i : ℕ, ((onward o ^ i) x).comp = x.comp := fun i =>
      (sameCycle_onward_iff (b := o)).1 ⟨(i : ℤ), by rw [zpow_natCast]⟩
    obtain ⟨i, rfl⟩ := hl'.exists_nat_pow_eq
    rw [fst_eq_cross, straightWalk_pow hl i fun j _ => hcomp _ (stay j)]
    exact hcomp _ (stay i)

/-- When a component has all its crossings in `S`, the walk from one of its legs runs through
exactly the legs of that component with the same direction. -/
lemma sameCycle_straightWalk_iff {l l' : (code D).C × ZMod 4}
    (hin : ∀ z : Pass D, z.comp = (legEquiv D l).1.comp → z.cross ∈ S) :
    (straightWalk S).SameCycle l l' ↔
      (legEquiv D l').1.comp = (legEquiv D l).1.comp ∧
        (legEquiv D l').2 = (legEquiv D l).2 := by
  rcases hl : legEquiv D l with ⟨x, o⟩
  rw [hl] at hin
  have stay : ∀ i : ℕ, ((onward o ^ i) x).comp = x.comp := fun i =>
    (sameCycle_onward_iff (b := o)).1 ⟨(i : ℤ), by rw [zpow_natCast]⟩
  have hrun : ∀ i : ℕ, legEquiv D ((straightWalk S ^ i) l) = ((onward o ^ i) x, o) := fun i =>
    straightWalk_pow hl i fun j _ => hin _ (stay j)
  constructor
  · intro hl'
    obtain ⟨i, rfl⟩ := hl'.exists_nat_pow_eq
    rw [hrun]
    exact ⟨stay i, rfl⟩
  · rintro ⟨hcomp, hdir⟩
    obtain ⟨i, hi⟩ := ((sameCycle_onward_iff (b := o)).2 hcomp).exists_nat_pow_eq
    refine ⟨(i : ℤ), ?_⟩
    rw [zpow_natCast]
    refine (legEquiv D).injective ?_
    rw [hrun]
    exact Prod.ext hi hdir.symm

variable (S) in
open Classical in
/-- The components with at least one crossing and with no crossing outside `S`. -/
noncomputable def swallowed :
    Finset (Fin D.n) :=
  Finset.univ.filter fun i =>
    (∃ z : Pass D, z.comp = i) ∧ ∀ z : Pass D, z.comp = i → z.cross ∈ S

variable (S) in
/-- The closed loops of legs inside `S` number two for every swallowed component, since each can
be run through in both directions. -/
theorem loopOrbits_eq_two_mul_swallowed : (code D).loopOrbits S (fun l => (l.1, l.2 + 2)) =
    2 * (swallowed S).card := by
  classical
  have hleg : ∀ (x : Pass D) (o : Bool), ∃ l : (code D).C × ZMod 4, legEquiv D l = (x, o) :=
    fun x o => (legEquiv D).surjective (x, o)
  -- the legs on a given component with a given direction
  let oneWay : Fin D.n × Bool → Finset ((code D).C × ZMod 4) := fun a =>
    Finset.univ.filter fun l => (legEquiv D l).1.comp = a.1 ∧ (legEquiv D l).2 = a.2
  have hloops :
      (Finset.univ.filter fun l => ∀ l', (straightWalk S).SameCycle l l' → l'.1 ∈ S).image
          (fun l => Finset.univ.filter fun l' => (straightWalk S).SameCycle l l') =
        (swallowed S ×ˢ (Finset.univ : Finset Bool)).image oneWay := by
    ext T
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      and_true, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨l, hl, rfl⟩
      have hall := forall_sameCycle_mem_iff.1 hl
      have hsw : (legEquiv D l).1.comp ∈ swallowed S :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨(legEquiv D l).1, rfl⟩, hall⟩
      refine ⟨((legEquiv D l).1.comp, (legEquiv D l).2), hsw, ?_⟩
      ext l'
      simp only [oneWay, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (sameCycle_straightWalk_iff hall).symm
    · rintro ⟨⟨i, o⟩, hi, rfl⟩
      simp only [swallowed, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨⟨x, rfl⟩, hall⟩ := hi
      obtain ⟨l, hl⟩ := hleg x o
      have hall' : ∀ z : Pass D, z.comp = (legEquiv D l).1.comp → z.cross ∈ S := by
        rw [hl]
        exact hall
      refine ⟨l, forall_sameCycle_mem_iff.2 hall', ?_⟩
      ext l'
      simp only [oneWay, Finset.mem_filter, Finset.mem_univ, true_and]
      have hiff := sameCycle_straightWalk_iff (l' := l') hall'
      rw [hl] at hiff
      exact hiff
  rw [show (code D).loopOrbits S (fun l => (l.1, l.2 + 2)) = _ from congrArg Finset.card hloops,
    Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  · -- a swallowed component has a leg in each direction, so `oneWay` tells the pairs apart
    rintro ⟨i, o⟩ hio ⟨i', o'⟩ - hsame
    have hi : i ∈ swallowed S := (Finset.mem_product.1 (Finset.mem_coe.1 hio)).1
    simp only [swallowed, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨x, rfl⟩ := hi.1
    obtain ⟨l, hl⟩ := hleg x o
    have hmem : l ∈ oneWay (x.comp, o) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hl]; exact ⟨rfl, rfl⟩⟩
    rw [show oneWay (x.comp, o) = oneWay (i', o') from hsame] at hmem
    obtain ⟨-, hcomp, hdir⟩ := Finset.mem_filter.1 hmem
    rw [hl] at hcomp hdir
    exact Prod.ext hcomp hdir

/-- Starting at an outgoing leg, an edge of the erasure ends at the next pass that is not in `S`. -/
lemma erase_α_eq_of_between
    {l l' : ((code D).erase S).C × ZMod 4} {x y : Pass D}
    (hl : legEquiv D ((l.1.1, l.2) : (code D).C × ZMod 4) = (x, true))
    (hl' : legEquiv D ((l'.1.1, l'.2) : (code D).C × ZMod 4) = (y, false))
    (hxy : y.comp = x.comp)
    (hskip : ∀ z, z.comp = x.comp → gap x z < gap x y → z.cross ∈ S) :
    ((code D).erase S).α l = l' := by
  have hx : x.cross ∉ S := by
    have hkept : ((l.1.1, l.2) : (code D).C × ZMod 4).1 ∉ S := l.1.2
    rw [fst_eq_cross, hl] at hkept
    exact hkept
  obtain ⟨N, harrive, hmid⟩ := exists_succ_pow (fun z => z.cross ∈ S) hxy hskip
  have hmid' : ∀ a < N, ((succ D ^ a) (succ D x)).cross ∈ S := by
    intro a ha
    have hcross := hmid a ha
    rwa [pow_succ, Equiv.Perm.mul_apply] at hcross
  have hrun : ∀ b ≤ N, legEquiv D ((straightWalk S ^ (b + 1)) (l.1.1, l.2)) =
      ((succ D ^ (b + 1)) x, false) := by
    intro b hb
    rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact straightWalk_pow (straightWalk_of_not_mem hl hx) b
      fun a ha => hmid' a (by omega)
  refine (splice_α_eq_iff _ _ _ _ _).2 ⟨N, (legEquiv D).injective ?_, fun a ha => ?_⟩
  · exact (hrun N le_rfl).trans (by rw [harrive, hl'])
  · rw [fst_eq_cross, hrun a (by omega)]
    exact hmid a ha

variable (S) in
/-- A leg of the erasure amounts to a direction together with a pass that is not in `S`. -/
noncomputable def keptLegs :
    ((code D).erase S).C × ZMod 4 ≃
      {x : Pass D // x.cross ∉ S} × Bool where
  toFun l :=
    (⟨(legEquiv D (l.1.1, l.2)).1, fun hmem => l.1.2 ((leg_cross l.1.1 l.2) ▸ hmem)⟩,
      (legEquiv D (l.1.1, l.2)).2)
  invFun a :=
    (⟨((legEquiv D).symm (a.1.1, a.2)).1, a.1.2⟩, ((legEquiv D).symm (a.1.1, a.2)).2)
  left_inv l := by
    obtain ⟨hcross, hturn⟩ := Prod.ext_iff.1 ((legEquiv D).symm_apply_apply (l.1.1, l.2))
    exact Prod.ext (Subtype.ext hcross) hturn
  right_inv a := by
    obtain ⟨hpass, hdir⟩ := Prod.ext_iff.1 ((legEquiv D).apply_symm_apply (a.1.1, a.2))
    exact Prod.ext (Subtype.ext hpass) hdir

/-- The free circles of `D` are counted by those of `D'` together with the components of `D'`
that `T` swallows. -/
lemma freeCount_eq_add_swallowed {T : Finset (code D').C} (τ : Fin D.n ≃ Fin D'.n)
    (g : Pass D ≃ {y : Pass D' // y.cross ∉ T}) (hg : ∀ x, (g x).1.comp = τ x.comp) :
    freeCount D = freeCount D' + (swallowed T).card := by
  classical
  have hfree : ∀ i, (∀ x : Pass D, x.comp ≠ i) ↔
      ∀ y : Pass D', y.comp = τ i → y.cross ∈ T := by
    refine fun i => ⟨fun hno y hy => ?_, fun hall x hx => ?_⟩
    · by_contra hyT
      obtain ⟨x, hx⟩ := g.surjective ⟨y, hyT⟩
      have hxc := hg x
      rw [hx] at hxc
      exact hno x (τ.injective (hxc.symm.trans hy))
    · exact (g x).2 (hall _ ((hg x).trans (congrArg τ hx)))
  have hcount : freeCount D = (Finset.univ.filter fun j : Fin D'.n =>
      ∀ y : Pass D', y.comp = j → y.cross ∈ T).card := by
    refine Finset.card_equiv τ fun i => ?_
    simp [hfree]
  have mem_sw : ∀ j, j ∈ swallowed T ↔
      (∃ y : Pass D', y.comp = j) ∧ ∀ y : Pass D', y.comp = j → y.cross ∈ T := fun j => by
    simp only [swallowed, Finset.mem_filter, Finset.mem_univ, true_and]
  have hapart : Disjoint
      (Finset.univ.filter fun j : Fin D'.n => ∀ y : Pass D', y.comp ≠ j) (swallowed T) := by
    refine Finset.disjoint_left.2 fun j hj hsw => ?_
    obtain ⟨⟨y, hy⟩, -⟩ := (mem_sw j).1 hsw
    exact (Finset.mem_filter.1 hj).2 y hy
  have hsplit : (Finset.univ.filter fun j : Fin D'.n =>
        ∀ y : Pass D', y.comp = j → y.cross ∈ T) =
      (Finset.univ.filter fun j : Fin D'.n => ∀ y : Pass D', y.comp ≠ j) ∪ swallowed T := by
    ext j
    simp only [mem_sw, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hall => ?_, ?_⟩
    · rcases Classical.em (∃ y : Pass D', y.comp = j) with hj | hj
      · exact Or.inr ⟨hj, hall⟩
      · exact Or.inl fun y hy => hj ⟨y, hy⟩
    · rintro (hno | ⟨-, hall⟩) y hy
      · exact (hno y hy).elim
      · exact hall y hy
  exact hcount.trans
    ((congrArg Finset.card hsplit).trans (Finset.card_union_of_disjoint hapart))

/-- Suppose the passes of `D` are matched with the passes of `D'` not in `S`, respecting over,
partners and signs, and that between the images of successive passes there are only passes of `S`.
Then erasing `S` from the code of `D'` gives the code of `D`. -/
theorem nonempty_oIso_erase_of_passEquiv
    {S : Finset (code D').C} (τ : Fin D.n ≃ Fin D'.n)
    (g : Pass D ≃ {y : Pass D' // y.cross ∉ S})
    (hgτ : ∀ x, (g x).1.comp = τ x.comp)
    (hgover : ∀ x, (g x).1.over = x.over)
    (hgpartner : ∀ x, (g (partner D x)).1 = partner D' (g x).1)
    (hgsign : ∀ c, ε (g (overPass c)).1.cross = ε c)
    (hgskip : ∀ x (y : Pass D'), y.comp = (g x).1.comp →
      gap (g x).1 y < gap (g x).1 (g (succ D x)).1 → y.cross ∈ S) :
    Nonempty <| OIso (orient D) ((orient D').erase S) := by
  let Ψ : (code D).C × ZMod 4 ≃ ((code D').erase S).C × ZMod 4 :=
    (legEquiv D).trans <| (g.prodCongr (Equiv.refl Bool)).trans (keptLegs S).symm
  have hΨ : ∀ l, legEquiv D' ((Ψ l).1.1, (Ψ l).2) =
      ((g (legEquiv D l).1).1, (legEquiv D l).2) := fun l =>
    (legEquiv D').apply_symm_apply ((g (legEquiv D l).1).1, (legEquiv D l).2)
  -- the same, for a leg whose pass and direction are known
  have hΨ' : ∀ {l : (code D).C × ZMod 4} {x : Pass D} {o : Bool}, legEquiv D l = (x, o) →
      legEquiv D' ((Ψ l).1.1, (Ψ l).2) = ((g x).1, o) := by
    intro l x o hl
    have himage := hΨ l
    rw [hl] at himage
    exact himage
  -- edges, read in the direction of travel
  have hforward : ∀ {l l' : (code D).C × ZMod 4} {x : Pass D}, legEquiv D l = (x, true) →
      legEquiv D l' = (succ D x, false) → ((code D').erase S).α (Ψ l) = Ψ l' := by
    intro l l' x hl hl'
    have hstart := hΨ' hl
    have hend := hΨ' hl'
    exact erase_α_eq_of_between hstart hend (by rw [hgτ, hgτ, succ_comp]) (hgskip x)
  have hedges : ∀ l, ((code D').erase S).α (Ψ l) = Ψ ((code D).α l) := by
    intro l
    have hother : legEquiv D ((code D).α l) = germα (legEquiv D l) := legEquiv_α l
    rcases hl : legEquiv D l with ⟨x, _ | _⟩
    · rw [hl] at hother
      simp only [germα, Bool.false_eq_true, if_false] at hother
      have hsucc : legEquiv D l = (succ D ((succ D).symm x), false) := by
        rw [hl, Equiv.apply_symm_apply]
      have hrev := hforward hother hsucc
      rw [← hrev]
      exact ((code D').erase S).α_α _
    · rw [hl] at hother
      simp only [germα, if_true] at hother
      exact hforward hl hother
  -- crossings go to crossings, and the numbering of the legs is kept
  have hplace : ∀ (c : D.crossings) (j : ZMod 4),
      (Ψ (c, j)).1.1 = (g (overPass c)).1.cross ∧ (Ψ (c, j)).2 = j := by
    intro c j
    have hupper : overPass (g (overPass c)).1.cross = (g (overPass c)).1 :=
      (eq_overPass (by rw [hgover, overPass_over])).symm
    have hlower : underPass (g (overPass c)).1.cross = (g (underPass c)).1 := by
      rw [underPass, hupper, underPass, hgpartner]
    have hlegs : leg (g (overPass c)).1.cross j = ((g (leg c j).1).1, (leg c j).2) := by
      rcases zmod4_cases j with rfl | rfl | rfl | rfl <;> simp [hupper, hlower, hgsign]
    have hboth : (((Ψ (c, j)).1.1, (Ψ (c, j)).2) : D'.crossings × ZMod 4) =
        ((g (overPass c)).1.cross, j) :=
      (legEquiv D').injective ((hΨ (c, j)).trans hlegs.symm)
    exact Prod.ext_iff.1 hboth
  refine ⟨OIso.ofLegEquiv Ψ hedges (fun c j => ?_) (fun c => Or.inl (hplace c 0).2) ?_
    fun l => ?_⟩
  · obtain ⟨hc, hj⟩ := hplace c j
    obtain ⟨hc', hj'⟩ := hplace c (j + 1)
    exact Prod.ext (Subtype.ext (hc'.trans hc.symm)) (hj'.trans (congrArg (· + 1) hj.symm))
  · change freeCount D =
      freeCount D' + (code D').loopOrbits S (fun l => (l.1, l.2 + 2)) / 2
    have hfree := freeCount_eq_add_swallowed τ g hgτ
    rwa [loopOrbits_eq_two_mul_swallowed S, Nat.mul_div_cancel_left _ Nat.two_pos]
  · exact congrArg Prod.snd (hΨ l)

/-! ### Links that coincide away from a region -/

open Filter Topology in
/-- If two parametrisations trace the same curve in the same direction, then the velocity of one
is a positive multiple of the velocity of the other. -/
lemma exists_pos_smul_of_eventuallyEq {P Q : ℝ → ℝ × ℝ} {θ : ℝ → ℝ} {a : ℝ}
    {v w : ℝ × ℝ} (hθ : Continuous θ) (hinc : StrictMono θ) (hP : HasDerivAt P v a)
    (hQ : HasDerivAt Q w (θ a)) (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hPQ : P =ᶠ[𝓝 a] Q ∘ θ) :
    ∃ r : ℝ, 0 < r ∧ v = r • w := by
  have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
  -- both difference quotients converge from the right
  have limP : Tendsto (slope P a) (𝓝[>] a) (𝓝 v) := by
    refine (hasDerivAt_iff_tendsto_slope.1 hP).mono_left ?_
    exact nhdsWithin_mono _ fun x hx => ne_of_gt hx
  have hθa : Tendsto θ (𝓝[>] a) (𝓝[≠] θ a) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (hθ.tendsto a).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hax : a < x := hx
      exact (hinc hax).ne'
  have limQ : Tendsto (fun x => slope Q (θ a) (θ x)) (𝓝[>] a) (𝓝 w) :=
    (hasDerivAt_iff_tendsto_slope.1 hQ).comp hθa
  have limScaled : Tendsto
      (fun x => (‖slope P a x‖ / ‖slope Q (θ a) (θ x)‖) • slope Q (θ a) (θ x))
      (𝓝[>] a) (𝓝 ((‖v‖ / ‖w‖) • w)) :=
    (limP.norm.div limQ.norm hnorm).smul limQ
  -- the first quotient is the second one, rescaled to the right length
  have hrescale : (fun x => (‖slope P a x‖ / ‖slope Q (θ a) (θ x)‖) • slope Q (θ a) (θ x))
      =ᶠ[𝓝[>] a] slope P a := by
    filter_upwards [nhdsWithin_le_nhds hPQ, self_mem_nhdsWithin,
      limQ.norm.eventually_ne hnorm] with x hxeq hx hxne
    have hax : a < x := hx
    have hatx : P x = Q (θ x) := hxeq
    have hata : P a = Q (θ a) := hPQ.self_of_nhds
    have hQne : ‖slope Q (θ a) (θ x)‖ ≠ 0 := hxne
    have hstep : θ x - θ a ≠ 0 := sub_ne_zero.2 (hinc hax).ne'
    have hrate : (θ x - θ a) / (x - a) * (θ x - θ a)⁻¹ = (x - a)⁻¹ := by
      rw [div_mul_eq_mul_div, mul_inv_cancel₀ hstep, one_div]
    have hquot : slope P a x = ((θ x - θ a) / (x - a)) • slope Q (θ a) (θ x) := by
      rw [slope_def_module, slope_def_module, smul_smul, hrate, hatx, hata]
    have hrate0 : 0 ≤ (θ x - θ a) / (x - a) :=
      div_nonneg (sub_nonneg.2 (hinc hax).le) (sub_nonneg.2 hax.le)
    rw [hquot, norm_smul, Real.norm_of_nonneg hrate0, mul_div_cancel_right₀ _ hQne]
  refine ⟨‖v‖ / ‖w‖, ?_, tendsto_nhds_unique limP (limScaled.congr' hrescale)⟩
  exact div_pos (norm_pos_iff.2 hv0) (norm_pos_iff.2 hw0)

/-- The relation between two links that an isotopy inside the cylinder over `K` leaves behind.
Components correspond, up to reparametrisation. Corresponding points are over the interior of `K`
at the same time and are equal when they are not over it, and the correspondence respects and
reflects equality of points. -/
structure Agreement (K : Set (ℝ × ℝ)) (E E' : PlaneDiagram) where
  /-- Which component of the second link belongs to a component of the first. -/
  σ : Fin E.n ≃ Fin E'.n
  /-- The change of time along each component. -/
  φ : Fin E.n → ℝ ≃ₜ ℝ
  mono : ∀ k, StrictMono (φ k)
  shift : ∀ k a, φ k (a + 1) = φ k a + 1
  outside : ∀ k a, (E.toFun k a).1 ∉ interior K → E'.toFun (σ k) (φ k a) = E.toFun k a
  inside : ∀ k a, (E'.toFun (σ k) (φ k a)).1 ∈ interior K ↔ (E.toFun k a).1 ∈ interior K
  toFun_eq_iff : ∀ k a l b,
    E'.toFun (σ k) (φ k a) = E'.toFun (σ l) (φ l b) ↔ E.toFun k a = E.toFun l b

/-- Links that are isotopic inside the cylinder over `K` have an agreement. -/
theorem IsotopicIn.nonempty_agreement {K : Set (ℝ × ℝ)} (hiso : D.IsotopicIn K D') :
    Nonempty (Agreement K D D') := by
  obtain ⟨τ, θ, hinc, hturn, hfix, hover, hrefl, hresp, -⟩ := TangencyArcs.isotopicIn_data hiso
  exact ⟨⟨τ, θ, hinc, hturn, hfix, hover,
    fun k a l b => ⟨hrefl k a l b, hresp k a l b⟩⟩⟩

namespace Agreement

variable
  {K : Set (ℝ × ℝ)}
  (m : Agreement K D D')

/-- The correspondence reaches all times of all components of the second link. -/
lemma exists_eq (l : Fin D'.n) (b : ℝ) : ∃ k a, m.σ k = l ∧ m.φ k a = b :=
  ⟨m.σ.symm l, (m.φ (m.σ.symm l)).symm b, m.σ.apply_symm_apply l,
    (m.φ (m.σ.symm l)).apply_symm_apply b⟩

/-- The same agreement with the two links exchanged. -/
noncomputable def symm :
    Agreement K D' D where
  σ := m.σ.symm
  φ l := (m.φ (m.σ.symm l)).symm
  mono l a b hab := by
    refine (m.mono (m.σ.symm l)).lt_iff_lt.1 ?_
    simpa using hab
  shift l b := by
    apply (m.φ (m.σ.symm l)).injective
    simp [m.shift]
  outside l b hb := by
    obtain ⟨k, a, rfl, rfl⟩ := m.exists_eq l b
    have ha := mt (m.inside k a).2 hb
    simp [m.outside k a ha]
  inside l b := by
    obtain ⟨k, a, rfl, rfl⟩ := m.exists_eq l b
    simpa using (m.inside k a).symm
  toFun_eq_iff l b l' b' := by
    obtain ⟨k, a, rfl, rfl⟩ := m.exists_eq l b
    obtain ⟨k', a', rfl, rfl⟩ := m.exists_eq l' b'
    simpa using (m.toFun_eq_iff k a k' a').symm

/-- A point is over `K` exactly if the corresponding point is. -/
lemma mem_iff (k : Fin D.n) (a : ℝ) :
    (D'.toFun (m.σ k) (m.φ k a)).1 ∈ K ↔ (D.toFun k a).1 ∈ K := by
  by_cases hin : (D.toFun k a).1 ∈ interior K
  · exact iff_of_true (interior_subset ((m.inside k a).2 hin)) (interior_subset hin)
  · rw [m.outside k a hin]

/-- A point that is not over `K` is its own corresponding point. -/
lemma eq_of_not_mem {i : Fin D.n} {s : ℝ} (hout : (D.toFun i s).1 ∉ K) :
    D'.toFun (m.σ i) (m.φ i s) = D.toFun i s := by
  exact m.outside i s fun hin => hout (interior_subset hin)

include m in
/-- Outside `K` a point is a crossing of one diagram exactly if it is one of the other. -/
lemma mem_crossings_iff {x : ℝ × ℝ} (hx : x ∉ K) :
    x ∈ D'.crossings ↔ x ∈ D.crossings := by
  -- by symmetry it is enough to carry crossings along an agreement
  have carry : ∀ A B : PlaneDiagram, Agreement K A B →
      x ∈ A.crossings → x ∈ B.crossings := by
    rintro A B n ⟨k, l, a, b, ha, hb, hne⟩
    have hka := n.eq_of_not_mem (i := k) (s := a) (by rwa [ha])
    have hlb := n.eq_of_not_mem (i := l) (s := b) (by rwa [hb])
    refine ⟨n.σ k, n.σ l, n.φ k a, n.φ l b, ?_, ?_, ?_⟩
    · rw [hka, ha]
    · rw [hlb, hb]
    · rw [hka, hlb]
      exact hne
  exact ⟨carry _ _ m.symm, carry _ _ m⟩

/-- At a point not over `K` the two links move in the same direction. -/
lemma exists_velocity_eq_smul (hclosed : IsClosed K) {k : Fin D.n} {a : ℝ}
    (ha : (D.toFun k a).1 ∉ K) :
    ∃ r : ℝ, 0 < r ∧ D.velocity k a = r • D'.velocity (m.σ k) (m.φ k a) := by
  refine exists_pos_smul_of_eventuallyEq (m.φ k).continuous (m.mono k)
    (hasDerivAt_proj k a) (hasDerivAt_proj _ _)
    (D.deriv_ne_zero _ _) (D'.deriv_ne_zero _ _) ?_
  filter_upwards [(D.smooth k).continuous.fst.continuousAt.preimage_mem_nhds
    (hclosed.isOpen_compl.mem_nhds ha)] with b hb
  have hsame := m.eq_of_not_mem (i := k) (s := b) hb
  exact congrArg Prod.fst hsame.symm

/-- The correspondence preserves the sign of a crossing that is not over `K`. -/
lemma crossingSign_eq (hclosed : IsClosed K) {k l : Fin D.n} {a b : ℝ}
    (ha : (D.toFun k a).1 ∉ K) (hb : (D.toFun l b).1 ∉ K) :
    D'.crossingSign (m.σ k) (m.φ k a) (m.σ l) (m.φ l b) = D.crossingSign k a l b := by
  obtain ⟨q, hq, hvq⟩ := m.exists_velocity_eq_smul hclosed ha
  obtain ⟨r, hr, hvr⟩ := m.exists_velocity_eq_smul hclosed hb
  have hqr : 0 < q * r := mul_pos hq hr
  simp only [crossingSign, hvq, hvr, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [← one_mul (SignType.sign (_ - _)), ← sign_pos hqr, ← sign_mul]
  congr 1
  ring

/-- A pass of the first diagram that is not over `K`, seen as a pass of the second. -/
noncomputable def image (x : Pass D) (hx : x.pt.1 ∉ K) : Pass D' :=
  Pass.mk' (m.σ x.comp) (m.φ x.comp x.t) (by
    have hcross := (m.mem_crossings_iff hx).2 (pass_comp_crossings x)
    rw [m.eq_of_not_mem hx]
    exact hcross)

variable
  {p : Pass D}
  (hp : p.pt.1 ∉ K)

/-- The corresponding pass goes through the same point of space. -/
lemma pt_image :
    (m.image p hp).pt = p.pt :=
  (Pass.pt_mk' _ _ _).trans <| m.eq_of_not_mem hp

/-- The corresponding pass is on the corresponding component. -/
lemma comp_image :
    (m.image p hp).comp = m.σ p.comp :=
  rfl

/-- The corresponding pass happens at the reparametrised time, taken modulo whole turns. -/
lemma t_image :
    (m.image p hp).t = Int.fract (m.φ p.comp p.t) :=
  rfl

/-- If a pass does not lie over `K`, neither does its partner, which sits at the same crossing. -/
lemma partner_not_mem {x : Pass D} (hx : x.pt.1 ∉ K) :
    (partner D x).pt.1 ∉ K := by
  have hpt := Pass.cross_eq_iff.1 (cross_partner x)
  rw [hpt]
  exact hx

/-- The passes of the second diagram away from `K` are all images of passes of the first. -/
lemma exists_image_eq {y : Pass D'} (hy : y.pt.1 ∉ K) :
    ∃ x hx, m.image x hx = y := by
  obtain ⟨k, a, hk, ha⟩ := m.exists_eq y.comp y.t
  have hpt : D'.toFun (m.σ k) (m.φ k a) = y.pt := by rw [hk, ha]; rfl
  have hout : (D.toFun k a).1 ∉ K := by rwa [← m.mem_iff, hpt]
  have hsame : y.pt = D.toFun k a := hpt.symm.trans (m.eq_of_not_mem hout)
  have hcross := (m.mem_crossings_iff hout).1
    (by rw [← hsame]; exact pass_comp_crossings y)
  have hnew : (Pass.mk' k a hcross).pt.1 ∉ K := by rwa [Pass.pt_mk']
  exact ⟨Pass.mk' k a hcross, hnew, Pass.eq_of_pt_eq
    (((m.pt_image hnew).trans (Pass.pt_mk' _ _ _)).trans hsame.symm)⟩

/-- The bijection between the passes of the two diagrams that do not lie over `K`. -/
noncomputable def outPasses :
    {x : Pass D // x.pt.1 ∉ K} ≃ {y : Pass D' // y.pt.1 ∉ K} :=
  Equiv.ofBijective (fun a => ⟨m.image a.1 a.2, (m.pt_image a.2).symm ▸ a.2⟩)
    ⟨fun a b hab => Subtype.ext (Pass.eq_of_pt_eq (by
        rw [← m.pt_image a.2, ← m.pt_image b.2]
        exact congrArg (fun c => c.1.pt) hab)),
      fun b => by
        obtain ⟨a, ha, hab⟩ := m.exists_image_eq b.2
        exact ⟨⟨a, ha⟩, Subtype.ext hab⟩⟩

/-- Taking partners commutes with passing to the second diagram. -/
lemma image_partner {x : Pass D} (hx : x.pt.1 ∉ K) :
    m.image (partner D x) (partner_not_mem hx) = partner D' (m.image x hx) := by
  have hcross : (m.image (partner D x) (partner_not_mem hx)).cross = (m.image x hx).cross := by
    have hpt := Pass.cross_eq_iff.1 (cross_partner x)
    rw [Pass.cross_eq_iff, m.pt_image, m.pt_image]
    exact hpt
  have hne : m.image (partner D x) (partner_not_mem hx) ≠ m.image x hx := by
    intro h
    apply partner_ne x
    apply Pass.eq_of_pt_eq
    rw [← m.pt_image (partner_not_mem hx), h, m.pt_image hx]
  exact eq_partner_of_cross_eq hcross hne

/-- A pass off `K` is an overpass exactly if its image is one. -/
lemma over_image {x : Pass D} (hx : x.pt.1 ∉ K) :
    (m.image x hx).over = x.over := by
  rw [Pass.over, Pass.over, ← m.image_partner hx, m.pt_image, m.pt_image]

/-- The sign of a crossing off `K` is the same in both diagrams. -/
lemma ε_image (hclosed : IsClosed K) {c : D.crossings}
    (hc : (overPass c).pt.1 ∉ K) :
    ε (m.image (overPass c) hc).cross = ε c := by
  have hsign := @Agreement.crossingSign_eq D D' K m hclosed
    (overPass c).comp (partner D (overPass c)).comp
    (overPass c).t (partner D (overPass c)).t hc (partner_not_mem hc)
  have hover : overPass (m.image (overPass c) hc).cross = m.image (overPass c) hc := by
    symm
    exact eq_overPass (by rw [over_image, overPass_over])
  have hunder : underPass (m.image (overPass c) hc).cross =
      m.image (partner D (overPass c)) (partner_not_mem hc) := by
    rw [underPass, hover, m.image_partner hc]
  simp only [ε, hover, hunder, comp_image, t_image, crossingSign_fract, hsign]
  rfl

/-- The reparametrisation carries the gap between two passes off `K` to the gap between their
images. -/
lemma gap_image {x : Pass D} (hx : x.pt.1 ∉ K) {y : Pass D} (hy : y.pt.1 ∉ K)
    (hyx : y.comp = x.comp) :
    gap (m.image x hx) (m.image y hy) =
      m.φ x.comp (x.t + gap x y) - m.φ x.comp x.t := by
  have hlt : m.φ x.comp x.t < m.φ x.comp (x.t + gap x y) :=
    m.mono x.comp (lt_add_of_pos_right x.t (gap_pos x y))
  have hle : m.φ x.comp (x.t + gap x y) ≤ m.φ x.comp x.t + 1 := by
    rw [← m.shift]
    exact (m.mono x.comp).monotone (by linarith [gap_le_one x y])
  refine (gap_of_lifts (m.t_image hx).symm ?_ (by linarith) (by linarith)).symm
  rw [t_image, hyx]
  refine (fract_phi_iff (fun k => (m.φ k).toEquiv) m.mono m.shift x.comp _ _).2 ?_
  rw [fract_add_gap (fract_t x), fract_t]

/-- A pass of the second diagram strictly between the images of a pass and its successor must lie
over `K`. -/
lemma mem_of_between_image {x : Pass D} (hx : x.pt.1 ∉ K)
    (hnext : (succ D x).pt.1 ∉ K) {z : Pass D'} (hz : z.comp = (m.image x hx).comp)
    (hbefore : gap (m.image x hx) z <
      gap (m.image x hx) (m.image (succ D x) hnext)) :
    z.pt.1 ∈ K := by
  by_contra hout
  obtain ⟨y, hy, rfl⟩ := m.exists_image_eq hout
  have hyx : y.comp = x.comp := m.σ.injective hz
  have hmin : gap x (succ D x) ≤ gap x y :=
    (eq_succ_iff_min.1 (rfl : succ D x = succ D x)).2 y hyx
  have hle : m.φ x.comp (x.t + gap x (succ D x)) ≤ m.φ x.comp (x.t + gap x y) :=
    (m.mono x.comp).monotone (by linarith)
  rw [m.gap_image hx hy hyx, m.gap_image hx hnext (succ_comp x)] at hbefore
  linarith

end Agreement

/-- Let `R` be closed and let `D` have no crossing over `R`. If an isotopy inside the cylinder over
`R` takes `D` to `D'`, then erasing the crossings over `R` from the oriented code of `D'` gives the
oriented code of `D`. -/
theorem nonempty_oIso_erase_of_isotopicIn
    {R : Set (ℝ × ℝ)} (hiso : D.IsotopicIn R D') (hclosed : IsClosed R)
    (hclear : ∀ x ∈ D.crossings, x ∉ R)
    (T : Finset (code D').C) (hT : ∀ y : D'.crossings, y ∈ T ↔ y.1 ∈ R) :
    Nonempty (OIso (orient D) ((orient D').erase T)) := by
  obtain ⟨m⟩ := hiso.nonempty_agreement
  have hoff : ∀ x : Pass D, x.pt.1 ∉ R := fun x => hclear _ (pass_comp_crossings x)
  refine nonempty_oIso_erase_of_passEquiv m.σ
    ((Equiv.subtypeUnivEquiv hoff).symm.trans (m.outPasses.trans
      (Equiv.subtypeEquivRight fun y => not_congr (hT y.cross).symm))) ?_ ?_ ?_ ?_ ?_
  · exact fun x => m.comp_image (hoff x)
  · exact fun x => m.over_image (hoff x)
  · exact fun x => m.image_partner (hoff x)
  · exact fun c => m.ε_image hclosed (hoff (overPass c))
  · exact fun x z hz hbefore =>
      (hT _).2 (m.mem_of_between_image (hoff x) (hoff (succ D x)) hz hbefore)

end Khovanov.PlaneDiagram

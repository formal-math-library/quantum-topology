import Canon.Topology.Knot.FiniteType.PlaneDiagram
import Canon.Topology.Knot.UnknottedDiagram.Sanity
import Canon.Lemmas.Knot.KinkPlaneDiagram
import Canon.Models.KinkedUnknot
import Canon.Models.SwitchedTrefoil
import Canon.Models.TrefoilSwitches
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Data.Nat.Choose.Sum

/-!
# Tests for finite type invariants given on plane diagrams

* Switching crossings: nothing switched, switching back, switching twice, and a worked pair, the
  two kinked diagrams of the unknot, which differ by the switch of their one crossing.
* Finite type invariants of degree `≤ n`: constants are of every degree; the degrees increase;
  sums and negatives stay of degree `≤ n`; an invariant of degree `≤ 0` does not change when a
  crossing is switched.
* Not of degree `≤ 0`: the number of positive crossings, which the switch of the kink changes.
* The number of components satisfies the definition for every `n`: nothing is asked on
  diagrams that are not knot diagrams.
* The switching relations alone do not make a finite type invariant: the starting point of the
  first component satisfies all of them and is changed by a reparametrisation, which is an
  isotopy of diagrams.
* A knot invariant that is not of degree `≤ 0`: the function that is `0` on the unknotted
  diagrams and `1` on the others is unchanged by isotopies of diagrams and by Reidemeister
  moves, and the switch of one crossing of the trefoil diagram, which gives a diagram of the
  unknot, changes it from `1` to `0`.
* Finite type invariants of every degree: the coefficient of `Xⁿ` of the Conway polynomial is of
  degree `≤ n`.
* A knot invariant of degree exactly `2`: the coefficient of `X²` of the Conway polynomial is
  not of degree `≤ 1`, because over the trefoil diagram and the three diagrams got from it by
  switching one or both of two of its crossings its alternating sum is `1`.
-/

namespace FiniteTypePlaneDiagramTests

open Khovanov Khovanov.PlaneDiagram KinkedUnknotModel

/-- No crossing switched: every diagram is a switch of itself at the empty set. -/
theorem isSwitchAt_empty (D : PlaneDiagram) : D.IsSwitchAt ∅ D :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => by simp⟩

/-- Two points of a diagram over the same plane point stay distinct after a switch: they differ in
height before, so one of them is over the other after. -/
theorem toFun_ne_of_isSwitchAt {D D' : PlaneDiagram} {X : Set (ℝ × ℝ)} (h : D.n = D'.n)
    (hord : ∀ i p j q, (D.toFun i p).1 = (D.toFun j q).1 → D.toFun i p ≠ D.toFun j q →
      ((D'.toFun (Fin.cast h j) q).2 < (D'.toFun (Fin.cast h i) p).2 ↔
        ((D.toFun j q).2 < (D.toFun i p).2 ↔ (D.toFun i p).1 ∉ X)))
    {i j : Fin D.n} {p q : ℝ} (hx : (D.toFun i p).1 = (D.toFun j q).1)
    (hne : D.toFun i p ≠ D.toFun j q) :
    D'.toFun (Fin.cast h i) p ≠ D'.toFun (Fin.cast h j) q := by
  intro heq
  have h₁ := hord i p j q hx hne
  have h₂ := hord j q i p hx.symm (Ne.symm hne)
  rw [heq, lt_self_iff_false] at h₁ h₂
  rw [← hx] at h₂
  have hh : (D.toFun i p).2 ≠ (D.toFun j q).2 := fun e => hne (Prod.ext hx e)
  rcases lt_or_gt_of_ne hh with hl | hl
  · have : ¬ (D.toFun j q).2 < (D.toFun i p).2 := not_lt.2 hl.le
    tauto
  · have : ¬ (D.toFun i p).2 < (D.toFun j q).2 := not_lt.2 hl.le
    tauto

/-- A switch at `X` is undone by switching the same crossings again. -/
theorem isSwitchAt_symm {D D' : PlaneDiagram} {X : Set (ℝ × ℝ)} (hs : D.IsSwitchAt X D') :
    D'.IsSwitchAt X D := by
  obtain ⟨h, hpr, hord⟩ := hs
  have e : ∀ k : Fin D'.n, Fin.cast h (Fin.cast h.symm k) = k := fun k => Fin.ext rfl
  refine ⟨h.symm, fun i t => ?_, fun i p j q hx hne => ?_⟩
  · have := hpr (Fin.cast h.symm i) t
    rw [e] at this
    exact this.symm
  · have hx₀ : (D.toFun (Fin.cast h.symm i) p).1 = (D.toFun (Fin.cast h.symm j) q).1 := by
      rw [← hpr, ← hpr, e, e]; exact hx
    have hne₀ : D.toFun (Fin.cast h.symm i) p ≠ D.toFun (Fin.cast h.symm j) q := by
      intro heq
      obtain ⟨hij, k, hk⟩ := D.eq _ _ _ _ heq
      have hij' : i = j := by rw [← e i, ← e j, hij]
      subst hij' hk
      apply hne
      have := ((D'.periodic i).int_mul k) p
      rw [mul_one] at this
      exact this.symm
    have := hord _ p _ q hx₀ hne₀
    rw [e, e] at this
    have hp := hpr (Fin.cast h.symm i) p
    rw [e] at hp
    rw [hp]
    tauto

/-- Switching at `X` and then at `Y` is switching at `Z`, the points in exactly one of `X`, `Y`. -/
theorem isSwitchAt_trans {D D' D'' : PlaneDiagram} {X Y Z : Set (ℝ × ℝ)}
    (h₁ : D.IsSwitchAt X D') (h₂ : D'.IsSwitchAt Y D'') (hZ : ∀ x, x ∈ Z ↔ ¬ (x ∈ X ↔ x ∈ Y)) :
    D.IsSwitchAt Z D'' := by
  obtain ⟨h, hpr, hord⟩ := h₁
  obtain ⟨h', hpr', hord'⟩ := h₂
  have e : ∀ k : Fin D.n, Fin.cast h' (Fin.cast h k) = Fin.cast (h.trans h') k :=
    fun k => Fin.ext rfl
  refine ⟨h.trans h', fun i t => ?_, fun i p j q hx hne => ?_⟩
  · rw [← e, hpr', hpr]
  · have hx' : (D'.toFun (Fin.cast h i) p).1 = (D'.toFun (Fin.cast h j) q).1 := by
      rw [hpr, hpr]; exact hx
    have hne' := toFun_ne_of_isSwitchAt h hord hx hne
    have a := hord i p j q hx hne
    have b := hord' _ p _ q hx' hne'
    rw [e, e, hpr] at b
    have := hZ (D.toFun i p).1
    tauto

/-- A switch keeps the crossings of the diagram. -/
theorem crossings_subset {D D' : PlaneDiagram} {X : Set (ℝ × ℝ)} (hs : D.IsSwitchAt X D') :
    D.crossings ⊆ D'.crossings := by
  obtain ⟨h, hpr, hord⟩ := hs
  rintro x ⟨i, j, s, t, hi, hj, hne⟩
  exact ⟨Fin.cast h i, Fin.cast h j, s, t, by rw [hpr, hi], by rw [hpr, hj],
    toFun_ne_of_isSwitchAt h hord (hi.trans hj.symm) hne⟩

/-- A constant is a finite type invariant of degree `≤ n` for every `n`: over the subsets of
`n + 1` crossings the signs `(-1)^{|σ|}` sum to `0`. -/
theorem isFiniteType_const {G : Type*} [AddCommGroup G] (g : G) (n : ℕ) :
    IsFiniteType (fun _ : PlaneDiagram => g) n := by
  refine ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun D S E _ _ hS _ => ?_⟩
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  rw [← Finset.sum_smul, Finset.sum_powerset_neg_one_pow_card_of_nonempty hne, zero_smul]

/-- Degree `≤ n` implies degree `≤ n + 1`. -/
theorem isFiniteType_succ {G : Type*} [AddCommGroup G] {ν : PlaneDiagram → G}
    {n : ℕ} (hν : IsFiniteType ν n) : IsFiniteType ν (n + 1) := by
  classical
  obtain ⟨hi, hr, hv⟩ := hν
  refine ⟨hi, hr, fun D S E hD hSc hS hE => ?_⟩
  obtain ⟨y, hy⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  have hyS : y ∉ S.erase y := Finset.notMem_erase y S
  have hS' : (S.erase y).card = n + 1 := by rw [Finset.card_erase_of_mem hy, hS]; rfl
  have hsub : ∀ σ ∈ (S.erase y).powerset, σ ∈ S.powerset := fun σ hσ =>
    Finset.mem_powerset.2 ((Finset.mem_powerset.1 hσ).trans (Finset.erase_subset y S))
  have hins : ∀ σ ∈ (S.erase y).powerset, insert y σ ∈ S.powerset := fun σ hσ =>
    Finset.mem_powerset.2 (Finset.insert_subset hy
      ((Finset.mem_powerset.1 hσ).trans (Finset.erase_subset y S)))
  have hSe : (↑(S.erase y) : Set (ℝ × ℝ)) ⊆ D.crossings :=
    (Finset.coe_subset.2 (Finset.erase_subset y S)).trans hSc
  have h₁ := hE {y} (Finset.mem_powerset.2 (Finset.singleton_subset_iff.2 hy))
  have hn₁ : D.n = (E {y}).n := h₁.1
  have first := hv D (S.erase y) E hD hSe hS' fun σ hσ => hE σ (hsub σ hσ)
  have second := hv (E {y}) (S.erase y) (fun σ => E (insert y σ)) (hn₁.symm.trans hD)
    (hSe.trans (crossings_subset h₁)) hS' fun σ hσ => by
      refine isSwitchAt_trans (isSwitchAt_symm h₁) (hE _ (hins σ hσ)) fun x => ?_
      have hyσ : y ∉ σ := fun h => hyS (Finset.mem_powerset.1 hσ h)
      by_cases hxy : x = y
      · subst hxy; simp [hyσ]
      · simp [hxy]
  rw [← Finset.insert_erase hy, Finset.sum_powerset_insert hyS, first, zero_add]
  rw [← neg_eq_zero, ← second, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hyσ : y ∉ σ := fun h => hyS (Finset.mem_powerset.1 hσ h)
  rw [Finset.card_insert_of_notMem hyσ, pow_succ, mul_neg_one, neg_smul, neg_neg]

/-- The degrees increase: an invariant of degree `≤ m` is of degree `≤ n` for every `n ≥ m`. -/
theorem isFiniteType_mono {G : Type*} [AddCommGroup G] {ν : PlaneDiagram → G} {m n : ℕ}
    (h : m ≤ n) (hν : IsFiniteType ν m) : IsFiniteType ν n :=
  Nat.le_induction hν (fun _ _ h => isFiniteType_succ h) n h

/-- The sum of two invariants of degree `≤ n` is of degree `≤ n`. -/
theorem isFiniteType_add {G : Type*} [AddCommGroup G] {ν μ : PlaneDiagram → G} {n : ℕ}
    (hν : IsFiniteType ν n) (hμ : IsFiniteType μ n) : IsFiniteType (fun D => ν D + μ D) n := by
  obtain ⟨hi, hr, hv⟩ := hν
  obtain ⟨hi', hr', hv'⟩ := hμ
  refine ⟨fun D D' h₁ h => ?_, fun D D' h₁ h => ?_, fun D S E hD hSc hS hE => ?_⟩
  · simp only [hi D D' h₁ h, hi' D D' h₁ h]
  · simp only [hr D D' h₁ h, hr' D D' h₁ h]
  · simp only [smul_add, Finset.sum_add_distrib, hv D S E hD hSc hS hE, hv' D S E hD hSc hS hE,
      add_zero]

/-- The negative of an invariant of degree `≤ n` is of degree `≤ n`. -/
theorem isFiniteType_neg {G : Type*} [AddCommGroup G] {ν : PlaneDiagram → G} {n : ℕ}
    (hν : IsFiniteType ν n) : IsFiniteType (fun D => -ν D) n := by
  obtain ⟨hi, hr, hv⟩ := hν
  refine ⟨fun D D' h₁ h => ?_, fun D D' h₁ h => ?_, fun D S E hD hSc hS hE => ?_⟩
  · simp only [hi D D' h₁ h]
  · simp only [hr D D' h₁ h]
  · simp only [smul_neg, Finset.sum_neg_distrib, hv D S E hD hSc hS hE, neg_zero]

/-- An invariant of degree `≤ 0` takes the same value on a knot diagram and on the diagram got
from it by switching one crossing. -/
theorem eq_of_isFiniteType_zero_of_isSwitchAt {G : Type*} [AddCommGroup G]
    {ν : PlaneDiagram → G} (hν : IsFiniteType ν 0) {D D' : PlaneDiagram} {x : ℝ × ℝ}
    (hD : D.n = 1) (hx : x ∈ D.crossings) (hs : D.IsSwitchAt {x} D') : ν D = ν D' := by
  classical
  have h := hν.2.2 D {x} (fun σ => if σ = ∅ then D else D') hD
    (by simpa using hx) (by simp) (fun σ hσ => by
      rcases Finset.subset_singleton_iff.1 (Finset.mem_powerset.1 hσ) with rfl | rfl
      · simpa using isSwitchAt_empty D
      · simpa using hs)
  rw [← Finset.insert_empty, Finset.sum_powerset_insert (Finset.notMem_empty x),
    Finset.powerset_empty, Finset.sum_singleton, Finset.sum_singleton] at h
  simpa [sub_eq_zero, ← sub_eq_add_neg] using h

/-- The kinked diagrams of the unknot with height factors `c` and `-c` differ by the switch of
their one crossing, which lies over the origin. -/
theorem isSwitchAt_kink (c : ℝ) (hc : c ≠ 0) :
    (kink c hc).IsSwitchAt {((0 : ℝ), (0 : ℝ))} (kink (-c) (neg_ne_zero.2 hc)) := by
  refine ⟨rfl, fun _ _ => rfl, fun i p j q hx hne => ?_⟩
  have h0 : ((kink c hc).toFun i p).1 ∈ ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) :=
    kinkMap_fst_eq_zero hx hne
  have hne' := kink_cos_ne hx hne
  show (-c * Real.cos (2 * Real.pi * q) < -c * Real.cos (2 * Real.pi * p)) ↔
    ((c * Real.cos (2 * Real.pi * q) < c * Real.cos (2 * Real.pi * p)) ↔ _)
  simp only [h0, not_true_eq_false, iff_false, neg_mul, neg_lt_neg_iff, not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h fun e => hne' (mul_left_cancel₀ hc e)⟩

/-- The kinked diagram is not its own switch at the crossing: a switch changes the diagram. -/
theorem not_isSwitchAt_kink_self (c : ℝ) (hc : c ≠ 0) :
    ¬ (kink c hc).IsSwitchAt {((0 : ℝ), (0 : ℝ))} (kink c hc) := by
  rintro ⟨_, _, h⟩
  obtain ⟨h0, h1⟩ := kinkMap_zero_half c
  have hx : (kinkMap c 0).1 = (kinkMap c (1 / 2)).1 :=
    (congrArg Prod.fst h0).trans (congrArg Prod.fst h1).symm
  have hne : kinkMap c 0 ≠ kinkMap c (1 / 2) := fun e => by
    rw [h0, h1] at e
    exact hc (by linarith [congrArg Prod.snd e])
  have h' : (kinkMap c (1 / 2)).2 < (kinkMap c 0).2 ↔
      ((kinkMap c (1 / 2)).2 < (kinkMap c 0).2 ↔
        (kinkMap c 0).1 ∉ ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ))) :=
    h (0 : Fin 1) 0 (0 : Fin 1) (1 / 2) hx hne
  have hmem : (kinkMap c 0).1 ∈ ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) := congrArg Prod.fst h0
  simp only [hmem, not_true_eq_false, iff_false] at h'
  exact (iff_not_self h')

/-- An invariant of degree `≤ 0` does not tell the kinked diagrams with height factors `c` and
`-c` apart. -/
theorem eq_kink_neg_of_isFiniteType_zero {G : Type*} [AddCommGroup G] {ν : PlaneDiagram → G}
    (hν : IsFiniteType ν 0) (c : ℝ) (hc : c ≠ 0) :
    ν (kink c hc) = ν (kink (-c) (neg_ne_zero.2 hc)) :=
  eq_of_isFiniteType_zero_of_isSwitchAt hν rfl (by rw [kink_crossings]; rfl)
    (isSwitchAt_kink c hc)

/-- The number of positive crossings of a diagram is not a finite type invariant of degree
`≤ 0`: switching the crossing of the kink changes it from `0` to `1`. -/
theorem not_isFiniteType_numPos_zero :
    ¬ IsFiniteType (fun D : PlaneDiagram => (D.numPos : ℤ)) 0 := fun h => by
  have h₁ : (negKink.numPos : ℤ) = posKink.numPos :=
    eq_kink_neg_of_isFiniteType_zero h 1 one_ne_zero
  rw [negKink_numPos_numNeg.1, posKink_numPos_numNeg.1] at h₁
  norm_num at h₁

/-- Isotopic diagrams have the same number of components. -/
theorem n_eq_of_isotopic {D D' : PlaneDiagram} (h : D.Isotopic D') : D.n = D'.n := by
  obtain ⟨_, _, _, _, σ, _⟩ := h
  exact Fin.equiv_iff_eq.1 ⟨σ⟩

/-- Diagrams isotopic inside a region have the same number of components. -/
theorem n_eq_of_isotopicIn {D D' : PlaneDiagram} {K : Set (ℝ × ℝ)} (h : D.IsotopicIn K D') :
    D.n = D'.n := by
  obtain ⟨_, _, _, _, σ, _⟩ := h
  exact Fin.equiv_iff_eq.1 ⟨σ⟩

/-- A Reidemeister move keeps the number of components. -/
theorem n_eq_of_reidemeisterMove {D D' : PlaneDiagram} (h : D.ReidemeisterMove D') :
    D.n = D'.n := by
  obtain ⟨K, h | h | h | h | h | h | h⟩ := h
  · exact n_eq_of_isotopicIn h.2.1
  · exact (n_eq_of_isotopicIn h.2.1).symm
  · exact n_eq_of_isotopicIn h.2.1
  · exact (n_eq_of_isotopicIn h.2.1).symm
  · exact n_eq_of_isotopicIn h.2.1
  · exact (n_eq_of_isotopicIn h.2.1).symm
  · rcases h.2.1 with h | h
    · exact n_eq_of_isotopicIn h
    · exact (n_eq_of_isotopicIn h).symm

/-- Nothing is asked on diagrams that are not knot diagrams: the number of components of a
diagram, which is `1` on every knot diagram, satisfies the definition for every `n`. -/
theorem isFiniteType_n (n : ℕ) : IsFiniteType (fun D : PlaneDiagram => (D.n : ℤ)) n := by
  refine ⟨fun D D' _ h => congrArg Nat.cast (n_eq_of_isotopic h),
    fun D D' _ h => congrArg Nat.cast (n_eq_of_reidemeisterMove h), fun D S E hD _ hS hE => ?_⟩
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hE' : ∀ σ ∈ S.powerset, ((-1 : ℤ) ^ σ.card) • ((E σ).n : ℤ) = (-1 : ℤ) ^ σ.card := by
    intro σ hσ
    rw [← (hE σ hσ).1, hD]
    simp
  rw [Finset.sum_congr rfl hE', Finset.sum_powerset_neg_one_pow_card_of_nonempty hne]

/-- With the signs left out the constant `1 : ℤ` would not be of degree `≤ 0`: over the subsets
of one crossing the unsigned sum is `2`, not `0`. -/
theorem unsigned_sum_const_ne_zero (x : ℝ × ℝ) :
    ∑ _σ ∈ ({x} : Finset (ℝ × ℝ)).powerset, (1 : ℤ) = 2 := by
  simp

/-- The diagram `D` with every component reparametrised by the shift `t ↦ t - a`. -/
def reparam (D : PlaneDiagram) (a : ℝ) : PlaneDiagram where
  n := D.n
  toFun i t := D.toFun i (t - a)
  smooth i := (D.smooth i).comp (contDiff_id.sub contDiff_const)
  periodic i t := by
    show D.toFun i (t + 1 - a) = D.toFun i (t - a)
    rw [show t + 1 - a = t - a + 1 by ring]
    exact D.periodic i (t - a)
  eq i j s t h := by
    obtain ⟨hij, k, hk⟩ := D.eq i j _ _ h
    exact ⟨hij, k, by linarith⟩
  deriv_ne_zero i t := by
    rw [deriv_comp_sub_const (f := fun t => (D.toFun i t).1)]
    exact D.deriv_ne_zero i (t - a)
  no_triple i j k s t u := D.no_triple i j k _ _ _
  transverse i j s t h hne := by
    rw [deriv_comp_sub_const (f := fun t => (D.toFun i t).1),
      deriv_comp_sub_const (f := fun t => (D.toFun j t).1)]
    exact D.transverse i j _ _ h hne
  finite := D.finite.subset fun x ⟨i, j, s, t, h1, h2, h3⟩ => ⟨i, j, s - a, t - a, h1, h2, h3⟩

/-- A diagram is isotopic to each of its reparametrisations by a shift: the isotopy does not
move the space, and the parameters are shifted. -/
theorem isotopic_reparam (D : PlaneDiagram) (a : ℝ) : D.Isotopic (reparam D a) := by
  refine ⟨fun _ => Homeomorph.refl _, continuous_snd, rfl,
    fun t y y' => ⟨Iff.rfl, fun _ h => h⟩, Equiv.refl _, fun i =>
      ⟨Homeomorph.addRight a, fun s t h => by simpa using h, fun s => ?_, fun s => ?_⟩⟩
  · show s + 1 + a = s + a + 1
    ring
  · show D.toFun i s = D.toFun i (s + a - a)
    rw [add_sub_cancel_right]

/-- The second coordinate of the plane point at which the first component of a diagram starts
satisfies every switching relation, for every number of crossings, and yet is not a finite type
invariant of any degree: it is not a function of the isotopy type of the knot, since a diagram
and its reparametrisation by a quarter turn are isotopic and have different starting points. -/
theorem startPoint_switching_and_not_isFiniteType (n : ℕ) :
    (∀ (D : PlaneDiagram) (S : Finset (ℝ × ℝ)) (E : Finset (ℝ × ℝ) → PlaneDiagram), D.n = 1 →
      (↑S : Set (ℝ × ℝ)) ⊆ D.crossings → S.card = n + 1 →
        (∀ σ ∈ S.powerset, D.IsSwitchAt ↑σ (E σ)) →
          ∑ σ ∈ S.powerset, ((-1 : ℤ) ^ σ.card) •
            (fun D : PlaneDiagram => if h : 0 < D.n then (D.toFun ⟨0, h⟩ 0).1.2 else (0 : ℝ))
              (E σ) = 0) ∧
      ¬ IsFiniteType
        (fun D : PlaneDiagram => if h : 0 < D.n then (D.toFun ⟨0, h⟩ 0).1.2 else (0 : ℝ)) n := by
  refine ⟨fun D S E hD _ hS hE => ?_, fun h => ?_⟩
  · have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    have hpos : 0 < D.n := by omega
    have hE' : ∀ σ ∈ S.powerset, ((-1 : ℤ) ^ σ.card) •
        (fun D : PlaneDiagram => if h : 0 < D.n then (D.toFun ⟨0, h⟩ 0).1.2 else (0 : ℝ)) (E σ) =
        ((-1 : ℤ) ^ σ.card) • (D.toFun ⟨0, hpos⟩ 0).1.2 := by
      intro σ hσ
      obtain ⟨hn, hpr, -⟩ := hE σ hσ
      have hpos' : 0 < (E σ).n := hn ▸ hpos
      have := hpr ⟨0, hpos⟩ 0
      simp only [hpos', ↓reduceDIte]
      rw [← this]
      rfl
    rw [Finset.sum_congr rfl hE', ← Finset.sum_smul,
      Finset.sum_powerset_neg_one_pow_card_of_nonempty hne, zero_smul]
  · have h₁ := h.1 (kink 1 one_ne_zero) (reparam (kink 1 one_ne_zero) (-1 / 4)) rfl
      (isotopic_reparam _ _)
    have e₁ : (kinkMap 1 0).1.2 = 0 := by simp [kinkMap]
    have e₂ : (kinkMap 1 (0 - -1 / 4)).1.2 = 1 := by
      show Real.sin (2 * Real.pi * (0 - -1 / 4)) = 1
      rw [show 2 * Real.pi * (0 - -1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have h₂ : (kinkMap 1 0).1.2 = (kinkMap 1 (0 - -1 / 4)).1.2 := by
      simpa [kink, reparam] using h₁
    rw [e₁, e₂] at h₂
    exact zero_ne_one h₂

/-! ### A knot invariant that is not of degree `≤ 0` -/

/-- The diagram of the trefoil and the diagram `SwitchedTrefoil.switched`, which has the same
picture, differ by the switch of one crossing, the one over `(-2, 0)`: there the trefoil diagram
has the second round over the first, at its two other crossings the first round over the second,
and the switched diagram has the first round over the second at all three. -/
theorem isSwitchAt_negTrefoil_switched :
    CableModelsLift.negTrefoil.IsSwitchAt {((-2 : ℝ), (0 : ℝ))} SwitchedTrefoil.switched := by
  refine ⟨rfl, fun _ _ => rfl, fun i p j q hx hne => ?_⟩
  rcases CableModelsLift.torFun_proj_eq (c := 1) hx with ⟨m, rfl⟩ | ⟨h0, m, rfl⟩
  · exact absurd (CableModelsLift.torFun_add_int 1 p m).symm hne
  show SwitchedTrefoil.height (p + 1 / 2 + m) < SwitchedTrefoil.height p ↔
    (1 * Real.sin (6 * Real.pi * (p + 1 / 2 + m)) < 1 * Real.sin (6 * Real.pi * p) ↔
      (((2 + Real.cos (6 * Real.pi * p)) * Real.cos (4 * Real.pi * p),
        (2 + Real.cos (6 * Real.pi * p)) * Real.sin (4 * Real.pi * p)) : ℝ × ℝ) ∉
        ({((-2 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)))
  rw [SwitchedTrefoil.height_half_lt_iff, CableModelsLift.sin6_half, h0, one_mul, one_mul,
    Set.mem_singleton_iff, Prod.mk.injEq, show 6 * Real.pi * p = 3 * (2 * Real.pi * p) by ring,
    show 4 * Real.pi * p = 2 * (2 * Real.pi * p) by ring, Real.sin_three_mul, Real.cos_two_mul]
  have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * p)
  have h3 : Real.cos (2 * Real.pi * p) * (4 * Real.cos (2 * Real.pi * p) ^ 2 - 3) = 0 := by
    rw [show 6 * Real.pi * p = 3 * (2 * Real.pi * p) by ring, Real.cos_three_mul] at h0
    linear_combination h0
  rcases mul_eq_zero.1 h3 with hc | hc
  · have hs : Real.sin (2 * Real.pi * p) ^ 2 = 1 := by rw [hc] at hsc; linarith
    have h1 : ((2 + 0) * (2 * Real.cos (2 * Real.pi * p) ^ 2 - 1) = -2 ∧
        (2 + 0) * Real.sin (2 * (2 * Real.pi * p)) = 0) := by
      rw [Real.sin_two_mul, hc]
      constructor <;> ring
    simp only [h1, and_self, not_true_eq_false, iff_false, not_lt]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  · have hs : Real.sin (2 * Real.pi * p) ^ 2 = 1 / 4 := by linarith
    have h1 : ¬ ((2 + 0) * (2 * Real.cos (2 * Real.pi * p) ^ 2 - 1) = -2 ∧
        (2 + 0) * Real.sin (2 * (2 * Real.pi * p)) = 0) := fun h => by
      have := h.1
      linarith
    simp only [h1, not_false_eq_true, iff_true]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith

/-- An invariant of degree `≤ 0` takes the same value on the diagram of the trefoil and on the
diagram got from it by switching its crossing over `(-2, 0)`. -/
theorem eq_negTrefoil_switched_of_isFiniteType_zero {G : Type*} [AddCommGroup G]
    {ν : PlaneDiagram → G} (hν : IsFiniteType ν 0) :
    ν CableModelsLift.negTrefoil = ν SwitchedTrefoil.switched :=
  eq_of_isFiniteType_zero_of_isSwitchAt hν rfl
    (by
      rw [CableModelsLift.negTrefoil, CableModelsLift.torus_crossings]
      exact Or.inr (Or.inl rfl))
    isSwitchAt_negTrefoil_switched

/-- An isotopy of diagrams is an isotopy of space. -/
theorem isotopicIn_univ_of_isotopic {D D' : PlaneDiagram} (h : D.Isotopic D') :
    D.IsotopicIn Set.univ D' := by
  obtain ⟨H, hc, h0, -, σ, hσ⟩ := h
  exact ⟨H, hc, h0, fun _ _ hy => absurd (Set.mem_univ _) (by rwa [interior_univ] at hy), σ, hσ⟩

/-- An isotopy of space that moves only the points over a region is an isotopy of space. -/
theorem isotopicIn_univ_of_isotopicIn {D D' : PlaneDiagram} {K : Set (ℝ × ℝ)}
    (h : D.IsotopicIn K D') : D.IsotopicIn Set.univ D' := by
  obtain ⟨H, hc, h0, -, σ, hσ⟩ := h
  exact ⟨H, hc, h0, fun _ _ hy => absurd (Set.mem_univ _) (by rwa [interior_univ] at hy), σ, hσ⟩

/-- The two diagrams of a Reidemeister move are related by an isotopy of space. -/
theorem isotopicIn_univ_of_reidemeisterMove {D D' : PlaneDiagram} (h : D.ReidemeisterMove D') :
    D.IsotopicIn Set.univ D' := by
  obtain ⟨K, h | h | h | h | h | h | h⟩ := h
  · exact isotopicIn_univ_of_isotopicIn h.2.1
  · exact (isotopicIn_univ_of_isotopicIn h.2.1).symm
  · exact isotopicIn_univ_of_isotopicIn h.2.1
  · exact (isotopicIn_univ_of_isotopicIn h.2.1).symm
  · exact isotopicIn_univ_of_isotopicIn h.2.1
  · exact (isotopicIn_univ_of_isotopicIn h.2.1).symm
  · rcases h.2.1 with h | h
    · exact isotopicIn_univ_of_isotopicIn h
    · exact (isotopicIn_univ_of_isotopicIn h).symm

open Classical in
/-- The knot invariant that tells the unknot from the other knots: `0` on the unknotted diagrams
and `1` on the others. -/
noncomputable def knotted (D : PlaneDiagram) : ℤ := if D.IsUnknotted then 0 else 1

/-- `knotted` takes the same value on diagrams related by an isotopy of space. -/
theorem knotted_eq_of_isotopicIn_univ {D D' : PlaneDiagram} (h : D.IsotopicIn Set.univ D') :
    knotted D = knotted D' := by
  have e := UnknottedDiagramSanity.isUnknotted_congr h
  unfold knotted
  by_cases hD : D.IsUnknotted
  · rw [if_pos hD, if_pos (e.1 hD)]
  · rw [if_neg hD, if_neg fun h' => hD (e.2 h')]

/-- `knotted` is a function of the isotopy type of the knot: it is unchanged by isotopies of
diagrams and by Reidemeister moves, on diagrams with any number of components. -/
theorem knotted_invariant :
    (∀ D D' : PlaneDiagram, D.Isotopic D' → knotted D = knotted D') ∧
      ∀ D D' : PlaneDiagram, D.ReidemeisterMove D' → knotted D = knotted D' :=
  ⟨fun _ _ h => knotted_eq_of_isotopicIn_univ (isotopicIn_univ_of_isotopic h),
    fun _ _ h => knotted_eq_of_isotopicIn_univ (isotopicIn_univ_of_reidemeisterMove h)⟩

/-- `knotted` is `1` on the diagram of the trefoil, which is not unknotted. -/
theorem knotted_negTrefoil : knotted CableModelsLift.negTrefoil = 1 := by
  unfold knotted
  rw [if_neg UnknottedDiagramSanity.not_isUnknotted_negTrefoil]

/-- `knotted` is `0` on the diagram of the trefoil with one crossing switched: that diagram,
which has three crossings, is unknotted. -/
theorem knotted_switched : knotted SwitchedTrefoil.switched = 0 := by
  unfold knotted
  rw [if_pos SwitchedTrefoil.isUnknotted_switched]

/-- A knot invariant that is not of finite type of degree `≤ 0`. The function `knotted` is
unchanged by isotopies of diagrams and by Reidemeister moves; the diagram of the trefoil and
`SwitchedTrefoil.switched` differ by the switch of the crossing over `(-2, 0)`; `knotted` is `1`
on the first and `0` on the second; hence `knotted` is not of degree `≤ 0`, and what fails is the
alternating sum, not the invariance. -/
theorem knotted_invariant_and_not_isFiniteType_zero :
    (∀ D D' : PlaneDiagram, D.Isotopic D' → knotted D = knotted D') ∧
      (∀ D D' : PlaneDiagram, D.ReidemeisterMove D' → knotted D = knotted D') ∧
      CableModelsLift.negTrefoil.IsSwitchAt {((-2 : ℝ), (0 : ℝ))} SwitchedTrefoil.switched ∧
      knotted CableModelsLift.negTrefoil = 1 ∧ knotted SwitchedTrefoil.switched = 0 ∧
      ¬ IsFiniteType knotted 0 :=
  ⟨knotted_invariant.1, knotted_invariant.2, isSwitchAt_negTrefoil_switched, knotted_negTrefoil,
    knotted_switched, fun h => by
      have h₁ := eq_negTrefoil_switched_of_isFiniteType_zero h
      rw [knotted_negTrefoil, knotted_switched] at h₁
      exact one_ne_zero h₁⟩

/-! ### The coefficients of the Conway polynomial -/

open Polynomial LieWeightConway in
/-- The coefficient of `Xⁿ` of the Conway polynomial is a finite type invariant of degree `≤ n`:
over the ways of switching `n + 1` crossings of a diagram the alternating sum of the Conway
polynomials is a multiple of `Xⁿ⁺¹`. -/
theorem isFiniteType_coeff_conway (n : ℕ) : IsFiniteType (fun D => (conway D).coeff n) n := by
  refine ⟨fun D D' _ h => congrArg (fun p => p.coeff n) (conway_eq_of_isotopic h),
    fun D D' _ h => congrArg (fun p => p.coeff n) (conway_eq_of_reidemeisterMove h),
    fun D S E _ hS hcard hE => ?_⟩
  obtain ⟨r, hr⟩ := exists_sum_powerset_conway_eq_X_pow_mul D S hS E hE
  have h := congrArg (fun p => p.coeff n) hr
  simp only [finsetSum_coeff, coeff_smul] at h
  rw [h, hcard, coeff_X_pow_mul', if_neg (by omega)]

open CableModelsLift TrefoilSwitches in
/-- The three diagrams `swA`, `swB` and `swAB` are the trefoil diagram with the crossing over
`(-2, 0)` switched, with the crossing over `(1, -√3)` switched, and with both switched. -/
theorem isSwitchAt_negTrefoil_sw :
    negTrefoil.IsSwitchAt {((-2 : ℝ), (0 : ℝ))} swA ∧
      negTrefoil.IsSwitchAt {((1 : ℝ), -√3)} swB ∧
      negTrefoil.IsSwitchAt {((-2 : ℝ), (0 : ℝ)), ((1 : ℝ), -√3)} swAB :=
  ⟨switch_a, switch_b, switch_ab⟩

open Polynomial LieWeightConway CableModelsLift TrefoilSwitches in
/-- The coefficient of `X²` of the Conway polynomial is not of degree `≤ 1`: its alternating sum
over the trefoil diagram and the diagrams got from it by switching the crossing over `(-2, 0)`,
the crossing over `(1, -√3)`, and both, is `1`. -/
theorem not_isFiniteType_coeff_two_conway_one :
    ¬ IsFiniteType (fun D => (conway D).coeff 2) 1 := by
  classical
  rintro ⟨-, -, h⟩
  have hab : ((-2 : ℝ), (0 : ℝ)) ≠ ((1 : ℝ), -√3) := fun e => by
    have := congrArg Prod.fst e
    norm_num at this
  have hcr : negTrefoil.crossings = pts := torus_crossings one_ne_zero
  have key := h negTrefoil {((-2 : ℝ), (0 : ℝ)), ((1 : ℝ), -√3)}
    (fun σ => if ((-2 : ℝ), (0 : ℝ)) ∈ σ then (if ((1 : ℝ), -√3) ∈ σ then swAB else swA)
      else (if ((1 : ℝ), -√3) ∈ σ then swB else negTrefoil)) rfl
    (by
      rw [Finset.coe_pair, hcr]
      rintro x (rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl))
    (Finset.card_pair hab)
    (fun σ hσ => by
      have hσ' : (σ : Set (ℝ × ℝ)) ⊆ {((-2 : ℝ), (0 : ℝ)), ((1 : ℝ), -√3)} := by
        rw [← Finset.coe_pair]
        exact Finset.coe_subset.2 (Finset.mem_powerset.1 hσ)
      have ha : ((-2 : ℝ), (0 : ℝ)) ∈ σ ↔ ((-2 : ℝ), (0 : ℝ)) ∈ (σ : Set (ℝ × ℝ)) := Iff.rfl
      have hb : ((1 : ℝ), -√3) ∈ σ ↔ ((1 : ℝ), -√3) ∈ (σ : Set (ℝ × ℝ)) := Iff.rfl
      simp only [ha, hb]
      rcases Set.subset_pair_iff_eq.1 hσ' with e | e | e | e <;>
        simp only [e, Set.mem_empty_iff_false, Set.mem_singleton_iff, Set.mem_insert_iff, hab,
          hab.symm, if_true, if_false, or_true, or_false]
      · exact isSwitchAt_empty negTrefoil
      · exact isSwitchAt_negTrefoil_sw.1
      · exact isSwitchAt_negTrefoil_sw.2.1
      · exact isSwitchAt_negTrefoil_sw.2.2)
  have hp : ({((1 : ℝ), -√3)} : Finset (ℝ × ℝ)).powerset = {∅, {((1 : ℝ), -√3)}} := by
    ext s
    simp [Finset.subset_singleton_iff]
  rw [Finset.sum_powerset_insert (by simp [hab]), hp,
    Finset.sum_pair (Finset.singleton_ne_empty _).symm, Finset.sum_pair (by simp)] at key
  have h2 := coeff_two_conway_second_difference
  simp [hab, hab.symm] at key
  simp only [coeff_add, coeff_sub] at h2
  omega

open Polynomial LieWeightConway in
/-- **Finite type invariants of every degree.** The polynomial `conway` of plane diagrams is the
Conway polynomial: it is unchanged by isotopies of diagrams and by Reidemeister moves, it is `1`
on the diagrams of the unknot without crossings, and it satisfies the skein relation
`∇(L₊) - ∇(L₋) = X ∇(L₀)`. Its coefficient of `Xⁿ` is of finite type of degree `≤ n`, for
every `n`. -/
theorem conway_skein_and_coeff_isFiniteType :
    (∀ D D' : PlaneDiagram, D.Isotopic D' → conway D = conway D') ∧
      (∀ D D' : PlaneDiagram, D.ReidemeisterMove D' → conway D = conway D') ∧
      (∀ D : PlaneDiagram, D.IsTrivialKnot → conway D = 1) ∧
      (∀ (K : Set (ℝ × ℝ)) (x : ℝ × ℝ) (Dpos Dneg Dzero : PlaneDiagram),
        IsSkeinTriple K x Dpos Dneg Dzero → conway Dpos - conway Dneg = X * conway Dzero) ∧
      ∀ n : ℕ, IsFiniteType (fun D => (conway D).coeff n) n :=
  ⟨fun _ _ h => conway_eq_of_isotopic h, fun _ _ h => conway_eq_of_reidemeisterMove h,
    fun _ h => conway_of_isTrivialKnot h, fun _ _ _ _ _ h => conway_sub_conway_of_isSkeinTriple h,
    isFiniteType_coeff_conway⟩

open Polynomial LieWeightConway CableModelsLift TrefoilSwitches in
/-- **A knot invariant of degree exactly `2`.** The coefficient of `X²` of the Conway polynomial,
which is of degree `≤ 2`, is not of degree `≤ 1`: the diagrams `swA`, `swB` and `swAB` are the
trefoil diagram with one crossing, another crossing, and both crossings switched, and over these
four diagrams the alternating sum of the coefficient of `X²` is `1`, not `0`. -/
theorem coeff_two_conway_isFiniteType_two_and_not_isFiniteType_one :
    IsFiniteType (fun D => (conway D).coeff 2) 2 ∧
      negTrefoil.IsSwitchAt {((-2 : ℝ), (0 : ℝ))} swA ∧
      negTrefoil.IsSwitchAt {((1 : ℝ), -√3)} swB ∧
      negTrefoil.IsSwitchAt {((-2 : ℝ), (0 : ℝ)), ((1 : ℝ), -√3)} swAB ∧
      (conway negTrefoil).coeff 2 - (conway swA).coeff 2 - (conway swB).coeff 2 +
        (conway swAB).coeff 2 = 1 ∧
      ¬ IsFiniteType (fun D => (conway D).coeff 2) 1 :=
  ⟨isFiniteType_coeff_conway 2, isSwitchAt_negTrefoil_sw.1, isSwitchAt_negTrefoil_sw.2.1,
    isSwitchAt_negTrefoil_sw.2.2, by
      have h := coeff_two_conway_second_difference
      simpa only [coeff_add, coeff_sub] using h,
    not_isFiniteType_coeff_two_conway_one⟩

end FiniteTypePlaneDiagramTests

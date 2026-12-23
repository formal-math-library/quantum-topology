/-
Tests for orbit counting with orientations.
-/
import Canon.Published3.OrbitCounting.Census
import Canon.Published3.OrbitCounting.Modification.Sanity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Pi
import Mathlib.Data.Finset.Powerset

/-!
# Tests for orbit counting with orientations
-/

namespace Published3.OrbitCounting.OrientedPairingSystem

open IntervalPairing IntervalPairingSanity ModificationSanity

variable {A : Type*} (S : OrientedPairingSystem A)

theorem mem_pairings {g : IntervalPairing} : g ∈ S.pairings ↔ ∃ b, (g, b) ∈ S.signed := by
  rw [← S.map_fst_signed, Multiset.mem_map]
  exact ⟨fun ⟨a, ha, h⟩ => ⟨a.2, h ▸ ha⟩, fun ⟨b, hb⟩ => ⟨_, hb, rfl⟩⟩

theorem sameLift_equivalence : Equivalence S.SameLift :=
  Relation.EqvGen.is_equivalence _

/-- An equivalence relation that contains the lifted pairings contains the orbits. -/
theorem sameLift_le {R : ℤ × Bool → ℤ × Bool → Prop} (hR : Equivalence R)
    (h : ∀ g ∈ S.signed, ∀ x ∈ g.1.domain, ∀ b, R (x, b) (g.1.map x, g.2 ^^ b)) {p q : ℤ × Bool}
    (hpq : S.SameLift p q) : R p q := by
  induction hpq with
  | rel p q hpq =>
    obtain ⟨g, hg, hx, rfl⟩ := hpq
    exact h g hg p.1 hx p.2
  | refl p => exact hR.refl p
  | symm p q _ ih => exact hR.symm ih
  | trans p q r _ _ ih ih' => exact hR.trans ih ih'

/-- Without the orientations these are the orbits. -/
theorem sameOrbit_of_sameLift {p q : ℤ × Bool} (h : S.SameLift p q) : S.SameOrbit p.1 q.1 :=
  S.sameLift_le (R := fun p q => S.SameOrbit p.1 q.1) ((sameOrbit_equivalence _).comap Prod.fst)
    (fun g hg _ hx _ => sameOrbit_map (S.mem_pairings.2 ⟨g.2, hg⟩) hx) h

/-- Both orientations can be exchanged. -/
theorem sameLift_not {p q : ℤ × Bool} (h : S.SameLift p q) : S.SameLift (p.1, !p.2) (q.1, !q.2) :=
  S.sameLift_le (R := fun p q => S.SameLift (p.1, !p.2) (q.1, !q.2))
    ((sameLift_equivalence S).comap fun p : ℤ × Bool => (p.1, !p.2))
    (fun g hg x hx b => .rel _ _ ⟨g, hg, hx, by simp⟩) h

/-- The numbers of an orbit can be carried to each other with orientations. -/
theorem exists_sameLift {x y : ℤ} (h : S.SameOrbit x y) : ∃ b, S.SameLift (x, false) (y, b) := by
  refine sameOrbit_le (R := fun x y => ∃ b, S.SameLift (x, false) (y, b))
    ⟨fun x => ⟨_, (sameLift_equivalence S).refl _⟩, ?_, ?_⟩ (fun g hg x hx => ?_) h
  · rintro x y ⟨b, hb⟩
    cases b
    · exact ⟨_, (sameLift_equivalence S).symm hb⟩
    · exact ⟨_, (sameLift_equivalence S).symm (S.sameLift_not hb)⟩
  · rintro x y z ⟨b, hb⟩ ⟨c, hc⟩
    cases b
    · exact ⟨_, (sameLift_equivalence S).trans hb hc⟩
    · exact ⟨_, (sameLift_equivalence S).trans hb (S.sameLift_not hc)⟩
  · obtain ⟨b, hb⟩ := S.mem_pairings.1 hg
    exact ⟨_, .rel _ _ ⟨_, hb, hx, rfl⟩⟩

/-- If one number of an orbit is carried to itself with the other orientation, then all are. -/
theorem oneSided_congr {x y : ℤ} (h : S.SameOrbit x y) (hx : S.SameLift (x, false) (x, true)) :
    S.SameLift (y, false) (y, true) := by
  have hS := sameLift_equivalence S
  obtain ⟨b, hb⟩ := S.exists_sameLift h
  have hb' := S.sameLift_not hb
  have := hS.trans (hS.symm hb) (hS.trans hx hb')
  cases b
  · exact this
  · exact hS.symm this

/-! ### The double cover -/

theorem bounds {g : IntervalPairing × Bool} (hg : g ∈ S.signed) (hw : 0 < g.1.width) :
    1 ≤ g.1.low ∧ g.1.high + g.1.width ≤ S.size + 1 := by
  have h := S.mem_pairings.2 ⟨_, hg⟩
  have h1 := Finset.mem_Icc.1 (S.domain_subset _ h (x := g.1.low)
    (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩))
  have h2 := Finset.mem_Icc.1 (S.range_subset _ h (x := g.1.high + g.1.width - 1)
    (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
  exact ⟨h1.1, by omega⟩

/-- The lifts of a pairing to the numbers from `1` to `2 N`. -/
def lift (n : ℕ) (g : IntervalPairing × Bool) (b : Bool) : IntervalPairing :=
  between (if b then g.1.low + n else g.1.low) (if g.2 ^^ b then g.1.high + n else g.1.high)
    g.1.width g.1.reversing

/-- The first half of the numbers from `1` to `2 N` stands for the numbers from `1` to `N` with the
positive orientation and the second half for those with the negative orientation. -/
def double : PairingSystem A where
  size := 2 * S.size
  pairings := S.signed.map (lift S.size · false) + S.signed.map (lift S.size · true)
  weight x := if x ≤ S.size then S.weight x false else S.weight (x - S.size) true
  domain_subset g hg x hx := by
    obtain ⟨k, hk, b, rfl⟩ : ∃ k ∈ S.signed, ∃ b, lift S.size k b = g := by
      simp only [Multiset.mem_add, Multiset.mem_map] at hg
      exact hg.elim (fun ⟨k, hk, h⟩ => ⟨k, hk, _, h⟩) fun ⟨k, hk, h⟩ => ⟨k, hk, _, h⟩
    have hkb := S.bounds hk
    have := k.1.low_le_high
    simp only [lift, between, domain, Finset.mem_Ico, Finset.mem_Icc, Nat.cast_mul] at hx ⊢
    split_ifs at hx <;> omega
  range_subset g hg x hx := by
    obtain ⟨k, hk, b, rfl⟩ : ∃ k ∈ S.signed, ∃ b, lift S.size k b = g := by
      simp only [Multiset.mem_add, Multiset.mem_map] at hg
      exact hg.elim (fun ⟨k, hk, h⟩ => ⟨k, hk, _, h⟩) fun ⟨k, hk, h⟩ => ⟨k, hk, _, h⟩
    have hkb := S.bounds hk
    have := k.1.low_le_high
    simp only [lift, between, range, Finset.mem_Ico, Finset.mem_Icc, Nat.cast_mul] at hx ⊢
    split_ifs at hx <;> omega

/-- The number from `1` to `2 N` that stands for a number with an orientation. -/
def code (n : ℕ) (p : ℤ × Bool) : ℤ :=
  if p.2 then p.1 + n else p.1

theorem partner_lift (n : ℕ) (g : IntervalPairing × Bool) (b : Bool) (u v : ℤ) :
    Partner (lift n g b) u v ↔ ∃ x ∈ g.1.domain,
      (u = code n (x, b) ∧ v = code n (g.1.map x, g.2 ^^ b)) ∨
        v = code n (x, b) ∧ u = code n (g.1.map x, g.2 ^^ b) := by
  rw [lift, partner_between]
  obtain ⟨⟨a, c, w, r, h⟩, s⟩ := g
  simp only [domain, map, code, Finset.mem_Ico]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · refine ⟨if b then u - n else u, ?_, Or.inl ?_⟩ <;>
        cases b <;> cases s <;> cases r <;> simp at * <;> omega
    · refine ⟨if b then v - n else v, ?_, Or.inr ?_⟩ <;>
        cases b <;> cases s <;> cases r <;> simp at * <;> omega
  · rintro ⟨x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · left
      cases b <;> cases s <;> cases r <;> simp at * <;> omega
    · right
      cases b <;> cases s <;> cases r <;> simp at * <;> omega

theorem mem_double {k : IntervalPairing} :
    k ∈ S.double.pairings ↔ ∃ g ∈ S.signed, ∃ b, lift S.size g b = k := by
  simp only [double, Multiset.mem_add, Multiset.mem_map]
  exact ⟨fun h => h.elim (fun ⟨g, hg, h⟩ => ⟨g, hg, _, h⟩) fun ⟨g, hg, h⟩ => ⟨g, hg, _, h⟩,
    fun ⟨g, hg, b, h⟩ => b.casesOn (fun h => Or.inl ⟨g, hg, h⟩) (fun h => Or.inr ⟨g, hg, h⟩) h⟩

/-- The orbits of the numbers with orientations are those of the numbers from `1` to `2 N`. -/
theorem sameLift_iff {p q : ℤ × Bool} (hp : p.1 ∈ Finset.Icc 1 (S.size : ℤ))
    (hq : q.1 ∈ Finset.Icc 1 (S.size : ℤ)) :
    S.SameLift p q ↔ S.double.SameOrbit (code S.size p) (code S.size q) := by
  have hd := sameOrbit_equivalence S.double
  constructor
  · exact S.sameLift_le (hd.comap _) fun g hg x hx b => sameOrbit_of_partner
      (S.mem_double.2 ⟨g, hg, b, rfl⟩) ((partner_lift _ g b _ _).2 ⟨x, hx, Or.inl ⟨rfl, rfl⟩⟩)
  · let d (u : ℤ) : ℤ × Bool := if u ≤ S.size then (u, false) else (u - S.size, true)
    have hdc (p : ℤ × Bool) (hp : p.1 ∈ Finset.Icc 1 (S.size : ℤ)) : d (code S.size p) = p := by
      obtain ⟨x, b⟩ := p
      rw [Finset.mem_Icc] at hp
      cases b <;> simp only [d, code, Bool.false_eq_true, if_false, if_true]
      · rw [if_pos hp.2]
      · rw [if_neg (by omega), add_sub_cancel_right]
    intro h
    rw [← hdc p hp, ← hdc q hq]
    refine sameOrbit_le (R := fun u v => S.SameLift (d u) (d v))
      ((sameLift_equivalence S).comap d) (fun k hk u hu => ?_) h
    obtain ⟨g, hg, b, rfl⟩ := S.mem_double.1 hk
    have hg' := S.mem_pairings.2 ⟨_, hg⟩
    obtain ⟨x, hx, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (partner_lift _ g b _ _).1 (Or.inl ⟨hu, rfl⟩)
    · rw [h2, h1, hdc _ (S.domain_subset _ hg' hx), hdc _ (S.range_subset _ hg' (map_mem_range hx))]
      exact .rel _ _ ⟨g, hg, hx, rfl⟩
    · rw [h1, h2, hdc _ (S.range_subset _ hg' (map_mem_range hx)), hdc _ (S.domain_subset _ hg' hx)]
      exact .symm _ _ (.rel _ _ ⟨g, hg, hx, rfl⟩)

/-! ### One-sided numbers -/

/-- No number lies in one orbit with both its orientations exactly when the positive orientations
can be chosen anew such that all pairings keep them. -/
theorem exists_orientation_iff :
    (∀ x ∈ numbers S.toPairingSystem, ¬S.SameLift (x, false) (x, true)) ↔
      ∃ ε : ℤ → Bool, ∀ g ∈ S.signed, ∀ x ∈ g.1.domain, ε (g.1.map x) = (g.2 ^^ ε x) := by
  classical
  have hS := sameLift_equivalence S
  constructor
  · intro h1
    let s : Setoid ℤ := ⟨S.SameOrbit, sameOrbit_equivalence _⟩
    let r (x : ℤ) : ℤ := (Quotient.mk s x).out
    have hr (x : ℤ) : S.SameOrbit (r x) x := Quotient.exact (s := s) (Quotient.out_eq _)
    refine ⟨fun x => decide (S.SameLift (r x, false) (x, true)), fun g hg x hx => ?_⟩
    have hg' := S.mem_pairings.2 ⟨_, hg⟩
    have hrr : r (g.1.map x) = r x :=
      congrArg Quotient.out (Quotient.sound (s := s) (sameOrbit_map hg' hx)).symm
    have hl (b : Bool) : S.SameLift (x, b) (g.1.map x, g.2 ^^ b) := .rel _ _ ⟨g, hg, hx, rfl⟩
    have h2 : S.SameLift (r x, false) (x, false) ↔ ¬S.SameLift (r x, false) (x, true) := by
      constructor
      · exact fun h3 h4 => h1 x (S.domain_subset _ hg' hx) (hS.trans (hS.symm h3) h4)
      · obtain ⟨b, hb⟩ := S.exists_sameLift (hr x)
        cases b
        · exact fun _ => hb
        · exact fun h => absurd hb h
    beta_reduce
    rw [hrr]
    cases hg2 : g.2 with
    | false =>
      have := hl true
      rw [hg2] at this
      simp only [Bool.false_xor, decide_eq_decide]
      exact ⟨fun h => hS.trans h (hS.symm this), fun h => hS.trans h this⟩
    | true =>
      have := hl false
      rw [hg2] at this
      simp only [Bool.true_xor, ← decide_not, decide_eq_decide, ← h2]
      exact ⟨fun h => hS.trans h (hS.symm this), fun h => hS.trans h this⟩
  · rintro ⟨ε, hε⟩ x - hx
    have := S.sameLift_le (R := fun p q => (ε p.1 ^^ p.2) = (ε q.1 ^^ q.2))
      ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ (fun g hg x hx b => by
        rw [hε g hg x hx]
        cases g.2 <;> cases ε x <;> cases b <;> rfl) hx
    revert this
    cases ε x <;> simp

/-! ### The output -/

/-- The numbers from `1` to `N` with orientations. -/
def orientedNumbers : Finset (ℤ × Bool) :=
  numbers S.toPairingSystem ×ˢ {false, true}

theorem mem_orientedNumbers {p : ℤ × Bool} :
    p ∈ S.orientedNumbers ↔ p.1 ∈ numbers S.toPairingSystem := by
  simp [orientedNumbers, Finset.mem_product]

theorem injOn_code : Set.InjOn (code S.size) S.orientedNumbers := by
  rintro ⟨x, b⟩ hx ⟨y, c⟩ hy h
  have hx := Finset.mem_Icc.1 (S.mem_orientedNumbers.1 hx)
  have hy := Finset.mem_Icc.1 (S.mem_orientedNumbers.1 hy)
  cases b <;> cases c <;> simp [code] at * <;> omega

theorem image_code : S.orientedNumbers.image (code S.size) = numbers S.double := by
  ext u
  simp only [Finset.mem_image, mem_orientedNumbers, numbers, Finset.mem_Icc, double, Nat.cast_mul,
    Nat.cast_ofNat, Prod.exists, code]
  constructor
  · rintro ⟨x, b, hx, rfl⟩
    cases b <;> simp <;> omega
  · intro hu
    rcases le_or_gt u S.size with h | h
    · exact ⟨u, false, by omega, by simp⟩
    · exact ⟨u - S.size, true, by omega, by simp⟩

variable [AddCommMonoid A]

open Classical in
theorem mem_census {c : A} : c ∈ S.census ↔ ∃ p ∈ S.orientedNumbers,
    c = ∑ q ∈ S.orientedNumbers with S.SameLift p q, S.weight q.1 q.2 := by
  simp only [census, Multiset.mem_map, Finset.mem_val, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩

/-- The output is that of the algorithm without orientations for the numbers from `1` to `2 N`. -/
theorem census_eq_orbitWeights_double : S.census = S.double.orbitWeights := by
  classical
  let c (p : ℤ × Bool) : Finset (ℤ × Bool) := {q ∈ S.orientedNumbers | S.SameLift p q}
  let d (u : ℤ) : Finset ℤ := {v ∈ numbers S.double | S.double.SameOrbit u v}
  have hcd (p : ℤ × Bool) (hp : p ∈ S.orientedNumbers) :
      d (code S.size p) = (c p).image (code S.size) := by
    ext v
    simp only [c, d, Finset.mem_filter, Finset.mem_image, ← S.image_code]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, h⟩
      exact ⟨q, ⟨hq,
        (S.sameLift_iff (S.mem_orientedNumbers.1 hp) (S.mem_orientedNumbers.1 hq)).2 h⟩, rfl⟩
    · rintro ⟨q, ⟨hq, h⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩,
        (S.sameLift_iff (S.mem_orientedNumbers.1 hp) (S.mem_orientedNumbers.1 hq)).1 h⟩
  have hc (o : Finset (ℤ × Bool)) (ho : o ∈ S.orientedNumbers.image c) : o ⊆ S.orientedNumbers := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 ho
    exact Finset.filter_subset _ _
  have himage : (numbers S.double).image d =
      (S.orientedNumbers.image c).image fun o => o.image (code S.size) := by
    rw [← S.image_code, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun p hp => hcd p hp
  have hinj : Set.InjOn (fun o : Finset (ℤ × Bool) => o.image (code S.size))
      (S.orientedNumbers.image c) := by
    intro o ho o' ho' h
    exact Finset.image_injOn_powerset_of_injOn S.injOn_code
      (Finset.mem_coe.2 (Finset.mem_powerset.2 (hc o ho)))
      (Finset.mem_coe.2 (Finset.mem_powerset.2 (hc o' ho'))) h
  have h1 : S.census = (S.orientedNumbers.image c).val.map fun o => ∑ p ∈ o, S.weight p.1 p.2 := by
    simp only [census, orientedNumbers, numbers, c]
  have h2 : S.double.orbitWeights = ((numbers S.double).image d).val.map fun o =>
      ∑ x ∈ o, S.double.weight x := by
    simp only [PairingSystem.orbitWeights, numbers, d]
  rw [h1, h2, himage, Finset.image_val_of_injOn hinj, Multiset.map_map]
  refine Multiset.map_congr rfl fun o ho => ?_
  rw [Function.comp_apply, Finset.sum_image (S.injOn_code.mono (hc o ho))]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp := Finset.mem_Icc.1 (S.mem_orientedNumbers.1 (hc o ho hp))
  obtain ⟨x, b⟩ := p
  cases b
  · simp only [double, code, Bool.false_eq_true, if_false]
    rw [if_pos hp.2]
  · simp only [double, code, if_true]
    rw [if_neg (by omega), add_sub_cancel_right]

/-- If all numbers lie in one orbit and all pairings keep the orientations `ε`, then the output
consists of the total weight of the numbers with these orientations and of their total weight with
the opposite ones. -/
theorem census_of_orientation (h0 : 0 < S.size)
    (hS : ∀ x ∈ numbers S.toPairingSystem, ∀ y ∈ numbers S.toPairingSystem, S.SameOrbit x y)
    {ε : ℤ → Bool} (hε : ∀ g ∈ S.signed, ∀ x ∈ g.1.domain, ε (g.1.map x) = (g.2 ^^ ε x)) :
    S.census = {∑ x ∈ numbers S.toPairingSystem, S.weight x (ε x),
      ∑ x ∈ numbers S.toPairingSystem, S.weight x (!ε x)} := by
  classical
  let c (b : Bool) : Finset (ℤ × Bool) :=
    (numbers S.toPairingSystem).image fun x => (x, b ^^ ε x)
  have h1 : (1 : ℤ) ∈ numbers S.toPairingSystem := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
  have hR {p q : ℤ × Bool} (h : S.SameLift p q) : (p.2 ^^ ε p.1) = (q.2 ^^ ε q.1) :=
    S.sameLift_le (R := fun p q => (p.2 ^^ ε p.1) = (q.2 ^^ ε q.1))
      ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ (fun g hg x hx b => by
        rw [hε g hg x hx]
        cases g.2 <;> cases ε x <;> cases b <;> rfl) h
  have hc (p : ℤ × Bool) (hp : p ∈ S.orientedNumbers) :
      ({q ∈ S.orientedNumbers | S.SameLift p q} : Finset (ℤ × Bool)) = c (p.2 ^^ ε p.1) := by
    ext q
    simp only [c, Finset.mem_filter, Finset.mem_image, mem_orientedNumbers]
    constructor
    · rintro ⟨hq, h⟩
      refine ⟨q.1, hq, Prod.ext rfl ?_⟩
      rw [hR h, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨hx, ?_⟩
      obtain ⟨b, hb⟩ := S.exists_sameLift (hS _ (S.mem_orientedNumbers.1 hp) x hx)
      have hb' : S.SameLift p (x, b ^^ p.2) := by
        obtain ⟨y, a⟩ := p
        cases a
        · simpa using hb
        · simpa using S.sameLift_not hb
      have := hR hb'
      rwa [this, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have himage : S.orientedNumbers.image (fun p =>
      ({q ∈ S.orientedNumbers | S.SameLift p q} : Finset (ℤ × Bool))) = {c false, c true} := by
    ext o
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [hc p hp]
      cases p.2 ^^ ε p.1 <;> simp
    · rintro (rfl | rfl)
      · exact ⟨(1, ε 1), S.mem_orientedNumbers.2 h1, by
          rw [hc _ (S.mem_orientedNumbers.2 h1), Bool.xor_self]⟩
      · exact ⟨(1, !ε 1), S.mem_orientedNumbers.2 h1, by
          rw [hc _ (S.mem_orientedNumbers.2 h1), Bool.not_xor_self]⟩
  have hne : c false ≠ c true := by
    intro h
    have : ((1 : ℤ), ε 1) ∈ c true := h ▸ Finset.mem_image.2 ⟨1, h1, by simp⟩
    obtain ⟨x, _, hx⟩ := Finset.mem_image.1 this
    obtain ⟨rfl, hx⟩ := Prod.ext_iff.1 hx
    revert hx
    cases ε 1 <;> simp
  have hsum (b : Bool) : ∑ p ∈ c b, S.weight p.1 p.2 =
      ∑ x ∈ numbers S.toPairingSystem, S.weight x (b ^^ ε x) :=
    Finset.sum_image fun x _ y _ h => congrArg Prod.fst h
  have h2 : S.census = (S.orientedNumbers.image fun p =>
      ({q ∈ S.orientedNumbers | S.SameLift p q} : Finset (ℤ × Bool))).val.map fun o =>
        ∑ p ∈ o, S.weight p.1 p.2 := by
    simp only [census, orientedNumbers, numbers]
  rw [h2, himage, Finset.insert_val_of_notMem (by simpa using hne), Finset.singleton_val,
    Multiset.map_cons, Multiset.map_singleton, hsum, hsum]
  simp only [Bool.false_xor, Bool.true_xor]
  rfl

/-- If all numbers lie in one orbit, and one of them lies in one orbit with both its orientations,
then the output is the total weight of all numbers with both orientations. -/
theorem census_of_oneSided
    (hS : ∀ x ∈ numbers S.toPairingSystem, ∀ y ∈ numbers S.toPairingSystem, S.SameOrbit x y)
    {z : ℤ} (hz : z ∈ numbers S.toPairingSystem) (h : S.SameLift (z, false) (z, true)) :
    S.census = {∑ x ∈ numbers S.toPairingSystem, (S.weight x false + S.weight x true)} := by
  classical
  have hE := sameLift_equivalence S
  have h1 (x : ℤ) (hx : x ∈ numbers S.toPairingSystem) (b : Bool) :
      S.SameLift (z, false) (x, b) := by
    obtain ⟨c, hc⟩ := S.exists_sameLift (hS z hz x hx)
    have h' := S.oneSided_congr (hS z hz x hx) h
    cases b <;> cases c
    · exact hc
    · exact hE.trans hc (hE.symm h')
    · exact hE.trans hc h'
    · exact hc
  have hc (p : ℤ × Bool) (hp : p ∈ S.orientedNumbers) :
      ({q ∈ S.orientedNumbers | S.SameLift p q} : Finset (ℤ × Bool)) = S.orientedNumbers :=
    Finset.filter_true_of_mem fun q hq => hE.trans
      (hE.symm (h1 p.1 (S.mem_orientedNumbers.1 hp) p.2)) (h1 q.1 (S.mem_orientedNumbers.1 hq) q.2)
  have himage : S.orientedNumbers.image (fun p =>
      ({q ∈ S.orientedNumbers | S.SameLift p q} : Finset (ℤ × Bool))) = {S.orientedNumbers} := by
    rw [Finset.image_congr hc, Finset.image_const ⟨(z, false), S.mem_orientedNumbers.2 hz⟩]
  have h2 : S.census = (S.orientedNumbers.image fun p =>
      ({q ∈ S.orientedNumbers | S.SameLift p q} : Finset (ℤ × Bool))).val.map fun o =>
        ∑ p ∈ o, S.weight p.1 p.2 := by
    simp only [census, orientedNumbers, numbers]
  rw [h2, himage, Finset.singleton_val, Multiset.map_singleton, orientedNumbers,
    Finset.sum_product]
  exact congrArg _ (Finset.sum_congr rfl fun x _ => Finset.sum_pair Bool.false_ne_true)

/-- **The test for transverse orientations.**  Let the first coordinate of a weight be an
intersection number with sign and let the others count the errors, the given orientations from which
an orientation differs.  If all numbers lie in one orbit, then some orientations are kept by all
pairings, have no errors and have the total intersection number `q` exactly when the output consists
of two weights and one of them is `(q, 0, …, 0)`. -/
theorem exists_orientation_without_errors_iff {ι : Type*}
    (S : OrientedPairingSystem (ℤ × (ι → ℕ))) (h0 : 0 < S.size)
    (hS : ∀ x ∈ numbers S.toPairingSystem, ∀ y ∈ numbers S.toPairingSystem, S.SameOrbit x y)
    (q : ℤ) :
    (∃ ε : ℤ → Bool, (∀ g ∈ S.signed, ∀ x ∈ g.1.domain, ε (g.1.map x) = (g.2 ^^ ε x)) ∧
      (∀ x ∈ numbers S.toPairingSystem, (S.weight x (ε x)).2 = 0) ∧
        ∑ x ∈ numbers S.toPairingSystem, (S.weight x (ε x)).1 = q) ↔
      S.census.card = 2 ∧ (q, 0) ∈ S.census := by
  have key (ε : ℤ → Bool) : (q, 0) = ∑ x ∈ numbers S.toPairingSystem, S.weight x (ε x) ↔
      (∀ x ∈ numbers S.toPairingSystem, (S.weight x (ε x)).2 = 0) ∧
        ∑ x ∈ numbers S.toPairingSystem, (S.weight x (ε x)).1 = q := by
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, and_comm, eq_comm,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ => zero_le, eq_comm (a := q)]
  constructor
  · rintro ⟨ε, hε, h⟩
    rw [S.census_of_orientation h0 hS hε, ← (key ε).2 h]
    simp
  · rintro ⟨h2, hq⟩
    have h1 : ∀ x ∈ numbers S.toPairingSystem, ¬S.SameLift (x, false) (x, true) := by
      intro x hx h
      rw [S.census_of_oneSided hS hx h, Multiset.card_singleton] at h2
      exact absurd h2 (by decide)
    obtain ⟨ε, hε⟩ := S.exists_orientation_iff.1 h1
    rw [S.census_of_orientation h0 hS hε, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hq
    rcases hq with hq | hq
    · exact ⟨ε, hε, (key ε).1 hq⟩
    · refine ⟨fun x => !ε x, fun g hg x hx => ?_, (key fun x => !ε x).1 hq⟩
      beta_reduce
      rw [hε g hg x hx]
      cases g.2 <;> cases ε x <;> rfl

/-- A disc that no pairing meets has two orientations, and the output consists of both weights. -/
theorem census_of_disc (hS : S.size = 1) (h : S.signed = 0) :
    S.census = {S.weight 1 false, S.weight 1 true} := by
  have h1 : numbers S.toPairingSystem = {1} := by
    rw [numbers, hS]
    rfl
  rw [S.census_of_orientation (ε := fun _ => false) (by omega) (fun x hx y hy => ?_) (by simp [h]),
    h1, Finset.sum_singleton, Finset.sum_singleton]
  · rfl
  · rw [h1, Finset.mem_singleton] at hx hy
    rw [hx, hy]
    exact (sameOrbit_equivalence _).refl _

/-- A disc that is glued to itself has one orbit or two, according to whether the pairing exchanges
the orientations. -/
theorem census_of_size_eq_one (b : Bool) (hS : S.size = 1)
    (hb : S.signed = {(between 1 1 1 false, b)}) :
    S.census = if b then {S.weight 1 false + S.weight 1 true}
      else {S.weight 1 false, S.weight 1 true} := by
  have h1 : numbers S.toPairingSystem = {1} := by
    rw [numbers, hS]
    rfl
  have h2 : ∀ x ∈ numbers S.toPairingSystem, ∀ y ∈ numbers S.toPairingSystem, S.SameOrbit x y := by
    intro x hx y hy
    rw [h1, Finset.mem_singleton] at hx hy
    rw [hx, hy]
    exact (sameOrbit_equivalence _).refl _
  cases b
  · rw [S.census_of_orientation (ε := fun _ => false) (by omega) h2 (by simp [hb]), h1,
      Finset.sum_singleton, Finset.sum_singleton]
    rfl
  · rw [S.census_of_oneSided h2 (z := 1) (by simp [h1])
      (.rel _ _ ⟨(between 1 1 1 false, true), by simp [hb], by decide, by decide⟩), h1,
      Finset.sum_singleton]
    rfl

/-- Two discs that are glued to each other, with intersection numbers that change their signs with
the orientations: the total intersection numbers are `2` and `-2` if the pairing keeps the positive
orientations, and both are `0` if it exchanges them. -/
theorem census_of_size_eq_two (S : OrientedPairingSystem ℤ) (b : Bool) (hS : S.size = 2)
    (hb : S.signed = {(between 1 2 1 false, b)}) (hw : ∀ x, S.weight x false = 1)
    (hw' : ∀ x, S.weight x true = -1) : S.census = if b then {0, 0} else {2, -2} := by
  have h1 : numbers S.toPairingSystem = {1, 2} := by
    rw [numbers, hS]
    rfl
  have h2 : S.SameOrbit 1 2 := .rel _ _ ⟨between 1 2 1 false,
    S.mem_pairings.2 ⟨b, by simp [hb]⟩, by decide, by decide⟩
  have hE := sameOrbit_equivalence S.toPairingSystem
  rw [S.census_of_orientation (ε := fun x => b && decide (x = 2)) (by omega) ?_ ?_, h1,
    Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  · cases b <;> simp [hw, hw']
  · simp only [h1, Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl) y (rfl | rfl)
    exacts [hE.refl _, h2, hE.symm h2, hE.refl _]
  · simp only [hb, Multiset.mem_singleton, forall_eq]
    cases b <;> decide

end Published3.OrbitCounting.OrientedPairingSystem

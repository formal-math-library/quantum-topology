/-
Tests for the orbit counting algorithm.
-/
import Canon.Lemmas.Links3.OrbitCounting.Periodic
import Canon.Published3.OrbitCounting.IntervalPairing.Sanity
import Canon.Published3.OrbitCounting.Modification

namespace Published3.OrbitCounting.ModificationSanity

open IntervalPairing IntervalPairingSanity Modification PairingSystem

/-! ### The steps keep the weights of the orbits -/

variable {A : Type*} {S T : PairingSystem A}

/-- The numbers of a system. -/
def numbers (S : PairingSystem A) : Finset ℤ :=
  Finset.Icc 1 (S.size : ℤ)

theorem sameOrbit_equivalence (S : PairingSystem A) : Equivalence S.SameOrbit :=
  Relation.EqvGen.is_equivalence _

theorem sameOrbit_of_partner {g : IntervalPairing} (hg : g ∈ S.pairings) {x y : ℤ}
    (h : Partner g x y) : S.SameOrbit x y := by
  rcases h with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
  · exact .rel _ _ ⟨g, hg, hx, rfl⟩
  · exact .symm _ _ (.rel _ _ ⟨g, hg, hy, rfl⟩)

theorem sameOrbit_map {g : IntervalPairing} (hg : g ∈ S.pairings) {x : ℤ} (hx : x ∈ g.domain) :
    S.SameOrbit x (g.map x) :=
  .rel _ _ ⟨g, hg, hx, rfl⟩

/-- An equivalence relation that contains the partners contains the orbits. -/
theorem sameOrbit_le {R : ℤ → ℤ → Prop} (hR : Equivalence R)
    (h : ∀ g ∈ S.pairings, ∀ x ∈ g.domain, R x (g.map x)) {x y : ℤ} (hxy : S.SameOrbit x y) :
    R x y := by
  induction hxy with
  | rel x y hxy =>
    obtain ⟨g, hg, hx, rfl⟩ := hxy
    exact h g hg x hx
  | refl x => exact hR.refl x
  | symm x y _ ih => exact hR.symm ih
  | trans x y z _ _ ih ih' => exact hR.trans ih ih'

variable [AddCommMonoid A]

/-- If the numbers in `J` are alone in their orbits and `f` carries the other numbers of `S` onto
those of `T`, such that orbits correspond to orbits and the weights are added, then the weights of
the orbits of `S` are those of the orbits of `T` and those of the numbers in `J`. -/
theorem orbitWeights_eq_add {S T : PairingSystem A} {J : Finset ℤ} {f e : ℤ → ℤ}
    (hJ : J ⊆ numbers S) (hJ' : ∀ z ∈ J, ∀ y, S.SameOrbit z y → z = y)
    (hf : ∀ x ∈ numbers S \ J, f x ∈ numbers T)
    (he : ∀ x ∈ numbers T, e x ∈ numbers S \ J ∧ f (e x) = x)
    (h : ∀ x ∈ numbers S \ J, ∀ y ∈ numbers S \ J, S.SameOrbit x y ↔ T.SameOrbit (f x) (f y))
    (hw : ∀ x ∈ numbers T, T.weight x = ∑ y ∈ numbers S \ J with f y = x, S.weight y) :
    S.orbitWeights = T.orbitWeights + J.val.map S.weight := by
  classical
  have hS := sameOrbit_equivalence S
  have hT := sameOrbit_equivalence T
  let c (x : ℤ) : Finset ℤ := {y ∈ numbers S | S.SameOrbit x y}
  let d (x : ℤ) : Finset ℤ := {y ∈ numbers T | T.SameOrbit x y}
  let P (o : Finset ℤ) : Finset ℤ := {y ∈ numbers S \ J | f y ∈ o}
  have hcJ (z : ℤ) (hz : z ∈ J) : c z = {z} := by
    ext y
    simp only [c, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hy => (hJ' z hz y hy.2).symm, by rintro rfl; exact ⟨hJ hz, hS.refl _⟩⟩
  have hc (x : ℤ) (hx : x ∈ numbers S \ J) : c x = P (d (f x)) := by
    ext y
    simp only [c, d, P, Finset.mem_filter]
    constructor
    · rintro ⟨hy, hxy⟩
      have hyJ : y ∈ numbers S \ J := by
        refine Finset.mem_sdiff.2 ⟨hy, fun hyJ => (Finset.mem_sdiff.1 hx).2 ?_⟩
        rwa [← hJ' y hyJ x (hS.symm hxy)]
      exact ⟨hyJ, hf y hyJ, (h x hx y hyJ).1 hxy⟩
    · rintro ⟨hy, _, hxy⟩
      exact ⟨(Finset.mem_sdiff.1 hy).1, (h x hx y hy).2 hxy⟩
  have hP : Set.InjOn P ((numbers T).image d) := by
    have key (o o' : Finset ℤ) (ho : o ⊆ numbers T) (hoo : P o = P o') : o ⊆ o' := by
      intro x hx
      have hx' : e x ∈ P o := Finset.mem_filter.2 ⟨(he x (ho hx)).1, by rwa [(he x (ho hx)).2]⟩
      rw [hoo] at hx'
      rw [← (he x (ho hx)).2]
      exact (Finset.mem_filter.1 hx').2
    have hsub (o : Finset ℤ) (ho : o ∈ ((numbers T).image d : Set (Finset ℤ))) : o ⊆ numbers T := by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ho)
      exact Finset.filter_subset _ _
    intro o ho o' ho' hoo
    exact (key o o' (hsub o ho) hoo).antisymm (key o' o (hsub o' ho') hoo.symm)
  have himage : (numbers S).image c = ((numbers T).image d).image P ∪ J.image singleton := by
    ext o
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxJ : x ∈ J
      · exact Or.inr ⟨x, hxJ, (hcJ x hxJ).symm⟩
      · have hx' := Finset.mem_sdiff.2 ⟨hx, hxJ⟩
        exact Or.inl ⟨_, ⟨f x, hf x hx', rfl⟩, (hc x hx').symm⟩
    · rintro (⟨_, ⟨x, hx, rfl⟩, rfl⟩ | ⟨x, hx, rfl⟩)
      · refine ⟨e x, (Finset.mem_sdiff.1 (he x hx).1).1, ?_⟩
        rw [hc _ (he x hx).1, (he x hx).2]
      · exact ⟨x, hJ hx, hcJ x hx⟩
  have hdisj : Disjoint (((numbers T).image d).image P) (J.image singleton) := by
    rw [Finset.disjoint_left]
    intro o ho ho'
    simp only [Finset.mem_image] at ho ho'
    obtain ⟨x, hx, rfl⟩ := ho'
    obtain ⟨o', _, ho'⟩ := ho
    have : x ∈ P o' := by simp [ho']
    exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 this).1).2 hx
  have hsum (o : Finset ℤ) (ho : o ∈ (numbers T).image d) :
      ∑ x ∈ P o, S.weight x = ∑ x ∈ o, T.weight x := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 ho
    rw [← Finset.sum_fiberwise_of_maps_to (t := d x) (g := f)
      (fun y hy => (Finset.mem_filter.1 hy).2)]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hw y (Finset.mem_filter.1 hy).1]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext z
    simp only [Finset.mem_filter]
    exact ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, hz.2 ▸ hy⟩, hz.2⟩⟩
  have hSo : S.orbitWeights = ((numbers S).image c).val.map fun o => ∑ x ∈ o, S.weight x := by
    simp only [orbitWeights, numbers, c]
  have hTo : T.orbitWeights = ((numbers T).image d).val.map fun o => ∑ x ∈ o, T.weight x := by
    simp only [orbitWeights, numbers, d]
  rw [hSo, hTo, himage, ← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val,
    Multiset.map_add, Finset.image_val_of_injOn hP,
    Finset.image_val_of_injOn (Finset.singleton_injective.injOn), Multiset.map_map,
    Multiset.map_map]
  congr 1
  · exact Multiset.map_congr rfl fun o ho => hsum o ho
  · exact Multiset.map_congr rfl fun x _ => Finset.sum_singleton _ _

/-- The weights of the orbits depend only on the orbits and on the weights. -/
theorem orbitWeights_congr (hs : T.size = S.size)
    (hw : ∀ x ∈ Finset.Icc 1 (T.size : ℤ), T.weight x = S.weight x)
    (h₁ : ∀ g ∈ S.pairings, ∀ x ∈ g.domain, T.SameOrbit x (g.map x))
    (h₂ : ∀ g ∈ T.pairings, ∀ x ∈ g.domain, S.SameOrbit x (g.map x)) :
    S.orbitWeights = T.orbitWeights + 0 := by
  have hn : numbers S = numbers T := by simp [numbers, hs]
  refine orbitWeights_eq_add (J := ∅) (f := id) (e := id) (by simp) (by simp) (by simp [hn])
    (by simp [hn]) (fun x _ y _ => ⟨sameOrbit_le (sameOrbit_equivalence T) h₁,
      sameOrbit_le (sameOrbit_equivalence S) h₂⟩) fun x hx => ?_
  have hx' : {y ∈ numbers S \ ∅ | id y = x} = {x} := by
    ext y
    simp only [hn, Finset.sdiff_empty, id, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨And.right, fun h => ⟨h ▸ hx, h⟩⟩
  rw [hx', Finset.sum_singleton]
  exact hw x hx

theorem orbitWeights_merger {g h : IntervalPairing} {L : Multiset IntervalPairing}
    (hS : S.pairings = g ::ₘ h ::ₘ L) (hT : T.pairings = g.merge h ::ₘ L)
    (size_eq : T.size = S.size)
    (weight_eq : ∀ x ∈ Finset.Icc 1 (T.size : ℤ), T.weight x = S.weight x)
    (hg : g.IsPeriodic) (hh : h.IsPeriodic) (hg' : g.low < g.high) (hh' : h.low < h.high)
    (ho : max g.low h.low + (g.high - g.low) + (h.high - h.low) ≤
      min (g.high + g.width) (h.high + h.width)) : S.orbitWeights = T.orbitWeights + 0 := by
  have hgS : g ∈ S.pairings := by simp [hS]
  have hhS : h ∈ S.pairings := by simp [hS]
  have hd1 : (Int.gcd (g.high - g.low) (h.high - h.low) : ℤ) ∣ g.high - g.low :=
    Int.gcd_dvd_left ..
  have hd2 : (Int.gcd (g.high - g.low) (h.high - h.low) : ℤ) ∣ h.high - h.low :=
    Int.gcd_dvd_right ..
  have hd0 : 0 < Int.gcd (g.high - g.low) (h.high - h.low) :=
    Int.gcd_pos_of_ne_zero_left _ (by omega)
  have hmem (x : ℤ) : x ∈ (g.merge h).domain ↔ min g.low h.low ≤ x ∧
      x + Int.gcd (g.high - g.low) (h.high - h.low) <
        max (g.high + g.width) (h.high + h.width) := by
    simp only [merge, between, domain, Finset.mem_Ico]
    omega
  have hmap (x : ℤ) :
      (g.merge h).map x = x + Int.gcd (g.high - g.low) (h.high - h.low) := by
    simp only [merge, between, map, Bool.false_eq_true, if_false]
    omega
  have hT' (x : ℤ) (hx : min g.low h.low ≤ x)
      (hx' : x + Int.gcd (g.high - g.low) (h.high - h.low) <
        max (g.high + g.width) (h.high + h.width)) :
      T.SameOrbit x (x + Int.gcd (g.high - g.low) (h.high - h.low)) := by
    rw [← hmap]
    exact sameOrbit_map (by simp [hT]) ((hmem x).2 ⟨hx, hx'⟩)
  have hrange (k : IntervalPairing) (hk : k = g ∨ k = h) (x : ℤ) (hx : x ∈ k.domain) :
      T.SameOrbit x (k.map x) := by
    have hkr : k.reversing = false := by rcases hk with rfl | rfl <;> [exact hg.1; exact hh.1]
    have hkd : (Int.gcd (g.high - g.low) (h.high - h.low) : ℤ) ∣ k.high - k.low := by
      rcases hk with rfl | rfl <;> assumption
    have hkl : k.low < k.high := by rcases hk with rfl | rfl <;> assumption
    obtain ⟨q, hq⟩ := hkd
    have hq0 : 0 ≤ q := by
      by_contra hq0
      have := mul_neg_of_pos_of_neg (Int.natCast_pos.2 hd0) (not_le.1 hq0)
      omega
    lift q to ℕ using hq0
    have := translate_mul (sameOrbit_equivalence T) (Int.natCast_pos.2 hd0) hT' q (x := x)
    simp only [domain, Finset.mem_Ico] at hx
    simp only [map, hkr, Bool.false_eq_true, if_false, hq]
    rw [mul_comm] at hq ⊢
    exact this (by rcases hk with rfl | rfl <;> omega) (by rcases hk with rfl | rfl <;> omega)
  refine orbitWeights_congr size_eq weight_eq (fun k hk x hx => ?_) fun k hk x hx => ?_
  · rw [hS, Multiset.mem_cons, Multiset.mem_cons] at hk
    rcases hk with rfl | rfl | hk
    · exact hrange _ (Or.inl rfl) x hx
    · exact hrange _ (Or.inr rfl) x hx
    · exact sameOrbit_map (by simp [hT, hk]) hx
  · rw [hT, Multiset.mem_cons] at hk
    rcases hk with rfl | hk
    · rw [hmap]
      rw [hmem] at hx
      refine translate_gcd (sameOrbit_equivalence S) (sub_pos.2 hg') (sub_pos.2 hh')
        (fun y hy hy' => ?_) (fun y hy hy' => ?_) ho hx.1 hx.2
      · have := sameOrbit_map (S := S) hgS (x := y) (by simp [domain]; omega)
        simpa [map, hg.1] using this
      · have := sameOrbit_map (S := S) hhS (x := y) (by simp [domain]; omega)
        simpa [map, hh.1] using this
    · exact sameOrbit_map (by simp [hS, hk]) hx

theorem orbitWeights_truncation {g : IntervalPairing} {L : Multiset IntervalPairing}
    (hS : S.pairings = g ::ₘ L) (hT : T.pairings = g.truncate T.size ::ₘ L)
    (size_le : T.size ≤ S.size)
    (weight_eq : ∀ x ∈ Finset.Icc 1 (T.size : ℤ), T.weight x =
      if x ∈ g.domain ∧ T.size < g.map x then S.weight x + S.weight (g.map x) else S.weight x)
    (hr : Finset.Ioc (T.size : ℤ) S.size ⊆ g.range) (hd : ∀ x ∈ g.domain, x ≤ T.size)
    (hL : ∀ h ∈ L, ∀ x ∈ h.range, x ≤ T.size) : S.orbitWeights = T.orbitWeights + 0 := by
  have hgS : g ∈ S.pairings := by simp [hS]
  have hgT : g.truncate T.size ∈ T.pairings := by simp [hT]
  have hg1 : ∀ x ∈ g.domain, 1 ≤ x := fun x hx =>
    (Finset.mem_Icc.1 (S.domain_subset g hgS hx)).1
  have hg2 : ∀ x ∈ g.domain, g.map x ≤ S.size := fun x hx =>
    (Finset.mem_Icc.1 (S.range_subset g hgS (map_mem_range hx))).2
  have hinj (x y : ℤ) (hxy : g.map x = g.map y) : x = y := by
    simp only [map] at hxy
    split_ifs at hxy <;> omega
  -- the partner of a removed number
  have hex (y : ℤ) : ∃ x, T.size < y ∧ y ≤ S.size → x ∈ g.domain ∧ g.map x = y := by
    by_cases hy : T.size < y ∧ y ≤ S.size
    · obtain ⟨x, hx⟩ := exists_map_eq (hr (Finset.mem_Ioc.2 hy))
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose p hp using hex
  let f (y : ℤ) : ℤ := if y ≤ T.size then y else p y
  have hf1 (y : ℤ) (hy : y ≤ T.size) : f y = y := if_pos hy
  have hf2 (x : ℤ) (hx : x ∈ g.domain) (hx' : T.size < g.map x) : f (g.map x) = x := by
    rw [show f (g.map x) = p (g.map x) from if_neg (not_le.2 hx')]
    exact hinj _ _ (hp _ ⟨hx', hg2 x hx⟩).2
  have hS' (y : ℤ) (hy : y ∈ numbers S) : S.SameOrbit y (f y) := by
    by_cases hyT : y ≤ T.size
    · rw [hf1 y hyT]
      exact (sameOrbit_equivalence S).refl y
    · have hpy := hp y ⟨not_le.1 hyT, (Finset.mem_Icc.1 hy).2⟩
      have := sameOrbit_map hgS hpy.1
      rw [hpy.2] at this
      rw [show f y = p y from if_neg hyT]
      exact (sameOrbit_equivalence S).symm this
  refine orbitWeights_eq_add (J := ∅) (f := f) (e := id) (by simp) (by simp) (fun x hx => ?_)
    (fun x hx => ?_) (fun x hx y hy => ⟨fun hxy => ?_, fun hxy => ?_⟩) fun x hx => ?_
  · rw [Finset.sdiff_empty, numbers, Finset.mem_Icc] at hx
    by_cases hxT : x ≤ T.size
    · rw [hf1 x hxT]
      exact Finset.mem_Icc.2 ⟨hx.1, hxT⟩
    · have hpx := (hp x ⟨not_le.1 hxT, hx.2⟩).1
      rw [show f x = p x from if_neg hxT]
      exact Finset.mem_Icc.2 ⟨hg1 _ hpx, hd _ hpx⟩
  · rw [numbers, Finset.mem_Icc] at hx
    refine ⟨?_, hf1 x hx.2⟩
    rw [Finset.sdiff_empty]
    exact Finset.mem_Icc.2 ⟨hx.1, hx.2.trans (by exact_mod_cast size_le)⟩
  · refine sameOrbit_le (R := fun x y => T.SameOrbit (f x) (f y))
      ((sameOrbit_equivalence T).comap f) (fun k hk z hz => ?_) hxy
    rw [hS, Multiset.mem_cons] at hk
    rcases hk with rfl | hk
    · rw [hf1 z (hd z hz)]
      rcases le_or_gt (k.map z) T.size with hzT | hzT
      · rw [hf1 _ hzT]
        exact sameOrbit_of_partner hgT (partner_truncate.2 (Or.inl ⟨hz, rfl, hzT⟩))
      · rw [hf2 z hz hzT]
        exact (sameOrbit_equivalence T).refl z
    · obtain ⟨w, hw, hzw⟩ := exists_le_range hz
      rw [hf1 z (hzw.trans (hL k hk w hw)), hf1 _ (hL k hk _ (map_mem_range hz))]
      exact sameOrbit_map (by simp [hT, hk]) hz
  · rw [Finset.sdiff_empty] at hx hy
    refine (sameOrbit_equivalence S).trans (hS' x hx) ((sameOrbit_equivalence S).trans ?_
      ((sameOrbit_equivalence S).symm (hS' y hy)))
    refine sameOrbit_le (sameOrbit_equivalence S) (fun k hk z hz => ?_) hxy
    rw [hT, Multiset.mem_cons] at hk
    rcases hk with rfl | hk
    · rcases partner_truncate.1 (Or.inl ⟨hz, rfl⟩) with h | h
      · exact sameOrbit_of_partner hgS (Or.inl ⟨h.1, h.2.1⟩)
      · exact sameOrbit_of_partner hgS (Or.inr ⟨h.1, h.2.1⟩)
    · exact sameOrbit_map (by simp [hS, hk]) hz
  · have hxT := (Finset.mem_Icc.1 hx).2
    have hxS : x ∈ numbers S :=
      Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hx).1, hxT.trans (by exact_mod_cast size_le)⟩
    have hfib (y : ℤ) : y ∈ numbers S ∧ f y = x ↔
        y = x ∨ (x ∈ g.domain ∧ T.size < g.map x) ∧ y = g.map x := by
      constructor
      · rintro ⟨hy, hyx⟩
        by_cases hyT : y ≤ T.size
        · exact Or.inl (by rwa [hf1 y hyT] at hyx)
        · have hpy := hp y ⟨not_le.1 hyT, (Finset.mem_Icc.1 hy).2⟩
          rw [show f y = p y from if_neg hyT] at hyx
          rw [hyx] at hpy
          exact Or.inr ⟨⟨hpy.1, hpy.2 ▸ not_le.1 hyT⟩, hpy.2.symm⟩
      · rintro (rfl | ⟨h, rfl⟩)
        · exact ⟨hxS, hf1 y hxT⟩
        · exact ⟨S.range_subset g hgS (map_mem_range h.1), hf2 x h.1 h.2⟩
    rw [weight_eq x hx, Finset.sdiff_empty]
    split_ifs with h
    · have : {y ∈ numbers S | f y = x} = {x, g.map x} := by
        ext y
        simp [hfib, h]
      rw [this, Finset.sum_pair (by omega)]
    · have : {y ∈ numbers S | f y = x} = {x} := by
        ext y
        simp [hfib, h]
      rw [this, Finset.sum_singleton]

theorem orbitWeights_contraction {m l : ℕ}
    (hT : T.pairings = S.pairings.map fun g =>
      .between (if g.low ≤ m then g.low else g.low - l)
        (if g.high ≤ m then g.high else g.high - l) g.width g.reversing)
    (size_eq : T.size + l = S.size) (hm : m ≤ T.size)
    (weight_eq : ∀ x ∈ Finset.Icc 1 (T.size : ℤ), T.weight x =
      if x ≤ m then S.weight x else S.weight (x + l))
    (hS : ∀ g ∈ S.pairings, ∀ x ∈ g.domain ∪ g.range, x ≤ m ∨ m + l < x) :
    S.orbitWeights = T.orbitWeights + (Finset.Ioc (m : ℤ) (m + l)).val.map S.weight := by
  let f (x : ℤ) : ℤ := if x ≤ m then x else x - l
  let e (x : ℤ) : ℤ := if x ≤ m then x else x + l
  have hfe (x : ℤ) : f (e x) = x := by simp only [f, e]; split_ifs <;> omega
  have hef (x : ℤ) (hx : x ≤ m ∨ m + l < x) : e (f x) = x := by
    simp only [f, e]; split_ifs <;> omega
  have hpartner (k : IntervalPairing) (hk : ∀ x ∈ k.domain ∪ k.range, x ≤ m ∨ m + l < x)
      (u v : ℤ) : Partner (between (if k.low ≤ m then k.low else k.low - l)
        (if k.high ≤ m then k.high else k.high - l) k.width k.reversing) u v ↔
        Partner k (e u) (e v) := by
    have h1 := hk k.low
    have h2 := hk k.high
    have h3 := hk (m + 1)
    rw [partner_between]
    rcases k with ⟨a, c, w, r, h⟩
    simp only [Partner, domain, range, map, Finset.mem_union, Finset.mem_Ico, e] at *
    cases r <;> simp only [Bool.false_eq_true, if_false, if_true] <;> split_ifs <;> omega
  have hsize : (T.size : ℤ) + l = S.size := by exact_mod_cast size_eq
  have hJ (x : ℤ) : x ∈ numbers S \ Finset.Ioc (m : ℤ) (m + l) ↔
      1 ≤ x ∧ x ≤ S.size ∧ (x ≤ m ∨ m + l < x) := by
    simp only [numbers, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  refine orbitWeights_eq_add (f := f) (e := e) (fun x hx => ?_) (fun z hz y hzy => ?_)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx y hy => ⟨fun hxy => ?_, fun hxy => ?_⟩)
    fun x hx => ?_
  · rw [Finset.mem_Ioc] at hx
    exact Finset.mem_Icc.2 (by omega)
  · have := sameOrbit_le (R := fun x y => x = y ∨ (x ≤ m ∨ m + l < x) ∧ (y ≤ m ∨ m + l < y))
      ⟨fun x => Or.inl rfl, fun {x y} h => by omega, fun {x y z} h h' => by omega⟩
      (fun k hk x hx => Or.inr ⟨hS k hk x (Finset.mem_union_left _ hx),
        hS k hk _ (Finset.mem_union_right _ (map_mem_range hx))⟩) hzy
    rw [Finset.mem_Ioc] at hz
    omega
  · rw [hJ] at hx
    refine Finset.mem_Icc.2 ?_
    simp only [f]
    split_ifs <;> omega
  · refine ⟨(hJ _).2 ?_, hfe x⟩
    rw [numbers, Finset.mem_Icc] at hx
    simp only [e]
    split_ifs <;> omega
  · refine sameOrbit_le (R := fun x y => T.SameOrbit (f x) (f y))
      ((sameOrbit_equivalence T).comap f) (fun k hk z hz => ?_) hxy
    refine sameOrbit_of_partner (hT ▸ Multiset.mem_map_of_mem _ hk)
      ((hpartner k (hS k hk) _ _).2 ?_)
    rw [hef z (hS k hk z (Finset.mem_union_left _ hz)),
      hef _ (hS k hk _ (Finset.mem_union_right _ (map_mem_range hz)))]
    exact Or.inl ⟨hz, rfl⟩
  · have := sameOrbit_le (R := fun x y => S.SameOrbit (e x) (e y))
      ((sameOrbit_equivalence S).comap e) (fun k hk z hz => ?_) hxy
    · rwa [hef x ((hJ x).1 hx).2.2, hef y ((hJ y).1 hy).2.2] at this
    · rw [hT, Multiset.mem_map] at hk
      obtain ⟨k, hk, rfl⟩ := hk
      exact sameOrbit_of_partner hk ((hpartner k (hS k hk) _ _).1 (Or.inl ⟨hz, rfl⟩))
  · have hx' : {y ∈ numbers S \ Finset.Ioc (m : ℤ) (m + l) | f y = x} = {e x} := by
      ext y
      rw [Finset.mem_filter, hJ, Finset.mem_singleton]
      rw [numbers, Finset.mem_Icc] at hx
      simp only [f, e]
      split_ifs <;> omega
    rw [hx', Finset.sum_singleton, weight_eq x hx]
    simp only [e]
    split_ifs <;> rfl

theorem orbitWeights_transmission {g h : IntervalPairing} {L : Multiset IntervalPairing}
    (hS : S.pairings = g ::ₘ h ::ₘ L) (hT : T.pairings = g ::ₘ g.transmit h ::ₘ L)
    (size_eq : T.size = S.size)
    (weight_eq : ∀ x ∈ Finset.Icc 1 (T.size : ℤ), T.weight x = S.weight x)
    (hr : h.range ⊆ g.range) : S.orbitWeights = T.orbitWeights + 0 := by
  have hgS : g ∈ S.pairings := by simp [hS]
  have hhS : h ∈ S.pairings := by simp [hS]
  have hgT : g ∈ T.pairings := by simp [hT]
  have hhT : g.transmit h ∈ T.pairings := by simp [hT]
  refine orbitWeights_congr size_eq weight_eq (fun k hk x hx => ?_) fun k hk x hx => ?_
  · rw [hS, Multiset.mem_cons, Multiset.mem_cons] at hk
    rcases hk with rfl | rfl | hk
    · exact sameOrbit_map hgT hx
    · obtain ⟨z, hz, hzx⟩ := exists_map_eq (hr (map_mem_range hx))
      rw [← hzx]
      exact (sameOrbit_equivalence T).trans
        (sameOrbit_of_partner hhT ((partner_transmit hr).2 (Or.inl ⟨hx, hz, hzx.symm⟩)))
        (sameOrbit_map hgT hz)
    · exact sameOrbit_map (by simp [hT, hk]) hx
  · rw [hT, Multiset.mem_cons, Multiset.mem_cons] at hk
    rcases hk with rfl | rfl | hk
    · exact sameOrbit_map hgS hx
    · rcases (partner_transmit hr).1 (Or.inl ⟨hx, rfl⟩) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact (sameOrbit_equivalence S).trans (h3 ▸ sameOrbit_map hhS h1)
          ((sameOrbit_equivalence S).symm (sameOrbit_map hgS h2))
      · exact (sameOrbit_equivalence S).trans (h3 ▸ sameOrbit_map hgS h2)
          ((sameOrbit_equivalence S).symm (sameOrbit_map hhS h1))
    · exact sameOrbit_map (by simp [hS, hk]) hx

theorem orbitWeights_trimming {g : IntervalPairing} {L : Multiset IntervalPairing}
    (hS : S.pairings = g ::ₘ L) (hT : T.pairings = g.trim ::ₘ L) (size_eq : T.size = S.size)
    (weight_eq : ∀ x ∈ Finset.Icc 1 (T.size : ℤ), T.weight x = S.weight x)
    (hg : g.reversing = true) (ho : ¬Disjoint g.domain g.range) :
    S.orbitWeights = T.orbitWeights + 0 := by
  have hgS : g ∈ S.pairings := by simp [hS]
  have hgT : g.trim ∈ T.pairings := by simp [hT]
  refine orbitWeights_congr size_eq weight_eq (fun k hk x hx => ?_) fun k hk x hx => ?_
  · rw [hS, Multiset.mem_cons] at hk
    rcases hk with rfl | hk
    · by_cases hx' : x = k.map x
      · rw [← hx']
        exact (sameOrbit_equivalence T).refl x
      · exact sameOrbit_of_partner hgT ((partner_trim hg ho).2 ⟨Or.inl ⟨hx, rfl⟩, hx'⟩)
    · exact sameOrbit_map (by simp [hT, hk]) hx
  · rw [hT, Multiset.mem_cons] at hk
    rcases hk with rfl | hk
    · exact sameOrbit_of_partner hgS ((partner_trim hg ho).1 (Or.inl ⟨hx, rfl⟩)).1
    · exact sameOrbit_map (by simp [hS, hk]) hx

theorem orbitWeights_deletion {g : IntervalPairing} {L : Multiset IntervalPairing}
    (hS : S.pairings = g ::ₘ L) (hT : T.pairings = L) (size_eq : T.size = S.size)
    (weight_eq : ∀ x ∈ Finset.Icc 1 (T.size : ℤ), T.weight x = S.weight x)
    (hg : ∀ x ∈ g.domain, g.map x = x) : S.orbitWeights = T.orbitWeights + 0 := by
  refine orbitWeights_congr size_eq weight_eq (fun k hk x hx => ?_) fun k hk x hx => ?_
  · rw [hS, Multiset.mem_cons] at hk
    rcases hk with rfl | hk
    · rw [hg x hx]
      exact (sameOrbit_equivalence T).refl x
    · exact sameOrbit_map (by simp [hT, hk]) hx
  · exact sameOrbit_map (by simp [hS, hT ▸ hk]) hx

omit [AddCommMonoid A] in
theorem exists_pairings_eq {g h : IntervalPairing} (hgh : {g, h} ≤ S.pairings) :
    ∃ L, S.pairings = g ::ₘ h ::ₘ L ∧ S.pairings.erase h = g ::ₘ L ∧
      (S.pairings.erase g).erase h = L := by
  obtain ⟨L, hL⟩ := Multiset.le_iff_exists_add.1 hgh
  have h1 : S.pairings = g ::ₘ h ::ₘ L := by
    rw [hL, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
  refine ⟨L, h1, ?_, ?_⟩
  · rw [h1, Multiset.cons_swap, Multiset.erase_cons_head]
  · rw [h1, Multiset.erase_cons_head, Multiset.erase_cons_head]

/-- Every modification keeps the weights of the orbits, those that are recorded included. -/
theorem orbitWeights_eq {m : Modification} {R : Multiset A} (hm : m.Transforms S T R) :
    S.orbitWeights = T.orbitWeights + R := by
  cases m with
  | transmission g h =>
    obtain ⟨hgh, hr, hT, size_eq, weight_eq, rfl⟩ := hm
    obtain ⟨L, hL, hL', -⟩ := exists_pairings_eq hgh
    exact orbitWeights_transmission hL (by rw [hT, hL', Multiset.cons_swap]) size_eq weight_eq hr
  | truncation g =>
    obtain ⟨hg, size_le, hr, hd, hL, hT, weight_eq, rfl⟩ := hm
    exact orbitWeights_truncation (Multiset.cons_erase hg).symm hT size_le weight_eq hr hd hL
  | contraction m l =>
    obtain ⟨hm, size_eq, hS, hT, weight_eq, rfl⟩ := hm
    exact orbitWeights_contraction hT size_eq hm weight_eq hS
  | trimming g =>
    obtain ⟨hg, hr, ho, hT, size_eq, weight_eq, rfl⟩ := hm
    exact orbitWeights_trimming (Multiset.cons_erase hg).symm hT size_eq weight_eq hr ho
  | merger g h =>
    obtain ⟨hgh, hg, hh, hg', hh', ho, hT, size_eq, weight_eq, rfl⟩ := hm
    obtain ⟨L, hL, -, hL'⟩ := exists_pairings_eq hgh
    exact orbitWeights_merger hL (by rw [hT, hL']) size_eq weight_eq hg hh hg' hh' ho
  | deletion g =>
    obtain ⟨hg, hm, hT, size_eq, weight_eq, rfl⟩ := hm
    exact orbitWeights_deletion (Multiset.cons_erase hg).symm hT size_eq weight_eq hm

/-! ### Examples -/

/-- The numbers from `1` to `6` with the weight one and the pairing `x ↦ x + 3`. -/
def six : PairingSystem ℕ where
  size := 6
  pairings := {between 1 4 3 false}
  weight := 1
  domain_subset := by decide
  range_subset := by decide

/-- The orbits of the numbers from `1` to `N` contain no other numbers. -/
theorem mem_Icc_iff_of_sameOrbit (S : PairingSystem ℕ) {x y : ℤ} (h : S.SameOrbit x y) :
    x ∈ Finset.Icc 1 (S.size : ℤ) ↔ y ∈ Finset.Icc 1 (S.size : ℤ) :=
  sameOrbit_le (R := fun x y => x ∈ Finset.Icc 1 (S.size : ℤ) ↔ y ∈ Finset.Icc 1 (S.size : ℤ))
    ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩ (fun g hg _ hx =>
      iff_of_true (S.domain_subset g hg hx) (S.range_subset g hg (map_mem_range hx))) h

/-- The numbers `4` and `1` are in the same orbit. -/
theorem sameOrbit_six : six.SameOrbit 4 1 :=
  .symm _ _ (.rel _ _ ⟨between 1 4 3 false, by decide, by decide, by decide⟩)

/-- The numbers `1` and `2` are in different orbits. -/
theorem not_sameOrbit_six : ¬six.SameOrbit 1 2 := by
  intro h
  have := sameOrbit_le (R := fun x y => x % 3 = y % 3)
    ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩ (by decide) h
  revert this
  decide

/-- The numbers from `1` to `3` with the weight two and the empty pairing. -/
def three : PairingSystem ℕ where
  size := 3
  pairings := {between 1 4 0 false}
  weight := 2
  domain_subset := by decide
  range_subset := by decide

/-- The numbers from `1` to `3` with the weight two. -/
def threeFree : PairingSystem ℕ where
  size := 3
  pairings := 0
  weight := 2
  domain_subset := by decide
  range_subset := by decide

/-- No numbers. -/
def none : PairingSystem ℕ where
  size := 0
  pairings := 0
  weight := 2
  domain_subset := by decide
  range_subset := by decide

/-- The pairing of six numbers is truncated, and three numbers are left. -/
theorem truncation_six : (truncation (between 1 4 3 false)).Transforms six three 0 := by
  decide

/-- The empty pairing is deleted. -/
theorem deletion_three : (deletion (between 1 4 0 false)).Transforms three threeFree 0 := by
  decide

/-- Three numbers without pairings are recorded and removed. -/
theorem contraction_three : (contraction 0 3).Transforms threeFree none {2, 2, 2} := by
  decide

/-- If there are no numbers, there are no orbits. -/
theorem orbitWeights_of_size_eq_zero (h : S.size = 0) : S.orbitWeights = 0 := by
  simp [orbitWeights, h]

/-- If all numbers are in one orbit, then the only weight is their total weight. -/
theorem orbitWeights_of_forall_sameOrbit (hS : S.size ≠ 0)
    (h : ∀ x ∈ Finset.Icc 1 (S.size : ℤ), S.SameOrbit 1 x) :
    S.orbitWeights = {∑ x ∈ Finset.Icc 1 (S.size : ℤ), S.weight x} := by
  classical
  have h1 : (Finset.Icc 1 (S.size : ℤ)).Nonempty := ⟨1, by simp; omega⟩
  have hx (x : ℤ) (hx : x ∈ Finset.Icc 1 (S.size : ℤ)) :
      {y ∈ Finset.Icc 1 (S.size : ℤ) | S.SameOrbit x y} = Finset.Icc 1 (S.size : ℤ) :=
    Finset.filter_true_of_mem fun y hy =>
      (sameOrbit_equivalence S).trans ((sameOrbit_equivalence S).symm (h x hx)) (h y hy)
  rw [orbitWeights, Finset.image_congr (g := fun _ => Finset.Icc 1 (S.size : ℤ))
    (fun x hx' => hx x hx'), Finset.image_const h1]
  simp

/-- The six numbers form three orbits of weight two. -/
theorem orbitWeights_six : six.orbitWeights = {2, 2, 2} := by
  rw [orbitWeights_eq truncation_six, orbitWeights_eq deletion_three,
    orbitWeights_eq contraction_three, orbitWeights_of_size_eq_zero rfl]
  rfl

/-- The translation by two on the numbers from `1` to `5`, the translation by three on the numbers
from `1` to `7` and the pairing `1 ↦ 7`. -/
def seven : PairingSystem ℕ where
  size := 7
  pairings := {between 1 3 3 false, between 1 4 4 false, between 1 7 1 false}
  weight := 1
  domain_subset := by decide
  range_subset := by decide

/-- The translation by one on the numbers from `1` to `7` and the pairing `1 ↦ 7`. -/
def sevenMerged : PairingSystem ℕ where
  size := 7
  pairings := {between 1 2 6 false, between 1 7 1 false}
  weight := 1
  domain_subset := by decide
  range_subset := by decide

/-- The translations by two and by three are merged: they have five numbers in common. -/
theorem merger_seven :
    (merger (between 1 3 3 false) (between 1 4 4 false)).Transforms seven sevenMerged 0 := by
  decide

/-- The translation by two on the numbers from `1` to `5` and the translation by three on the
numbers from `3` to `9`. -/
def nine : PairingSystem ℕ where
  size := 9
  pairings := {between 1 3 3 false, between 3 6 4 false}
  weight := 1
  domain_subset := by decide
  range_subset := by decide

/-- The translation by one on the numbers from `1` to `9`. -/
def nineMerged : PairingSystem ℕ where
  size := 9
  pairings := {between 1 2 8 false}
  weight := 1
  domain_subset := by decide
  range_subset := by decide

/-- The translations by two and by three are not merged if they have three numbers in common. -/
theorem not_merger_nine :
    ¬(merger (between 1 3 3 false) (between 3 6 4 false)).Transforms nine nineMerged 0 := by
  decide

/-- The pairings `1 ↦ 4`, `2 ↦ 3`, the pairing `3 ↦ 4` and the pairing `2 ↦ 5`. -/
def five : PairingSystem ℕ where
  size := 5
  pairings := {between 1 3 2 true, between 3 4 1 false, between 2 5 1 false}
  weight := 1
  domain_subset := by decide
  range_subset := by decide

/-- The pairings `1 ↦ 4`, `2 ↦ 3`, the pairing `1 ↦ 3` and the pairing `2 ↦ 5`. -/
def fiveMoved : PairingSystem ℕ where
  size := 5
  pairings := {between 1 3 2 true, between 1 3 1 true, between 2 5 1 false}
  weight := 1
  domain_subset := by decide
  range_subset := by decide

/-- The pairing `3 ↦ 4` slides along the pairing `1 ↦ 4`, `2 ↦ 3`. -/
theorem transmission_five :
    (transmission (between 1 3 2 true) (between 3 4 1 false)).Transforms five fiveMoved 0 := by
  decide

/-- The pairing `x ↦ 6 - x` from `{1, 2, 3}` to `{5, 4, 3}`. -/
def mirror : PairingSystem ℕ where
  size := 5
  pairings := {between 1 3 3 true}
  weight := 1
  domain_subset := by decide
  range_subset := by decide

/-- The pairing `x ↦ 6 - x` from `{1, 2}` to `{5, 4}`. -/
def mirrorTrimmed : PairingSystem ℕ where
  size := 5
  pairings := {between 1 4 2 true}
  weight := 1
  domain_subset := by decide
  range_subset := by decide

/-- The pairing `x ↦ 6 - x` is trimmed. -/
theorem trimming_mirror : (trimming (between 1 3 3 true)).Transforms mirror mirrorTrimmed 0 := by
  decide

/-- The pairing `x ↦ 5 - x` from `{1, 2}` to `{4, 3}`. -/
def mirrorFree : PairingSystem ℕ where
  size := 4
  pairings := {between 1 3 2 true}
  weight := 1
  domain_subset := by decide
  range_subset := by decide

/-- The number `3`, which is alone, is recorded and removed. -/
theorem contraction_mirror : (contraction 2 1).Transforms mirrorTrimmed mirrorFree {1} := by
  decide

/-- A number in the middle that is alone can be removed: of the numbers from `1` to `5` with the
pairing `x ↦ 6 - x` from `{1, 2}` to `{5, 4}` this is the number `3`. -/
theorem exists_transforms_middle : ∃ m : Modification, m.Transforms
    (⟨5, {.between 1 4 2 true}, 1, by decide, by decide⟩ : PairingSystem ℕ)
    ⟨4, {.between 1 3 2 true}, 1, by decide, by decide⟩ {1} :=
  ⟨_, contraction_mirror⟩

end Published3.OrbitCounting.ModificationSanity

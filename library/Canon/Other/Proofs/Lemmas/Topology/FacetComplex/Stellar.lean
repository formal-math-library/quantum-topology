import Canon.Other.Proofs.Lemmas.Topology.FacetComplex.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.List.Basic

/-!
# Stellar subdivisions of complexes given by bit masks

Starring a face at a point of its open cell gives a complex with the same realisation up to a
linear homeomorphism, which carries every subfamily of facets onto the subdivided subfamily. A
list of subdivisions and of their inverses is checked by computation, and the kernel can do it.
-/

noncomputable section

open Set Finset

namespace Canon.FacetComplex

variable {N : ℕ}

/-- The facet with the given vertices. -/
def maskOf : List ℕ → ℕ
  | [] => 0
  | i :: σ => 2 ^ i ||| maskOf σ

/-- The vertices of `maskOf σ` are the members of `σ`. -/
theorem testBit_maskOf {σ : List ℕ} {j : ℕ} : (maskOf σ).testBit j ↔ j ∈ σ := by
  induction σ with
  | nil => simp [maskOf]
  | cons i σ ih =>
    rw [maskOf, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_iff,
      List.mem_cons, eq_comm]

/-- Inclusion of facets, as computed. -/
theorem land_eq_left_iff {s t : ℕ} : s &&& t = s ↔ ∀ i, s.testBit i → t.testBit i := by
  refine ⟨fun h i hi => ?_, fun h => Nat.eq_of_testBit_eq fun i => ?_⟩
  · have := congrArg (fun n => n.testBit i) h
    simpa [Nat.testBit_land, hi] using this
  · rw [Nat.testBit_land]
    cases hs : s.testBit i
    · rfl
    · simp [h i hs]

/-- The facets replacing one facet when the face `σ` is starred at the new vertex `w`. -/
def starFacet (w : ℕ) (σ : List ℕ) (t : ℕ) : List ℕ :=
  if maskOf σ &&& t == maskOf σ then σ.map fun i => (t ^^^ 2 ^ i) ||| 2 ^ w else [t]

/-- The facets after starring `σ` at the new vertex `w`. -/
def star (w : ℕ) (σ : List ℕ) (L : List ℕ) : List ℕ := L.flatMap (starFacet w σ)

/-- The membership rule of the starred list. -/
theorem mem_star {w : ℕ} {σ L : List ℕ} {u : ℕ} : u ∈ star w σ L ↔ ∃ t ∈ L,
    (∀ j ∈ σ, t.testBit j) ∧ (∃ i ∈ σ, (t ^^^ 2 ^ i) ||| 2 ^ w = u) ∨
      ¬(∀ j ∈ σ, t.testBit j) ∧ u = t := by
  simp only [star, List.mem_flatMap, starFacet, beq_iff_eq, land_eq_left_iff, testBit_maskOf]
  refine exists_congr fun t => and_congr_right fun _ => ?_
  by_cases h : ∀ j ∈ σ, t.testBit j = true
  · rw [if_pos h, List.mem_map]
    exact ⟨fun hu => Or.inl ⟨h, hu⟩, fun hu => hu.elim (·.2) fun hn => absurd h hn.1⟩
  · rw [if_neg h, List.mem_singleton]
    exact ⟨fun hu => Or.inr ⟨h, hu⟩, fun hu => hu.elim (fun hh => absurd hh.1 h) (·.2)⟩

/-- The linear map of the subdivision: the weight of `w` goes to `σ` with the proportions `c`. -/
def starMap (w : ℕ) (c : ℕ → ℝ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  (if i = w then 0 else x i) + x w * c i

/-- The subdivision map is continuous. -/
theorem continuous_starMap (w : ℕ) (c : ℕ → ℝ) : Continuous (starMap w c) := by
  refine continuous_pi fun i => ?_
  unfold starMap
  split_ifs <;> fun_prop

/-- What is assumed of a starring: a new vertex, and positive proportions of total one on `σ`. -/
structure IsStarring (N w : ℕ) (σ : List ℕ) (c : ℕ → ℝ) (L : List ℕ) : Prop where
  lt : w < N
  lt_of_mem : ∀ i ∈ σ, i < N
  not_mem : w ∉ σ
  ne_nil : σ ≠ []
  fresh : ∀ t ∈ L, t.testBit w = false
  pos : ∀ i ∈ σ, 0 < c i
  eq_zero : ∀ i, i ∉ σ → c i = 0
  sum_eq_one : ∑ i ∈ range N, c i = 1

variable {w : ℕ} {σ : List ℕ} {c : ℕ → ℝ} {L K : List ℕ}

/-- A starring of a list is one of each part of it. -/
theorem IsStarring.mono (h : IsStarring N w σ c L) (hK : K ⊆ L) : IsStarring N w σ c K :=
  { h with fresh := fun t ht => h.fresh t (hK ht) }

/-- The subdivision map keeps the pairing, the new vertex carrying the mean value. -/
theorem pairing_starMap (h : IsStarring N w σ c L) {p : ℕ → ℝ} (hp : p w = pairing N p c)
    (x : ℕ → ℝ) : pairing N p (starMap w c x) = pairing N p x := by
  have hw : w ∈ range N := Finset.mem_range.2 h.lt
  simp only [pairing, starMap, mul_add, sum_add_distrib]
  have h1 : ∑ i ∈ range N, p i * (x w * c i) = x w * p w := by
    rw [hp, pairing, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [h1, ← add_sum_erase _ _ hw, ← add_sum_erase _ (fun i => p i * x i) hw,
    if_pos rfl, sum_congr rfl fun i hi => by rw [if_neg (ne_of_mem_erase hi)]]
  ring

/-- The subdivision map sends each new cell into an old one. -/
theorem mapsTo_starMap (h : IsStarring N w σ c L) :
    MapsTo (starMap w c) (realization N (star w σ L)) (realization N L) := by
  rintro x ⟨u, hu, hx⟩
  obtain ⟨t, ht, hcase⟩ := mem_star.1 hu
  have hc0 : ∀ i, 0 ≤ c i := fun i => by
    by_cases hi : i ∈ σ
    · exact (h.pos i hi).le
    · exact (h.eq_zero i hi).ge
  refine ⟨t, ht, fun i => ?_, fun i hi => ?_, ?_⟩
  · exact add_nonneg (by split_ifs <;> simp [hx.1 i]) (mul_nonneg (hx.1 w) (hc0 i))
  · have key : x i = 0 ∧ x w * c i = 0 ∨ i = w ∧ x w * c i = 0 := by
      by_cases hiw : i = w
      · exact Or.inr ⟨hiw, by rw [hiw, h.eq_zero w h.not_mem, mul_zero]⟩
      rcases hcase with ⟨hs, j, hj, rfl⟩ | ⟨-, rfl⟩
      · refine Or.inl ⟨hx.2.1 i fun hh => hi ⟨hh.1, ?_⟩, ?_⟩
        · have := hh.2
          simp only [Nat.testBit_lor, Nat.testBit_xor, Nat.testBit_two_pow, Bool.or_eq_true,
            decide_eq_true_iff, Ne.symm hiw, or_false] at this
          by_cases hji : j = i
          · exact hji ▸ hs j hj
          · simpa [hji] using this
        · by_cases hiσ : i ∈ σ
          · exact absurd ⟨h.lt_of_mem i hiσ, hs i hiσ⟩ hi
          · rw [h.eq_zero i hiσ, mul_zero]
      · refine Or.inl ⟨hx.2.1 i hi, ?_⟩
        rw [hx.2.1 w fun hh => by simp [h.fresh _ ht] at hh, zero_mul]
    rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [starMap, h1, h2]
    · simp only [starMap, h1, if_true, zero_add]
      exact h1 ▸ h2
  · have := pairing_starMap h (p := fun _ => 1) (by simp [pairing, h.sum_eq_one]) x
    simpa [pairing, hx.2.2] using this

/-- Two points of the subdivision with the same image are equal. -/
theorem injOn_starMap (h : IsStarring N w σ c L) :
    InjOn (starMap w c) (realization N (star w σ L)) := by
  have key : ∀ x ∈ realization N (star w σ L), ∀ y ∈ realization N (star w σ L),
      starMap w c x = starMap w c y → x w ≤ y w := by
    intro x hx y hy e
    obtain ⟨u, hu, hxu⟩ := hx
    obtain ⟨v, hv, hyv⟩ := hy
    have hother : ∀ i, i ≠ w → x i + x w * c i = y i + y w * c i := fun i hi => by
      simpa [starMap, hi] using congrFun e i
    obtain ⟨t, ht, ⟨hs, j, hj, rfl⟩ | ⟨hns, rfl⟩⟩ := mem_star.1 hv
    · have hjw : j ≠ w := fun e => h.not_mem (e ▸ hj)
      have hy0 : y j = 0 := hyv.2.1 j fun hh => by
        simp [hs j hj, Ne.symm hjw] at hh
      have := hother j hjw
      rw [hy0, zero_add] at this
      nlinarith [hxu.1 j, h.pos j hj]
    · have hy0 : y w = 0 := hyv.2.1 w fun hh => by simp [h.fresh _ ht] at hh
      obtain ⟨i, hi, hiv⟩ : ∃ i ∈ σ, ¬(v.testBit i = true) := by simpa using hns
      have hiw : i ≠ w := fun e => h.not_mem (e ▸ hi)
      have := hother i hiw
      rw [hyv.2.1 i fun hh => hiv hh.2, hy0, zero_mul, add_zero] at this
      have hle : x w * c i ≤ 0 := by linarith [hxu.1 i]
      nlinarith [h.pos i hi, hxu.1 w]
  intro x hx y hy e
  have hw := le_antisymm (key x hx y hy e) (key y hy x hx e.symm)
  funext i
  by_cases hi : i = w
  · rw [hi, hw]
  · simpa [starMap, hi, hw] using congrFun e i

/-- Every point of the complex comes from the subdivision. -/
theorem surjOn_starMap (h : IsStarring N w σ c L) :
    SurjOn (starMap w c) (realization N (star w σ L)) (realization N L) := by
  rintro y ⟨t, ht, hy⟩
  have hyw : y w = 0 := hy.2.1 w fun hh => by simp [h.fresh _ ht] at hh
  by_cases hs : ∀ j ∈ σ, t.testBit j
  · obtain ⟨i, hi, hmin⟩ := σ.toFinset.exists_min_image (fun j => y j / c j)
      (List.toFinset_nonempty_iff σ |>.2 h.ne_nil)
    rw [List.mem_toFinset] at hi
    set m := y i / c i with hm
    have hm0 : 0 ≤ m := div_nonneg (hy.1 i) (h.pos i hi).le
    let x : ℕ → ℝ := fun j => if j = w then m else y j - m * c j
    have hxy : starMap w c x = y := by
      funext j
      by_cases hj : j = w
      · simp [starMap, x, hj, hyw, h.eq_zero w h.not_mem]
      · simp [starMap, x, hj]
    refine ⟨x, ⟨(t ^^^ 2 ^ i) ||| 2 ^ w, mem_star.2 ⟨t, ht, Or.inl ⟨hs, i, hi, rfl⟩⟩, ?_, ?_, ?_⟩,
      hxy⟩
    · intro j
      by_cases hj : j = w
      · simp [x, hj, hm0]
      · simp only [x, if_neg hj, sub_nonneg]
        by_cases hjσ : j ∈ σ
        · have := hmin j (List.mem_toFinset.2 hjσ)
          rwa [le_div_iff₀ (h.pos j hjσ)] at this
        · rw [h.eq_zero j hjσ, mul_zero]; exact hy.1 j
    · intro j hj
      have hjw : j ≠ w := fun e => hj ⟨e ▸ h.lt, by simp [e]⟩
      simp only [x, if_neg hjw]
      by_cases hji : j = i
      · rw [hji, hm, div_mul_cancel₀ _ (h.pos i hi).ne', sub_self]
      · have hjt : ¬(j < N ∧ t.testBit j) := fun hh => hj ⟨hh.1, by
          simp [hh.2, Ne.symm hji]⟩
        rw [hy.2.1 j hjt, h.eq_zero j fun hjσ => hjt ⟨h.lt_of_mem j hjσ, hs j hjσ⟩, mul_zero,
          sub_zero]
    · have := pairing_starMap h (p := fun _ => 1) (by simp [pairing, h.sum_eq_one]) x
      rw [hxy] at this
      simpa [pairing, hy.2.2] using this.symm
  · refine ⟨y, ⟨t, mem_star.2 ⟨t, ht, Or.inr ⟨hs, rfl⟩⟩, hy⟩, ?_⟩
    funext j
    by_cases hj : j = w
    · simp [starMap, hj, hyw, h.eq_zero w h.not_mem]
    · simp [starMap, hj, hyw]

/-- Starring gives a homeomorphism of realisations, linear on weights. -/
def starHomeo (h : IsStarring N w σ c L) :
    realization N (star w σ L) ≃ₜ realization N L :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (mapsTo_starMap h).restrict
    ⟨fun a b e => Subtype.ext (injOn_starMap h a.2 b.2 (congrArg Subtype.val e)),
      (mapsTo_starMap h).restrict_surjective_iff.2
      (surjOn_starMap h)⟩)
    ((continuous_starMap w c).restrict (mapsTo_starMap h))

/-- The formula of the homeomorphism of a starring. -/
theorem coe_starHomeo (h : IsStarring N w σ c L) (x : realization N (star w σ L)) :
    (starHomeo h x : ℕ → ℝ) = starMap w c x :=
  rfl

/-- The homeomorphism of a starring carries the subdivision of any other list, for which it is a
starring too, onto that list. -/
theorem starHomeo_mem_iff (h : IsStarring N w σ c L) (hK : IsStarring N w σ c K)
    (x : realization N (star w σ L)) :
    (starHomeo h x : ℕ → ℝ) ∈ realization N K ↔ (x : ℕ → ℝ) ∈ realization N (star w σ K) := by
  rw [coe_starHomeo]
  refine ⟨fun hx => ?_, fun hx => mapsTo_starMap hK hx⟩
  obtain ⟨x', hx', e⟩ := surjOn_starMap hK hx
  have hboth : IsStarring N w σ c (L ++ K) :=
    { h with fresh := fun t ht => (List.mem_append.1 ht).elim (h.fresh t) (hK.fresh t) }
  have happ : realization N (star w σ (L ++ K)) =
      realization N (star w σ L) ∪ realization N (star w σ K) := by
    rw [star, List.flatMap_append, realization_append]
    rfl
  exact injOn_starMap hboth (happ ▸ Or.inr hx') (happ ▸ Or.inl x.2) e ▸ hx'

end Canon.FacetComplex

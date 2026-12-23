import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidCut
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidDivisibility
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidLinkForm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidParity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidValue

/-!
# The cyclotomic expansion of a closed braid

For an ascending word that touches every position and whose linking numbers and self-writhes
vanish, the framed coloured Jones function of the closure is, at `v = A²`, an integral combination
of products of the `s_p` with the parity of the weights; the coefficients are those of every word
with the same state sum, so the cut at the first position of a conjugate makes the coefficient at
`p` a multiple of `{2k+1}_k [k+1]` for every component, `k` its value at `p`.

## Main results

* `Canon.BraidWord.expansionCoeff_congr`, `Canon.BraidWord.dvd_expansionCoeff_of_cut`
* `Canon.BraidWord.qBraceProd_mul_qNat_dvd_expansionCoeff`
* `Canon.BraidWord.framedColoredJones_eq_sum_expansionCoeff`
* `Canon.BraidWord.exists_cyclotomicExpansion`
-/

noncomputable section

open Finset LaurentPolynomial

namespace Canon.BraidWord

open BraidGroup RankOneBridge

lemma quantumSquare_eq_eval₂ (f : ℤ[T;T⁻¹]) : quantumSquare f =
    eval₂ (Int.castRingHom ℤ[T;T⁻¹]) ((isUnit_T (R := ℤ) 1).unit ^ 2) f := by
  have h : (isUnit_T (R := ℤ) 2).unit = (isUnit_T (R := ℤ) 1).unit ^ 2 := Units.ext (by
    rw [IsUnit.unit_spec, Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow]
    norm_num)
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T n a => simp [quantumSquare, h]

lemma map_quantumSquare_unit : Units.map (quantumSquare : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹])
    (isUnit_T (R := ℤ) 1).unit = (isUnit_T (R := ℤ) 1).unit ^ 2 :=
  Units.ext (by
    simp only [Units.coe_map, MonoidHom.coe_coe, quantumSquare_eq_eval₂, IsUnit.unit_spec, eval₂_T,
      zpow_one])

variable {m : ℕ} {C : Type*} [Fintype C] [DecidableEq C] {w : BraidWord m} {c : Fin m → C}
  {b : C → Fin m}

/-- The state sum is the expansion at `v = A²`. -/
theorem braidValue_eq_quantumSquare
    (hc : ∀ p q, c p = c q ↔ (toPerm (ofWord w)).SameCycle p q)
    (hb : ∀ j, c (b j) = j) (hlink : ∀ X, linkForm w c X = 0) (n : C → ℕ) :
    braidValue (isUnit_T (R := ℤ) 1).unit w c (fun j => n j + 1) =
      quantumSquare (∑ p ∈ Fintype.piFinset fun j => range (n j + 1),
        expansionCoeff w c b (isUnit_T (R := ℤ) 1).unit p *
          ∏ j, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p j) (n j)) := by
  rw [braidValue_eq_sum_expansionCoeff _ hc hb hlink n, map_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [map_mul, map_prod]
  simp only [map_cyclotomicBasis, map_quantumSquare_unit]
  congr 1
  simp only [expansionCoeff, map_sum, map_mul, map_prod, stepCoeff, apply_ite quantumSquare,
    map_zero, map_pow, map_neg, map_one, eval_unit_T, ← quantumSquare_eq_eval₂]
  refine sum_congr rfl fun k _ => ?_
  congr 2
  congr 1
  rw [← MonoidHom.coe_coe quantumSquare, ← Units.coe_map, map_zpow, map_quantumSquare_unit]

/-- Words with the same state sums have the same coefficients. -/
theorem expansionCoeff_congr {m' : ℕ} {w' : BraidWord m'} {c' : Fin m' → C} {b' : C → Fin m'}
    (hc : ∀ p q, c p = c q ↔ (toPerm (ofWord w)).SameCycle p q)
    (hb : ∀ j, c (b j) = j) (hlink : ∀ X, linkForm w c X = 0)
    (hc' : ∀ p q, c' p = c' q ↔ (toPerm (ofWord w')).SameCycle p q)
    (hb' : ∀ j, c' (b' j) = j) (hlink' : ∀ X, linkForm w' c' X = 0)
    (h : ∀ n : C → ℕ, braidValue (isUnit_T (R := ℤ) 1).unit w' c' n =
      braidValue (isUnit_T (R := ℤ) 1).unit w c n) (p : C → ℕ) :
    expansionCoeff w' c' b' (isUnit_T (R := ℤ) 1).unit p =
      expansionCoeff w c b (isUnit_T (R := ℤ) 1).unit p := by
  refine sub_eq_zero.1 (eq_zero_of_sum_prod_cyclotomicBasis_eq_zero _ qBrace_unit_T_ne_zero
    (P := fun _ => True) (fun _ _ _ _ => trivial)
    (F := fun p => expansionCoeff w' c' b' (isUnit_T (R := ℤ) 1).unit p -
      expansionCoeff w c b (isUnit_T (R := ℤ) 1).unit p) (fun n _ => ?_) p trivial)
  refine eval₂_T_two_injective ?_
  rw [← quantumSquare_eq_eval₂, ← quantumSquare_eq_eval₂, map_zero]
  simp only [sub_mul, sum_sub_distrib, map_sub]
  rw [← braidValue_eq_quantumSquare hc' hb' hlink', ← braidValue_eq_quantumSquare hc hb hlink, h,
    sub_self]

/-- If for the component `i` some word with the same state sums has a cut at a base of `i` that
does not depend on the label, the coefficient at `p` is a multiple of `{2k+1}_k [k+1]`,
`k = p i`. -/
theorem dvd_expansionCoeff_of_cut
    (hc : ∀ p q, c p = c q ↔ (toPerm (ofWord w)).SameCycle p q)
    (hb : ∀ j, c (b j) = j) (hlink : ∀ X, linkForm w c X = 0) (i : C)
    {m' : ℕ} {w' : BraidWord m'} {c' : Fin m' → C} {b' : C → Fin m'}
    (hc' : ∀ p q, c' p = c' q ↔ (toPerm (ofWord w')).SameCycle p q)
    (hb' : ∀ j, c' (b' j) = j) (hlink' : ∀ X, linkForm w' c' X = 0)
    (hvalue : ∀ n : C → ℕ, braidValue (isUnit_T (R := ℤ) 1).unit w' c' n =
      braidValue (isUnit_T (R := ℤ) 1).unit w c n)
    (hcut : ∀ (n : C → ℕ) (a : ℕ), a < n (c' (b' i)) →
      cutValue (isUnit_T (R := ℤ) 1).unit w' c' n (b' i) a =
        cutValue (isUnit_T (R := ℤ) 1).unit w' c' n (b' i) 0)
    (p : C → ℕ) :
    qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * p i + 1 : ℕ) (p i) *
        qNat (isUnit_T (R := ℤ) 1).unit (p i + 1) ∣
      expansionCoeff w c b (isUnit_T (R := ℤ) 1).unit p := by
  rw [← expansionCoeff_congr hc hb hlink hc' hb' hlink' hvalue p]
  exact dvd_expansionCoeff hc' hb' hlink' i hcut p

/-- The coefficients of a word with vanishing quadratic form are multiples of `{2k+1}_k [k+1]` for
each component, `k` the index of the component. -/
theorem qBraceProd_mul_qNat_dvd_expansionCoeff
    (hc : ∀ p q, c p = c q ↔ (toPerm (ofWord w)).SameCycle p q)
    (hb : ∀ j, c (b j) = j) (hlink : ∀ X, linkForm w c X = 0) (i : C) (p : C → ℕ) :
    qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * p i + 1 : ℕ) (p i) *
        qNat (isUnit_T (R := ℤ) 1).unit (p i + 1) ∣
      expansionCoeff w c b (isUnit_T (R := ℤ) 1).unit p := by
  classical
  have hm : 0 < m := (b i).pos
  obtain ⟨w', c', h₀, hrange, hc', hlink', hvalue⟩ :=
    exists_conjugate_apply_zero hc ⟨0, hm⟩ (b i) rfl
  have hsurj : ∀ j, ∃ q, c' q = j := fun j => by
    rw [← Set.mem_range, hrange]
    exact ⟨b j, hb j⟩
  have hb' : ∀ j, c' (Function.update (fun j => (hsurj j).choose) i ⟨0, hm⟩ j) = j := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self, h₀, hb]
    · rw [Function.update_of_ne hj]
      exact (hsurj j).choose_spec
  refine dvd_expansionCoeff_of_cut hc hb hlink i hc' hb' (fun X => (hlink' X).trans (hlink X))
    (hvalue _ _) (fun n a ha => ?_) p
  refine cutValue_eq_cutValue _ n ?_ (by rw [Function.update_self]) (mem_Ico.2 ⟨by positivity,
    by exact_mod_cast ha⟩) (mem_Ico.2 ⟨le_rfl, by exact_mod_cast lt_of_le_of_lt (Nat.zero_le a) ha⟩)
  exact funext fun q => (hc' _ _).2 (Equiv.Perm.SameCycle.refl _ _).apply_left

/-- The sum over the indices up to the weights is that over any larger box. -/
lemma sum_range_succ_eq_sum_range {R : Type*} [CommRing R] (v : Rˣ) (F : (C → ℕ) → R) {N : ℕ}
    {n : C → ℕ} (hn : ∀ j, n j < N) :
    ∑ p ∈ Fintype.piFinset (fun j => range (n j + 1)), F p * ∏ j, cyclotomicBasis v (p j) (n j) =
      ∑ p ∈ Fintype.piFinset (fun _ => range N), F p * ∏ j, cyclotomicBasis v (p j) (n j) := by
  refine sum_subset (Fintype.piFinset_subset _ _ fun j => range_subset_range.2 (hn j))
    fun p _ hp => ?_
  simp only [Fintype.mem_piFinset, mem_range, not_forall, not_lt] at hp
  obtain ⟨j, hj⟩ := hp
  rw [prod_eq_zero (mem_univ j) (cyclotomicBasis_eq_zero_of_lt v hj), mul_zero]

variable {w : BraidWord m} (hw : ∀ p, IsTouched w p)

/-- Every component of the closure of a touched word is that of a position. -/
lemma exists_axisComponent_eq (i : w.closureDiagram.Component) : ∃ p, axisComponent hw p = i := by
  rcases i with x | k
  · obtain ⟨v, hv⟩ := w.closureDiagram.exists_componentAt_eq x
    exact ⟨visitTop w v, (componentAt_eq_axisComponent hw v).symm.trans hv⟩
  · exact (Fin.cast (numFreeCircles_closureDiagram hw) k).elim0

/-- A position of each component of the closure. -/
def componentBase (i : w.closureDiagram.Component) : Fin m := (exists_axisComponent_eq hw i).choose

lemma axisComponent_componentBase (i : w.closureDiagram.Component) :
    axisComponent hw (componentBase hw i) = i :=
  (exists_axisComponent_eq hw i).choose_spec

/-- The framed coloured Jones function of a closed braid with vanishing linking numbers and
self-writhes is an expansion in the `s_p` at `v = A²` whose values have the parity of the
weights. -/
theorem framedColoredJones_eq_sum_expansionCoeff (hm : 0 < m) (hasc : IsAscending w)
    (hlink : ∀ X, linkForm w (axisComponent hw) X = 0) (N : ℕ)
    (n : w.closureDiagram.Component → ℕ) (hn : ∀ i, n i < N) :
    w.closureDiagram.framedColoredJones (fun i => n i + 1) =
        quantumSquare (∑ p ∈ Fintype.piFinset fun _ => range N,
          expansionCoeff w (axisComponent hw) (componentBase hw) (isUnit_T (R := ℤ) 1).unit p *
            ∏ i, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p i) (n i)) ∧
      negateVariable (∑ p ∈ Fintype.piFinset fun _ => range N,
          expansionCoeff w (axisComponent hw) (componentBase hw) (isUnit_T (R := ℤ) 1).unit p *
            ∏ i, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p i) (n i)) =
        (-1) ^ (∑ i, n i) * ∑ p ∈ Fintype.piFinset fun _ => range N,
          expansionCoeff w (axisComponent hw) (componentBase hw) (isUnit_T (R := ℤ) 1).unit p *
            ∏ i, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p i) (n i) := by
  classical
  have hc : ∀ p q, axisComponent hw p = axisComponent hw q ↔
      (toPerm (ofWord w)).SameCycle p q := fun _ _ => axisComponent_eq_iff hw
  have hb := axisComponent_componentBase hw
  rw [← sum_range_succ_eq_sum_range _ _ hn]
  refine ⟨?_, negateVariable_sum_expansionCoeff hc hb hlink n⟩
  rw [framedColoredJones_eq_braidValue hw hm hasc, ← braidValue_eq_quantumSquare hc hb hlink n]
  rfl

include hw in
/-- An ascending closed braid whose linking numbers and self-writhes vanish has a cyclotomic
expansion with divisible coefficients and values of the parity of the weights. -/
theorem exists_cyclotomicExpansion (hm : 0 < m) (hasc : IsAscending w)
    (h : w.closureDiagram.doubledLinkingMatrix = 0) :
    ∃ cp : (w.closureDiagram.Component → ℕ) → ℤ[T;T⁻¹],
      (∀ p i, qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * p i + 1 : ℕ) (p i) *
        qNat (isUnit_T (R := ℤ) 1).unit (p i + 1) ∣ cp p) ∧
      ∀ (N : ℕ) (n : w.closureDiagram.Component → ℕ), (∀ i, n i < N) →
        w.closureDiagram.framedColoredJones (fun i => n i + 1) =
            quantumSquare (∑ p ∈ Fintype.piFinset fun _ => range N,
              cp p * ∏ i, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p i) (n i)) ∧
          negateVariable (∑ p ∈ Fintype.piFinset fun _ => range N,
              cp p * ∏ i, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p i) (n i)) =
            (-1) ^ (∑ i, n i) * ∑ p ∈ Fintype.piFinset fun _ => range N,
              cp p * ∏ i, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p i) (n i) :=
  ⟨_, fun p i => qBraceProd_mul_qNat_dvd_expansionCoeff (fun _ _ => axisComponent_eq_iff hw)
      (axisComponent_componentBase hw) (linkForm_eq_zero hw h) i p,
    fun N n hn =>
      framedColoredJones_eq_sum_expansionCoeff hw hm hasc (linkForm_eq_zero hw h) N n hn⟩

end Canon.BraidWord

end

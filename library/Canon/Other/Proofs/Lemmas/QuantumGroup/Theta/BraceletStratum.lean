import Canon.Other.Proofs.Lemmas.QuantumGroup.Scattering.Series
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.SeparatedTop
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

/-!
# The top stratum of a product of Chebyshev polynomials

Let elements `x j`, with leads `g j`, have products of powers whose exponents pair nonpositively
with their leads, for all positive powers: in a triangulation these are the bangles of weighted
multicurves. Then each factor pairs with each lead at most as its own lead does. If the leads
pair to zero with one another, each `x j` is `z^(g j) + z^(-g j)` where it pairs to zero with
`g j`, and a further factor `y` is there its lead `z^r`, then the product of `y` and Chebyshev
polynomials `T_(W j) (x j)` has, where it pairs to zero with the whole lead, only the exponents
`r + ∑ ± W j g j`: the degrees of a pointed expansion there are sums of full tops.

## Main results

* `Canon.QuantumSeed.mem_span_pairing_le_of_products`
* `Canon.QuantumSeed.prod_chebyshev_mem_span`
* `Canon.QuantumSeed.IsPointedExpansion.seriesPairing_nonpos_of_stratum`
-/

namespace Canon.QuantumSeed

open Submodule Polynomial
open scoped Pointwise

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {S : QuantumSeed v F ex}

/-- The pairing is linear on the left. -/
theorem pairing_sum_smul_left {J : Type*} (s : Finset J) (w : J → ℤ) (g : J → ι → ℤ) (α : ι → ℤ) :
    S.pairing (∑ j ∈ s, w j • g j) α = ∑ j ∈ s, w j * S.pairing (g j) α := by
  simp only [pairing, sum_dotProduct, smul_dotProduct, smul_eq_mul]

/-- A product of elements lies in the span of the sums of their exponents on the top stratum and
of the lower exponents. -/
theorem list_prod_mem_span_lt_union {f : (ι → ℤ) →+ ℤ} : ∀ {l : List (F × Set (ι → ℤ))},
    (∀ p ∈ l, p.1 ∈ span k (S.M '' ({α | f α < 0} ∪ p.2)) ∧ ∀ α ∈ p.2, f α ≤ 0) →
    (l.map Prod.fst).prod ∈ span k (S.M '' ({α | f α < 0} ∪ (l.map Prod.snd).sum)) ∧
      ∀ α ∈ (l.map Prod.snd).sum, f α ≤ 0
  | [], _ => by
    simp only [List.map_nil, List.prod_nil, List.sum_nil, ← S.M_zero]
    exact ⟨M_mem_span_image (Or.inr rfl), fun α (hα : α = 0) => by simp [hα]⟩
  | p :: l, h => by
    obtain ⟨hp, hpT⟩ := h p List.mem_cons_self
    obtain ⟨hl, hlT⟩ := list_prod_mem_span_lt_union fun q hq => h q (List.mem_cons_of_mem p hq)
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    refine ⟨by simpa using mul_mem_span_lt_union (a := 0) (b := 0) hpT hlT hp hl, ?_⟩
    rintro _ ⟨α, hα, β, hβ, rfl⟩
    have := hpT α hα
    have := hlT β hβ
    simp only [map_add]
    omega

variable {J : Type*} [Fintype J] {x : J → F} {g : J → ι → ℤ}

/-- **Factors from products.** If for all positive powers the product pairs nonpositively with
its lead, each factor pairs with each lead at most as its own lead does. -/
theorem mem_span_pairing_le_of_products (hx : ∀ j, x j ∈ S.laurentTorus)
    (hlead : ∀ j, x j - S.M (g j) ∈ span k (S.M '' {α | α ≠ g j}))
    (hkey : ∀ w : J → ℕ, (∀ j, 1 ≤ w j) → (Finset.univ.toList.map fun j => x j ^ w j).prod ∈
      span k (S.M '' {α | S.pairing (∑ j, (w j : ℤ) • g j) α ≤ 0})) (j : J) :
    x j ∈ span k (S.M '' {α | ∀ i, S.pairing (g i) α ≤ S.pairing (g i) (g j)}) := by
  classical
  refine mem_span_forall_le (fun i => S.pairingHom (g i)) fun w hw => ?_
  set G := ∑ i, (w i : ℤ) • g i with hG
  have hsum : ∀ α, ∑ i, (w i : ℤ) * S.pairingHom (g i) α = S.pairingHom G α := fun α =>
    (pairing_sum_smul_left _ _ _ _).symm
  simp only [hsum]
  let l : List (F × ℤ) := ((Finset.univ : Finset J).toList.map fun i =>
    List.replicate (w i) (x i, S.pairingHom G (g i))).flatten
  have hl : ∀ p ∈ l, ∃ i, p = (x i, S.pairingHom G (g i)) := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := List.mem_flatten.1 hp
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq
    exact ⟨i, List.eq_of_mem_replicate hpq⟩
  refine mem_span_le_of_prod_mem (l := l) (fun p hp => ?_) ?_ (x j, S.pairingHom G (g j))
    (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨j, Finset.mem_toList.2 (Finset.mem_univ j), rfl⟩,
      List.mem_replicate.2 ⟨by have := hw j; omega, rfl⟩⟩)
  · obtain ⟨i, rfl⟩ := hl p hp
    refine ⟨hx i, notMem_span_lt (c := 1) (β := g i) ?_ le_rfl (by simpa using hlead i)⟩
    have : Nontrivial k := RingHom.domain_nontrivial (algebraMap k F)
    exact one_ne_zero
  · have h1 : (l.map Prod.fst).prod = (Finset.univ.toList.map fun i => x i ^ w i).prod := by
      simp [l, List.map_flatten, List.prod_flatten, Function.comp_def, List.map_map]
    have h2 : (l.map Prod.snd).sum = 0 := by
      simp only [l, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def,
        List.map_replicate, List.sum_replicate, Finset.sum_map_toList]
      rw [← S.pairing_self G]
      change _ = S.pairingHom G G
      conv_rhs => rw [hG, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, nsmul_eq_mul, smul_eq_mul]
    rw [h1, h2]
    exact hkey w hw

/-- An exponent that pairs nonpositively with each lead and negatively with one of them pairs
negatively with their positive combinations. -/
theorem pairing_sum_neg {W : J → ℕ} (hW : ∀ j, 1 ≤ W j) {α : ι → ℤ}
    (h : ∀ i, S.pairing (g i) α ≤ 0) {j : J} (hj : S.pairing (g j) α < 0) :
    S.pairing (∑ i, (W i : ℤ) • g i) α < 0 := by
  rw [pairing_sum_smul_left]
  exact Finset.sum_neg' (fun i _ => mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (h i))
    ⟨j, Finset.mem_univ j, mul_neg_of_pos_of_neg (by have := hW j; omega) hj⟩

variable {y : F} {r : ι → ℤ}

/-- **The stratum of a bracelet.** The product of `y` and the Chebyshev polynomials has, where it
pairs to zero with the whole lead, only the exponents `r + ∑ ± W j g j`. -/
theorem prod_chebyshev_mem_span (hx : ∀ j, x j ∈ S.laurentTorus) (hy : y ∈ S.laurentTorus)
    (hg : ∀ j, g j ≠ 0)
    (hgg : ∀ i j, S.pairing (g i) (g j) = 0) (hrg : ∀ j, S.pairing r (g j) = 0)
    (hloop : ∀ j, x j - (S.M (g j) + S.M (-g j)) ∈
      span k (S.M '' {α | S.pairing (g j) α < 0}))
    (harc : y - S.M r ∈ span k (S.M '' {α | S.pairing r α < 0}))
    (hkey : ∀ w : Option J → ℕ, (∀ o, 1 ≤ w o) →
      (Finset.univ.toList.map fun o : Option J => o.elim y x ^ w o).prod ∈
        span k (S.M '' {α | S.pairing (∑ o : Option J, (w o : ℤ) • o.elim r g) α ≤ 0}))
    {W : J → ℕ} (hW : ∀ j, 1 ≤ W j) :
    (Finset.univ.toList.map fun j => aeval (x j) (Chebyshev.C k (W j))).prod * y ∈
      span k (S.M '' ({α | S.pairing (r + ∑ j, (W j : ℤ) • g j) α < 0} ∪
        {α | ∃ A : Finset J, α = r + ∑ j, (W j : ℤ) • g j -
          ∑ j ∈ A, (2 * (W j : ℤ)) • g j})) := by
  classical
  let e : Option J → ι → ℤ := fun o => o.elim r g
  let w : Option J → ℕ := fun o => o.elim 1 W
  have hw : ∀ o, 1 ≤ w o := fun o => by cases o <;> simp [w, hW]
  have hcomm : ∀ o o', S.pairing (e o) (e o') = 0 := fun o o' => by
    rcases o with _ | i <;> rcases o' with _ | j
    exacts [S.pairing_self r, hrg j, by rw [S.pairing_comm]; simp [e, hrg], hgg i j]
  have hlead : ∀ o : Option J,
      o.elim y x - S.M (e o) ∈ span k (S.M '' {α | α ≠ e o}) := fun o => by
    have hne : ∀ β α, S.pairing β α < 0 → α ≠ β := fun β α h => by rintro rfl; simp at h
    rcases o with _ | j
    · refine span_image_mono ?_ harc
      exact fun α h => hne r α h
    · simp only [Option.elim_some, e]
      rw [show x j - S.M (g j) = x j - (S.M (g j) + S.M (-g j)) + S.M (-g j) by abel]
      refine add_mem (span_image_mono ?_ (hloop j)) (M_mem_span_image fun h => hg j ?_)
      · exact fun α h => hne (g j) α h
      · funext i
        have := congrFun h i
        simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢
        omega
  have hfac := fun o => mem_span_pairing_le_of_products (S := S)
    (x := fun o : Option J => o.elim y x)
    (g := e) (fun o => by cases o; exacts [hy, hx _]) hlead hkey o
  set G := r + ∑ j, (W j : ℤ) • g j with hG
  have hGe : G = ∑ o, (w o : ℤ) • e o := by rw [Fintype.sum_option]; simp [w, e, hG]
  have hG0 : ∀ o, S.pairingHom G (e o) = 0 := fun o => by
    change S.pairing G (e o) = 0
    rw [hGe, pairing_sum_smul_left]
    exact Finset.sum_eq_zero fun i _ => by rw [hcomm, mul_zero]
  -- off the stratum every factor is below
  have hlow : ∀ (o : Option J) (t : F) (T : Set (ι → ℤ)), (∀ β ∈ T, ∀ i, S.pairing (e i) β = 0) →
      t ∈ span k (S.M '' T) → o.elim y x - t ∈ span k (S.M '' {α | S.pairing (e o) α < 0}) →
      o.elim y x - t ∈ span k (S.M '' {α | S.pairingHom G α < 0}) := fun o t T hT ht hlt => by
    have hle : o.elim y x - t ∈ span k (S.M '' {α | ∀ i, S.pairing (e i) α ≤ 0}) :=
      sub_mem (span_image_mono (s := {α | ∀ i, S.pairing (e i) α ≤ S.pairing (e i) (e o)})
          (fun α hα i => (hα i).trans_eq (hcomm i o)) (hfac o))
        (span_image_mono (fun α hα i => (hT α hα i).le) ht)
    refine span_image_mono ?_ (mem_span_iInter (J := Bool) (T := fun b => bif b
      then {α | S.pairing (e o) α < 0} else {α | ∀ i, S.pairing (e i) α ≤ 0})
      fun b => by cases b; exacts [hle, hlt])
    intro α hα
    change S.pairing G α < 0
    rw [hGe]
    exact pairing_sum_neg hw (Set.mem_iInter.1 hα false) (j := o) (Set.mem_iInter.1 hα true)
  let T : J → Set (ι → ℤ) := fun j => {(W j : ℤ) • g j, -((W j : ℤ) • g j)}
  have hTj : ∀ j, ∀ α ∈ T j, S.pairingHom G α ≤ 0 := fun j α hα => by
    have := hG0 (some j)
    rcases hα with rfl | rfl <;> simp only [map_neg, map_zsmul, e, Option.elim_some] at this ⊢ <;>
      simp [this]
  have hx' : ∀ j, x j - (S.M (g j) + S.M (-g j)) ∈ span k (S.M '' {α | S.pairingHom G α < 0}) :=
    fun j => hlow (some j) _ {g j, -g j} (fun β hβ i => by
      have := hcomm i (some j)
      rcases hβ with rfl | rfl
      · exact this
      · rw [S.pairing_neg_right]; simpa [e] using this)
      (add_mem (M_mem_span_image (Or.inl rfl)) (M_mem_span_image (Or.inr rfl))) (hloop j)
  have hy' : y ∈ span k (S.M '' ({α | S.pairingHom G α < 0} ∪ {r})) := by
    rw [← sub_add_cancel y (S.M r)]
    exact add_mem (span_image_mono Set.subset_union_left (hlow none _ {r}
      (fun β (hβ : β = r) i => by rw [hβ]; exact hcomm i none) (M_mem_span_image rfl) harc))
      (M_mem_span_image (Or.inr rfl))
  obtain ⟨hprod, hT⟩ := list_prod_mem_span_lt_union (f := S.pairingHom G)
    (l := (Finset.univ : Finset J).toList.map fun j => (aeval (x j) (Chebyshev.C k (W j)), T j))
    fun p hp => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
      exact ⟨aeval_chebyshevC_mem_span_lt_union (hG0 (some j)) (hx' j) (W j), hTj j⟩
  simp only [List.map_map, Function.comp_def] at hprod hT
  have hres := mul_mem_span_lt_union (a := 0) (b := 0) (T' := {r}) hT
    (fun β (hβ : β = r) => by rw [hβ]; exact (hG0 none).le) hprod hy'
  rw [add_zero] at hres
  refine span_image_mono (Set.union_subset_union_right _ ?_) hres
  rintro _ ⟨a, ha, b, hb, rfl⟩
  obtain rfl := Set.mem_singleton_iff.1 hb
  rw [Finset.sum_map_toList, Set.mem_fintype_sum] at ha
  obtain ⟨s, hs, rfl⟩ := ha
  refine ⟨Finset.univ.filter fun j => s j ≠ (W j : ℤ) • g j, ?_⟩
  rw [Finset.sum_filter, hG, add_sub_assoc, ← Finset.sum_sub_distrib]
  beta_reduce
  rw [add_comm]
  refine congrArg (b + ·) (Finset.sum_congr rfl fun j _ => ?_)
  split_ifs with h
  · rw [(hs j).resolve_left h, mul_smul, two_smul]
    abel
  · rw [not_not.1 h, sub_zero]

omit [Fintype J] in
/-- If moreover the leads pair to zero with the exponent of the expansion, every degree pairs
nonpositively with it. -/
theorem IsPointedExpansion.seriesPairing_nonpos_of_stratum {m : ι → ℤ}
    {P : (ex →₀ ℕ) → LaurentPolynomial ℤ} {z : F} (h : S.IsPointedExpansion m P z) {W : J → ℕ}
    (hz : z ∈ span k (S.M '' ({α | S.pairing m α < 0} ∪
      {α | ∃ A : Finset J, α = m - ∑ j ∈ A, (2 * (W j : ℤ)) • g j})))
    (hg : ∀ j, S.pairing m (g j) = 0) {n : ex →₀ ℕ}
    (hn : LaurentPolynomial.eval₂ (Int.castRingHom k) v (P n) ≠ 0) :
    seriesPairing S.B S.Λ n m ≤ 0 := by
  have hval : S.pairing m (m + seriesExponent S.B n) = seriesPairing S.B S.Λ n m := by
    rw [S.pairing_add_right, S.pairing_self, zero_add]; rfl
  rw [← hval]
  rcases h.exponent_mem hz hn with hlt | ⟨A, hA⟩
  · exact le_of_lt hlt
  · rw [hA]
    change S.pairingHom m _ ≤ 0
    rw [map_sub, map_sum]
    refine le_of_eq ?_
    rw [Finset.sum_eq_zero fun j _ => by
      rw [map_zsmul, show S.pairingHom m (g j) = 0 from hg j, smul_zero], sub_zero]
    exact S.pairing_self m

end Canon.QuantumSeed

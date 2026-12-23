/-
Tests for shuffles and the cross product of ordered simplices.
-/
import Canon.Lemmas.Links2.Shuffle.Boundary
import Canon.Published2.Prism.Basic
import Canon.Published2.ProductTriangulation.Sanity
import Canon.Published2.Shuffle
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

/-!
# Tests for shuffles and the cross product of ordered simplices

* The shuffles of `[p]` and `[q]` are the non-degenerate `(p + q)`-simplices of Mathlib's simplicial
  set `Δ[p] ⊗ Δ[q]`; there are `(p + q).choose p` of them.  They are the simplices of dimension
  `p + q` of `Published2.productTriangulation`.
* The sign of a shuffle is the sign of a permutation.
* A simplex times a vertex is a simplex, an edge times an edge two triangles, an edge times a
  triangle three tetrahedra, a triangle times a triangle six simplices of dimension four, with the
  signs computed.
* A simplex times an edge is the prism of `Published2.Prism`.
* The Leibniz rule for the boundary, in all dimensions.
-/

namespace Published2.ShuffleTests

open Shuffle Finset ChainFactorization.EilenbergZilber

variable {p q : ℕ} {V W : Type*}

section Shuffles

open CategoryTheory MonoidalCategory Simplicial

/-- There are `(p + q)! / (p! q!)` shuffles. -/
theorem card_shuffle (p q : ℕ) : Fintype.card (Shuffle p q) = (p + q).choose p := by
  have h := sum_eq_sum_steps (p := p) (q := q) (fun _ => 1) (fun _ => 1) fun _ _ => rfl
  simpa using h

/-- **Mathlib.** A simplex of dimension `p + q` of `Δ[p] ⊗ Δ[q]` is non-degenerate if and only if
its vertices form a shuffle. -/
theorem mem_nonDegenerate_iff (z : (Δ[p] ⊗ Δ[q] : SSet.{0}) _⦋p + q⦌) :
    z ∈ (Δ[p] ⊗ Δ[q] : SSet.{0}).nonDegenerate (p + q) ↔
      ∃ s : Shuffle p q, s.1 = SSet.prodStdSimplex.objEquiv z := by
  rw [SSet.prodStdSimplex.nonDegenerate_iff_strictMono_objEquiv]
  constructor
  · intro h
    have h1 := (SSet.prodStdSimplex.strictMono_orderHomOfSimplex_iff z rfl).2 h
    exact ⟨⟨_, (SSet.prodStdSimplex.objEquiv z).monotone, fun t =>
      congrArg Fin.val (le_antisymm h1.apply_le h1.le_apply)⟩, rfl⟩
  · rintro ⟨s, hs⟩ t t' h
    refine lt_of_le_of_ne ((SSet.prodStdSimplex.objEquiv z).monotone h.le) fun e =>
      h.ne (Fin.ext ?_)
    rw [← s.2.2 t, ← s.2.2 t', hs, e]

/-- The shuffles list the vertices of the simplices of the highest dimension in the staircase
triangulation of the product of two simplices. -/
theorem mem_productTriangulation_iff {s : Finset (Fin (p + 1) × Fin (q + 1))}
    (hs : s.card = p + q + 1) :
    s ∈ productTriangulation ⊤ ⊤ ↔ ∃ u : Shuffle p q, s = univ.image u.1 := by
  constructor
  · intro h
    obtain ⟨z, ⟨hz, hr⟩, -⟩ := (ProductTriangulationSanity.mem_iff_existsUnique_nonDegenerate hs).1 h
    obtain ⟨u, hu⟩ := (mem_nonDegenerate_iff z).1 hz
    refine ⟨u, coe_injective ?_⟩
    rw [← hr, coe_image, coe_univ, Set.image_univ, hu]
  · rintro ⟨u, rfl⟩
    refine ⟨?_, (univ_nonempty.image _).image _, (univ_nonempty.image _).image _⟩
    rw [coe_image, coe_univ, Set.image_univ]
    exact u.2.1.isChain_range

/-- The two shuffles of `[1]` and `[1]`, the paths below and above the diagonal of a square, have
opposite signs. -/
theorem sign_edge_edge :
    sign (⟨![(0, 0), (1, 0), (1, 1)], by decide⟩ : Shuffle 1 1) = 1 ∧
      sign (⟨![(0, 0), (0, 1), (1, 1)], by decide⟩ : Shuffle 1 1) = -1 := by
  decide

/-- The sign of a shuffle is the sign of the permutation that lists first the steps in the first
direction and then those in the second. -/
theorem sign_eq_sign_perm (s : Shuffle p q) (π : Equiv.Perm (Fin (p + q)))
    (h₁ : StrictMono fun i : Fin p => π (i.castAdd q))
    (h₂ : StrictMono fun j : Fin q => π (j.natAdd p))
    (h : ∀ i : Fin p, (s.1 (π (i.castAdd q)).castSucc).1 < (s.1 (π (i.castAdd q)).succ).1) :
    s.sign = π.sign := by
  have hs : steps s = (univ : Finset (Fin p)).image fun i => (π (i.castAdd q) : ℕ) := by
    symm
    refine eq_of_subset_of_card_le (fun t ht => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := mem_image.1 ht
      exact (mem_steps s _).2 (h i)
    · rw [(mem_powersetCard.1 (steps_mem s)).2, card_image_of_injective _
        fun i j e => h₁.injective (Fin.ext e), card_univ, Fintype.card_fin]
  have hm : ∀ j : Fin q, ¬ (s.1 (π (j.natAdd p)).castSucc).1 < (s.1 (π (j.natAdd p)).succ).1 := by
    intro j hj
    rw [← mem_steps, hs] at hj
    obtain ⟨i, -, e⟩ := mem_image.1 hj
    have e1 := congrArg Fin.val (π.injective (Fin.ext e))
    have := i.2
    simp only [Fin.val_castAdd, Fin.val_natAdd] at e1
    omega
  have hl : ∀ t : Fin (p + q), ((s.1 t.castSucc).2 : ℕ) =
      ∑ j : Fin q, if π (j.natAdd p) < t then 1 else 0 := by
    intro t
    have h3 := lv_steps s t t.castSucc.2
    have h4 := s.2.2 t.castSucc
    have h5 : (t : ℕ) = ∑ u : Fin (p + q), if π u < t then 1 else 0 := by
      rw [Equiv.sum_comp π fun u => if u < t then 1 else 0, ← card_filter, filter_gt_eq_Iio,
        Fin.card_Iio]
    have h6 : EZ.lv (steps s) t = ∑ i : Fin p, if π (i.castAdd q) < t then 1 else 0 := by
      rw [EZ.lv, hs, filter_image, card_image_of_injective _ fun i j e => h₁.injective (Fin.ext e)]
      exact card_filter _ _
    rw [Fin.sum_univ_add] at h5
    change (s.1 t.castSucc).1.1 + (s.1 t.castSucc).2.1 = (t : ℕ) at h4
    change _ = (s.1 t.castSucc).1.1 at h3
    omega
  have e1 : (∑ t : Fin (p + q), if (s.1 t.castSucc).1 < (s.1 t.succ).1 then
      ((s.1 t.castSucc).2 : ℕ) else 0) =
      ∑ i : Fin p, ∑ j : Fin q, if π (j.natAdd p) < π (i.castAdd q) then 1 else 0 := by
    rw [← Equiv.sum_comp π, Fin.sum_univ_add, sum_congr rfl fun i _ => if_pos (h i),
      sum_congr rfl fun j _ => if_neg (hm j), sum_const_zero, add_zero]
    exact sum_congr rfl fun i _ => hl _
  have e2 (J : Fin (p + q)) : ∏ i ∈ Iio J, (if π i < π J then (1 : ℤˣ) else -1) =
      ∏ i, if i < J ∧ ¬ π i < π J then -1 else 1 := by
    rw [← filter_gt_eq_Iio, prod_filter]
    refine prod_congr rfl fun i _ => ?_
    by_cases h3 : i < J <;> by_cases h4 : π i < π J <;> simp [h3, h4]
  have e3 (i j : Fin p) : ¬(i.castAdd q < j.castAdd q ∧ ¬ π (i.castAdd q) < π (j.castAdd q)) :=
    fun h' => h'.2 (h₁ h'.1)
  have e4 (i : Fin q) (j : Fin p) :
      ¬(i.natAdd p < j.castAdd q ∧ ¬ π (i.natAdd p) < π (j.castAdd q)) := fun h' => by
    have h3 := Fin.lt_def.1 h'.1
    have := j.2
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h3
    omega
  have e5 (i j : Fin q) : ¬(i.natAdd p < j.natAdd p ∧ ¬ π (i.natAdd p) < π (j.natAdd p)) :=
    fun h' => h'.2 (h₂ ((Fin.natAdd_lt_natAdd_iff p).1 h'.1))
  have e6 (i : Fin p) (j : Fin q) :
      (i.castAdd q < j.natAdd p ∧ ¬ π (i.castAdd q) < π (j.natAdd p)) ↔
        π (j.natAdd p) < π (i.castAdd q) := by
    have h3 : i.castAdd q < j.natAdd p := Fin.lt_def.2 (by simp; omega)
    have h4 : π (i.castAdd q) ≠ π (j.natAdd p) := π.injective.ne h3.ne
    rw [and_iff_right h3, not_lt, le_iff_lt_or_eq]
    exact or_iff_left h4.symm
  rw [Equiv.Perm.sign_eq_prod_prod_Iio, sign, e1]
  simp only [e2, Fin.prod_univ_add, e3, e4, e5, e6, if_false, prod_const_one, one_mul, mul_one]
  rw [prod_comm, ← prod_pow_eq_pow_sum, Units.coe_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_pow_eq_pow_sum, Units.coe_prod]
  refine prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

end Shuffles

section Products

/-- A simplex times a vertex is the simplex. -/
theorem crossProduct_vertex (a : Fin (p + 1) → V) (w : W) :
    crossProduct a ![w] = Finsupp.single (fun t => (a t, w)) 1 := by
  refine (cross_rfl a ![w]).symm.trans ((cross_eq_sum (n := p) rfl a ![w]).trans ?_)
  have h : (range p).powersetCard p = {range p} := by
    simpa using powersetCard_self (range p)
  have h1 : EZ.sgn p (range p) = 1 := (Even.add_self _).neg_one_pow
  rw [h, sum_singleton, h1, one_smul]
  congr 1
  funext t
  have h2 : EZ.lv (range p) t = t := by
    have : (range p).filter (· < (t : ℕ)) = range t := by
      ext x
      have := t.2
      simp only [mem_filter, mem_range]
      omega
    rw [EZ.lv, this, card_range]
  refine Prod.ext (congrArg a (Fin.ext ?_)) ?_
  · change min (EZ.lv (range p) t) p = t
    rw [h2, min_eq_left (Nat.lt_succ_iff.1 t.2)]
  · simp [cell]

/-- An edge times an edge: the square is cut into two triangles. -/
theorem crossProduct_edge_edge (a : Fin 2 → V) (b : Fin 2 → W) :
    crossProduct a b = Finsupp.single ![(a 0, b 0), (a 1, b 0), (a 1, b 1)] 1 -
      Finsupp.single ![(a 0, b 0), (a 0, b 1), (a 1, b 1)] 1 := by
  have h : (range (1 + 1)).powersetCard 1 = {{0}, {1}} := by decide
  have h0 : cell 2 a b (EZ.lv {0}) (fun x => x - EZ.lv {0} x) =
      ![(a 0, b 0), (a 1, b 0), (a 1, b 1)] := by funext t; fin_cases t <;> rfl
  have h1 : cell 2 a b (EZ.lv {1}) (fun x => x - EZ.lv {1} x) =
      ![(a 0, b 0), (a 0, b 1), (a 1, b 1)] := by funext t; fin_cases t <;> rfl
  have e0 : EZ.sgn 1 {0} = 1 := rfl
  have e1 : EZ.sgn 1 {1} = -1 := rfl
  rw [← cross_rfl, cross_eq_sum, h, sum_pair (by decide), h0, h1, e0, e1, one_smul, neg_one_smul,
    sub_eq_add_neg]

/-- An edge times a triangle: the prism is cut into three tetrahedra. -/
theorem crossProduct_edge_triangle (a : Fin 2 → V) (b : Fin 3 → W) :
    crossProduct a b = Finsupp.single ![(a 0, b 0), (a 1, b 0), (a 1, b 1), (a 1, b 2)] 1 -
      Finsupp.single ![(a 0, b 0), (a 0, b 1), (a 1, b 1), (a 1, b 2)] 1 +
      Finsupp.single ![(a 0, b 0), (a 0, b 1), (a 0, b 2), (a 1, b 2)] 1 := by
  have h : (range (1 + 2)).powersetCard 1 = {{0}, {1}, {2}} := by decide
  have h0 : cell 3 a b (EZ.lv {0}) (fun x => x - EZ.lv {0} x) =
      ![(a 0, b 0), (a 1, b 0), (a 1, b 1), (a 1, b 2)] := by funext t; fin_cases t <;> rfl
  have h1 : cell 3 a b (EZ.lv {1}) (fun x => x - EZ.lv {1} x) =
      ![(a 0, b 0), (a 0, b 1), (a 1, b 1), (a 1, b 2)] := by funext t; fin_cases t <;> rfl
  have h2 : cell 3 a b (EZ.lv {2}) (fun x => x - EZ.lv {2} x) =
      ![(a 0, b 0), (a 0, b 1), (a 0, b 2), (a 1, b 2)] := by funext t; fin_cases t <;> rfl
  have e0 : EZ.sgn 1 {0} = 1 := rfl
  have e1 : EZ.sgn 1 {1} = -1 := rfl
  have e2 : EZ.sgn 1 {2} = 1 := rfl
  rw [← cross_rfl, cross_eq_sum, h, sum_insert (by decide), sum_pair (by decide), h0, h1, h2, e0, e1,
    e2, one_smul, neg_one_smul, one_smul, sub_eq_add_neg]
  exact (add_assoc _ _ _).symm

/-- A triangle times an edge. -/
theorem crossProduct_triangle_edge (a : Fin 3 → V) (b : Fin 2 → W) :
    crossProduct a b = Finsupp.single ![(a 0, b 0), (a 1, b 0), (a 2, b 0), (a 2, b 1)] 1 -
      Finsupp.single ![(a 0, b 0), (a 1, b 0), (a 1, b 1), (a 2, b 1)] 1 +
      Finsupp.single ![(a 0, b 0), (a 0, b 1), (a 1, b 1), (a 2, b 1)] 1 := by
  have h : (range (2 + 1)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by decide
  have h0 : cell 3 a b (EZ.lv {0, 1}) (fun x => x - EZ.lv {0, 1} x) =
      ![(a 0, b 0), (a 1, b 0), (a 2, b 0), (a 2, b 1)] := by funext t; fin_cases t <;> rfl
  have h1 : cell 3 a b (EZ.lv {0, 2}) (fun x => x - EZ.lv {0, 2} x) =
      ![(a 0, b 0), (a 1, b 0), (a 1, b 1), (a 2, b 1)] := by funext t; fin_cases t <;> rfl
  have h2 : cell 3 a b (EZ.lv {1, 2}) (fun x => x - EZ.lv {1, 2} x) =
      ![(a 0, b 0), (a 0, b 1), (a 1, b 1), (a 2, b 1)] := by funext t; fin_cases t <;> rfl
  have e0 : EZ.sgn 2 {0, 1} = 1 := rfl
  have e1 : EZ.sgn 2 {0, 2} = -1 := rfl
  have e2 : EZ.sgn 2 {1, 2} = 1 := rfl
  rw [← cross_rfl, cross_eq_sum, h, sum_insert (by decide), sum_pair (by decide), h0, h1, h2, e0, e1,
    e2, one_smul, neg_one_smul, one_smul, sub_eq_add_neg]
  exact (add_assoc _ _ _).symm

/-- A triangle times a triangle: six simplices of dimension four. -/
theorem crossProduct_triangle_triangle (a : Fin 3 → V) (b : Fin 3 → W) :
    crossProduct a b =
      Finsupp.single ![(a 0, b 0), (a 1, b 0), (a 2, b 0), (a 2, b 1), (a 2, b 2)] 1 -
      Finsupp.single ![(a 0, b 0), (a 1, b 0), (a 1, b 1), (a 2, b 1), (a 2, b 2)] 1 +
      Finsupp.single ![(a 0, b 0), (a 1, b 0), (a 1, b 1), (a 1, b 2), (a 2, b 2)] 1 +
      Finsupp.single ![(a 0, b 0), (a 0, b 1), (a 1, b 1), (a 2, b 1), (a 2, b 2)] 1 -
      Finsupp.single ![(a 0, b 0), (a 0, b 1), (a 1, b 1), (a 1, b 2), (a 2, b 2)] 1 +
      Finsupp.single ![(a 0, b 0), (a 0, b 1), (a 0, b 2), (a 1, b 2), (a 2, b 2)] 1 := by
  have h : (range (2 + 2)).powersetCard 2 =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
  have h0 : cell 4 a b (EZ.lv {0, 1}) (fun x => x - EZ.lv {0, 1} x) =
      ![(a 0, b 0), (a 1, b 0), (a 2, b 0), (a 2, b 1), (a 2, b 2)] := by
    funext t; fin_cases t <;> rfl
  have h1 : cell 4 a b (EZ.lv {0, 2}) (fun x => x - EZ.lv {0, 2} x) =
      ![(a 0, b 0), (a 1, b 0), (a 1, b 1), (a 2, b 1), (a 2, b 2)] := by
    funext t; fin_cases t <;> rfl
  have h2 : cell 4 a b (EZ.lv {0, 3}) (fun x => x - EZ.lv {0, 3} x) =
      ![(a 0, b 0), (a 1, b 0), (a 1, b 1), (a 1, b 2), (a 2, b 2)] := by
    funext t; fin_cases t <;> rfl
  have h3 : cell 4 a b (EZ.lv {1, 2}) (fun x => x - EZ.lv {1, 2} x) =
      ![(a 0, b 0), (a 0, b 1), (a 1, b 1), (a 2, b 1), (a 2, b 2)] := by
    funext t; fin_cases t <;> rfl
  have h4 : cell 4 a b (EZ.lv {1, 3}) (fun x => x - EZ.lv {1, 3} x) =
      ![(a 0, b 0), (a 0, b 1), (a 1, b 1), (a 1, b 2), (a 2, b 2)] := by
    funext t; fin_cases t <;> rfl
  have h5 : cell 4 a b (EZ.lv {2, 3}) (fun x => x - EZ.lv {2, 3} x) =
      ![(a 0, b 0), (a 0, b 1), (a 0, b 2), (a 1, b 2), (a 2, b 2)] := by
    funext t; fin_cases t <;> rfl
  have e0 : EZ.sgn 2 {0, 1} = 1 := rfl
  have e1 : EZ.sgn 2 {0, 2} = -1 := rfl
  have e2 : EZ.sgn 2 {0, 3} = 1 := rfl
  have e3 : EZ.sgn 2 {1, 2} = 1 := rfl
  have e4 : EZ.sgn 2 {1, 3} = -1 := rfl
  have e5 : EZ.sgn 2 {2, 3} = 1 := rfl
  rw [← cross_rfl, cross_eq_sum, h]
  simp only [sum_insert (show ({0, 1} : Finset ℕ) ∉
      ({{0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} : Finset (Finset ℕ)) by decide),
    sum_insert (show ({0, 2} : Finset ℕ) ∉
      ({{0, 3}, {1, 2}, {1, 3}, {2, 3}} : Finset (Finset ℕ)) by decide),
    sum_insert (show ({0, 3} : Finset ℕ) ∉
      ({{1, 2}, {1, 3}, {2, 3}} : Finset (Finset ℕ)) by decide),
    sum_insert (show ({1, 2} : Finset ℕ) ∉ ({{1, 3}, {2, 3}} : Finset (Finset ℕ)) by decide),
    sum_pair (show ({1, 3} : Finset ℕ) ≠ {2, 3} by decide), h0, h1, h2, h3, h4, h5, e0, e1, e2, e3,
    e4, e5, one_smul, neg_one_smul]
  abel

/-- A simplex times an edge is the prism over the simplex, up to the sign of the order of the two
factors. -/
theorem crossProduct_edge (a : Fin (p + 1) → V) (x y : W) :
    crossProduct a ![x, y] = (-1 : ℤ) ^ p •
      Prism.operator (fun s => Finsupp.single s 1) (fun k => (a k, x)) (fun k => (a k, y)) := by
  have hS : ∑ S ∈ (range (p + 1)).powersetCard p, EZ.sgn p S •
        Finsupp.single (cell (p + 1) a ![x, y] (EZ.lv S) (fun x => x - EZ.lv S x)) (1 : ℤ) =
      ∑ i ∈ range (p + 1), EZ.sgn p ((range (p + 1)).erase i) •
        Finsupp.single (cell (p + 1) a ![x, y] (EZ.lv ((range (p + 1)).erase i))
          (fun x => x - EZ.lv ((range (p + 1)).erase i) x)) (1 : ℤ) := by
    symm
    refine sum_bij (fun i _ => (range (p + 1)).erase i) (fun i hi => ?_) (fun i hi j hj h => ?_)
      (fun S hS => ?_) fun _ _ => rfl
    · exact mem_powersetCard.2 ⟨erase_subset _ _, by rw [card_erase_of_mem hi, card_range]; rfl⟩
    · by_contra hij
      exact notMem_erase i (range (p + 1)) (h ▸ mem_erase.2 ⟨hij, hi⟩)
    · obtain ⟨h1, h2⟩ := mem_powersetCard.1 hS
      obtain ⟨i, hi⟩ : (range (p + 1) \ S).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset h1, card_range, h2]
        omega
      obtain ⟨hi1, hi2⟩ := mem_sdiff.1 hi
      refine ⟨i, hi1, (eq_of_subset_of_card_le (fun j hj => mem_erase.2 ⟨?_, h1 hj⟩) ?_).symm⟩
      · rintro rfl
        exact hi2 hj
      · rw [card_erase_of_mem hi1, card_range, h2]
        rfl
  rw [← cross_rfl, cross_eq_sum, hS, Prism.operator, smul_sum, sum_range]
  refine sum_congr rfl fun i _ => ?_
  have e1 : EZ.sgn p ((range (p + 1)).erase i) = (-1 : ℤ) ^ p * (-1) ^ (i : ℕ) := by
    have h1 := add_sum_erase (range (p + 1)) (fun m => m) (mem_range.2 i.2)
    rw [sum_range_succ] at h1
    rw [EZ.sgn, ← pow_add]
    have := i.2
    exact EZ.negpow (by omega)
  have e2 : ∀ t ≤ p + 1, EZ.lv ((range (p + 1)).erase i) t = if t ≤ i then t else t - 1 := by
    intro t ht
    have h1 : ((range (p + 1)).erase i).filter (· < t) = (range t).erase i := by
      ext x
      simp only [mem_filter, mem_erase, mem_range]
      omega
    rw [EZ.lv, h1, card_erase_eq_ite, card_range]
    simp only [mem_range]
    split_ifs <;> omega
  rw [smul_smul, e1]
  congr 2
  funext t
  have h1 := e2 t (Nat.lt_succ_iff.1 t.2)
  have h2 := t.2
  have h3 := i.2
  have h4 : ((i.predAbove t : Fin (p + 1)) : ℕ) = if (t : ℕ) ≤ i then (t : ℕ) else t - 1 := by
    rw [Fin.predAbove]
    split_ifs with h5 h6 h6
    · exact absurd (Fin.lt_def.1 h5) (by simpa using h6)
    · rfl
    · rfl
    · exact absurd (Fin.lt_def.2 (by simpa using h6)) h5
  have h5 : a ⟨min (if (t : ℕ) ≤ i then (t : ℕ) else t - 1) p, by omega⟩ = a (i.predAbove t) :=
    congrArg a (Fin.ext (by
      rw [h4]
      change min _ p = _
      split_ifs <;> omega))
  unfold cell Prism.vertices
  simp only [h1, h5]
  by_cases ht : t ≤ i.castSucc
  · rw [if_pos ht]
    have h6 : (t : ℕ) ≤ i := ht
    simp [h6]
  · rw [if_neg ht]
    have h6 : ¬(t : ℕ) ≤ i := ht
    have h7 : (t : ℕ) - (t - 1) = 1 := by omega
    simp [h6, h7]

/-- **The Leibniz rule** `∂(a × b) = ∂a × b ± a × ∂b`, with the sign `(-1)^(p+1)` for a simplex `a`
of dimension `p + 1`. -/
theorem boundary_crossProduct {n : ℕ} (h : p + 1 + (q + 1) = n + 1) (a : Fin (p + 2) → V)
    (b : Fin (q + 2) → W) :
    boundary n (cross h a b) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
          cross (show p + (q + 1) = n by omega) (a ∘ i.succAbove) b +
        (-1 : ℤ) ^ (p + 1) • ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) •
          cross (show p + 1 + q = n by omega) a (b ∘ j.succAbove) :=
  boundary_cross h a b

end Products

end Published2.ShuffleTests

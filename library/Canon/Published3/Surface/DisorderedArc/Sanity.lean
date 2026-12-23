import Canon.Lemmas.Links3.Surface.BoundaryAut
import Canon.Published3.Surface.DisorderedArc
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic

/-!
# Tests of the disordered arcs

The boundary of the surface runs along both sides of the bands in the order that says that every two
bands cross, and the loops generate the fundamental group.
-/

namespace Published3.DisorderedArcSanity

open commutatorElement
open FreeGroup (of)

variable {g : ℕ}

/-- The product of the `f k` with `k ≥ m`. -/
def prodFrom {G : Type*} [Group G] (f : Fin g → G) (m : ℕ) : G :=
  (((List.finRange g).drop m).map f).prod

theorem prodFrom_eq {G : Type*} [Group G] (f : Fin g → G) (j : Fin g) :
    prodFrom f j = f j * prodFrom f (j + 1) := by
  rw [prodFrom, List.drop_eq_getElem_cons (by simp), List.map_cons, List.prod_cons,
    List.getElem_finRange]
  rfl

theorem prodFrom_self {G : Type*} [Group G] (f : Fin g → G) : prodFrom f g = 1 := by
  rw [prodFrom, List.drop_eq_nil_of_le (by simp), List.map_nil, List.prod_nil]

/-- The product of the `a_k b_k a_k⁻¹` with `k ≥ m`. -/
def tail (g m : ℕ) : FreeGroup (Fin g × Fin 2) :=
  prodFrom (fun k => of (k, 0) * of (k, 1) * (of (k, 0))⁻¹) m

theorem disorderedArc_apply (j : Fin g) (e : Fin 2) :
    disorderedArc g (finProdFinEquiv (j, e)) =
      of (j, 0) * (if e = 0 then of (j, 1) else 1) * tail g (j + 1) := by
  have h := finProdFinEquiv.symm_apply_apply (j, e)
  have h1 : (finProdFinEquiv (j, e)).divNat = j := congrArg Prod.fst h
  have h2 : (finProdFinEquiv (j, e)).modNat = e := congrArg Prod.snd h
  rw [disorderedArc, h1, h2, tail, prodFrom]

/-- The boundary word in the loops: every two bands cross. -/
theorem boundary (g : ℕ) :
    (List.ofFn fun i => disorderedArc g i ^ ((-1 : ℤ) ^ (i : ℕ))).prod *
        (List.ofFn fun i => disorderedArc g i ^ (-(-1 : ℤ) ^ (i : ℕ))).prod =
      FreeGroup.mk (FlatConnection.surfaceWord g) := by
  have h (ε : ℤ) : (List.ofFn fun i => disorderedArc g i ^ (ε * (-1 : ℤ) ^ (i : ℕ))).prod =
      prodFrom (fun j => disorderedArc g (finProdFinEquiv (j, 0)) ^ ε *
        disorderedArc g (finProdFinEquiv (j, 1)) ^ (-ε)) 0 := by
    rw [List.ofFn_mul, List.prod_flatten, List.map_ofFn, List.ofFn_eq_map]
    refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
    have h0 : finProdFinEquiv (j, 0) = (⟨j * 2, by omega⟩ : Fin (g * 2)) :=
      Fin.ext (by simp [mul_comm])
    have h1 : finProdFinEquiv (j, 1) = (⟨j * 2 + 1, by omega⟩ : Fin (g * 2)) :=
      Fin.ext (by simp [mul_comm, add_comm])
    simp [h0, h1, pow_add, pow_mul', List.ofFn_succ]
  have key (m) : ∀ n, n + m = g → tail g n * prodFrom (fun j : Fin g =>
      disorderedArc g (finProdFinEquiv (j, 0)) ^ (-1 : ℤ) *
        disorderedArc g (finProdFinEquiv (j, 1)) ^ (- -1 : ℤ)) n =
      prodFrom (fun j => ⁅of (j, (0 : Fin 2)), of (j, 1)⁆) n := by
    induction m with
    | zero =>
      rintro n rfl
      rw [tail, Nat.add_zero, prodFrom_self, prodFrom_self, prodFrom_self, one_mul]
    | succ m ih =>
      intro n hn
      lift n to Fin g using by omega
      rw [tail, prodFrom_eq, prodFrom_eq, prodFrom_eq, ← ih (n + 1) (by omega),
        disorderedArc_apply, disorderedArc_apply, commutatorElement_def, tail]
      simp [mul_assoc]
  have h1 := h 1
  have h2 := h (-1)
  simp only [one_mul, neg_one_mul] at h1 h2
  rw [h1, h2, mk_surfaceWord, List.ofFn_eq_map]
  refine Eq.trans ?_ (key g 0 (zero_add g))
  congr 1
  refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
  rw [disorderedArc_apply, disorderedArc_apply]
  simp

/-- The loops generate the fundamental group. -/
theorem closure_range (g : ℕ) : Subgroup.closure (Set.range (disorderedArc g)) = ⊤ := by
  have hc (i) : disorderedArc g i ∈ Subgroup.closure (Set.range (disorderedArc g)) :=
    Subgroup.subset_closure ⟨i, rfl⟩
  have h (m : ℕ) : ∀ n, n + m = g → tail g n ∈ Subgroup.closure (Set.range (disorderedArc g)) := by
    induction m with
    | zero =>
      rintro n rfl
      rw [tail, Nat.add_zero, prodFrom_self]
      exact one_mem _
    | succ m ih =>
      intro n hn
      lift n to Fin g using by omega
      have h1 := mul_mem (mul_mem (hc (finProdFinEquiv (n, 0)))
        (inv_mem (hc (finProdFinEquiv (n, 1))))) (ih (n + 1) (by omega))
      rw [disorderedArc_apply, disorderedArc_apply] at h1
      rw [tail, prodFrom_eq]
      simpa [tail, mul_assoc] using h1
  have ha (j : Fin g) : of (j, 0) ∈ Subgroup.closure (Set.range (disorderedArc g)) := by
    have h1 := mul_mem (hc (finProdFinEquiv (j, 1))) (inv_mem (h (g - (j + 1)) (j + 1) (by omega)))
    rwa [disorderedArc_apply, mul_inv_cancel_right, if_neg one_ne_zero, mul_one] at h1
  rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨⟨j, e⟩, rfl⟩
  fin_cases e
  · exact ha j
  · have h1 := mul_mem (inv_mem (ha j)) (mul_mem (hc (finProdFinEquiv (j, 0)))
      (inv_mem (h (g - (j + 1)) (j + 1) (by omega))))
    rw [disorderedArc_apply, mul_inv_cancel_right, if_pos rfl, inv_mul_cancel_left] at h1
    exact h1

/-- In genus one the loops are `a b` and `a`. -/
theorem genus_one : disorderedArc 1 0 = of (0, 0) * of (0, 1) ∧ disorderedArc 1 1 = of (0, 0) := by
  decide

/-- In genus two the loops are `a b c d c⁻¹`, `a c d c⁻¹`, `c d` and `c`. -/
theorem genus_two : List.ofFn (disorderedArc 2) =
    [of (0, 0) * of (0, 1) * of (1, 0) * of (1, 1) * (of (1, 0))⁻¹,
      of (0, 0) * of (1, 0) * of (1, 1) * (of (1, 0))⁻¹,
      of (1, 0) * of (1, 1), of (1, 0)] := by
  decide

end Published3.DisorderedArcSanity

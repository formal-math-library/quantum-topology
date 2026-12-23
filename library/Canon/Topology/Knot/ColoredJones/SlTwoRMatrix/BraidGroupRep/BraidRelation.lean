import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep.YBSum

noncomputable section

namespace GeneratorCollapse

open QuantumSlTwo

abbrev lft {m : ℕ} (i : Fin (m - 1)) : Fin m := ⟨i, by have := i.isLt; omega⟩

abbrev rgt {m : ℕ} (i : Fin (m - 1)) : Fin m := ⟨i + 1, by have := i.isLt; omega⟩

theorem lft_ne_rgt {m : ℕ} (i : Fin (m - 1)) : lft i ≠ rgt i := by
  rw [Ne, Fin.mk.injEq]
  omega

theorem sum_mul_coord_aux {m : ℕ} (c : Fin m → ℕ) (l r : Fin m) (hlr : l ≠ r) (ε : Bool)
    (F : (Fin m → ℕ) → RatFunc ℚ) (a : Fin m → ℕ) :
    ∑ x : (∀ j, Fin ((c ∘ Equiv.swap l r) j)),
        F (fun j => x j) *
          (if (∀ j, a j < c j) ∧ (∀ j, (x j : ℕ) < (c ∘ Equiv.swap l r) j) then
            (if ∀ j, j ≠ l → j ≠ r → (x j : ℕ) = a j then
              braidingCoeff ε (c l) (c r) (a l) (a r) (x l) (x r)
            else 0) else 0) =
      if ∀ j, a j < c j then
        ∑ p ∈ Finset.range (c r), ∑ q ∈ Finset.range (c l),
          F (Function.update (Function.update a l p) r q) *
            braidingCoeff ε (c l) (c r) (a l) (a r) p q
      else 0 := by
  have hsl : Equiv.swap l r l = r := Equiv.swap_apply_left l r
  have hsr : Equiv.swap l r r = l := Equiv.swap_apply_right l r
  have hsj : ∀ j, j ≠ l → j ≠ r → Equiv.swap l r j = j :=
    fun j h1 h2 => Equiv.swap_apply_of_ne_of_ne h1 h2
  by_cases ha : ∀ j, a j < c j
  swap
  · rw [if_neg ha]
    exact Finset.sum_eq_zero fun x _ => by simp only [ha, false_and, if_false, mul_zero]
  rw [if_pos ha]
  let e : Fin (c r) × Fin (c l) → ∀ j, Fin ((c ∘ Equiv.swap l r) j) := fun p j =>
    ⟨Function.update (Function.update a l p.1) r p.2 j, by
      by_cases h2 : j = r
      · subst h2
        rw [Function.update_self, Function.comp_apply, hsr]
        exact p.2.isLt
      · rw [Function.update_of_ne h2]
        by_cases h1 : j = l
        · subst h1
          rw [Function.update_self, Function.comp_apply, hsl]
          exact p.1.isLt
        · rw [Function.update_of_ne h1, Function.comp_apply, hsj j h1 h2]
          exact ha j⟩
  have hev : ∀ p, (fun j => ((e p j : ℕ))) = Function.update (Function.update a l p.1) r p.2 :=
    fun p => rfl
  have he : Function.Injective e := by
    intro p q hpq
    have h1 := congrArg Fin.val (congrFun hpq l)
    have h2 := congrArg Fin.val (congrFun hpq r)
    simp only [e, Function.update_self, Function.update_of_ne hlr] at h1 h2
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hx2 : ∀ p j, j ≠ l → j ≠ r → (e p j : ℕ) = a j := by
    intro p j h1 h2
    simp only [e, Function.update_of_ne h1, Function.update_of_ne h2]
  have hxl : ∀ p : Fin (c r) × Fin (c l), (e p l : ℕ) = p.1 := by
    intro p
    simp only [e, Function.update_self, Function.update_of_ne hlr]
  have hxr : ∀ p : Fin (c r) × Fin (c l), (e p r : ℕ) = p.2 := by
    intro p
    simp only [e, Function.update_self]
  refine (Fintype.sum_of_injective e he _ _ ?_ fun _ => rfl).symm.trans ?_
  · intro x hx
    have hna : ¬ ∀ j, j ≠ l → j ≠ r → (x j : ℕ) = a j := by
      intro hxa
      apply hx
      refine ⟨(⟨x l, (x l).isLt.trans_eq (by rw [Function.comp_apply, hsl])⟩,
        ⟨x r, (x r).isLt.trans_eq (by rw [Function.comp_apply, hsr])⟩), ?_⟩
      funext j
      apply Fin.ext
      by_cases h1 : j = l
      · subst h1
        exact hxl _
      · by_cases h2 : j = r
        · subst h2
          exact hxr _
        · exact (hx2 _ j h1 h2).trans (hxa j h1 h2).symm
    simp only [hna, if_false, ite_self, mul_zero]
  · rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hx1 : ∀ j, (e (p, q) j : ℕ) < (c ∘ Equiv.swap l r) j := fun j => (e (p, q) j).isLt
    have hA : (∀ j, a j < c j) ∧ ∀ j, (e (p, q) j : ℕ) < (c ∘ Equiv.swap l r) j := ⟨ha, hx1⟩
    have hA' : ∀ j, j ≠ l → j ≠ r → (e (p, q) j : ℕ) = a j := hx2 (p, q)
    rw [if_pos hA, if_pos hA', hxl, hxr, hev]

theorem sum_mul_coord_gen {m : ℕ} (c : Fin m → ℕ) (i : Fin (m - 1)) (ε : Bool)
    (F : (Fin m → ℕ) → RatFunc ℚ) (a : Fin m → ℕ) :
    ∑ x : (∀ j, Fin ((c ∘ strandSwap i) j)),
        F (fun j => x j) * matrixCoord (RatFunc ℚ) (braidGenerator c i ε) a (fun j => x j) =
      if ∀ j, a j < c j then
        ∑ p ∈ Finset.range (c (rgt i)), ∑ q ∈ Finset.range (c (lft i)),
          F (Function.update (Function.update a (lft i) p) (rgt i) q) *
            braidingCoeff ε (c (lft i)) (c (rgt i)) (a (lft i)) (a (rgt i)) p q
      else 0 := by
  simp only [BraidWordCoordinates.matrixCoord_braidGenerator]
  exact sum_mul_coord_aux c (lft i) (rgt i) (lft_ne_rgt i) ε F a

end GeneratorCollapse


noncomputable section

namespace GeneratorCollapse

open QuantumSlTwo

theorem matrixCoord_comp_gen {m : ℕ} {c' : Fin m → ℕ} (c : Fin m → ℕ) (i : Fin (m - 1))
    (ε : Bool)
    (B : TensorRep (RatFunc ℚ) (c ∘ strandSwap i) →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) c')
    (a b : Fin m → ℕ) :
    matrixCoord (RatFunc ℚ) (B ∘ₗ braidGenerator c i ε) a b =
      if ∀ j, a j < c j then
        ∑ p ∈ Finset.range (c (rgt i)), ∑ q ∈ Finset.range (c (lft i)),
          matrixCoord (RatFunc ℚ) B (Function.update (Function.update a (lft i) p) (rgt i) q) b *
            braidingCoeff ε (c (lft i)) (c (rgt i)) (a (lft i)) (a (rgt i)) p q
      else 0 := by
  rw [BraidWordCoordinates.matrixCoord_comp]
  exact sum_mul_coord_gen c i ε (fun y => matrixCoord (RatFunc ℚ) B y b) a

end GeneratorCollapse


noncomputable section

namespace BraidRelation

open QuantumSlTwo SlTwoYangBaxter

def WindowCond {m : ℕ} (c : Fin m → ℕ) (l r t : Fin m) (a b : Fin m → ℕ) : Prop :=
  (∀ k, a k < c k) ∧ (b l < c t ∧ b r < c r ∧ b t < c l) ∧
    ∀ k, k ≠ l → k ≠ r → k ≠ t → b k = a k

theorem left_abstract {m : ℕ} (c : Fin m → ℕ) (l r t : Fin m) (hlr : l ≠ r) (hrt : r ≠ t)
    (hlt : l ≠ t) (a b : Fin m → ℕ) (C : Prop) [Decidable C] (T : (Fin m → ℕ) → RatFunc ℚ)
    (hT : (∀ k, a k < c k) → ∀ p q p' q', p < c r → q < c l → p' < c t → q' < c l →
      T (Function.update (Function.update (Function.update (Function.update a l p) r q) r p')
        t q') = if C ∧ b t = q' then braidingCoeff true (c r) (c t) p p' (b l) (b r) else 0)
    (hC : C → b t < c l) (hCa : C → ∀ k, a k < c k) :
    (if ∀ k, a k < c k then
      ∑ p ∈ Finset.range (c r), ∑ q ∈ Finset.range (c l),
        (if ∀ k, Function.update (Function.update a l p) r q k < (c ∘ Equiv.swap l r) k then
          ∑ p' ∈ Finset.range ((c ∘ Equiv.swap l r) t),
            ∑ q' ∈ Finset.range ((c ∘ Equiv.swap l r) r),
              T (Function.update (Function.update (Function.update (Function.update a l p) r q)
                  r p') t q') *
                braidingCoeff true ((c ∘ Equiv.swap l r) r) ((c ∘ Equiv.swap l r) t)
                  (Function.update (Function.update a l p) r q r)
                  (Function.update (Function.update a l p) r q t) p' q'
        else 0) * braidingCoeff true (c l) (c r) (a l) (a r) p q
    else 0) = if C then ybLeft (c l) (c r) (c t) (a l) (a r) (a t) (b l) (b r) (b t) else 0 := by
  by_cases ha : ∀ k, a k < c k
  swap
  · rw [if_neg ha, if_neg fun h => ha (hCa h)]
  rw [if_pos ha]
  have hc1t : (c ∘ Equiv.swap l r) t = c t := by
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hlt.symm hrt.symm]
  have hc1r : (c ∘ Equiv.swap l r) r = c l := by
    rw [Function.comp_apply, Equiv.swap_apply_right]
  have hA1 : ∀ p q, p < c r → q < c l →
      ∀ k, Function.update (Function.update a l p) r q k < (c ∘ Equiv.swap l r) k := by
    intro p q hp hq k
    by_cases h2 : k = r
    · subst h2
      rw [Function.update_self, hc1r]
      exact hq
    · rw [Function.update_of_ne h2]
      by_cases h1 : k = l
      · subst h1
        rw [Function.update_self, Function.comp_apply, Equiv.swap_apply_left]
        exact hp
      · rw [Function.update_of_ne h1, Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact ha k
  have ha1r : ∀ p q, Function.update (Function.update a l p) r q r = q :=
    fun p q => Function.update_self _ _ _
  have ha1t : ∀ p q, Function.update (Function.update a l p) r q t = a t := by
    intro p q
    rw [Function.update_of_ne hrt.symm, Function.update_of_ne hlt.symm]
  trans ∑ p ∈ Finset.range (c r), ∑ q ∈ Finset.range (c l),
      (∑ p' ∈ Finset.range (c t), ∑ q' ∈ Finset.range (c l),
        (if C ∧ b t = q' then braidingCoeff true (c r) (c t) p p' (b l) (b r) else 0) *
          braidingCoeff true (c l) (c t) q (a t) p' q') *
        braidingCoeff true (c l) (c r) (a l) (a r) p q
  · refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_range] at hp hq
    rw [if_pos (hA1 p q hp hq), hc1t, hc1r, ha1r, ha1t]
    congr 1
    refine Finset.sum_congr rfl fun p' hp' => Finset.sum_congr rfl fun q' hq' => ?_
    rw [Finset.mem_range] at hp' hq'
    rw [hT ha p q p' q' hp hq hp' hq']
  · by_cases hCc : C
    · rw [if_pos hCc, ybLeft]
      simp only [hCc, true_and, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_range,
        if_pos (hC hCc)]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p' _ => ?_
      ring
    · rw [if_neg hCc]
      simp only [hCc, false_and, if_false, zero_mul, Finset.sum_const_zero]

end BraidRelation


noncomputable section

namespace BraidRelation

open QuantumSlTwo SlTwoYangBaxter

theorem right_abstract {m : ℕ} (c : Fin m → ℕ) (l r t : Fin m) (hlr : l ≠ r) (hrt : r ≠ t)
    (hlt : l ≠ t) (a b : Fin m → ℕ) (C : Prop) [Decidable C] (T : (Fin m → ℕ) → RatFunc ℚ)
    (hT : (∀ k, a k < c k) → ∀ p q p' q', p < c t → q < c r → p' < c t → q' < c l →
      T (Function.update (Function.update (Function.update (Function.update a r p) t q) l p')
        r q') = if C ∧ b l = p' then braidingCoeff true (c l) (c r) q' q (b r) (b t) else 0)
    (hC : C → b l < c t) (hCa : C → ∀ k, a k < c k) :
    (if ∀ k, a k < c k then
      ∑ p ∈ Finset.range (c t), ∑ q ∈ Finset.range (c r),
        (if ∀ k, Function.update (Function.update a r p) t q k < (c ∘ Equiv.swap r t) k then
          ∑ p' ∈ Finset.range ((c ∘ Equiv.swap r t) r),
            ∑ q' ∈ Finset.range ((c ∘ Equiv.swap r t) l),
              T (Function.update (Function.update (Function.update (Function.update a r p) t q)
                  l p') r q') *
                braidingCoeff true ((c ∘ Equiv.swap r t) l) ((c ∘ Equiv.swap r t) r)
                  (Function.update (Function.update a r p) t q l)
                  (Function.update (Function.update a r p) t q r) p' q'
        else 0) * braidingCoeff true (c r) (c t) (a r) (a t) p q
    else 0) = if C then ybRight (c l) (c r) (c t) (a l) (a r) (a t) (b l) (b r) (b t) else 0 := by
  by_cases ha : ∀ k, a k < c k
  swap
  · rw [if_neg ha, if_neg fun h => ha (hCa h)]
  rw [if_pos ha]
  have hc1l : (c ∘ Equiv.swap r t) l = c l := by
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hlr hlt]
  have hc1r : (c ∘ Equiv.swap r t) r = c t := by
    rw [Function.comp_apply, Equiv.swap_apply_left]
  have hA1 : ∀ p q, p < c t → q < c r →
      ∀ k, Function.update (Function.update a r p) t q k < (c ∘ Equiv.swap r t) k := by
    intro p q hp hq k
    by_cases h2 : k = t
    · subst h2
      rw [Function.update_self, Function.comp_apply, Equiv.swap_apply_right]
      exact hq
    · rw [Function.update_of_ne h2]
      by_cases h1 : k = r
      · subst h1
        rw [Function.update_self, hc1r]
        exact hp
      · rw [Function.update_of_ne h1, Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact ha k
  have ha1l : ∀ p q, Function.update (Function.update a r p) t q l = a l := by
    intro p q
    rw [Function.update_of_ne hlt, Function.update_of_ne hlr]
  have ha1r : ∀ p q, Function.update (Function.update a r p) t q r = p := by
    intro p q
    rw [Function.update_of_ne hrt, Function.update_self]
  trans ∑ p ∈ Finset.range (c t), ∑ q ∈ Finset.range (c r),
      (∑ p' ∈ Finset.range (c t), ∑ q' ∈ Finset.range (c l),
        (if C ∧ b l = p' then braidingCoeff true (c l) (c r) q' q (b r) (b t) else 0) *
          braidingCoeff true (c l) (c t) (a l) p p' q') *
        braidingCoeff true (c r) (c t) (a r) (a t) p q
  · refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_range] at hp hq
    rw [if_pos (hA1 p q hp hq), hc1l, hc1r, ha1l, ha1r]
    congr 1
    refine Finset.sum_congr rfl fun p' hp' => Finset.sum_congr rfl fun q' hq' => ?_
    rw [Finset.mem_range] at hp' hq'
    rw [hT ha p q p' q' hp hq hp' hq']
  · by_cases hCc : C
    · rw [if_pos hCc, ybRight]
      simp only [hCc, true_and, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq, Finset.mem_range, if_pos (hC hCc)]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q' _ => ?_
      ring
    · rw [if_neg hCc]
      simp only [hCc, false_and, if_false, zero_mul, Finset.sum_const_zero]

end BraidRelation

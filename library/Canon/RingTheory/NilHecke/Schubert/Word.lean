import Canon.RingTheory.NilHecke.Schubert.Calculus

noncomputable section

open Equiv MvPolynomial

namespace MvPolynomial.Schubert

variable (R : Type*) [CommRing R] [IsDomain R] (n : ℕ)

/-- A defining relation of the nilCoxeter algebra holds for the `∂ᵢ`. -/
theorem lift_rel {x y : FreeAlgebra R (Fin n)} (h : NilCoxeterAlgebra.Rel R n x y) :
    FreeAlgebra.lift R (divDiff R) x = FreeAlgebra.lift R (divDiff R) y := by
  have e := congrArg (nilCoxeterAction R) (RingQuot.mkAlgHom_rel R h)
  rwa [nilCoxeterAction, RingQuot.liftAlgHom_mkAlgHom_apply,
    RingQuot.liftAlgHom_mkAlgHom_apply] at e

/-- `∂ᵢ ∂ᵢ = 0`. -/
theorem divDiff_sq (i : Fin n) : divDiff R i * divDiff R i = 0 := by
  have h := lift_rel R n (NilCoxeterAlgebra.Rel.sq (R := R) i)
  simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply] at h
  exact h

/-- `∂ᵢ ∂ⱼ = ∂ⱼ ∂ᵢ` for `i + 1 < j`. -/
theorem divDiff_comm (i j : Fin n) (hij : (i : ℕ) + 1 < j) :
    divDiff R i * divDiff R j = divDiff R j * divDiff R i := by
  have h := lift_rel R n (NilCoxeterAlgebra.Rel.comm (R := R) i j hij)
  simp only [map_mul, FreeAlgebra.lift_ι_apply] at h
  exact h

/-- `∂ᵢ ∂ⱼ ∂ᵢ = ∂ⱼ ∂ᵢ ∂ⱼ` for `j = i + 1`. -/
theorem divDiff_braid (i j : Fin n) (hij : (j : ℕ) = i + 1) :
    divDiff R i * divDiff R j * divDiff R i = divDiff R j * divDiff R i * divDiff R j := by
  have h := lift_rel R n (NilCoxeterAlgebra.Rel.braid (R := R) i j hij)
  simp only [map_mul, FreeAlgebra.lift_ι_apply] at h
  exact h

/-- `sᵢ sᵢ = 1`. -/
theorem gen_sq (i : Fin n) : Perm.coxeterGen n i * Perm.coxeterGen n i = 1 :=
  swap_mul_self _ _

/-- `sᵢ sⱼ = sⱼ sᵢ` for `i + 1 < j`. -/
theorem gen_comm (i j : Fin n) (hij : (i : ℕ) + 1 < j) :
    Perm.coxeterGen n i * Perm.coxeterGen n j = Perm.coxeterGen n j * Perm.coxeterGen n i := by
  have h₁ : j.castSucc ≠ i.castSucc :=
    Fin.ne_of_val_ne (by rw [Fin.val_castSucc, Fin.val_castSucc]; omega)
  have h₂ : j.castSucc ≠ i.succ :=
    Fin.ne_of_val_ne (by rw [Fin.val_castSucc, Fin.val_succ]; omega)
  have h₃ : j.succ ≠ i.castSucc :=
    Fin.ne_of_val_ne (by rw [Fin.val_succ, Fin.val_castSucc]; omega)
  have h₄ : j.succ ≠ i.succ :=
    Fin.ne_of_val_ne (by rw [Fin.val_succ, Fin.val_succ]; omega)
  rw [Perm.coxeterGen, Perm.coxeterGen,
    mul_swap_eq_swap_mul (swap i.castSucc i.succ) j.castSucc j.succ,
    swap_apply_of_ne_of_ne h₁ h₂, swap_apply_of_ne_of_ne h₃ h₄]

/-- `sᵢ sⱼ sᵢ = sⱼ sᵢ sⱼ` for `j = i + 1`. -/
theorem gen_braid (i j : Fin n) (hij : (j : ℕ) = i + 1) :
    Perm.coxeterGen n i * Perm.coxeterGen n j * Perm.coxeterGen n i =
      Perm.coxeterGen n j * Perm.coxeterGen n i * Perm.coxeterGen n j := by
  have hjc : j.castSucc = i.succ := Fin.ext (by rw [Fin.val_castSucc, Fin.val_succ, hij])
  have hab : i.castSucc ≠ i.succ := Fin.ne_of_val_ne (by rw [Fin.val_castSucc, Fin.val_succ]; omega)
  have hac : i.castSucc ≠ j.succ := Fin.ne_of_val_ne (by rw [Fin.val_castSucc, Fin.val_succ]; omega)
  have hbc : i.succ ≠ j.succ := Fin.ne_of_val_ne (by rw [Fin.val_succ, Fin.val_succ]; omega)
  rw [Perm.coxeterGen, Perm.coxeterGen, hjc,
    mul_swap_eq_swap_mul (swap i.castSucc i.succ) i.succ j.succ, swap_apply_right,
    swap_apply_of_ne_of_ne hac.symm hbc.symm, mul_assoc, swap_mul_self, mul_one,
    mul_swap_eq_swap_mul (swap i.succ j.succ) i.castSucc i.succ, swap_apply_left,
    swap_apply_of_ne_of_ne hab hac, mul_assoc, swap_mul_self, mul_one]

/-- `sᵢ · (s_i s_{a₁} ⋯) = s_{a₁} ⋯`. -/
theorem gen_mul_prod_cons (i : Fin n) (a : List (Fin n)) :
    Perm.coxeterGen n i * ((i :: a).map (Perm.coxeterGen n)).prod =
      (a.map (Perm.coxeterGen n)).prod := by
  rw [List.map_cons, List.prod_cons, ← mul_assoc, gen_sq, one_mul]

/-- If `i :: a` is a reduced word, `sᵢ` is a left descent of its product. -/
theorem desc_of_cons (hG : HGenMul n) (i : Fin n) (a : List (Fin n))
    (h : Perm.coxeterLength n ((i :: a).map (Perm.coxeterGen n)).prod = (i :: a).length) :
    Perm.coxeterLength n (Perm.coxeterGen n i * ((i :: a).map (Perm.coxeterGen n)).prod) + 1 =
      Perm.coxeterLength n ((i :: a).map (Perm.coxeterGen n)).prod := by
  have hle := coxeterLength_le n a
  have hc := hG i ((i :: a).map (Perm.coxeterGen n)).prod
  rw [gen_mul_prod_cons] at hc
  rw [gen_mul_prod_cons]
  rw [List.length_cons] at h
  omega

/-- Any two reduced words of one permutation, of a common length `k < m`, have the same
`∂`-product. -/
def SameBelow (m : ℕ) : Prop := ∀ k < m, ∀ a b : List (Fin n), a.length = k → b.length = k →
  Perm.coxeterLength n (a.map (Perm.coxeterGen n)).prod = k →
  (a.map (Perm.coxeterGen n)).prod = (b.map (Perm.coxeterGen n)).prod →
  (a.map (divDiff R)).prod = (b.map (divDiff R)).prod

/-- Far descents `i + 1 < j` of `w`: reduced words `a` of `sᵢ w` and `b` of `sⱼ w` give
`∂ᵢ ∂_a = ∂ⱼ ∂_b`, through a reduced word of `sᵢ sⱼ w`. -/
theorem meet_far (h2 : HDesc2 n) (m : ℕ) (ih : SameBelow R n m) (i j : Fin n)
    (hij : (i : ℕ) + 1 < j) (w : Perm (Fin (n + 1))) (hw : Perm.coxeterLength n w = m)
    (hi : Perm.coxeterLength n (Perm.coxeterGen n i * w) + 1 = Perm.coxeterLength n w)
    (hj : Perm.coxeterLength n (Perm.coxeterGen n j * w) + 1 = Perm.coxeterLength n w)
    (a b : List (Fin n)) (ha : a.length + 1 = m) (hb : b.length + 1 = m)
    (hpa : (a.map (Perm.coxeterGen n)).prod = Perm.coxeterGen n i * w)
    (hpb : (b.map (Perm.coxeterGen n)).prod = Perm.coxeterGen n j * w) :
    divDiff R i * (a.map (divDiff R)).prod = divDiff R j * (b.map (divDiff R)).prod := by
  obtain ⟨c, hcl, hcp⟩ :=
    exists_word_length n (Perm.coxeterGen n i * (Perm.coxeterGen n j * w))
  have hd := h2 i j w hij hi hj
  have e1 : ((j :: c).map (Perm.coxeterGen n)).prod = Perm.coxeterGen n i * w := by
    rw [List.map_cons, List.prod_cons, hcp, ← mul_assoc, ← gen_comm n i j hij, mul_assoc,
      ← mul_assoc (Perm.coxeterGen n j) (Perm.coxeterGen n j) w, gen_sq, one_mul]
  have e2 : ((i :: c).map (Perm.coxeterGen n)).prod = Perm.coxeterGen n j * w := by
    rw [List.map_cons, List.prod_cons, hcp, ← mul_assoc, gen_sq, one_mul]
  have ea := ih a.length (by omega) a (j :: c) rfl (by rw [List.length_cons]; omega)
    (by rw [hpa]; omega) (by rw [hpa, e1])
  have eb := ih b.length (by omega) b (i :: c) rfl (by rw [List.length_cons]; omega)
    (by rw [hpb]; omega) (by rw [hpb, e2])
  rw [ea, eb, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mul_assoc,
    ← mul_assoc, divDiff_comm R n i j hij]

/-- Adjacent descents `j = i + 1` of `w`: reduced words `a` of `sᵢ w` and `b` of `sⱼ w` give
`∂ᵢ ∂_a = ∂ⱼ ∂_b`, through a reduced word of `sᵢ sⱼ sᵢ w`. -/
theorem meet_adj (h3 : HDesc3 n) (m : ℕ) (ih : SameBelow R n m) (i j : Fin n)
    (hij : (j : ℕ) = i + 1) (w : Perm (Fin (n + 1))) (hw : Perm.coxeterLength n w = m)
    (hi : Perm.coxeterLength n (Perm.coxeterGen n i * w) + 1 = Perm.coxeterLength n w)
    (hj : Perm.coxeterLength n (Perm.coxeterGen n j * w) + 1 = Perm.coxeterLength n w)
    (a b : List (Fin n)) (ha : a.length + 1 = m) (hb : b.length + 1 = m)
    (hpa : (a.map (Perm.coxeterGen n)).prod = Perm.coxeterGen n i * w)
    (hpb : (b.map (Perm.coxeterGen n)).prod = Perm.coxeterGen n j * w) :
    divDiff R i * (a.map (divDiff R)).prod = divDiff R j * (b.map (divDiff R)).prod := by
  obtain ⟨c, hcl, hcp⟩ := exists_word_length n
    (Perm.coxeterGen n i * (Perm.coxeterGen n j * (Perm.coxeterGen n i * w)))
  have hd := h3 i j w hij hi hj
  have e1 : ((j :: i :: c).map (Perm.coxeterGen n)).prod = Perm.coxeterGen n i * w := by
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, hcp,
      ← mul_assoc (Perm.coxeterGen n i) (Perm.coxeterGen n i), gen_sq, one_mul,
      ← mul_assoc (Perm.coxeterGen n j) (Perm.coxeterGen n j), gen_sq, one_mul]
  have e2 : ((i :: j :: c).map (Perm.coxeterGen n)).prod = Perm.coxeterGen n j * w := by
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, hcp]
    simp only [← mul_assoc]
    rw [gen_braid n i j hij, mul_assoc (Perm.coxeterGen n j * Perm.coxeterGen n i), gen_sq,
      mul_one, mul_assoc (Perm.coxeterGen n j), gen_sq, mul_one]
  have ea := ih a.length (by omega) a (j :: i :: c) rfl
    (by rw [List.length_cons, List.length_cons]; omega) (by rw [hpa]; omega) (by rw [hpa, e1])
  have eb := ih b.length (by omega) b (i :: j :: c) rfl
    (by rw [List.length_cons, List.length_cons]; omega) (by rw [hpb]; omega) (by rw [hpb, e2])
  rw [ea, eb]
  simp only [List.map_cons, List.prod_cons, ← mul_assoc]
  rw [divDiff_braid R n i j hij]

/-- The step of the induction: from `SameBelow m` to words of length exactly `m`. -/
theorem same_step (hG : HGenMul n) (h2 : HDesc2 n) (h3 : HDesc3 n) (m : ℕ)
    (ih : SameBelow R n m) (a b : List (Fin n)) (ha : a.length = m) (hb : b.length = m)
    (hl : Perm.coxeterLength n (a.map (Perm.coxeterGen n)).prod = m)
    (hp : (a.map (Perm.coxeterGen n)).prod = (b.map (Perm.coxeterGen n)).prod) :
    (a.map (divDiff R)).prod = (b.map (divDiff R)).prod := by
  match a, b, ha, hb with
  | [], [], _, _ => rfl
  | [], _ :: _, ha, hb => rw [List.length_nil] at ha; rw [List.length_cons] at hb; omega
  | _ :: _, [], ha, hb => rw [List.length_nil] at hb; rw [List.length_cons] at ha; omega
  | i :: a, j :: b, ha, hb =>
    rw [List.length_cons] at ha hb
    have hi := desc_of_cons n hG i a (by rw [hl, List.length_cons, ha])
    have hj := desc_of_cons n hG j b (by rw [← hp, hl, List.length_cons, hb])
    rw [← hp] at hj
    have hpa := (gen_mul_prod_cons n i a).symm
    have hpb : (b.map (Perm.coxeterGen n)).prod =
        Perm.coxeterGen n j * ((i :: a).map (Perm.coxeterGen n)).prod := by
      rw [hp, gen_mul_prod_cons]
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    by_cases hij : i = j
    · subst hij
      rw [ih a.length (by omega) a b rfl (by omega) (by rw [← hpa] at hi; omega)
        (by rw [hpa, hpb])]
    · have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      rcases (by omega : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i ∨ (j : ℕ) = i + 1 ∨
          (i : ℕ) = j + 1) with h | h | h | h
      · exact meet_far R n h2 m ih i j h _ hl hi hj a b (by omega) (by omega) hpa hpb
      · exact (meet_far R n h2 m ih j i h _ hl hj hi b a (by omega) (by omega) hpb hpa).symm
      · exact meet_adj R n h3 m ih i j h _ hl hi hj a b (by omega) (by omega) hpa hpb
      · exact (meet_adj R n h3 m ih j i h _ hl hj hi b a (by omega) (by omega) hpb hpa).symm

/-- `SameBelow m` for every `m`. -/
theorem sameBelow (hG : HGenMul n) (h2 : HDesc2 n) (h3 : HDesc3 n) (m : ℕ) :
    SameBelow R n m := by
  induction m with
  | zero => exact fun k hk => absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact ih k hk
    · exact same_step R n hG h2 h3 k ih

/-- Two reduced words of one permutation have the same `∂`-product. -/
theorem prod_eq_of_reduced (hG : HGenMul n) (h2 : HDesc2 n) (h3 : HDesc3 n)
    (a b : List (Fin n)) (hb : b.length = a.length)
    (hl : Perm.coxeterLength n (a.map (Perm.coxeterGen n)).prod = a.length)
    (hp : (a.map (Perm.coxeterGen n)).prod = (b.map (Perm.coxeterGen n)).prod) :
    (a.map (divDiff R)).prod = (b.map (divDiff R)).prod :=
  sameBelow R n hG h2 h3 (a.length + 1) a.length (Nat.lt_succ_self _) a b rfl hb hl hp

/-- A reduced word gives `∂_w` of its product. -/
theorem prod_eq_divDiffOfPerm (hG : HGenMul n) (h2 : HDesc2 n) (h3 : HDesc3 n)
    (l : List (Fin n)) (hl : Perm.coxeterLength n (l.map (Perm.coxeterGen n)).prod = l.length) :
    (l.map (divDiff R)).prod = divDiffOfPerm R (l.map (Perm.coxeterGen n)).prod := by
  rw [divDiffOfPerm]
  exact prod_eq_of_reduced R n hG h2 h3 l _ (by rw [length_reducedWord, hl]) hl
    (hWordSpec n _).2.symm

/-- A word that is not reduced gives `0`. -/
theorem prod_eq_zero (hG : HGenMul n) (h2 : HDesc2 n) (h3 : HDesc3 n) (l : List (Fin n))
    (hl : Perm.coxeterLength n (l.map (Perm.coxeterGen n)).prod ≠ l.length) :
    (l.map (divDiff R)).prod = 0 := by
  induction l with
  | nil => exact absurd (coxeterLength_one n) hl
  | cons i a ih =>
    rw [List.map_cons, List.prod_cons]
    by_cases ha : Perm.coxeterLength n (a.map (Perm.coxeterGen n)).prod = a.length
    · have hg : ((i :: a).map (Perm.coxeterGen n)).prod =
          Perm.coxeterGen n i * (a.map (Perm.coxeterGen n)).prod := by
        rw [List.map_cons, List.prod_cons]
      rw [hg, List.length_cons] at hl
      have hd : Perm.coxeterLength n (Perm.coxeterGen n i * (a.map (Perm.coxeterGen n)).prod)
          + 1 = a.length := by
        rcases hG i (a.map (Perm.coxeterGen n)).prod with h | h <;> omega
      obtain ⟨c, hcl, hcp⟩ :=
        exists_word_length n (Perm.coxeterGen n i * (a.map (Perm.coxeterGen n)).prod)
      have hic : ((i :: c).map (Perm.coxeterGen n)).prod = (a.map (Perm.coxeterGen n)).prod := by
        rw [List.map_cons, List.prod_cons, hcp, ← mul_assoc, gen_sq, one_mul]
      have e := prod_eq_of_reduced R n hG h2 h3 a (i :: c)
        (by rw [List.length_cons]; omega) ha hic.symm
      rw [e, List.map_cons, List.prod_cons, ← mul_assoc, divDiff_sq, zero_mul]
    · rw [ih ha, mul_zero]

/-- Step B1 holds for every `n`: `HWord` from `HWordSpec`, `HGenMul`, `HDesc2`,
`HDesc3`. -/
theorem stepWord : StepWord R n := by
  intro _ hG h2 h3 l
  by_cases hl : Perm.coxeterLength n (l.map (Perm.coxeterGen n)).prod = l.length
  · rw [if_pos hl, prod_eq_divDiffOfPerm R n hG h2 h3 l hl]
  · rw [if_neg hl, prod_eq_zero R n hG h2 h3 l hl]

end MvPolynomial.Schubert

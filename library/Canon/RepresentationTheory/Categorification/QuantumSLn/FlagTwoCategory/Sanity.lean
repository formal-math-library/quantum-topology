import Canon.RepresentationTheory.Categorification.QuantumSLn.FlagTwoCategory
import Canon.Lemmas.ComplementaryLemmas.NStepFlag.CrossingShift
import Mathlib.CategoryTheory.Idempotents.Biproducts
import Mathlib.Algebra.DualNumber

open MvPolynomial CategoryTheory
open scoped TensorProduct

noncomputable section

namespace NStepFlag.Sanity

/-- The object `H_{(0,0,2)}` of `Flag_2` for `sl_2`. -/
abbrev k002 : Flag.Obj 1 2 := ⟨![0, 0, 2], by decide⟩

/-- For `sl_1` (`r = 0`) `Flag_N` has exactly one object, `k = (0, N)`. -/
theorem flagObj_slOne_subsingleton (N : ℕ) : Subsingleton (Flag.Obj 0 N) :=
  ⟨fun a b => Subtype.ext (funext fun u => by
    fin_cases u
    · exact a.2.1.1.trans b.2.1.1.symm
    · exact a.2.2.trans b.2.2.symm)⟩

/-- The hom-categories of `Flag_N` are idempotent complete. -/
theorem flagHom_isIdempotentComplete {r N : ℕ} (k k' : Flag.Obj r N) :
    IsIdempotentComplete (Flag.Hom k k') := inferInstance

/-- The hom-categories of `Flag_N` are additive: they have finite direct sums. -/
theorem flagHom_hasFiniteBiproducts {r N : ℕ} (k k' : Flag.Obj r N) :
    Limits.HasFiniteBiproducts (Flag.Hom k k') := inferInstance

/-- Multiplication by `x(k)_{j,1}` is a 2-morphism `H_k → H_k{-2}`: `x(k)_{j,1}` has degree `2`
(an element of degree `d` of `H_k` has degree `d - 2` in `H_k{-2}`). -/
theorem mulGen_mem_twoMorphisms {r : ℕ} (k : DimSeq r) (j : Fin (r + 1)) :
    (AddMonoidHom.mulLeft (gen k j 1) : (iterated k []).1 →+ (iterated k []).1) ∈
      twoMorphisms k [] [] 0 (-2) := by
  refine ⟨⟨fun a x => mul_left_comm _ _ _, fun b x => mul_left_comm _ _ _⟩, fun e x hx => ?_⟩
  simp only [iteratedDeg, cohomDeg] at hx ⊢
  obtain ⟨p, hp, rfl⟩ := hx
  refine ⟨X (j, 0) * p, ?_, ?_⟩
  · have h := (isWeightedHomogeneous_X (R := ℚ) cohomWeight (j, 0)).mul hp
    rwa [show cohomWeight (j, 0) + (e - 0) = e - -2 by simp only [cohomWeight]; ring] at h
  · simp only [gen, one_ne_zero, ↓reduceIte, Nat.sub_self]
    exact map_mul (Ideal.Quotient.mk _) _ _

/-- `Γ_2` for `sl_2` sends the weight `2` to `H_{(0,2,2)}` (`Gr(2, 2)`, a point). -/
theorem gammaObj_two :
    gammaObj 2 (fun _ : Fin 1 => (2 : ℤ)) = some ⟨![0, 2, 2], by decide⟩ := by
  have hex : ∃ k : Flag.Obj 1 2, weight k.1 = fun _ => 2 := ⟨⟨![0, 2, 2], by decide⟩, by decide⟩
  have uniq : ∀ k : Flag.Obj 1 2, weight k.1 = (fun _ => 2) →
      k = ⟨![0, 2, 2], by decide⟩ := by
    intro k hw
    have h0 : k.1 0 = 0 := k.2.1.1
    have h1 : -(k.1 2 : ℤ) + 2 * k.1 1 - k.1 0 = 2 := congrFun hw 0
    have h2 : k.1 2 = 2 := k.2.2
    apply Subtype.ext
    funext u
    fin_cases u
    · exact h0
    · change k.1 1 = 2; omega
    · exact h2
  rw [gammaObj, dif_pos hex]
  exact congrArg some (uniq _ hex.choose_spec)

/-- `Γ_2` for `sl_2` sends the weight `4` to `0`: the solution `k = (0, 3, 2)` is not monotone. -/
theorem gammaObj_none : gammaObj 2 (fun _ : Fin 1 => (4 : ℤ)) = none := by
  rw [gammaObj, dif_neg]
  rintro ⟨⟨k, ⟨h0, hle⟩, hN⟩, hw⟩
  have h1 : -(k 2 : ℤ) + 2 * k 1 - k 0 = 4 := congrFun hw 0
  have h2 : k 2 = 2 := hN
  have h3 : k 1 ≤ k 2 := hle 1
  have h4 : k 0 = 0 := h0
  omega

/-- The shift of `Γ_2(F E 1_λ)` at `k = (0, 0, 2)`: `E` contributes `1 + k₁ - k₂ = -1` at `k`,
`F` contributes `1 + k₀ - k₁ = 0` at `+1 k = (0, 1, 2)`, so the total is `-1`. -/
theorem wordShift_FE : wordShift (![0, 0, 2] : DimSeq 1) [(-1, 0), (1, 0)] = -1 := by decide

/-- `E_1 1_λ` at `k = (0, 1, 2)` (`k₁ = 1 ≠ 0`) is shifted by `1 + k₁ - k₂ = 0` (Lauda's
`1 - N + k` at `N = 2`, `k = 1`). -/
theorem letterShift_plus_k012 : letterShift (1, 0) (![0, 1, 2] : DimSeq 1) = 0 := by decide

/-- The shift of `Γ_2(F E 1_λ)` at `k = (0, 1, 2)`: `0 + (1 - 2) = -1 = 1 + k₀ - k₂`, the shift of
the counter-clockwise cup's target. -/
theorem wordShift_FE_k012 : wordShift (![0, 1, 2] : DimSeq 1) [(-1, 0), (1, 0)] = -1 := by decide

/-- The shift of `Γ_2(E F 1_λ)` at `k = (0, 1, 2)`: `(1 + 0 - 1) + (1 + 0 - 2) = -1 = 1 + k₀ - k₂`,
the shift of the clockwise cup's target. -/
theorem wordShift_EF_k012 : wordShift (![0, 1, 2] : DimSeq 1) [(1, 0), (-1, 0)] = -1 := by decide

/-- `Γ_2(F E 1_λ)` from `H_{(0,0,2)}` to itself is a nonzero 1-morphism:
`(-1)(+1) (0, 0, 2) = (0, 0, 2)`. -/
theorem gammaOne_FE_nonempty : Nonempty (gammaOne k002 k002 [(-1, 0), (1, 0)] 0).ι := by
  rw [gammaOne, dif_pos (by decide)]
  exact ⟨()⟩

/-- `Γ_2(E F 1_λ)` from `H_{(0,0,2)}` to itself is zero: `(+1)(-1) (0, 0, 2) = ∅`. -/
theorem gammaOne_EF_isEmpty : IsEmpty (gammaOne k002 k002 [(1, 0), (-1, 0)] 0).ι := by
  rw [gammaOne, dif_neg (by decide)]
  exact inferInstanceAs (IsEmpty Empty)

/-- The last letter acts first. For `sl_3` and `N = 1` the 1-morphism `E_1 E_2 1_λ` from
`H_{(0,0,0,1)}` to `H_{(0,1,1,1)}` goes to `H^{+1+2}_k{0}`, and `E_2 E_1 1_λ` goes to zero. -/
theorem gammaOne_EE :
    (∃ h, gammaOne (r := 2) (N := 1) ⟨![0, 0, 0, 1], by decide⟩ ⟨![0, 1, 1, 1], by decide⟩
      [(1, 0), (1, 1)] 0 = ⟨Unit, fun _ => ⟨([(1, 0), (1, 1)], 0), h⟩⟩) ∧
    IsEmpty (gammaOne (r := 2) (N := 1) ⟨![0, 0, 0, 1], by decide⟩ ⟨![0, 1, 1, 1], by decide⟩
      [(1, 1), (1, 0)] 0).ι := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · rw [gammaOne, dif_pos (by decide)]
    rfl
  · rw [gammaOne, dif_neg (by decide)]
    exact inferInstanceAs (IsEmpty Empty)

/-- For `sl_3`, from `k = (0, 0, 1, 2)` to `(0, 1, 2, 2)`: the image of `E_1 E_2 1_λ` is shifted by
`-1` and that of `E_2 E_1 1_λ` by `0`. -/
theorem gammaOne_adjacent :
    (∃ h, gammaOne (r := 2) (N := 2) ⟨![0, 0, 1, 2], by decide⟩ ⟨![0, 1, 2, 2], by decide⟩
      [(1, 0), (1, 1)] 0 = ⟨Unit, fun _ => ⟨([(1, 0), (1, 1)], -1), h⟩⟩) ∧
    ∃ h, gammaOne (r := 2) (N := 2) ⟨![0, 0, 1, 2], by decide⟩ ⟨![0, 1, 2, 2], by decide⟩
      [(1, 1), (1, 0)] 0 = ⟨Unit, fun _ => ⟨([(1, 1), (1, 0)], 0), h⟩⟩ := by
  constructor <;> refine ⟨by decide, ?_⟩ <;> rw [gammaOne, dif_pos (by decide)] <;> rfl

/-- If block `i` of `k` is empty (`k_i = k_{i-1}`) the counter-clockwise cup (`cw = true`, KL III
(6.2), degree `1 + λ_i`) sends `1` to `1 ⊗ 1`. -/
theorem cup_blockSize_zero {r : ℕ} (k : DimSeq r) (i : Fin r) (h : blockSize k i.castSucc = 0) :
    cup k i true 1 = strandDiagram k (cupWord i true) [(0, 1), (0, X (i.castSucc, 0, false))] := by
  simp only [cup, cupElement, cupBlock, cond_true, h, zero_add, Finset.sum_range_one, Nat.sub_zero,
    pow_zero, one_smul, AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_coe, map_one, AddMonoidHom.mulRight_apply, one_mul]

/-- If block `i` of `k` has size `1` the counter-clockwise cup (`cw = true`, KL III (6.2)) sends
`1` to `ξ ⊗ 1 - 1 ⊗ x(k)_{i,1}`. -/
theorem cup_blockSize_one {r : ℕ} (k : DimSeq r) (i : Fin r) (h : blockSize k i.castSucc = 1) :
    cup k i true 1 = strandDiagram k (cupWord i true) [(1, 1), (0, X (i.castSucc, 0, false))] -
      strandDiagram k (cupWord i true) [(0, 1), (0, X (i.castSucc, 1, false))] := by
  simp only [cup, cupElement, cupBlock, cond_true, h, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, one_smul, neg_smul, zero_add,
    AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_coe, map_one, AddMonoidHom.mulRight_apply, one_mul, Nat.reduceAdd]
  abel

/-- The counter-clockwise cap (`cw = true`, KL III (6.4)) has value `1` in its lowest degree:
`capValue` at `α₁ + α₂ = k_{i+1} - k_i - 1` is the dual generator `x̄(k)_{i+1,0} = 1`. -/
theorem capValue_cw_bottom {r : ℕ} (k : DimSeq r) (i : Fin r)
    (h : k i.succ.castSucc < k i.succ.succ) : capValue k i true (blockSize k i.succ - 1) = 1 := by
  have he : capExponent k i true (blockSize k i.succ - 1) = 0 := by
    simp only [capExponent, cond_true, blockSize]
    omega
  have h0 : ∀ j, (blockChern k j).coeff 0 = 1 := fun j => by
    simp only [blockChern, Polynomial.coeff_add, Polynomial.coeff_one_zero,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Nat.right_eq_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_zero,
      Finset.sum_const_zero, add_zero]
  simp only [capValue, he, lt_self_iff_false, ↓reduceIte, Int.toNat_zero, pow_zero, one_smul,
    dualGen, Polynomial.coeff_zero_prod, h0, Finset.prod_const_one, map_one]

/-- On `H_∅ = 0` a cap image exists (the zero map): the laws are consistent. -/
theorem capImage_empty {r : ℕ} (i : Fin r) (cw : Bool) :
    Nonempty (CapImage (emptySeq : DimSeq r) i cw) := by
  have hs : Subsingleton (Cohomology (emptySeq : DimSeq r)) := by
    have h : (1 : Cohomology (emptySeq : DimSeq r)) = 0 := by
      rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, relations,
        if_neg (by simp only [IsValid, emptySeq, one_ne_zero, false_and, not_false_eq_true])]
      exact Submodule.mem_top
    exact ⟨fun a b => by rw [← mul_one a, ← mul_one b, h, mul_zero, mul_zero]⟩
  exact ⟨⟨0, ⟨fun _ _ => (mul_zero _).symm, fun _ _ => (mul_zero _).symm⟩,
    fun _ _ => Subsingleton.elim (α := Cohomology (emptySeq : DimSeq r)) _ _⟩⟩

/-- The dot adds a dot: `Γ(dot)` on the upward strand with `d` dots and the bubbles `p` to its
right gives `d + 1` dots. -/
theorem dotImage_letterDiagram {r : ℕ} (k : DimSeq r) (i : Fin r)
    (p : MvPolynomial (BubbleLabel r) ℚ) (d : ℕ) :
    dotImage k (1, i) (letterDiagram (1, i) (some k) (d, p)) =
      letterDiagram (1, i) (some k) (d + 1, p) := by
  simp only [dotImage, letterDiagram, AddMonoidHom.coe_mulLeft]
  ring

/-- `Γ(dot)` is a 2-morphism `E_i 1_λ → E_i 1_λ{-2}`: a bimodule map of degree `2`. -/
theorem dotImage_mem_twoMorphisms {r : ℕ} (k : DimSeq r) (i : Fin r) :
    dotImage k (1, i) ∈ twoMorphisms k [(1, i)] [(1, i)] 0 (-2) := by
  refine ⟨⟨fun a x => mul_left_comm _ _ _, fun b x => mul_left_comm _ _ _⟩, fun e x hx => ?_⟩
  simp only [iteratedDeg, cohomDeg] at hx ⊢
  obtain ⟨p, hp, rfl⟩ := hx
  refine ⟨X (i.succ.castSucc, 0) * p, ?_, ?_⟩
  · have h := (isWeightedHomogeneous_X (R := ℚ) cohomWeight (i.succ.castSucc, 0)).mul hp
    rwa [show cohomWeight (i.succ.castSucc, 0) + (e - 0) = e - -2 by
      simp only [cohomWeight]; ring] at h
  · exact map_mul (Ideal.Quotient.mk _) _ _

/-- The downward dot (6.7) adds a dot: on the downward line `-i` with `d` dots and the bubbles
`p` to its right, `Γ(dot)` gives `d + 1` dots. -/
theorem dotImage_down_letterDiagram {r : ℕ} (k : DimSeq r) (i : Fin r)
    (p : MvPolynomial (BubbleLabel r) ℚ) (d : ℕ) :
    dotImage k (-1, i) (letterDiagram (-1, i) (some k) (d, p)) =
      letterDiagram (-1, i) (some k) (d + 1, p) := by
  simp only [dotImage, letterDiagram, AddMonoidHom.coe_mulLeft]
  ring

/-- The downward dot is a 2-morphism `F_i 1_{λ+i_X} → F_i 1_{λ+i_X}{-2}`, of degree `2`. -/
theorem dotImage_down_mem_twoMorphisms {r : ℕ} (k : DimSeq r) (i : Fin r) :
    dotImage k (-1, i) ∈ twoMorphisms k [(-1, i)] [(-1, i)] 0 (-2) := by
  refine ⟨⟨fun a x => mul_left_comm _ _ _, fun b x => mul_left_comm _ _ _⟩, fun e x hx => ?_⟩
  simp only [iteratedDeg, cohomDeg] at hx ⊢
  obtain ⟨p, hp, rfl⟩ := hx
  refine ⟨X (i.succ.castSucc, 0) * p, ?_, ?_⟩
  · have h := (isWeightedHomogeneous_X (R := ℚ) cohomWeight (i.succ.castSucc, 0)).mul hp
    rwa [show cohomWeight (i.succ.castSucc, 0) + (e - 0) = e - -2 by
      simp only [cohomWeight]; ring] at h
  · exact map_mul (Ideal.Quotient.mk _) _ _

section Crossing

open ComplementaryLemmas.NStepFlag

/-- The images of `F_i E_i 1_λ` and `E_i F_i 1_λ` are both shifted by `1 + k_{i-1} - k_{i+1}`, as in
the cups and caps (6.2)–(6.5). -/
theorem wordShift_cupWord {r : ℕ} {k : DimSeq r} {i : Fin r} {cw : Bool}
    (h : (signedAction (cupWord i cw) k).isSome) :
    wordShift k (cupWord i cw) = 1 + k i.castSucc.castSucc - k i.succ.succ := by
  have h₀ : ¬(-1 : ℤˣ) = 1 := by decide
  have h₁ : i.castSucc.castSucc ≠ i.succ.castSucc := by simp [Fin.ext_iff]
  have h₂ : i.succ.succ ≠ i.succ.castSucc := by simp [Fin.ext_iff]
  rcases cw with _ | _
  · have h₃ := signedStep_down (isSome_signedStep (s := (1, i)) (s' := (-1, i)) h)
    change 0 + letterShift (-1, i) k + letterShift (1, i) ((signedStep (-1, i) (some k)).getD _) = _
    rw [h₃.2, Option.getD_some, letterShift, letterShift, if_neg h₀, if_pos rfl,
      Function.update_self, Function.update_of_ne h₂, Nat.cast_sub (by omega)]
    push_cast
    ring
  · have h₃ := signedStep_up (isSome_signedStep (s := (-1, i)) (s' := (1, i)) h)
    change 0 + letterShift (1, i) k + letterShift (-1, i) ((signedStep (1, i) (some k)).getD _) = _
    rw [h₃.2, Option.getD_some, letterShift, letterShift, if_neg h₀, if_pos rfl,
      Function.update_self, Function.update_of_ne h₁]
    push_cast
    ring

/-- The image of `E_{i+1} E_i 1_λ` is shifted by one more than that of `E_i E_{i+1} 1_λ`. -/
theorem wordShift_adjacent {r : ℕ} {k : DimSeq r} {i j : Fin r} (hij : (i : ℕ) + 1 = j)
    (h : (signedAction [(1, i), (1, j)] k).isSome) (h' : (signedAction [(1, j), (1, i)] k).isSome) :
    wordShift k [(1, j), (1, i)] = wordShift k [(1, i), (1, j)] + 1 := by
  rw [wordShift_up_swap h h', CartanMatrix.A, Matrix.of_apply]
  simp only [Fin.ext_iff]
  split_ifs <;> omega

/-- The upward crossing (6.8) exists for every dimension sequence and every two colours. -/
theorem nonempty_crossingImage {r : ℕ} (k : DimSeq r) (i j : Fin r) :
    Nonempty (CrossingImage k i j) := by
  obtain ⟨f, hf, -, hv⟩ := exists_crossing_up k i j
  exact ⟨⟨f, hf, fun a b h => hv h a b⟩⟩

/-- The upward crossing is determined by its values on the `ξ`-monomials. -/
theorem subsingleton_crossingImage {r : ℕ} (k : DimSeq r) (i j : Fin r) :
    Subsingleton (CrossingImage k i j) := by
  refine ⟨fun c c' => ?_⟩
  have h : c.toHom = c'.toHom := ext_strandDiagram c.isBimod.2 c'.isBimod.2 fun h a b =>
    (c.apply_xi a b h).trans (c'.apply_xi a b h).symm
  cases c
  cases c'
  cases h
  rfl

/-- The upward crossing is a 2-morphism of degree `-i·j`, from `E_i E_j 1_λ{t}` to
`E_j E_i 1_λ{t + i·j}`. -/
theorem crossingImage_mem_twoMorphisms {r : ℕ} {k : DimSeq r} {i j : Fin r}
    (c : CrossingImage k i j) (t : ℤ) :
    c.toHom ∈ twoMorphisms k [(1, i), (1, j)] [(1, j), (1, i)] (t + wordShift k [(1, i), (1, j)])
      (t + CartanMatrix.A r i j + wordShift k [(1, j), (1, i)]) := by
  obtain ⟨f, hf, hd, hv⟩ := exists_crossing_up k i j
  have h : c.toHom = f := ext_strandDiagram c.isBimod.2 hf.2 fun h a b =>
    (c.apply_xi a b h).trans (hv h a b).symm
  rw [h]
  exact mem_twoMorphisms_of hf hd fun h₁ h₂ => by rw [wordShift_up_swap h₁ h₂]; ring

/-- The signed relation (4.11): for two colours `i ≠ j` the upward crossing after the upward
crossing is the identity if they are distant, and `(i - j) (ξ_i - ξ_j)` if they are adjacent. -/
theorem crossingImage_crossingImage {r : ℕ} {k : DimSeq r} {i j : Fin r} (hij : i ≠ j)
    (c : CrossingImage k i j) (c' : CrossingImage k j i)
    (h : (signedAction [(1, i), (1, j)] k).isSome) (h' : (signedAction [(1, j), (1, i)] k).isSome)
    (a b : ℕ) : c'.toHom (c.toHom (strandDiagram k [(1, i), (1, j)] [(a, 1), (b, 1)])) =
      if CartanMatrix.A r i j = 0 then strandDiagram k [(1, i), (1, j)] [(a, 1), (b, 1)]
      else ((i : ℤ) - j) • (strandDiagram k [(1, i), (1, j)] [(a + 1, 1), (b, 1)] -
        strandDiagram k [(1, i), (1, j)] [(a, 1), (b + 1, 1)]) := by
  rw [c.apply_xi _ _ h, crossingValue, if_neg hij, CartanMatrix.A, Matrix.of_apply, if_neg hij]
  by_cases h₁ : (j : ℕ) + 1 = i
  · have h₂ : ¬(i : ℕ) + 1 = j := by omega
    rw [if_pos h₁, if_pos (Or.inr h₁), if_neg (by decide), map_sub, c'.apply_xi _ _ h',
      c'.apply_xi _ _ h', crossingValue, crossingValue, if_neg hij.symm, if_neg hij.symm, if_neg h₂,
      if_neg h₂, ← h₁]
    simp
  · rw [if_neg h₁, c'.apply_xi _ _ h', crossingValue, if_neg hij.symm]
    by_cases h₂ : (i : ℕ) + 1 = j
    · rw [if_pos h₂, if_pos (Or.inl h₂), if_neg (by decide), ← h₂]
      simp
    · rw [if_neg h₂, if_neg (not_or.2 ⟨h₂, h₁⟩), if_pos rfl]

/-- The downward crossing (6.9) exists for every dimension sequence and every two colours. -/
theorem nonempty_crossingImageDown {r : ℕ} (k : DimSeq r) (i j : Fin r) :
    Nonempty (CrossingImageDown k i j) := by
  obtain ⟨f, hf, -, hv⟩ := exists_crossing_down k i j
  exact ⟨⟨f, hf, fun a b h => hv h a b⟩⟩

/-- The downward crossing is determined by its values on the `ξ`-monomials. -/
theorem subsingleton_crossingImageDown {r : ℕ} (k : DimSeq r) (i j : Fin r) :
    Subsingleton (CrossingImageDown k i j) := by
  refine ⟨fun c c' => ?_⟩
  have h : c.toHom = c'.toHom := ext_strandDiagram c.isBimod.2 c'.isBimod.2 fun h a b =>
    (c.apply_xi a b h).trans (c'.apply_xi a b h).symm
  cases c
  cases c'
  cases h
  rfl

/-- The downward crossing is a 2-morphism of degree `-i·j`. -/
theorem crossingImageDown_mem_twoMorphisms {r : ℕ} {k : DimSeq r} {i j : Fin r}
    (c : CrossingImageDown k i j) (t : ℤ) :
    c.toHom ∈ twoMorphisms k [(-1, i), (-1, j)] [(-1, j), (-1, i)]
      (t + wordShift k [(-1, i), (-1, j)])
      (t + CartanMatrix.A r i j + wordShift k [(-1, j), (-1, i)]) := by
  obtain ⟨f, hf, hd, hv⟩ := exists_crossing_down k i j
  have h : c.toHom = f := ext_strandDiagram c.isBimod.2 hf.2 fun h a b =>
    (c.apply_xi a b h).trans (hv h a b).symm
  rw [h]
  exact mem_twoMorphisms_of hf hd fun h₁ h₂ => by rw [wordShift_down_swap h₁ h₂]; ring

end Crossing

/-- The equal-colour crossing is the divided difference: `∂(ξ ⊗ 1) = 1 ⊗ 1`. -/
theorem crossingValue_same_one_zero {r : ℕ} (k : DimSeq r) (i : Fin r) :
    crossingValue k i i 1 0 = strandDiagram k [(1, i), (1, i)] [(0, 1), (0, 1)] := by
  simp only [crossingValue, ↓reduceIte, Finset.sum_range_one, Finset.range_zero,
    Finset.sum_empty, sub_zero, add_zero, Nat.sub_self]

/-- The divided difference kills symmetric monomials: `∂(ξ^a ⊗ ξ^a) = 0`. -/
theorem crossingValue_same_diag {r : ℕ} (k : DimSeq r) (i : Fin r) (a : ℕ) :
    crossingValue k i i a a = 0 := by
  simp only [crossingValue, ↓reduceIte, sub_self]

/-- Distant colours (`1` and `3` of `sl_4`) cross by swapping tensor factors. -/
theorem crossingValue_distant (k : DimSeq 3) (a b : ℕ) :
    crossingValue k 0 2 a b = strandDiagram k [(1, 2), (1, 0)] [(b, 1), (a, 1)] := by
  simp only [crossingValue]
  rw [if_neg (by decide), if_neg (by decide)]

/-- The downward equal-colour crossing is minus the divided difference: `ξ ⊗ 1 ↦ -(1 ⊗ 1)`. -/
theorem crossingValueDown_same_one_zero {r : ℕ} (k : DimSeq r) (i : Fin r) :
    crossingValueDown k i i 1 0 = -strandDiagram k [(-1, i), (-1, i)] [(0, 1), (0, 1)] := by
  simp only [crossingValueDown, ↓reduceIte, Finset.sum_range_one, Finset.range_zero,
    Finset.sum_empty, zero_sub, add_zero, Nat.sub_self]

/-- The downward divided difference kills symmetric monomials: `ξ^a ⊗ ξ^a ↦ 0`. -/
theorem crossingValueDown_same_diag {r : ℕ} (k : DimSeq r) (i : Fin r) (a : ℕ) :
    crossingValueDown k i i a a = 0 := by
  simp only [crossingValueDown, ↓reduceIte, sub_self]

/-- The downward crossing of the colours `1`, `2` of `sl_3` (Lean `0`, `1`), whose edge is oriented
`1 → 2`: `ξ_1^a ⊗ ξ_2^b ↦ ξ_2^{b+1} ⊗ ξ_1^a - ξ_2^b ⊗ ξ_1^{a+1}` and
`ξ_2^a ⊗ ξ_1^b ↦ ξ_1^b ⊗ ξ_2^a`. -/
theorem crossingValueDown_adjacent (k : DimSeq 2) (a b : ℕ) :
    crossingValueDown k 0 1 a b = strandDiagram k [(-1, 1), (-1, 0)] [(b + 1, 1), (a, 1)] -
        strandDiagram k [(-1, 1), (-1, 0)] [(b, 1), (a + 1, 1)] ∧
    crossingValueDown k 1 0 a b = strandDiagram k [(-1, 0), (-1, 1)] [(b, 1), (a, 1)] := by
  constructor <;> simp only [crossingValueDown]
  · rw [if_neg (by decide), if_pos (by decide)]
  · rw [if_neg (by decide), if_neg (by decide)]

/-- The upward crossing of the colours `1`, `2` of `sl_3` (Lean `0`, `1`), whose edge is oriented
`1 → 2`: `ξ_1^a ⊗ ξ_2^b ↦ ξ_2^b ⊗ ξ_1^a` and
`ξ_2^a ⊗ ξ_1^b ↦ ξ_1^b ⊗ ξ_2^{a+1} - ξ_1^{b+1} ⊗ ξ_2^a`. -/
theorem crossingValue_adjacent (k : DimSeq 2) (a b : ℕ) :
    crossingValue k 0 1 a b = strandDiagram k [(1, 1), (1, 0)] [(b, 1), (a, 1)] ∧
    crossingValue k 1 0 a b = strandDiagram k [(1, 0), (1, 1)] [(b, 1), (a + 1, 1)] -
        strandDiagram k [(1, 0), (1, 1)] [(b + 1, 1), (a, 1)] := by
  constructor <;> simp only [crossingValue]
  · rw [if_neg (by decide), if_neg (by decide)]
  · rw [if_neg (by decide), if_pos (by decide)]

namespace CapOne

variable {r : ℕ}

/-- A block Chern polynomial has constant term `1` in every coefficient after `X ↦ 0`. -/
theorem blockChern_map_constantCoeff {m : ℕ} (K : DimSeq m) (j : Fin (m + 1)) :
    (blockChern K j).map (constantCoeff : MvPolynomial (Fin (m + 1) × ℕ) ℚ →+* ℚ) = 1 := by
  simp only [blockChern, Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, constantCoeff_X, map_zero, Polynomial.map_pow,
    Polynomial.map_X, zero_mul, Finset.sum_const_zero, add_zero]

/-- The augmentation `H_K → ℚ` (all Chern classes to `0`) of a dimension sequence `K`. -/
def aug {m : ℕ} (K : DimSeq m) (hK : IsValid K) : Cohomology K →+* ℚ :=
  Ideal.Quotient.lift _ constantCoeff fun p hp => by
    rw [relations, if_pos hK] at hp
    refine (sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_) :
      _ ≤ RingHom.ker (constantCoeff : MvPolynomial (Fin (m + 1) × ℕ) ℚ →+* ℚ)) hp
    · rintro _ ⟨g, hg, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, ← Polynomial.coeff_map, Polynomial.map_prod]
      simp only [blockChern_map_constantCoeff, Finset.prod_const_one, Polynomial.coeff_one,
        if_neg hg.ne']
    · rintro _ ⟨j, a, -, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, constantCoeff_X]

/-- The augmentation is the constant term. -/
theorem aug_mk {m : ℕ} (K : DimSeq m) (hK : IsValid K)
    (p : MvPolynomial (Fin (m + 1) × ℕ) ℚ) :
    aug K hK (Ideal.Quotient.mk _ p) = constantCoeff p := rfl

/-- The dimension sequence `(0, 0, 1)` of `sl_2` at `N = 1`: `Fl(0, 1) = Gr(0, ℚ¹)`, a point. -/
abbrev k001 : DimSeq 1 := ![0, 0, 1]

/-- The letter `-1` of `sl_2`. -/
abbrev sMinus : ℤˣ × Fin 1 := (-1, 0)

/-- The letter `+1` of `sl_2`. -/
abbrev sPlus : ℤˣ × Fin 1 := (1, 0)

/-- `forgetVar` has no constant term. -/
theorem constantCoeff_forgetVar (K : DimSeq (r + 1)) (c : Fin (r + 1)) (v : Fin (r + 1) × ℕ) :
    constantCoeff (forgetVar K c v) = 0 := by
  unfold forgetVar
  split_ifs
  · rw [← Polynomial.coeff_map, Polynomial.map_mul, blockChern_map_constantCoeff,
      blockChern_map_constantCoeff, one_mul, Polynomial.coeff_one, if_neg (Nat.succ_ne_zero _)]
  · exact constantCoeff_X (R := ℚ) _

/-- The forgetful maps on the variables. -/
theorem forget_mk_X (K : DimSeq (r + 1)) (c : Fin (r + 1)) (k : DimSeq r)
    (hk : IsValid K → ∀ j, k j = K (c.succ.castSucc.succAbove j)) (v : Fin (r + 1) × ℕ) :
    forget K c k hk (Ideal.Quotient.mk _ (X v)) = Ideal.Quotient.mk _ (forgetVar K c v) := by
  rw [forget, Ideal.Quotient.lift_mk, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, aeval_X]

/-- Two augmentations of `H_k` agreeing on the variables agree. -/
theorem aug_ext {m : ℕ} (k : DimSeq m) (hk : IsValid k) (f : Cohomology k →+* ℚ)
    (hX : ∀ v, f (Ideal.Quotient.mk _ (X v)) = 0) : f = aug k hk := by
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun q => ?_) fun v => ?_)
  · exact RingHom.congr_fun (RingHom.ext_rat
      ((f.comp (Ideal.Quotient.mk _)).comp (C : ℚ →+* MvPolynomial (Fin (m + 1) × ℕ) ℚ))
      (((aug k hk).comp (Ideal.Quotient.mk _)).comp C)) q
  · rw [RingHom.comp_apply, RingHom.comp_apply, hX, aug_mk, constantCoeff_X]

/-- The validity of the carrier `H_{K}` of `H^s_o`. -/
abbrev TwoStepValid (s : ℤˣ × Fin r) (o : Option (DimSeq r)) : Prop :=
  IsValid (plusSeq ((if s.1 = 1 then o else signedStep s o).getD emptySeq) s.2)

/-- The augmentation of `H^s_o`. -/
def augTwo (s : ℤˣ × Fin r) (o : Option (DimSeq r)) (h : TwoStepValid s o) :
    (twoStep s o).1 →+* ℚ :=
  aug _ h

/-- The augmentation of `H^s_o` restricts to that of its left ring. -/
theorem augTwo_fst (s : ℤˣ × Fin r) (o : Option (DimSeq r)) (h : TwoStepValid s o)
    (h' : IsValid ((signedStep s o).getD emptySeq)) :
    (augTwo s o h).comp (twoStep s o).2.1 = aug _ h' := by
  refine aug_ext _ h' _ fun v => ?_
  rw [RingHom.comp_apply]
  unfold twoStep
  dsimp only
  split
  · rw [forget_mk_X]; exact constantCoeff_forgetVar _ _ _
  · rw [forget_mk_X]; exact constantCoeff_forgetVar _ _ _

/-- The augmentation of `H^s_o` restricts to that of its right ring. -/
theorem augTwo_snd (s : ℤˣ × Fin r) (o : Option (DimSeq r)) (h : TwoStepValid s o)
    (h' : IsValid (o.getD emptySeq)) :
    (augTwo s o h).comp (twoStep s o).2.2 = aug _ h' := by
  refine aug_ext _ h' _ fun v => ?_
  rw [RingHom.comp_apply]
  unfold twoStep
  dsimp only
  split
  · rw [forget_mk_X]; exact constantCoeff_forgetVar _ _ _
  · rw [forget_mk_X]; exact constantCoeff_forgetVar _ _ _

/-- The augmentation of `H^{s s'}_k = H^s_{s'k} ⊗_{H_{s'k}} H^{s'}_k`. -/
def augIter (k : DimSeq r) (s s' : ℤˣ × Fin r) (hA : TwoStepValid s (signedAction [s'] k))
    (hC : TwoStepValid s' (some k)) (hB : IsValid ((signedAction [s'] k).getD emptySeq)) :
    (iterated k [s, s']).1 →+* ℚ :=
  letI := (twoStep s (signedAction [s'] k)).2.2.toAlgebra
  letI := (iterated k [s']).2.1.toAlgebra
  letI := (aug _ hB).toAlgebra
  haveI : IsScalarTower (RingOf (signedAction [s'] k)) (RingOf (signedAction [s'] k))
    (twoStep s (signedAction [s'] k)).1 := ⟨fun x y z => mul_smul x y z⟩
  haveI : IsScalarTower (RingOf (signedAction [s'] k)) (RingOf (signedAction [s'] k)) ℚ :=
    ⟨fun x y z => mul_smul x y z⟩
  (Algebra.TensorProduct.lift
    ({ augTwo s _ hA with commutes' := fun b => RingHom.congr_fun (augTwo_snd s _ hA hB) b } :
      (twoStep s (signedAction [s'] k)).1 →ₐ[RingOf (signedAction [s'] k)] ℚ)
    ({ augTwo s' _ hC with commutes' := fun b => RingHom.congr_fun (augTwo_fst s' _ hC hB) b } :
      (iterated k [s']).1 →ₐ[RingOf (signedAction [s'] k)] ℚ)
    fun _ _ => Commute.all _ _).toRingHom

/-- `augIter` on pure tensors. -/
theorem augIter_tmul (k : DimSeq r) (s s' : ℤˣ × Fin r)
    (hA : TwoStepValid s (signedAction [s'] k)) (hC : TwoStepValid s' (some k))
    (hB : IsValid ((signedAction [s'] k).getD emptySeq))
    (x : (twoStep s (signedAction [s'] k)).1) (y : (twoStep s' (some k)).1) :
    letI := (twoStep s (signedAction [s'] k)).2.2.toAlgebra
    letI := (iterated k [s']).2.1.toAlgebra
    augIter k s s' hA hC hB (x ⊗ₜ[RingOf (signedAction [s'] k)] y) =
      augTwo s _ hA x * augTwo s' _ hC y := by
  unfold augIter
  dsimp only
  let _ := (twoStep s (signedAction [s'] k)).2.2.toAlgebra
  let _ := (iterated k [s']).2.1.toAlgebra
  let _ := (aug _ hB).toAlgebra
  have : IsScalarTower (RingOf (signedAction [s'] k)) (RingOf (signedAction [s'] k))
    (twoStep s (signedAction [s'] k)).1 := ⟨fun x y z => mul_smul x y z⟩
  have : IsScalarTower (RingOf (signedAction [s'] k)) (RingOf (signedAction [s'] k)) ℚ :=
    ⟨fun x y z => mul_smul x y z⟩
  exact Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- `augIter` restricts to the augmentation of the left ring `H_{s s' k}`. -/
theorem augIter_fst (k : DimSeq r) (s s' : ℤˣ × Fin r)
    (hA : TwoStepValid s (signedAction [s'] k)) (hC : TwoStepValid s' (some k))
    (hB : IsValid ((signedAction [s'] k).getD emptySeq))
    (h : IsValid ((signedAction [s, s'] k).getD emptySeq)) (p) :
    augIter k s s' hA hC hB ((iterated k [s, s']).2.1 (Ideal.Quotient.mk _ p)) =
      constantCoeff p := by
  have := augIter_tmul k s s' hA hC hB ((twoStep s (signedAction [s'] k)).2.1
    (Ideal.Quotient.mk _ p)) 1
  rw [map_one, mul_one] at this
  exact this.trans ((RingHom.congr_fun (augTwo_fst s _ hA h) _).trans (aug_mk _ _ _))

/-- `augIter` restricts to the augmentation of the right ring `H_k`. -/
theorem augIter_snd (k : DimSeq r) (s s' : ℤˣ × Fin r)
    (hA : TwoStepValid s (signedAction [s'] k)) (hC : TwoStepValid s' (some k))
    (hB : IsValid ((signedAction [s'] k).getD emptySeq)) (h : IsValid k) (b : Cohomology k) :
    augIter k s s' hA hC hB ((iterated k [s, s']).2.2 b) = aug k h b := by
  have := augIter_tmul k s s' hA hC hB 1 ((twoStep s' (some k)).2.2 b)
  rw [map_one, one_mul] at this
  exact this.trans (RingHom.congr_fun (augTwo_snd s' _ hC h) _)

/-- A line of the letter `s` with `d` dots and no bubbles augments to `0 ^ d`. -/
theorem augTwo_letterDiagram (s : ℤˣ × Fin r) (o : Option (DimSeq r)) (h : TwoStepValid s o)
    (d : ℕ) : augTwo s o h (letterDiagram s o (d, 1)) = 0 ^ d := by
  simp only [letterDiagram, map_pow, map_one, mul_one]
  exact congrArg (· ^ d) (constantCoeff_X (R := ℚ) _)

/-- In `H_{(0,0,1)} = H*(pt)` every Chern class vanishes. -/
theorem k001_mk_X (v : Fin 2 × ℕ) : Ideal.Quotient.mk (relations k001) (X v) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, relations, if_pos (by decide)]
  obtain ⟨j, a⟩ := v
  fin_cases j
  · exact Ideal.mem_sup_right (Ideal.subset_span ⟨0, a, Nat.zero_le a, rfl⟩)
  · rcases a with _ | a
    · refine Ideal.mem_sup_left (Ideal.subset_span ⟨1, one_pos, ?_⟩)
      simp only [Nat.reduceAdd, Fin.mk_one, Fin.isValue, blockChern, blockSize,
        Matrix.cons_val_succ, Fin.prod_univ_two, Matrix.cons_val_zero, Fin.castSucc_zero, tsub_self,
        Finset.range_zero, Finset.sum_empty, add_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.castSucc_one, tsub_zero, Finset.range_one, Finset.sum_singleton, zero_add, pow_one,
        one_mul, Polynomial.coeff_add, Polynomial.coeff_one, one_ne_zero, ↓reduceIte,
        Polynomial.coeff_mul_X, Polynomial.coeff_C_zero]
    · exact Ideal.mem_sup_right (Ideal.subset_span ⟨1, a + 1, Nat.succ_le_succ a.zero_le, rfl⟩)

/-- `H_{(0,0,1)} = ℚ`: every class is its constant term. -/
theorem k001_mk (p : MvPolynomial (Fin 2 × ℕ) ℚ) :
    Ideal.Quotient.mk (relations k001) p = algebraMap ℚ (Cohomology k001) (constantCoeff p) := by
  refine RingHom.congr_fun (MvPolynomial.ringHom_ext (fun q => ?_) fun v => ?_ :
    Ideal.Quotient.mk (relations k001) = (algebraMap ℚ (Cohomology k001)).comp constantCoeff) p
  · exact RingHom.congr_fun (RingHom.ext_rat ((Ideal.Quotient.mk (relations k001)).comp C)
      (((algebraMap ℚ (Cohomology k001)).comp constantCoeff).comp C)) q
  · rw [k001_mk_X, RingHom.comp_apply, constantCoeff_X, map_zero]

/-- The counter-clockwise cap at `k = (0, 0, 1)` takes the value `1` in degree `0` and `0` above. -/
theorem capValue_k001 (n : ℕ) : capValue k001 0 true n = if n = 0 then 1 else 0 := by
  have he : capExponent k001 0 true n = n := by
    simp only [capExponent, Nat.reduceAdd, Fin.isValue, Fin.succ_zero_eq_one, Fin.castSucc_one,
      Matrix.cons_val_one, Matrix.cons_val_zero, CharP.cast_eq_zero, Fin.succ_one_eq_two,
      Matrix.cons_val, Nat.cast_one, zero_sub, Int.reduceNeg, Fin.castSucc_zero, sub_self,
      cond_true, add_neg_cancel_right]
  have hb : (blockChern k001 0) = 1 := by
    simp only [Nat.reduceAdd, blockChern, blockSize, Fin.isValue, Fin.succ_zero_eq_one,
      Matrix.cons_val_one, Matrix.cons_val_zero, Fin.castSucc_zero, tsub_self, Finset.range_zero,
      Finset.sum_empty, add_zero]
  have hu : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [capValue, he, if_neg (by omega), Int.toNat_natCast, dualGen]
  simp only [cupBlock, Bool.not_true, cond_false, Fin.succ_zero_eq_one, hu,
    Finset.prod_singleton, hb, Polynomial.coeff_one]
  rcases n with _ | n
  · simp only [Int.reduceNeg, pow_zero, Nat.reduceAdd, ↓reduceIte, map_one, one_smul]
  · simp only [Int.reduceNeg, Nat.reduceAdd, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, map_zero, smul_zero]

/-- `H^{-1}_{(0,1,1)}` is the cohomology of a dimension sequence. -/
theorem valid_minus : TwoStepValid sMinus (signedAction [sPlus] k001) := by decide

/-- `H^{+1}_{(0,0,1)}` is the cohomology of a dimension sequence. -/
theorem valid_plus : TwoStepValid sPlus (some k001) := by decide

/-- `+1 (0, 0, 1) = (0, 1, 1)` is a dimension sequence. -/
theorem valid_mid : IsValid ((signedAction [sPlus] k001).getD emptySeq) := by decide

/-- `(-1)(+1) (0, 0, 1)` is a dimension sequence. -/
theorem valid_end : IsValid ((signedAction [sMinus, sPlus] k001).getD emptySeq) := by decide

/-- The augmentation `H^{(-1)(+1)}_{(0,0,1)} → ℚ`. -/
abbrev augOne : (iterated k001 [sMinus, sPlus]).1 →+* ℚ :=
  augIter k001 sMinus sPlus valid_minus valid_plus valid_mid

/-- The image under `Γ_1` of the counter-clockwise cap `F E 1_λ → 1_λ` of `sl_2` at `N = 1`,
`k = (0, 0, 1)`, `λ = -1` (Khovanov–Lauda III, Definition 6.1): all flag varieties involved are
points, `H^{(-1)(+1)}_k = ℚ`, and the cap is the augmentation, `1 ⊗ 1 ↦ 1 = x̄(k)_{2,0}`.
Degenerate (every ring `ℚ`, every structure map the identity): a consistency check only. -/
def capImageOne : CapImage k001 0 true where
  toHom := ((algebraMap ℚ (Cohomology k001)).comp augOne).toAddMonoidHom
  isBimod := by
    refine ⟨fun a x => ?_, fun b x => ?_⟩
    · change algebraMap ℚ (Cohomology k001) (augOne ((iterated k001 [sMinus, sPlus]).2.1
        (Ideal.Quotient.mk _ a) * show (iterated k001 [sMinus, sPlus]).1 from x)) =
          Ideal.Quotient.mk (relations k001) a * algebraMap ℚ (Cohomology k001) (augOne x)
      rw [map_mul, augIter_fst _ _ _ _ _ _ valid_end, map_mul, k001_mk]
    · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
      change algebraMap ℚ (Cohomology k001) (augOne ((iterated k001 [sMinus, sPlus]).2.2
        (Ideal.Quotient.mk _ p) * show (iterated k001 [sMinus, sPlus]).1 from x)) =
          Ideal.Quotient.mk (relations k001) p * algebraMap ℚ (Cohomology k001) (augOne x)
      rw [map_mul, augIter_snd _ _ _ _ _ _ (by decide), aug_mk, map_mul, k001_mk]
  apply_xi a b := by
    rw [capValue_k001]
    let _ := (twoStep sMinus (signedAction [sPlus] k001)).2.2.toAlgebra
    let _ := (iterated k001 [sPlus]).2.1.toAlgebra
    change algebraMap ℚ (Cohomology k001) (augOne
      (letterDiagram sMinus (signedAction [sPlus] k001) (a, 1) ⊗ₜ[RingOf
        (signedAction [sPlus] k001)] letterDiagram sPlus (some k001) (b, 1))) = _
    rw [augIter_tmul, augTwo_letterDiagram, augTwo_letterDiagram, ← pow_add]
    rcases a + b with _ | n
    · simp only [pow_zero, map_one, ↓reduceIte]
    · simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
        map_zero, ↓reduceIte]

end CapOne

namespace CapP1

open CapOne

/-- The variables of `H_K` in terms of those of `H_k`, `k` = `K` without its last (empty)
block: `X (j, a) ↦ X (j, a)` off the last block, `0` on it. -/
def dropVar {m : ℕ} (v : Fin (m + 2) × ℕ) : MvPolynomial (Fin (m + 1) × ℕ) ℚ :=
  if h : v.1 = Fin.last _ then 0 else X (v.1.castPred h, v.2)

/-- `dropVar` off the last block. -/
theorem dropVar_castSucc {m : ℕ} (j : Fin (m + 1)) (a : ℕ) :
    dropVar (j.castSucc, a) = X (j, a) := by
  simp only [dropVar, Fin.castSucc_ne_last, ↓reduceDIte, Fin.castPred_castSucc]

/-- `H_K ≅ H_k` when `K` is `k` with an empty block appended (the flag varieties agree):
the ring map dropping the last block's (vanishing) Chern classes. -/
def drop {m : ℕ} (K : DimSeq (m + 1)) (k : DimSeq m) (hK : IsValid K) (hk : IsValid k)
    (hl : blockSize K (Fin.last _) = 0) (hs : ∀ j, blockSize K j.castSucc = blockSize k j) :
    Cohomology K →+* Cohomology k :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (aeval dropVar).toRingHom) fun p hp => by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    rw [relations, if_pos hK] at hp
    rw [relations, if_pos hk]
    refine Ideal.mem_comap.1 ((sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_) :
      _ ≤ Ideal.comap (aeval (dropVar (m := m))).toRingHom _) hp)
    · rintro _ ⟨g, hg, rfl⟩
      have hc : ∀ j, (blockChern K j.castSucc).map (aeval (dropVar (m := m))).toRingHom =
          blockChern k j := fun j => by
        simp only [blockChern, Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum,
          Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, dropVar_castSucc, hs]
      have h1 : blockChern K (Fin.last _) = 1 := by
        simp only [blockChern, hl, Finset.range_zero, Finset.sum_empty, add_zero]
      rw [SetLike.mem_coe, Ideal.mem_comap, ← Polynomial.coeff_map, Polynomial.map_prod,
        Fin.prod_univ_castSucc (n := m + 1), h1, Polynomial.map_one, mul_one]
      simp only [hc]
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨g, hg, rfl⟩)
    · rintro _ ⟨j, a, hja, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · rw [dropVar_castSucc]
        exact Ideal.mem_sup_right (Ideal.subset_span ⟨j', a, (hs j') ▸ hja, rfl⟩)
      · simp only [dropVar, ↓reduceDIte]
        exact zero_mem _

/-- `drop` on classes of polynomials. -/
theorem drop_mk {m : ℕ} (K : DimSeq (m + 1)) (k : DimSeq m) (hK : IsValid K) (hk : IsValid k)
    (hl : blockSize K (Fin.last _) = 0) (hs : ∀ j, blockSize K j.castSucc = blockSize k j)
    (p : MvPolynomial (Fin (m + 2) × ℕ) ℚ) :
    drop K k hK hk hl hs (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (aeval dropVar p) := rfl

/-- The dimension sequence `(0, 1, 2)` of `sl_2` at `N = 2`: `Fl(1; ℚ²) = P¹`,
`λ = 0`. -/
abbrev k012 : DimSeq 1 := ![0, 1, 2]

/-- In `H_{(0,2,2)} = H*(Gr(2, 2)) = ℚ` every Chern class vanishes. -/
theorem k022_mk_X (K : DimSeq 1) (hK : K = ![0, 2, 2]) (v : Fin 2 × ℕ) :
    Ideal.Quotient.mk (relations K) (X v) = 0 := by
  subst hK
  rw [Ideal.Quotient.eq_zero_iff_mem, relations, if_pos (by decide)]
  obtain ⟨j, a⟩ := v
  fin_cases j
  · rcases a with _ | _ | a
    · refine Ideal.mem_sup_left (Ideal.subset_span ⟨1, one_pos, ?_⟩)
      simp only [Nat.reduceAdd, Fin.zero_eta, Fin.isValue, blockChern, blockSize,
          Nat.succ_eq_add_one, Matrix.cons_val_succ, Fin.prod_univ_two, Matrix.cons_val_zero,
          Fin.castSucc_zero, tsub_zero, Finset.sum_range_succ, Finset.range_one,
          Finset.sum_singleton, zero_add, pow_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.castSucc_one, tsub_self, Finset.range_zero, Finset.sum_empty, add_zero, mul_one,
          Polynomial.coeff_add, Polynomial.coeff_one, one_ne_zero, ↓reduceIte,
          Polynomial.coeff_mul_X, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, OfNat.one_ne_ofNat, mul_zero]
    · refine Ideal.mem_sup_left (Ideal.subset_span ⟨2, two_pos, ?_⟩)
      simp only [Nat.reduceAdd, Fin.zero_eta, Fin.isValue, zero_add, blockChern, blockSize,
          Nat.succ_eq_add_one, Matrix.cons_val_succ, Fin.prod_univ_two, Matrix.cons_val_zero,
          Fin.castSucc_zero, tsub_zero, Finset.sum_range_succ, Finset.range_one,
          Finset.sum_singleton, pow_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.castSucc_one, tsub_self, Finset.range_zero, Finset.sum_empty, add_zero, mul_one,
          Polynomial.coeff_add, Polynomial.coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte,
          Polynomial.coeff_mul_X, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
    · exact Ideal.mem_sup_right (Ideal.subset_span ⟨0, a + 2, by simp only [blockSize,
        Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.succ_zero_eq_one, Matrix.cons_val_one,
        Matrix.cons_val_zero, Fin.castSucc_zero, tsub_zero, le_add_iff_nonneg_left, zero_le], rfl⟩)
  · exact Ideal.mem_sup_right (Ideal.subset_span ⟨1, a, by simp only [blockSize,
      Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.succ_one_eq_two, Matrix.cons_val,
      Fin.castSucc_one, Matrix.cons_val_one, Matrix.cons_val_zero, tsub_self, zero_le], rfl⟩)

/-- `drop` undoes the pullback `H_{(0,1,2)} → H_{(0,1,2,2)}` merging blocks `1`, `2`. -/
theorem forget_drop (K : DimSeq 2) (hK : K = ![0, 1, 2, 2]) (c : Fin 2) (hc : c = 1)
    (v : Fin 2 × ℕ) :
    Ideal.Quotient.mk (relations k012) (aeval dropVar (forgetVar K c v)) =
      Ideal.Quotient.mk (relations k012) (X v) := by
  subst hK hc
  obtain ⟨j, a⟩ := v
  fin_cases j
  · simp only [Nat.reduceAdd, aeval_eq_bind₁, forgetVar, Fin.zero_eta, Fin.isValue, zero_ne_one,
      ↓reduceIte, Fin.castSucc_one, ne_eq, one_ne_zero, not_false_eq_true,
      Fin.succAbove_ne_zero_zero, bind₁_X_right, dropVar, Fin.reduceLast, Fin.reduceEq, ↓reduceDIte,
      Fin.castPred_zero]
  · rcases a with _ | a
    · simp only [Nat.reduceAdd, aeval_eq_bind₁, forgetVar, Fin.mk_one, Fin.isValue, ↓reduceIte,
        blockChern, blockSize, Nat.succ_eq_add_one, Fin.castSucc_one, Fin.succ_one_eq_two,
        Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.add_one_sub_one,
        Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Fin.reduceSucc,
        Fin.reduceCastSucc, tsub_self, Finset.range_zero, Finset.sum_empty, add_zero, mul_one,
        Polynomial.coeff_add, Polynomial.coeff_one, one_ne_zero, Polynomial.coeff_mul_X,
        Polynomial.coeff_C_zero, bind₁_X_right, dropVar, Fin.reduceLast, Fin.reduceEq, ↓reduceDIte,
        Fin.castPred_one]
    · have h0 : Ideal.Quotient.mk (relations k012) (X ((1 : Fin 2), a + 1)) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem, relations, if_pos (by decide)]
        exact Ideal.mem_sup_right (Ideal.subset_span ⟨1, a + 1, by simp only [blockSize,
            Nat.reduceAdd, Fin.isValue, Fin.succ_one_eq_two, Matrix.cons_val, Fin.castSucc_one,
            Matrix.cons_val_one, Matrix.cons_val_zero, Nat.add_one_sub_one, le_add_iff_nonneg_left,
            zero_le], rfl⟩)
      refine (?_ : _ = (0 : Cohomology k012)).trans h0.symm
      simp only [Nat.reduceAdd, aeval_eq_bind₁, forgetVar, Fin.mk_one, Fin.isValue, ↓reduceIte,
          blockChern, blockSize, Nat.succ_eq_add_one, Fin.castSucc_one, Fin.succ_one_eq_two,
          Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.add_one_sub_one,
          Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Fin.reduceSucc,
          Fin.reduceCastSucc, tsub_self, Finset.range_zero, Finset.sum_empty, add_zero, mul_one,
          Polynomial.coeff_add, Polynomial.coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          and_self, Polynomial.coeff_mul_X, Polynomial.coeff_C_succ, map_zero]

/-- The coefficients of `t`, `t²` in `(1 + x t)(1 + y t)`. -/
theorem coeff_pair {σ : Type} (x y : MvPolynomial σ ℚ) :
    ((1 + Polynomial.C x * Polynomial.X) * (1 + Polynomial.C y * Polynomial.X)).coeff 1 = x + y ∧
    ((1 + Polynomial.C x * Polynomial.X) * (1 + Polynomial.C y * Polynomial.X)).coeff 2 =
      x * y := by
  rw [show (1 + Polynomial.C x * Polynomial.X) * (1 + Polynomial.C y * Polynomial.X) =
      Polynomial.C (x * y) * Polynomial.X ^ 2 + Polynomial.C (x + y) * Polynomial.X + 1 by
    simp only [map_add, map_mul]; ring]
  refine ⟨?_, ?_⟩ <;> simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_one] <;> norm_num

/-- In `H_{(0,1,2)} = H*(P¹)`, `x_{1,1} + x_{2,1} = 0`. -/
theorem w1 : Ideal.Quotient.mk (relations k012) (X (0, 0) + X (1, 0)) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, relations, if_pos (by decide)]
  refine Ideal.mem_sup_left (Ideal.subset_span ⟨1, one_pos, ?_⟩)
  simp only [Nat.reduceAdd, Fin.isValue, blockChern, blockSize, Matrix.cons_val_succ,
      Fin.prod_univ_two, Matrix.cons_val_zero, Fin.castSucc_zero, tsub_zero, Finset.range_one,
      Finset.sum_singleton, zero_add, pow_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.castSucc_one, Nat.add_one_sub_one, coeff_pair]

/-- In `H_{(0,1,2)} = H*(P¹)`, `x_{1,1} x_{2,1} = 0`. -/
theorem w2 : Ideal.Quotient.mk (relations k012) (X (0, 0) * X (1, 0)) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, relations, if_pos (by decide)]
  refine Ideal.mem_sup_left (Ideal.subset_span ⟨2, two_pos, ?_⟩)
  simp only [Nat.reduceAdd, Fin.isValue, blockChern, blockSize, Matrix.cons_val_succ,
      Fin.prod_univ_two, Matrix.cons_val_zero, Fin.castSucc_zero, tsub_zero, Finset.range_one,
      Finset.sum_singleton, zero_add, pow_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.castSucc_one, Nat.add_one_sub_one, coeff_pair]

/-- Ring maps out of `H_{(0,2,2)} = ℚ` agree. -/
theorem ringHom_ext_k022 {R : Type} [Ring R] (K : DimSeq 1) (hK : K = ![0, 2, 2])
    (f g : Cohomology K →+* R) : f = g := by
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun q => ?_) fun v => ?_)
  · exact RingHom.congr_fun (RingHom.ext_rat ((f.comp (Ideal.Quotient.mk _)).comp C)
      ((g.comp (Ideal.Quotient.mk _)).comp C)) q
  · rw [RingHom.comp_apply, RingHom.comp_apply, k022_mk_X K hK, map_zero, map_zero]

/-- The left factor `H^{-1}_{(0,2,2)} = H_{(0,1,2,2)} ≅ H_{(0,1,2)}`. -/
abbrev rhoL : (twoStep sMinus (signedAction [sPlus] k012)).1 →+* Cohomology k012 :=
  drop _ k012 (by decide) (by decide) (by decide) (by decide)

/-- The right factor `H^{+1}_{(0,1,2)} = H_{(0,1,2,2)} ≅ H_{(0,1,2)}`. -/
abbrev rhoR : (twoStep sPlus (some k012)).1 →+* Cohomology k012 :=
  drop _ k012 (by decide) (by decide) (by decide) (by decide)

/-- `rhoL`, `rhoR` agree on the middle ring `H_{(0,2,2)}`. -/
theorem rho_compat : rhoL.comp (twoStep sMinus (signedAction [sPlus] k012)).2.2 =
    rhoR.comp (iterated k012 [sPlus]).2.1 :=
  ringHom_ext_k022 _ (by decide) _ _

/-- The cap `H^{(-1)(+1)}_{(0,1,2)} = H_{(0,1,2,2)} ⊗_{H_{(0,2,2)}} H_{(0,1,2,2)} →
H_{(0,1,2)}`,
`x ⊗ y ↦ rhoL x · rhoR y` (a ring map, since here the pushforward is along an isomorphism). -/
def capHom : (iterated k012 [sMinus, sPlus]).1 →+* Cohomology k012 :=
  letI := (twoStep sMinus (signedAction [sPlus] k012)).2.2.toAlgebra
  letI := (iterated k012 [sPlus]).2.1.toAlgebra
  letI := (rhoR.comp (iterated k012 [sPlus]).2.1).toAlgebra
  haveI : IsScalarTower (RingOf (signedAction [sPlus] k012)) (RingOf (signedAction [sPlus] k012))
    (twoStep sMinus (signedAction [sPlus] k012)).1 := ⟨fun x y z => mul_smul x y z⟩
  haveI : IsScalarTower (RingOf (signedAction [sPlus] k012)) (RingOf (signedAction [sPlus] k012))
    (Cohomology k012) := ⟨fun x y z => mul_smul x y z⟩
  (Algebra.TensorProduct.lift
    ({ rhoL with commutes' := fun b => RingHom.congr_fun rho_compat b } :
      (twoStep sMinus (signedAction [sPlus] k012)).1 →ₐ[RingOf (signedAction [sPlus] k012)]
        Cohomology k012)
    ({ rhoR with commutes' := fun _ => rfl } :
      (iterated k012 [sPlus]).1 →ₐ[RingOf (signedAction [sPlus] k012)] Cohomology k012)
    fun _ _ => Commute.all _ _).toRingHom

/-- `capHom` on pure tensors. -/
theorem capHom_tmul (x : (twoStep sMinus (signedAction [sPlus] k012)).1)
    (y : (twoStep sPlus (some k012)).1) :
    letI := (twoStep sMinus (signedAction [sPlus] k012)).2.2.toAlgebra
    letI := (iterated k012 [sPlus]).2.1.toAlgebra
    capHom (x ⊗ₜ[RingOf (signedAction [sPlus] k012)] y) = rhoL x * rhoR y := by
  unfold capHom
  dsimp only
  let _ := (twoStep sMinus (signedAction [sPlus] k012)).2.2.toAlgebra
  let _ := (iterated k012 [sPlus]).2.1.toAlgebra
  let _ := (rhoR.comp (iterated k012 [sPlus]).2.1).toAlgebra
  have : IsScalarTower (RingOf (signedAction [sPlus] k012)) (RingOf (signedAction [sPlus] k012))
    (twoStep sMinus (signedAction [sPlus] k012)).1 := ⟨fun x y z => mul_smul x y z⟩
  have : IsScalarTower (RingOf (signedAction [sPlus] k012)) (RingOf (signedAction [sPlus] k012))
    (Cohomology k012) := ⟨fun x y z => mul_smul x y z⟩
  exact Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- `rhoL` restricts to the identity on the left ring `H_{(0,1,2)}`. -/
theorem rhoL_forget (a : MvPolynomial (Fin 2 × ℕ) ℚ) :
    rhoL ((twoStep sMinus (signedAction [sPlus] k012)).2.1 (Ideal.Quotient.mk _ a)) =
      Ideal.Quotient.mk (relations k012) a := by
  refine RingHom.congr_fun (MvPolynomial.ringHom_ext (fun q => ?_) fun v => ?_ :
    (rhoL.comp (twoStep sMinus (signedAction [sPlus] k012)).2.1).comp
      (Ideal.Quotient.mk _) = Ideal.Quotient.mk (relations k012)) a
  · exact RingHom.congr_fun (RingHom.ext_rat (R := Cohomology k012)
      (((rhoL.comp (twoStep sMinus (signedAction [sPlus] k012)).2.1).comp
        (Ideal.Quotient.mk _)).comp C) ((Ideal.Quotient.mk (relations k012)).comp C)) q
  · rw [RingHom.comp_apply, RingHom.comp_apply]
    unfold twoStep
    dsimp only
    split
    · exact absurd ‹_› (by decide)
    · rw [forget_mk_X, drop_mk]; exact forget_drop _ (by decide) _ rfl v

/-- `rhoR` restricts to the identity on the right ring `H_{(0,1,2)}`. -/
theorem rhoR_forget (b : Cohomology k012) :
    rhoR ((twoStep sPlus (some k012)).2.2 b) = b := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine RingHom.congr_fun (MvPolynomial.ringHom_ext (fun q => ?_) fun v => ?_ :
    (rhoR.comp (twoStep sPlus (some k012)).2.2).comp
      (Ideal.Quotient.mk _) = Ideal.Quotient.mk (relations k012)) a
  · exact RingHom.congr_fun (RingHom.ext_rat (R := Cohomology k012)
      (((rhoR.comp (twoStep sPlus (some k012)).2.2).comp
        (Ideal.Quotient.mk _)).comp C) ((Ideal.Quotient.mk (relations k012)).comp C)) q
  · rw [RingHom.comp_apply, RingHom.comp_apply]
    unfold twoStep
    dsimp only
    split
    · rw [forget_mk_X, drop_mk]; exact forget_drop _ (by decide) _ rfl v
    · exact absurd ‹_› (by decide)

/-- `rhoL (ξ^a) = x_{2,1}^a`. -/
theorem rhoL_letter (a : ℕ) :
    rhoL (letterDiagram sMinus (signedAction [sPlus] k012) (a, 1)) =
      Ideal.Quotient.mk (relations k012) (X (1, 0)) ^ a := by
  simp only [letterDiagram, map_one, mul_one, map_pow]
  show drop _ k012 _ _ _ _ (Ideal.Quotient.mk _ (X _)) ^ _ = _
  rw [drop_mk, aeval_X]
  rfl

/-- `rhoR (ξ^b) = x_{2,1}^b`. -/
theorem rhoR_letter (b : ℕ) :
    rhoR (letterDiagram sPlus (some k012) (b, 1)) =
      Ideal.Quotient.mk (relations k012) (X (1, 0)) ^ b := by
  simp only [letterDiagram, map_one, mul_one, map_pow]
  show drop _ k012 _ _ _ _ (Ideal.Quotient.mk _ (X _)) ^ _ = _
  rw [drop_mk, aeval_X]
  rfl

/-- `x_{2,1}^n = capValue (0,1,2) 0 true n` (`1`, `-x_{1,1}`, then `0`). -/
theorem capValue_k012 (n : ℕ) :
    Ideal.Quotient.mk (relations k012) (X (1, 0)) ^ n = capValue k012 0 true n := by
  have he : capExponent k012 0 true n = n := by
    simp only [capExponent, Nat.reduceAdd, Fin.isValue, Fin.succ_zero_eq_one, Fin.castSucc_one,
        Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_one, Fin.succ_one_eq_two,
        Matrix.cons_val, Nat.cast_ofNat, Int.reduceSub, Fin.castSucc_zero, CharP.cast_eq_zero,
        zero_sub, Int.reduceNeg, Bool.cond_self, add_neg_cancel_right]
  have hu : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hb : blockChern k012 0 = 1 + Polynomial.C (X (0, 0)) * Polynomial.X := by
    simp only [Nat.reduceAdd, blockChern, blockSize, Fin.isValue, Fin.succ_zero_eq_one,
        Matrix.cons_val_one, Matrix.cons_val_zero, Fin.castSucc_zero, tsub_zero, Finset.range_one,
        Finset.sum_singleton, zero_add, pow_one]
  rw [capValue, he, if_neg (by omega), Int.toNat_natCast, dualGen]
  simp only [cupBlock, Bool.not_true, cond_false, Fin.succ_zero_eq_one, hu,
    Finset.prod_singleton, hb]
  have h1 := w1
  have h2 := w2
  rw [map_add] at h1
  rw [map_mul] at h2
  rcases n with _ | _ | n
  · simp only [Nat.reduceAdd, Fin.isValue, pow_zero, Int.reduceNeg, Polynomial.coeff_add,
      Polynomial.coeff_one_zero, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero,
      Polynomial.coeff_X_zero, mul_zero, add_zero, map_one, one_smul]
  · simp only [Nat.reduceAdd, Fin.isValue, eq_neg_of_add_eq_zero_right h1, zero_add, pow_one,
      Int.reduceNeg, Polynomial.coeff_add, Polynomial.coeff_one, one_ne_zero, ↓reduceIte,
      Polynomial.coeff_mul_X, Polynomial.coeff_C_zero, neg_smul, one_smul]
  · have : Ideal.Quotient.mk (relations k012) (X ((1 : Fin 2), 0)) ^ 2 = 0 := by
      linear_combination (Ideal.Quotient.mk (relations k012) (X ((1 : Fin 2), 0))) * h1 - h2
    rw [show n + 1 + 1 = n + 2 from rfl, pow_add, this, mul_zero]
    simp only [Nat.reduceAdd, Int.reduceNeg, Fin.isValue, Polynomial.coeff_add,
        Polynomial.coeff_one, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
        Polynomial.coeff_mul_X, Polynomial.coeff_C_succ, add_zero, map_zero, smul_zero]

/-- `capHom` restricts to the identity on the left ring. -/
theorem capHom_left (a : MvPolynomial (Fin 2 × ℕ) ℚ) :
    capHom ((iterated k012 [sMinus, sPlus]).2.1 (Ideal.Quotient.mk _ a)) =
      Ideal.Quotient.mk (relations k012) a := by
  have := capHom_tmul ((twoStep sMinus (signedAction [sPlus] k012)).2.1
    (Ideal.Quotient.mk _ a)) 1
  rw [map_one, mul_one, rhoL_forget] at this
  exact this

/-- `capHom` restricts to the identity on the right ring. -/
theorem capHom_right (b : Cohomology k012) :
    capHom ((iterated k012 [sMinus, sPlus]).2.2 b) = b := by
  have := capHom_tmul 1 ((twoStep sPlus (some k012)).2.2 b)
  rw [map_one, one_mul, rhoR_forget] at this
  exact this

/-- The image under `Γ_2` of the counter-clockwise cap `F E 1_0 → 1_0` of `sl_2` at `N = 2`,
`k = (0, 1, 2)`, `λ = 0` (Khovanov–Lauda III, Definition 6.1, (6.4)): `H_k = H*(P¹)`, the cap
`H_{(0,1,2,2)} ⊗_{H_{(0,2,2)}} H_{(0,1,2,2)} → H*(P¹)`,
`ξ^a ⊗ ξ^b ↦ (-1)^{a+b} x̄(k)_{2,a+b}`. -/
def capImageP1 : CapImage k012 0 true where
  toHom := capHom.toAddMonoidHom
  isBimod := ⟨fun a x => by
      change capHom ((iterated k012 [sMinus, sPlus]).2.1 (Ideal.Quotient.mk _ a) *
        show (iterated k012 [sMinus, sPlus]).1 from x) =
          Ideal.Quotient.mk (relations k012) a * capHom x
      rw [map_mul, capHom_left],
    fun b x => by
      change capHom ((iterated k012 [sMinus, sPlus]).2.2 b *
        show (iterated k012 [sMinus, sPlus]).1 from x) = b * capHom x
      rw [map_mul, capHom_right]⟩
  apply_xi a b := by
    let _ := (twoStep sMinus (signedAction [sPlus] k012)).2.2.toAlgebra
    let _ := (iterated k012 [sPlus]).2.1.toAlgebra
    change capHom (letterDiagram sMinus (signedAction [sPlus] k012) (a, 1) ⊗ₜ[RingOf
      (signedAction [sPlus] k012)] letterDiagram sPlus (some k012) (b, 1)) = _
    rw [capHom_tmul, rhoL_letter, rhoR_letter, ← pow_add, capValue_k012]

end CapP1

/-- The identity of `H_k` (degree `0`) is not a 2-morphism `H_k → H_k{2}`, which needs degree
`-2`: `1 ∈ H_k` has degree `0` and the degree-`(-2)` part of `H_k` is `0`. -/
theorem id_not_mem_twoMorphisms {r : ℕ} (k : DimSeq r) (hk : IsValid k) :
    AddMonoidHom.id (iterated k []).1 ∉ twoMorphisms k [] [] 0 2 := by
  rintro ⟨-, h⟩
  have h1 : (1 : (iterated k []).1) ∈ iteratedDeg k [] (0 - 0) :=
    ⟨1, isWeightedHomogeneous_one ℚ cohomWeight, map_one (Ideal.Quotient.mk (relations k))⟩
  obtain ⟨p, hp, hp1⟩ := h 0 1 h1
  have hc : constantCoeff p = 1 := by
    rw [← CapOne.aug_mk k hk p]
    exact (congrArg (CapOne.aug k hk) hp1).trans (map_one _)
  have h0 : coeff 0 p ≠ 0 := by rw [← constantCoeff_eq, hc]; exact one_ne_zero
  have := hp h0
  simp only [map_zero] at this
  omega

namespace CrossDown

open CapOne CapP1

/-- A ring map `H_K → ℚ[ε]` from values on the variables. -/
def liftD {m : ℕ} (K : DimSeq m) (hK : IsValid K) (φ : Fin (m + 1) × ℕ → DualNumber ℚ)
    (hw : (∏ j, blockChern K j).map (aeval φ).toRingHom = 1)
    (hv : ∀ j a, blockSize K j ≤ a → φ (j, a) = 0) : Cohomology K →+* DualNumber ℚ :=
  Ideal.Quotient.lift _ (aeval φ).toRingHom fun p hp => by
    rw [relations, if_pos hK] at hp
    refine (sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_) :
      _ ≤ RingHom.ker (aeval φ).toRingHom) hp
    · rintro _ ⟨g, hg, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, ← Polynomial.coeff_map, hw, Polynomial.coeff_one,
        if_neg hg.ne']
    · rintro _ ⟨j, a, hja, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
        hv j a hja]

/-- `liftD` on classes of polynomials. -/
theorem liftD_mk {m : ℕ} (K : DimSeq m) (hK : IsValid K) (φ : Fin (m + 1) × ℕ → DualNumber ℚ)
    (hw : (∏ j, blockChern K j).map (aeval φ).toRingHom = 1)
    (hv : ∀ j a, blockSize K j ≤ a → φ (j, a) = 0) (p : MvPolynomial (Fin (m + 1) × ℕ) ℚ) :
    liftD K hK φ hw hv (Ideal.Quotient.mk _ p) = aeval φ p := rfl

/-- `(1 + ε t)(1 - ε t) = 1`. -/
theorem eps_pair : (1 + Polynomial.C (DualNumber.eps : DualNumber ℚ) * Polynomial.X) *
    (1 + -Polynomial.C (DualNumber.eps : DualNumber ℚ) * Polynomial.X) = 1 := by
  have h : Polynomial.C (DualNumber.eps : DualNumber ℚ) * Polynomial.C DualNumber.eps = 0 := by
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  calc _ = 1 - (Polynomial.C (DualNumber.eps : DualNumber ℚ) * Polynomial.C DualNumber.eps) *
        Polynomial.X ^ 2 := by ring
    _ = 1 := by rw [h, zero_mul, sub_zero]

/-- Values on `H_{(0,0,1,2)}`: `x_{2,1} ↦ ε`, `x_{3,1} ↦ -ε`. -/
def phiL (v : Fin 3 × ℕ) : DualNumber ℚ :=
  if v.2 = 0 then (if v.1 = 1 then DualNumber.eps else if v.1 = 2 then -DualNumber.eps else 0)
  else 0

/-- Values on `H_{(0,1,2,2)}`: `x_{1,1} ↦ ε`, `x_{2,1} ↦ -ε`. -/
def phiR (v : Fin 3 × ℕ) : DualNumber ℚ :=
  if v.2 = 0 then (if v.1 = 0 then DualNumber.eps else if v.1 = 1 then -DualNumber.eps else 0)
  else 0

/-- `phiL` kills the Whitney relations of `(0, 0, 1, 2)`. -/
theorem phiL_w (K : DimSeq 2) (hK : K = ![0, 0, 1, 2]) :
    (∏ j, blockChern K j).map (aeval phiL).toRingHom = 1 := by
  subst hK
  simp only [AlgHom.toRingHom_eq_coe, Nat.reduceAdd, blockChern, blockSize, Nat.succ_eq_add_one,
      Matrix.cons_val_succ, Fin.prod_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Fin.castSucc_zero, tsub_self, Finset.range_zero, Finset.sum_empty, add_zero,
      Matrix.cons_val_one, Fin.castSucc_one, tsub_zero, Finset.range_one, Finset.sum_singleton,
      zero_add, pow_one, one_mul, Matrix.cons_val, Fin.reduceCastSucc, Nat.add_one_sub_one,
      Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one, Polynomial.map_C, RingHom.coe_coe,
      aeval_X, phiL, ↓reduceIte, Polynomial.map_X, Fin.reduceEq, map_neg, eps_pair]

/-- `phiR` kills the Whitney relations of `(0, 1, 2, 2)`. -/
theorem phiR_w (K : DimSeq 2) (hK : K = ![0, 1, 2, 2]) :
    (∏ j, blockChern K j).map (aeval phiR).toRingHom = 1 := by
  subst hK
  simp only [AlgHom.toRingHom_eq_coe, Nat.reduceAdd, blockChern, blockSize, Nat.succ_eq_add_one,
      Matrix.cons_val_succ, Fin.prod_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Fin.castSucc_zero, tsub_zero, Finset.range_one, Finset.sum_singleton, zero_add, pow_one,
      Matrix.cons_val_one, Fin.castSucc_one, Nat.add_one_sub_one, Matrix.cons_val,
      Fin.reduceCastSucc, tsub_self, Finset.range_zero, Finset.sum_empty, add_zero, mul_one,
      Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one, Polynomial.map_C, RingHom.coe_coe,
      aeval_X, phiR, ↓reduceIte, Polynomial.map_X, one_ne_zero, map_neg, eps_pair]

/-- `phiL` kills the variables above the block sizes of `(0, 0, 1, 2)`. -/
theorem phiL_v (K : DimSeq 2) (hK : K = ![0, 0, 1, 2]) (j : Fin 3) (a : ℕ)
    (h : blockSize K j ≤ a) : phiL (j, a) = 0 := by
  subst hK
  fin_cases j <;> rcases a with _ | a <;> simp_all only [blockSize, Nat.succ_eq_add_one,
      Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Fin.succ_zero_eq_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, Fin.castSucc_zero, tsub_self, Std.le_refl, phiL, ↓reduceIte,
      zero_ne_one, Fin.reduceEq, zero_le, Nat.add_eq_zero_iff, one_ne_zero, and_false, Fin.mk_one,
      Fin.succ_one_eq_two, Matrix.cons_val, Fin.castSucc_one, tsub_zero, nonpos_iff_eq_zero,
      le_add_iff_nonneg_left, Fin.reduceFinMk, Fin.reduceSucc, Fin.reduceCastSucc,
      Nat.add_one_sub_one]

/-- `phiR` kills the variables above the block sizes of `(0, 1, 2, 2)`. -/
theorem phiR_v (K : DimSeq 2) (hK : K = ![0, 1, 2, 2]) (j : Fin 3) (a : ℕ)
    (h : blockSize K j ≤ a) : phiR (j, a) = 0 := by
  subst hK
  fin_cases j <;> rcases a with _ | a <;> simp_all only [blockSize, Nat.succ_eq_add_one,
      Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Fin.succ_zero_eq_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, Fin.castSucc_zero, tsub_zero, nonpos_iff_eq_zero, one_ne_zero,
      le_add_iff_nonneg_left, zero_le, phiR, Nat.add_eq_zero_iff, and_false, ↓reduceIte, Fin.mk_one,
      Fin.succ_one_eq_two, Matrix.cons_val, Fin.castSucc_one, Nat.add_one_sub_one, Fin.reduceFinMk,
      Fin.reduceSucc, Fin.reduceCastSucc, tsub_self, Std.le_refl, Fin.reduceEq]

/-- The dimension sequence `(0, 2, 2)` of `sl_2` at `N = 2` (`λ = 2`). -/
abbrev k022 : DimSeq 1 := ![0, 2, 2]

/-- `H^{-1}_{(0,1,2)} = H_{(0,0,1,2)} ≅ H*(P¹) → ℚ[ε]`, `ξ ↦ ε`. -/
abbrev dL : (twoStep sMinus (signedAction [sMinus] k022)).1 →+* DualNumber ℚ :=
  liftD _ (by decide) phiL (phiL_w _ (by decide)) (phiL_v _ (by decide))

/-- `H^{-1}_{(0,2,2)} = H_{(0,1,2,2)} ≅ H*(P¹) → ℚ[ε]`, `ξ ↦ -ε`. -/
abbrev dR : (twoStep sMinus (some k022)).1 →+* DualNumber ℚ :=
  liftD _ (by decide) phiR (phiR_w _ (by decide)) (phiR_v _ (by decide))

/-- `phiL`, `phiR` agree on the pullbacks of the variables of
`H_{(0,1,2)}`. -/
theorem forgetVar_L (K : DimSeq 2) (hK : K = ![0, 0, 1, 2]) (c : Fin 2) (hc : c = 0)
    (v : Fin 2 × ℕ) (K' : DimSeq 2) (hK' : K' = ![0, 1, 2, 2]) (c' : Fin 2) (hc' : c' = 1) :
    aeval phiL (forgetVar K c v) = aeval phiR (forgetVar K' c' v) := by
  subst hK hc hK' hc'
  obtain ⟨j, a⟩ := v
  fin_cases j <;> rcases a with _ | a <;>
    simp only [forgetVar, Nat.reduceAdd, Fin.zero_eta, Fin.isValue, ↓reduceIte, blockChern,
        blockSize, Nat.succ_eq_add_one, Fin.castSucc_zero, Fin.succ_zero_eq_one,
        Matrix.cons_val_one, Matrix.cons_val_zero, tsub_self, Finset.range_zero, Finset.sum_empty,
        add_zero, Fin.succ_one_eq_two, Matrix.cons_val, Fin.castSucc_one, tsub_zero,
        Finset.range_one, Finset.sum_singleton, zero_add, pow_one, one_mul, Polynomial.coeff_add,
        Polynomial.coeff_one, one_ne_zero, Polynomial.coeff_mul_X, Polynomial.coeff_C_zero, aeval_X,
        phiL, zero_ne_one, ne_eq, not_false_eq_true, Fin.succAbove_ne_zero_zero, phiR,
        Nat.add_eq_zero_iff, and_false, and_self, Polynomial.coeff_C_succ, map_zero, Fin.mk_one,
        Fin.zero_succAbove, Fin.reduceEq, Nat.add_one_sub_one, Fin.reduceSucc, Fin.reduceCastSucc,
        mul_one]

/-- `H^{-1}_k` as the one-letter iterated bimodule. -/
theorem iter_one (b : RingOf (signedAction [sMinus] k022)) :
    (iterated k022 [sMinus]).2.1 b = (twoStep sMinus (some k022)).2.1 b := rfl

/-- `dL`, `dR` agree on the middle ring `H_{(0,1,2)}`. -/
theorem d_compat : dL.comp (twoStep sMinus (signedAction [sMinus] k022)).2.2 =
    dR.comp (iterated k022 [sMinus]).2.1 := by
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun q => ?_) fun v => ?_)
  · exact RingHom.congr_fun (RingHom.ext_rat (R := DualNumber ℚ)
      (((dL.comp (twoStep sMinus (signedAction [sMinus] k022)).2.2).comp
        (Ideal.Quotient.mk _)).comp C)
      (((dR.comp (iterated k022 [sMinus]).2.1).comp (Ideal.Quotient.mk _)).comp C)) q
  · show dL ((twoStep sMinus (signedAction [sMinus] k022)).2.2 (Ideal.Quotient.mk _ (X v))) =
      dR ((twoStep sMinus (some k022)).2.1 (Ideal.Quotient.mk _ (X v)))
    unfold twoStep
    simp only [dif_neg (show ¬ (sMinus : ℤˣ × Fin 1).1 = 1 by decide), forget_mk_X]
    exact (liftD_mk _ _ _ _ _ _).trans ((forgetVar_L _ (by decide) _ rfl v _ (by decide) _
      rfl).trans (liftD_mk _ _ _ _ _ _).symm)

/-- The bimodule
`H^{(-1)(-1)}_{(0,2,2)} = H_{(0,0,1,2)} ⊗_{H_{(0,1,2)}} H_{(0,1,2,2)}`. -/
abbrev M : Type := (iterated k022 [sMinus, sMinus]).1

/-- The ring map `H^{(-1)(-1)}_{(0,2,2)} → ℚ[ε]`, `x ⊗ y ↦ dL x · dR y`. -/
def Theta : M →+* DualNumber ℚ :=
  letI := (twoStep sMinus (signedAction [sMinus] k022)).2.2.toAlgebra
  letI := (iterated k022 [sMinus]).2.1.toAlgebra
  letI := (dR.comp (iterated k022 [sMinus]).2.1).toAlgebra
  haveI : IsScalarTower (RingOf (signedAction [sMinus] k022)) (RingOf (signedAction [sMinus] k022))
    (twoStep sMinus (signedAction [sMinus] k022)).1 := ⟨fun x y z => mul_smul x y z⟩
  haveI : IsScalarTower (RingOf (signedAction [sMinus] k022)) (RingOf (signedAction [sMinus] k022))
    (DualNumber ℚ) := ⟨fun x y z => mul_smul x y z⟩
  (Algebra.TensorProduct.lift
    ({ dL with commutes' := fun b => RingHom.congr_fun d_compat b } :
      (twoStep sMinus (signedAction [sMinus] k022)).1 →ₐ[RingOf (signedAction [sMinus] k022)]
        DualNumber ℚ)
    ({ dR with commutes' := fun _ => rfl } :
      (iterated k022 [sMinus]).1 →ₐ[RingOf (signedAction [sMinus] k022)] DualNumber ℚ)
    fun _ _ => Commute.all _ _).toRingHom

/-- `Theta` on pure tensors. -/
theorem Theta_tmul (x : (twoStep sMinus (signedAction [sMinus] k022)).1)
    (y : (twoStep sMinus (some k022)).1) :
    letI := (twoStep sMinus (signedAction [sMinus] k022)).2.2.toAlgebra
    letI := (iterated k022 [sMinus]).2.1.toAlgebra
    Theta (x ⊗ₜ[RingOf (signedAction [sMinus] k022)] y) = dL x * dR y := by
  unfold Theta
  dsimp only
  let _ := (twoStep sMinus (signedAction [sMinus] k022)).2.2.toAlgebra
  let _ := (iterated k022 [sMinus]).2.1.toAlgebra
  let _ := (dR.comp (iterated k022 [sMinus]).2.1).toAlgebra
  have : IsScalarTower (RingOf (signedAction [sMinus] k022)) (RingOf (signedAction [sMinus] k022))
    (twoStep sMinus (signedAction [sMinus] k022)).1 := ⟨fun x y z => mul_smul x y z⟩
  have : IsScalarTower (RingOf (signedAction [sMinus] k022)) (RingOf (signedAction [sMinus] k022))
    (DualNumber ℚ) := ⟨fun x y z => mul_smul x y z⟩
  exact Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- `ℚ → H^{(-1)(-1)}_{(0,2,2)}` through the right ring. -/
abbrev iota : ℚ →+* M :=
  (iterated k022 [sMinus, sMinus]).2.2.comp (algebraMap ℚ (Cohomology k022))

/-- The downward crossing on `H^{(-1)(-1)}_{(0,2,2)} ≅ H*(P¹)`: minus the `ε`-coefficient
of `Theta`, so `1 ↦ 0`, `ξ ⊗ 1 ↦ -1` (the divided difference). -/
def crossHom : M →+ M where
  toFun x := iota (-(Theta x).snd)
  map_zero' := by simp only [map_zero, TrivSqZeroExt.snd_zero, neg_zero]
  map_add' x y := by rw [map_add, TrivSqZeroExt.snd_add, neg_add, map_add]

/-- `Theta` on rationals. -/
theorem Theta_iota (c : ℚ) : Theta (iota c) = algebraMap ℚ (DualNumber ℚ) c :=
  RingHom.congr_fun (RingHom.ext_rat (Theta.comp iota) (algebraMap ℚ (DualNumber ℚ))) c

/-- `crossHom` is `ℚ`-linear. -/
theorem crossHom_iota_mul (c : ℚ) (x : M) : crossHom (iota c * x) = iota c * crossHom x := by
  change iota (-(Theta (iota c * x)).snd) = iota c * iota (-(Theta x).snd)
  rw [map_mul Theta, Theta_iota, ← Algebra.smul_def, TrivSqZeroExt.snd_smul, smul_eq_mul,
    ← mul_neg, map_mul]

/-- In `H_{(0,0,2)} = H*(Gr(0, 2)) = ℚ` every Chern class vanishes. -/
theorem k002_mk_X (K : DimSeq 1) (hK : K = ![0, 0, 2]) (v : Fin 2 × ℕ) :
    Ideal.Quotient.mk (relations K) (X v) = 0 := by
  subst hK
  rw [Ideal.Quotient.eq_zero_iff_mem, relations, if_pos (by decide)]
  obtain ⟨j, a⟩ := v
  fin_cases j
  · exact Ideal.mem_sup_right (Ideal.subset_span ⟨0, a, by simp only [blockSize,
      Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.succ_zero_eq_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, Fin.castSucc_zero, tsub_self, zero_le], rfl⟩)
  · rcases a with _ | _ | a
    · refine Ideal.mem_sup_left (Ideal.subset_span ⟨1, one_pos, ?_⟩)
      simp only [Nat.reduceAdd, Fin.mk_one, Fin.isValue, blockChern, blockSize, Nat.succ_eq_add_one,
          Matrix.cons_val_succ, Fin.prod_univ_two, Matrix.cons_val_zero, Fin.castSucc_zero,
          tsub_self, Finset.range_zero, Finset.sum_empty, add_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.castSucc_one, tsub_zero, Finset.sum_range_succ,
          Finset.range_one, Finset.sum_singleton, zero_add, pow_one, one_mul, Polynomial.coeff_add,
          Polynomial.coeff_one, one_ne_zero, ↓reduceIte, Polynomial.coeff_mul_X,
          Polynomial.coeff_C_zero, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          OfNat.one_ne_ofNat, mul_zero]
    · refine Ideal.mem_sup_left (Ideal.subset_span ⟨2, two_pos, ?_⟩)
      simp only [Nat.reduceAdd, Fin.mk_one, Fin.isValue, zero_add, blockChern, blockSize,
          Nat.succ_eq_add_one, Matrix.cons_val_succ, Fin.prod_univ_two, Matrix.cons_val_zero,
          Fin.castSucc_zero, tsub_self, Finset.range_zero, Finset.sum_empty, add_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.castSucc_one, tsub_zero,
          Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_one, one_mul,
          Polynomial.coeff_add, Polynomial.coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte,
          Polynomial.coeff_mul_X, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, mul_one]
    · exact Ideal.mem_sup_right (Ideal.subset_span ⟨1, a + 2, by simp only [blockSize,
        Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.succ_one_eq_two, Matrix.cons_val,
        Fin.castSucc_one, Matrix.cons_val_one, Matrix.cons_val_zero, tsub_zero,
        le_add_iff_nonneg_left, zero_le], rfl⟩)

/-- The left ring `H_{(0,0,2)} = ℚ` acts through `ℚ`. -/
theorem left_eq (a : MvPolynomial (Fin 2 × ℕ) ℚ) :
    (iterated k022 [sMinus, sMinus]).2.1 (Ideal.Quotient.mk _ a) = iota (constantCoeff a) := by
  refine RingHom.congr_fun (MvPolynomial.ringHom_ext (fun q => ?_) fun v => ?_ :
    ((iterated k022 [sMinus, sMinus]).2.1).comp (Ideal.Quotient.mk _) =
      iota.comp constantCoeff) a
  · exact RingHom.congr_fun (RingHom.ext_rat (R := M)
      ((((iterated k022 [sMinus, sMinus]).2.1).comp (Ideal.Quotient.mk _)).comp C)
      ((iota.comp constantCoeff).comp C)) q
  · rw [RingHom.comp_apply, k002_mk_X _ (by decide), map_zero, RingHom.comp_apply,
      constantCoeff_X, map_zero]

/-- The right ring `H_{(0,2,2)} = ℚ` acts through `ℚ`. -/
theorem right_eq (a : MvPolynomial (Fin 2 × ℕ) ℚ) :
    (iterated k022 [sMinus, sMinus]).2.2 (Ideal.Quotient.mk _ a) = iota (constantCoeff a) := by
  refine RingHom.congr_fun (MvPolynomial.ringHom_ext (fun q => ?_) fun v => ?_ :
    ((iterated k022 [sMinus, sMinus]).2.2).comp (Ideal.Quotient.mk (relations k022)) =
      iota.comp constantCoeff) a
  · exact RingHom.congr_fun (RingHom.ext_rat (R := M)
      ((((iterated k022 [sMinus, sMinus]).2.2).comp (Ideal.Quotient.mk _)).comp C)
      ((iota.comp constantCoeff).comp C)) q
  · rw [RingHom.comp_apply, k022_mk_X _ rfl, map_zero, RingHom.comp_apply,
      constantCoeff_X, map_zero]

/-- `crossHom` commutes with the left action. -/
theorem crossHom_left (a : MvPolynomial (Fin 2 × ℕ) ℚ) (x : M) :
    crossHom ((iterated k022 [sMinus, sMinus]).2.1 (Ideal.Quotient.mk _ a) * x) =
      (iterated k022 [sMinus, sMinus]).2.1 (Ideal.Quotient.mk _ a) * crossHom x := by
  rw [left_eq, crossHom_iota_mul]

/-- `crossHom` commutes with the right action. -/
theorem crossHom_right (b : Cohomology k022) (x : M) :
    crossHom ((iterated k022 [sMinus, sMinus]).2.2 b * x) =
      (iterated k022 [sMinus, sMinus]).2.2 b * crossHom x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [right_eq, crossHom_iota_mul]

/-- The strand diagram `ξ^p ⊗ ξ^q` of `H^{(-1)(-1)}_{(0,2,2)}`. -/
abbrev sd (p q : ℕ) : M := strandDiagram k022 [sMinus, sMinus] [(p, 1), (q, 1)]

/-- `dL ξ = ε`. -/
theorem dL_xi : dL (letterXi sMinus (signedAction [sMinus] k022)) = DualNumber.eps := by
  show liftD _ _ _ _ _ (Ideal.Quotient.mk _ (X _)) = _
  rw [liftD_mk, aeval_X]
  rfl

/-- `dR ξ = -ε`. -/
theorem dR_xi : dR (letterXi sMinus (some k022)) = -DualNumber.eps := by
  show liftD _ _ _ _ _ (Ideal.Quotient.mk _ (X _)) = _
  rw [liftD_mk, aeval_X]
  rfl

/-- `Theta (ξ^p ⊗ ξ^q) = ε^p (-ε)^q`. -/
theorem Theta_sd (p q : ℕ) :
    Theta (sd p q) = DualNumber.eps ^ p * (-DualNumber.eps) ^ q := by
  let _ := (twoStep sMinus (signedAction [sMinus] k022)).2.2.toAlgebra
  let _ := (iterated k022 [sMinus]).2.1.toAlgebra
  change Theta (letterDiagram sMinus (signedAction [sMinus] k022) (p, 1) ⊗ₜ[RingOf
    (signedAction [sMinus] k022)] letterDiagram sMinus (some k022) (q, 1)) = _
  rw [Theta_tmul]
  simp only [letterDiagram, map_one, mul_one, map_pow, dL_xi, dR_xi]

/-- The pullback of `x_{1,1}` to `H_{(0,0,1,2)}` is `x_{2,1}`. -/
theorem forgetVar_L0 (K : DimSeq 2) (hK : K = ![0, 0, 1, 2]) :
    forgetVar K 0 (0, 0) = X (1, 0) := by
  subst hK
  simp only [Nat.reduceAdd, forgetVar, Fin.isValue, ↓reduceIte, blockChern, blockSize,
      Nat.succ_eq_add_one, Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, tsub_self, Finset.range_zero, Finset.sum_empty, add_zero,
      Fin.succ_one_eq_two, Matrix.cons_val, Fin.castSucc_one, tsub_zero, Finset.range_one,
      Finset.sum_singleton, zero_add, pow_one, one_mul, Polynomial.coeff_add, Polynomial.coeff_one,
      one_ne_zero, Polynomial.coeff_mul_X, Polynomial.coeff_C_zero]

/-- The pullback of `x_{2,1}` to `H_{(0,1,2,2)}` is `x_{2,1}`. -/
theorem forgetVar_R1 (K : DimSeq 2) (hK : K = ![0, 1, 2, 2]) :
    forgetVar K 1 (1, 0) = X (1, 0) := by
  subst hK
  simp only [Nat.reduceAdd, forgetVar, Fin.isValue, ↓reduceIte, blockChern, blockSize,
      Nat.succ_eq_add_one, Fin.castSucc_one, Fin.succ_one_eq_two, Matrix.cons_val,
      Matrix.cons_val_one, Matrix.cons_val_zero, Nat.add_one_sub_one, Finset.range_one,
      Finset.sum_singleton, zero_add, pow_one, Fin.reduceSucc, Fin.reduceCastSucc, tsub_self,
      Finset.range_zero, Finset.sum_empty, add_zero, mul_one, Polynomial.coeff_add,
      Polynomial.coeff_one, one_ne_zero, Polynomial.coeff_mul_X, Polynomial.coeff_C_zero]

/-- `ξ` on the left strand is the pullback of `x_{1,1}` of `H_{(0,1,2)}`. -/
theorem beta_L : (twoStep sMinus (signedAction [sMinus] k022)).2.2
    (Ideal.Quotient.mk _ (X (0, 0))) = letterXi sMinus (signedAction [sMinus] k022) := by
  unfold twoStep
  simp only [dif_neg (show ¬ (sMinus : ℤˣ × Fin 1).1 = 1 by decide), forget_mk_X]
  exact congrArg (Ideal.Quotient.mk _) (forgetVar_L0 _ (by decide))

/-- `ξ` on the right strand is the pullback of `x_{2,1}` of `H_{(0,1,2)}`. -/
theorem beta_R : (iterated k022 [sMinus]).2.1 (Ideal.Quotient.mk _ (X (1, 0))) =
    letterXi sMinus (some k022) := by
  rw [iter_one]
  unfold twoStep
  simp only [dif_neg (show ¬ (sMinus : ℤˣ × Fin 1).1 = 1 by decide), forget,
    AlgHom.toRingHom_eq_coe]
  refine congrArg (Ideal.Quotient.mk _) ((aeval_X _ _).trans (forgetVar_R1 _ ?_))
  decide

/-- `x_{1,1} = -x_{2,1}` in `H_{(0,1,2)}`. -/
theorem mid_rel (K : DimSeq 1) (hK : K = ![0, 1, 2]) :
    Ideal.Quotient.mk (relations K) (X (0, 0)) = -Ideal.Quotient.mk (relations K) (X (1, 0)) := by
  subst hK
  have := w1
  rw [map_add] at this
  exact eq_neg_of_add_eq_zero_left this

/-- `x_{2,1}² = 0` in `H_{(0,1,2,2)}`. -/
theorem xiR_sq (K : DimSeq 2) (hK : K = ![0, 1, 2, 2]) :
    Ideal.Quotient.mk (relations K) (X (1, 0)) ^ 2 = 0 := by
  subst hK
  have h1 : Ideal.Quotient.mk (relations ![0, 1, 2, 2]) (X (0, 0) + X (1, 0)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, relations, if_pos (by decide)]
    refine Ideal.mem_sup_left (Ideal.subset_span ⟨1, one_pos, ?_⟩)
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, blockChern, blockSize,
        Matrix.cons_val_succ, Fin.prod_univ_three, Matrix.cons_val_zero, Fin.castSucc_zero,
        tsub_zero, Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Matrix.cons_val_one,
        Fin.castSucc_one, Nat.add_one_sub_one, Matrix.cons_val, Fin.reduceCastSucc, tsub_self,
        Finset.range_zero, Finset.sum_empty, add_zero, mul_one, coeff_pair]
  have h2 : Ideal.Quotient.mk (relations ![0, 1, 2, 2]) (X (0, 0) * X (1, 0)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, relations, if_pos (by decide)]
    refine Ideal.mem_sup_left (Ideal.subset_span ⟨2, two_pos, ?_⟩)
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, blockChern, blockSize,
        Matrix.cons_val_succ, Fin.prod_univ_three, Matrix.cons_val_zero, Fin.castSucc_zero,
        tsub_zero, Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Matrix.cons_val_one,
        Fin.castSucc_one, Nat.add_one_sub_one, Matrix.cons_val, Fin.reduceCastSucc, tsub_self,
        Finset.range_zero, Finset.sum_empty, add_zero, mul_one, coeff_pair]
  rw [map_add] at h1
  rw [map_mul] at h2
  linear_combination (Ideal.Quotient.mk (relations ![0, 1, 2, 2]) (X ((1 : Fin 3), 0))) * h1 - h2

/-- `ξ` on the left strand. -/
def xiL : (twoStep sMinus (signedAction [sMinus] k022)).1 :=
  letterXi sMinus (signedAction [sMinus] k022)

/-- `ξ` on the right strand. -/
def xiR : (iterated k022 [sMinus]).1 := letterXi sMinus (some k022)

/-- Pure tensors of `H^{(-1)(-1)}_{(0,2,2)}`. -/
def tm (x : (twoStep sMinus (signedAction [sMinus] k022)).1) (y : (iterated k022 [sMinus]).1) :
    M :=
  letI := (twoStep sMinus (signedAction [sMinus] k022)).2.2.toAlgebra
  letI := (iterated k022 [sMinus]).2.1.toAlgebra
  x ⊗ₜ[RingOf (signedAction [sMinus] k022)] y

/-- Products of pure tensors. -/
theorem tm_mul (x x' : (twoStep sMinus (signedAction [sMinus] k022)).1)
    (y y' : (iterated k022 [sMinus]).1) : tm x y * tm x' y' = tm (x * x') (y * y') := by
  let _ := (twoStep sMinus (signedAction [sMinus] k022)).2.2.toAlgebra
  let _ := (iterated k022 [sMinus]).2.1.toAlgebra
  exact Algebra.TensorProduct.tmul_mul_tmul _ _ _ _

/-- Powers of pure tensors. -/
theorem tm_pow (x : (twoStep sMinus (signedAction [sMinus] k022)).1)
    (y : (iterated k022 [sMinus]).1) (n : ℕ) : tm x y ^ n = tm (x ^ n) (y ^ n) := by
  let _ := (twoStep sMinus (signedAction [sMinus] k022)).2.2.toAlgebra
  let _ := (iterated k022 [sMinus]).2.1.toAlgebra
  exact Algebra.TensorProduct.tmul_pow _ _ _

/-- Negation in the right factor. -/
theorem tm_neg (x : (twoStep sMinus (signedAction [sMinus] k022)).1)
    (y : (iterated k022 [sMinus]).1) : tm x (-y) = -tm x y := by
  let _ := (twoStep sMinus (signedAction [sMinus] k022)).2.2.toAlgebra
  let _ := (iterated k022 [sMinus]).2.1.toAlgebra
  exact TensorProduct.tmul_neg _ _

/-- Zero in the right factor. -/
theorem tm_zero (x : (twoStep sMinus (signedAction [sMinus] k022)).1) : tm x 0 = 0 := by
  let _ := (twoStep sMinus (signedAction [sMinus] k022)).2.2.toAlgebra
  let _ := (iterated k022 [sMinus]).2.1.toAlgebra
  exact TensorProduct.tmul_zero _ _

/-- The middle ring passes across the tensor sign. -/
theorem tm_balance (b : RingOf (signedAction [sMinus] k022)) :
    tm ((twoStep sMinus (signedAction [sMinus] k022)).2.2 b) 1 =
      tm 1 ((iterated k022 [sMinus]).2.1 b) := by
  let _ := (twoStep sMinus (signedAction [sMinus] k022)).2.2.toAlgebra
  let _ := (iterated k022 [sMinus]).2.1.toAlgebra
  have h1 : (twoStep sMinus (signedAction [sMinus] k022)).2.2 b =
      b • (1 : (twoStep sMinus (signedAction [sMinus] k022)).1) := by
    rw [Algebra.smul_def, mul_one]; rfl
  have h2 : (iterated k022 [sMinus]).2.1 b = b • (1 : (iterated k022 [sMinus]).1) := by
    rw [Algebra.smul_def, mul_one]; rfl
  unfold tm
  rw [h1, h2]
  exact (TensorProduct.smul_tmul' b (1 : (twoStep sMinus (signedAction [sMinus] k022)).1)
    (1 : (iterated k022 [sMinus]).1)).symm.trans (TensorProduct.tmul_smul b
      (1 : (twoStep sMinus (signedAction [sMinus] k022)).1) (1 : (iterated k022 [sMinus]).1)).symm

/-- `ξ^p ⊗ ξ^q` as a pure tensor. -/
theorem sd_tm (p q : ℕ) : sd p q = tm (xiL ^ p) (xiR ^ q) := by
  change tm (letterDiagram sMinus (signedAction [sMinus] k022) (p, 1))
    (letterDiagram sMinus (some k022) (q, 1)) = _
  simp only [letterDiagram, map_one, mul_one]
  rfl

/-- `mid_rel` at the middle ring. -/
theorem mid_rel' : Ideal.Quotient.mk (relations ((signedAction [sMinus] k022).getD emptySeq))
    (X (0, 0)) = -Ideal.Quotient.mk _ (X (1, 0)) :=
  mid_rel _ (by decide)

/-- `ξ^p ⊗ ξ^q = (-t)^p t^q`, `t = 1 ⊗ ξ` (as `ξ ⊗ 1 = -(1 ⊗ ξ)`). -/
theorem sd_pow (p q : ℕ) : sd p q = (-sd 0 1) ^ p * sd 0 1 ^ q := by
  have h10 : sd 1 0 = -sd 0 1 := by
    rw [sd_tm, sd_tm, pow_one, pow_zero, pow_zero, pow_one, xiL, ← beta_L, tm_balance,
      mid_rel', map_neg, tm_neg, beta_R]
    rfl
  rw [← h10, sd_tm, sd_tm, sd_tm, tm_pow, tm_pow, tm_mul]
  simp only [pow_one, pow_zero, one_pow, mul_one, one_mul]

/-- `(1 ⊗ ξ)² = 0`. -/
theorem t_sq : sd 0 1 ^ 2 = 0 := by
  rw [sd_tm, tm_pow]
  simp only [pow_zero, pow_one, one_pow]
  rw [show xiR ^ 2 = 0 from xiR_sq _ (by decide), tm_zero]

/-- `ξ^p ⊗ ξ^q = 0` in degree `p + q ≥ 2`. -/
theorem sd_zero (p q : ℕ) (h : 2 ≤ p + q) : sd p q = 0 := by
  rw [sd_pow, neg_pow, mul_assoc, ← pow_add, show p + q = 2 + (p + q - 2) by omega, pow_add, t_sq,
    zero_mul, mul_zero]

/-- `ε^a (-ε)^b = 0` for `a + b ≥ 2`. -/
theorem eps_zero (a b : ℕ) (h : 2 ≤ a + b) :
    (DualNumber.eps : DualNumber ℚ) ^ a * (-DualNumber.eps) ^ b = 0 := by
  rw [neg_pow, mul_left_comm, ← pow_add, show a + b = 2 + (a + b - 2) by omega, pow_add, sq,
    DualNumber.eps_mul_eps, zero_mul, mul_zero]

/-- `crossHom` on `ξ^a ⊗ ξ^b`. -/
theorem crossHom_sd (a b : ℕ) :
    crossHom (sd a b) =
      iota (-(DualNumber.eps ^ a * (-DualNumber.eps) ^ b : DualNumber ℚ).snd) := by
  change iota (-(Theta (sd a b)).snd) = _
  rw [Theta_sd]

/-- The image under `Γ_2` of the downward `sl_2` crossing `F F 1_2 → F F 1_2` at
`N = 2`, `k = (0, 2, 2)` (Khovanov–Lauda III, Definition 6.2, (6.9)): on
`H^{(-1)(-1)}_k = H_{(0,0,1,2)} ⊗_{H_{(0,1,2)}} H_{(0,1,2,2)} ≅ H*(Fl(ℚ²))` the negated
divided difference, `1 ↦ 0`, `ξ ⊗ 1 ↦ -1`, `1 ⊗ ξ ↦ 1`. -/
def crossingImageDownP1 : CrossingImageDown k022 0 0 where
  toHom := crossHom
  isBimod := ⟨crossHom_left, crossHom_right⟩
  apply_xi a b _ := by
    change crossHom (sd a b) = _
    rw [crossHom_sd]
    simp only [crossingValueDown, if_pos]
    by_cases h : 3 ≤ a + b
    · rw [eps_zero a b (by omega), Finset.sum_eq_zero fun f hf => sd_zero _ _ (by
        simp only [Finset.mem_range] at hf; omega), Finset.sum_eq_zero fun f hf => sd_zero _ _ (by
        simp only [Finset.mem_range] at hf; omega)]
      simp only [TrivSqZeroExt.snd_zero, neg_zero, map_zero, Fin.isValue, sub_self]
    · obtain ⟨t, hs⟩ : ∃ t : M, ∀ p q, sd p q = (-1) ^ p * t ^ (p + q) :=
        ⟨sd 0 1, fun p q => by rw [sd_pow, neg_pow, mul_assoc, ← pow_add]⟩
      have ha : a ≤ 2 := by omega
      have hb : b ≤ 2 := by omega
      interval_cases a <;> interval_cases b <;> (try omega) <;>
        simp only [pow_zero, mul_one, TrivSqZeroExt.snd_one, neg_zero, map_zero, Fin.isValue,
            Finset.range_zero, add_zero, zero_tsub, hs, zero_add, one_mul, Finset.sum_empty,
            sub_self, pow_one, mul_neg, TrivSqZeroExt.snd_neg,
            DualNumber.snd_eps, neg_neg, map_one, Finset.range_one, tsub_self, Finset.sum_singleton,
            sub_zero, sq, neg_mul, DualNumber.eps_mul_eps, mul_zero, TrivSqZeroExt.snd_zero,
            Nat.add_one_sub_one, Finset.sum_range_succ, tsub_zero, neg_add_cancel, map_neg,
            zero_sub, Nat.reduceAdd]

end CrossDown

namespace CrossUp

open CapOne CapP1 CrossDown

/-- The dimension sequence `(0, 0, 2)` of `sl_2` at `N = 2` (`λ = -2`). -/
abbrev kUp : DimSeq 1 := ![0, 0, 2]

/-- `H^{+1}_{(0,1,2)} = H_{(0,1,2,2)} ≅ H*(P¹) → ℚ[ε]`, `ξ ↦ -ε`. -/
abbrev uL : (twoStep sPlus (signedAction [sPlus] kUp)).1 →+* DualNumber ℚ :=
  liftD _ (by decide) phiR (phiR_w _ (by decide)) (phiR_v _ (by decide))

/-- `H^{+1}_{(0,0,2)} = H_{(0,0,1,2)} ≅ H*(P¹) → ℚ[ε]`, `ξ ↦ ε`. -/
abbrev uR : (twoStep sPlus (some kUp)).1 →+* DualNumber ℚ :=
  liftD _ (by decide) phiL (phiL_w _ (by decide)) (phiL_v _ (by decide))

/-- `uL`, `uR` agree on the middle ring `H_{(0,1,2)}`. -/
theorem u_compat : uL.comp (twoStep sPlus (signedAction [sPlus] kUp)).2.2 =
    uR.comp (iterated kUp [sPlus]).2.1 := by
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun q => ?_) fun v => ?_)
  · exact RingHom.congr_fun (RingHom.ext_rat (R := DualNumber ℚ)
      (((uL.comp (twoStep sPlus (signedAction [sPlus] kUp)).2.2).comp
        (Ideal.Quotient.mk _)).comp C)
      (((uR.comp (iterated kUp [sPlus]).2.1).comp (Ideal.Quotient.mk _)).comp C)) q
  · show uL ((twoStep sPlus (signedAction [sPlus] kUp)).2.2 (Ideal.Quotient.mk _ (X v))) =
      uR ((twoStep sPlus (some kUp)).2.1 (Ideal.Quotient.mk _ (X v)))
    unfold twoStep
    simp only [↓reduceDIte, forget_mk_X]
    exact (liftD_mk _ _ _ _ _ _).trans ((forgetVar_L _ (by decide) _ rfl v _ (by decide) _
      rfl).symm.trans (liftD_mk _ _ _ _ _ _).symm)

/-- The bimodule
`H^{(+1)(+1)}_{(0,0,2)} = H_{(0,1,2,2)} ⊗_{H_{(0,1,2)}} H_{(0,0,1,2)}`. -/
abbrev MU : Type := (iterated kUp [sPlus, sPlus]).1

/-- The ring map `H^{(+1)(+1)}_{(0,0,2)} → ℚ[ε]`, `x ⊗ y ↦ uL x · uR y`. -/
def ThetaU : MU →+* DualNumber ℚ :=
  letI := (twoStep sPlus (signedAction [sPlus] kUp)).2.2.toAlgebra
  letI := (iterated kUp [sPlus]).2.1.toAlgebra
  letI := (uR.comp (iterated kUp [sPlus]).2.1).toAlgebra
  haveI : IsScalarTower (RingOf (signedAction [sPlus] kUp)) (RingOf (signedAction [sPlus] kUp))
    (twoStep sPlus (signedAction [sPlus] kUp)).1 := ⟨fun x y z => mul_smul x y z⟩
  haveI : IsScalarTower (RingOf (signedAction [sPlus] kUp)) (RingOf (signedAction [sPlus] kUp))
    (DualNumber ℚ) := ⟨fun x y z => mul_smul x y z⟩
  (Algebra.TensorProduct.lift
    ({ uL with commutes' := fun b => RingHom.congr_fun u_compat b } :
      (twoStep sPlus (signedAction [sPlus] kUp)).1 →ₐ[RingOf (signedAction [sPlus] kUp)]
        DualNumber ℚ)
    ({ uR with commutes' := fun _ => rfl } :
      (iterated kUp [sPlus]).1 →ₐ[RingOf (signedAction [sPlus] kUp)] DualNumber ℚ)
    fun _ _ => Commute.all _ _).toRingHom

/-- `ThetaU` on pure tensors. -/
theorem ThetaU_tmul (x : (twoStep sPlus (signedAction [sPlus] kUp)).1)
    (y : (twoStep sPlus (some kUp)).1) :
    letI := (twoStep sPlus (signedAction [sPlus] kUp)).2.2.toAlgebra
    letI := (iterated kUp [sPlus]).2.1.toAlgebra
    ThetaU (x ⊗ₜ[RingOf (signedAction [sPlus] kUp)] y) = uL x * uR y := by
  unfold ThetaU
  dsimp only
  let _ := (twoStep sPlus (signedAction [sPlus] kUp)).2.2.toAlgebra
  let _ := (iterated kUp [sPlus]).2.1.toAlgebra
  let _ := (uR.comp (iterated kUp [sPlus]).2.1).toAlgebra
  have : IsScalarTower (RingOf (signedAction [sPlus] kUp)) (RingOf (signedAction [sPlus] kUp))
    (twoStep sPlus (signedAction [sPlus] kUp)).1 := ⟨fun x y z => mul_smul x y z⟩
  have : IsScalarTower (RingOf (signedAction [sPlus] kUp)) (RingOf (signedAction [sPlus] kUp))
    (DualNumber ℚ) := ⟨fun x y z => mul_smul x y z⟩
  exact Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- `ℚ → H^{(+1)(+1)}_{(0,0,2)}` through the right ring. -/
abbrev iotaU : ℚ →+* MU :=
  (iterated kUp [sPlus, sPlus]).2.2.comp (algebraMap ℚ (Cohomology kUp))

/-- The upward crossing on `H^{(+1)(+1)}_{(0,0,2)} ≅ H*(Fl(ℚ²))`: minus the `ε`-coefficient
of `ThetaU`, so `1 ↦ 0`, `ξ ⊗ 1 ↦ 1` (the divided difference). -/
def crossHomU : MU →+ MU where
  toFun x := iotaU (-(ThetaU x).snd)
  map_zero' := by simp only [map_zero, TrivSqZeroExt.snd_zero, neg_zero]
  map_add' x y := by rw [map_add, TrivSqZeroExt.snd_add, neg_add, map_add]

/-- `ThetaU` on rationals. -/
theorem ThetaU_iota (c : ℚ) : ThetaU (iotaU c) = algebraMap ℚ (DualNumber ℚ) c :=
  RingHom.congr_fun (RingHom.ext_rat (ThetaU.comp iotaU) (algebraMap ℚ (DualNumber ℚ))) c

/-- `crossHomU` is `ℚ`-linear. -/
theorem crossHomU_iota_mul (c : ℚ) (x : MU) :
    crossHomU (iotaU c * x) = iotaU c * crossHomU x := by
  change iotaU (-(ThetaU (iotaU c * x)).snd) = iotaU c * iotaU (-(ThetaU x).snd)
  rw [map_mul ThetaU, ThetaU_iota, ← Algebra.smul_def, TrivSqZeroExt.snd_smul, smul_eq_mul,
    ← mul_neg, map_mul]

/-- The left ring `H_{(0,2,2)} = ℚ` acts through `ℚ`. -/
theorem left_eqU (a : MvPolynomial (Fin 2 × ℕ) ℚ) :
    (iterated kUp [sPlus, sPlus]).2.1 (Ideal.Quotient.mk _ a) = iotaU (constantCoeff a) := by
  refine RingHom.congr_fun (MvPolynomial.ringHom_ext (fun q => ?_) fun v => ?_ :
    ((iterated kUp [sPlus, sPlus]).2.1).comp (Ideal.Quotient.mk _) =
      iotaU.comp constantCoeff) a
  · exact RingHom.congr_fun (RingHom.ext_rat (R := MU)
      ((((iterated kUp [sPlus, sPlus]).2.1).comp (Ideal.Quotient.mk _)).comp C)
      ((iotaU.comp constantCoeff).comp C)) q
  · rw [RingHom.comp_apply, k022_mk_X _ (by decide), map_zero, RingHom.comp_apply,
      constantCoeff_X, map_zero]

/-- The right ring `H_{(0,0,2)} = ℚ` acts through `ℚ`. -/
theorem right_eqU (a : MvPolynomial (Fin 2 × ℕ) ℚ) :
    (iterated kUp [sPlus, sPlus]).2.2 (Ideal.Quotient.mk _ a) = iotaU (constantCoeff a) := by
  refine RingHom.congr_fun (MvPolynomial.ringHom_ext (fun q => ?_) fun v => ?_ :
    ((iterated kUp [sPlus, sPlus]).2.2).comp (Ideal.Quotient.mk (relations kUp)) =
      iotaU.comp constantCoeff) a
  · exact RingHom.congr_fun (RingHom.ext_rat (R := MU)
      ((((iterated kUp [sPlus, sPlus]).2.2).comp (Ideal.Quotient.mk _)).comp C)
      ((iotaU.comp constantCoeff).comp C)) q
  · rw [RingHom.comp_apply, k002_mk_X _ rfl, map_zero, RingHom.comp_apply,
      constantCoeff_X, map_zero]

/-- `crossHomU` commutes with the left action. -/
theorem crossHomU_left (a : MvPolynomial (Fin 2 × ℕ) ℚ) (x : MU) :
    crossHomU ((iterated kUp [sPlus, sPlus]).2.1 (Ideal.Quotient.mk _ a) * x) =
      (iterated kUp [sPlus, sPlus]).2.1 (Ideal.Quotient.mk _ a) * crossHomU x := by
  rw [left_eqU, crossHomU_iota_mul]

/-- `crossHomU` commutes with the right action. -/
theorem crossHomU_right (b : Cohomology kUp) (x : MU) :
    crossHomU ((iterated kUp [sPlus, sPlus]).2.2 b * x) =
      (iterated kUp [sPlus, sPlus]).2.2 b * crossHomU x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [right_eqU, crossHomU_iota_mul]

/-- The strand diagram `ξ^p ⊗ ξ^q` of `H^{(+1)(+1)}_{(0,0,2)}`. -/
abbrev sdU (p q : ℕ) : MU := strandDiagram kUp [sPlus, sPlus] [(p, 1), (q, 1)]

/-- `uL ξ = -ε`. -/
theorem uL_xi : uL (letterXi sPlus (signedAction [sPlus] kUp)) = -DualNumber.eps := by
  show liftD _ _ _ _ _ (Ideal.Quotient.mk _ (X _)) = _
  rw [liftD_mk, aeval_X]
  rfl

/-- `uR ξ = ε`. -/
theorem uR_xi : uR (letterXi sPlus (some kUp)) = DualNumber.eps := by
  show liftD _ _ _ _ _ (Ideal.Quotient.mk _ (X _)) = _
  rw [liftD_mk, aeval_X]
  rfl

/-- `ThetaU (ξ^p ⊗ ξ^q) = (-ε)^p ε^q`. -/
theorem ThetaU_sd (p q : ℕ) :
    ThetaU (sdU p q) = (-DualNumber.eps) ^ p * DualNumber.eps ^ q := by
  let _ := (twoStep sPlus (signedAction [sPlus] kUp)).2.2.toAlgebra
  let _ := (iterated kUp [sPlus]).2.1.toAlgebra
  change ThetaU (letterDiagram sPlus (signedAction [sPlus] kUp) (p, 1) ⊗ₜ[RingOf
    (signedAction [sPlus] kUp)] letterDiagram sPlus (some kUp) (q, 1)) = _
  rw [ThetaU_tmul]
  simp only [letterDiagram, map_one, mul_one, map_pow, uL_xi, uR_xi]

/-- `ξ` on the left strand is the pullback of `x_{2,1}` of `H_{(0,1,2)}`. -/
theorem betaU_L : (twoStep sPlus (signedAction [sPlus] kUp)).2.2
    (Ideal.Quotient.mk _ (X (1, 0))) = letterXi sPlus (signedAction [sPlus] kUp) := by
  unfold twoStep
  simp only [↓reduceDIte, forget_mk_X]
  exact congrArg (Ideal.Quotient.mk _) (forgetVar_R1 _ (by decide))

/-- `ξ` on the right strand is the pullback of `x_{1,1}` of `H_{(0,1,2)}`. -/
theorem betaU_R : (iterated kUp [sPlus]).2.1 (Ideal.Quotient.mk _ (X (0, 0))) =
    letterXi sPlus (some kUp) := by
  show (twoStep sPlus (some kUp)).2.1 _ = _
  unfold twoStep
  simp only [↓reduceDIte]
  refine congrArg (Ideal.Quotient.mk _) ((aeval_X _ _).trans (forgetVar_L0 _ ?_))
  decide

/-- `ξ` on the left strand. -/
def xiLU : (twoStep sPlus (signedAction [sPlus] kUp)).1 :=
  letterXi sPlus (signedAction [sPlus] kUp)

/-- `ξ` on the right strand. -/
def xiRU : (iterated kUp [sPlus]).1 := letterXi sPlus (some kUp)

/-- Pure tensors of `H^{(+1)(+1)}_{(0,0,2)}`. -/
def tmU (x : (twoStep sPlus (signedAction [sPlus] kUp)).1) (y : (iterated kUp [sPlus]).1) :
    MU :=
  letI := (twoStep sPlus (signedAction [sPlus] kUp)).2.2.toAlgebra
  letI := (iterated kUp [sPlus]).2.1.toAlgebra
  x ⊗ₜ[RingOf (signedAction [sPlus] kUp)] y

/-- Products of pure tensors. -/
theorem tmU_mul (x x' : (twoStep sPlus (signedAction [sPlus] kUp)).1)
    (y y' : (iterated kUp [sPlus]).1) : tmU x y * tmU x' y' = tmU (x * x') (y * y') := by
  let _ := (twoStep sPlus (signedAction [sPlus] kUp)).2.2.toAlgebra
  let _ := (iterated kUp [sPlus]).2.1.toAlgebra
  exact Algebra.TensorProduct.tmul_mul_tmul _ _ _ _

/-- Powers of pure tensors. -/
theorem tmU_pow (x : (twoStep sPlus (signedAction [sPlus] kUp)).1)
    (y : (iterated kUp [sPlus]).1) (n : ℕ) : tmU x y ^ n = tmU (x ^ n) (y ^ n) := by
  let _ := (twoStep sPlus (signedAction [sPlus] kUp)).2.2.toAlgebra
  let _ := (iterated kUp [sPlus]).2.1.toAlgebra
  exact Algebra.TensorProduct.tmul_pow _ _ _

/-- Negation in the left factor. -/
theorem tmU_neg (x : (twoStep sPlus (signedAction [sPlus] kUp)).1)
    (y : (iterated kUp [sPlus]).1) : tmU (-x) y = -tmU x y := by
  let _ := (twoStep sPlus (signedAction [sPlus] kUp)).2.2.toAlgebra
  let _ := (iterated kUp [sPlus]).2.1.toAlgebra
  exact TensorProduct.neg_tmul _ _

/-- Zero in the left factor. -/
theorem tmU_zero (y : (iterated kUp [sPlus]).1) : tmU 0 y = 0 := by
  let _ := (twoStep sPlus (signedAction [sPlus] kUp)).2.2.toAlgebra
  let _ := (iterated kUp [sPlus]).2.1.toAlgebra
  exact TensorProduct.zero_tmul _ _

/-- The middle ring passes across the tensor sign. -/
theorem tmU_balance (b : RingOf (signedAction [sPlus] kUp)) :
    tmU ((twoStep sPlus (signedAction [sPlus] kUp)).2.2 b) 1 =
      tmU 1 ((iterated kUp [sPlus]).2.1 b) := by
  let _ := (twoStep sPlus (signedAction [sPlus] kUp)).2.2.toAlgebra
  let _ := (iterated kUp [sPlus]).2.1.toAlgebra
  have h1 : (twoStep sPlus (signedAction [sPlus] kUp)).2.2 b =
      b • (1 : (twoStep sPlus (signedAction [sPlus] kUp)).1) := by
    rw [Algebra.smul_def, mul_one]; rfl
  have h2 : (iterated kUp [sPlus]).2.1 b = b • (1 : (iterated kUp [sPlus]).1) := by
    rw [Algebra.smul_def, mul_one]; rfl
  unfold tmU
  rw [h1, h2]
  exact (TensorProduct.smul_tmul' b (1 : (twoStep sPlus (signedAction [sPlus] kUp)).1)
    (1 : (iterated kUp [sPlus]).1)).symm.trans (TensorProduct.tmul_smul b
      (1 : (twoStep sPlus (signedAction [sPlus] kUp)).1) (1 : (iterated kUp [sPlus]).1)).symm

/-- `ξ^p ⊗ ξ^q` as a pure tensor. -/
theorem sdU_tm (p q : ℕ) : sdU p q = tmU (xiLU ^ p) (xiRU ^ q) := by
  change tmU (letterDiagram sPlus (signedAction [sPlus] kUp) (p, 1))
    (letterDiagram sPlus (some kUp) (q, 1)) = _
  simp only [letterDiagram, map_one, mul_one]
  rfl

/-- `mid_rel` at the middle ring. -/
theorem mid_relU : Ideal.Quotient.mk (relations ((signedAction [sPlus] kUp).getD emptySeq))
    (X (0, 0)) = -Ideal.Quotient.mk _ (X (1, 0)) :=
  mid_rel _ (by decide)

/-- `ξ^p ⊗ ξ^q = u^p (-u)^q`, `u = ξ ⊗ 1` (as `1 ⊗ ξ = -(ξ ⊗ 1)`). -/
theorem sdU_pow (p q : ℕ) : sdU p q = sdU 1 0 ^ p * (-sdU 1 0) ^ q := by
  have h01 : sdU 0 1 = -sdU 1 0 := by
    rw [sdU_tm, sdU_tm]
    simp only [pow_zero, pow_one]
    rw [xiRU, ← betaU_R, ← tmU_balance, mid_relU, map_neg, tmU_neg, betaU_L]
    rfl
  rw [← h01, sdU_tm, sdU_tm, sdU_tm, tmU_pow, tmU_pow, tmU_mul]
  simp only [pow_one, pow_zero, one_pow, mul_one, one_mul]

/-- `(ξ ⊗ 1)² = 0`. -/
theorem u_sq : sdU 1 0 ^ 2 = 0 := by
  rw [sdU_tm, tmU_pow]
  simp only [pow_zero, pow_one, one_pow]
  rw [show xiLU ^ 2 = 0 from xiR_sq _ (by decide), tmU_zero]

/-- `ξ^p ⊗ ξ^q = 0` in degree `p + q ≥ 2`. -/
theorem sdU_zero (p q : ℕ) (h : 2 ≤ p + q) : sdU p q = 0 := by
  rw [sdU_pow, neg_pow, mul_left_comm, ← pow_add, show p + q = 2 + (p + q - 2) by omega,
    pow_add, u_sq, zero_mul, mul_zero]

/-- `crossHomU` on `ξ^a ⊗ ξ^b`. -/
theorem crossHomU_sd (a b : ℕ) :
    crossHomU (sdU a b) =
      iotaU (-((-DualNumber.eps) ^ a * DualNumber.eps ^ b : DualNumber ℚ).snd) := by
  change iotaU (-(ThetaU (sdU a b)).snd) = _
  rw [ThetaU_sd]

/-- The image under `Γ_2` of the upward `sl_2` crossing `E E 1_{-2} → E E 1_{-2}` at
`N = 2`, `k = (0, 0, 2)` (Khovanov–Lauda III, Definition 6.2, (6.8)): on
`H^{(+1)(+1)}_k = H_{(0,1,2,2)} ⊗_{H_{(0,1,2)}} H_{(0,0,1,2)} ≅ H*(Fl(ℚ²))` the divided
difference, `1 ↦ 0`, `ξ ⊗ 1 ↦ 1`, `1 ⊗ ξ ↦ -1`. -/
def crossingImageP1 : CrossingImage kUp 0 0 where
  toHom := crossHomU
  isBimod := ⟨crossHomU_left, crossHomU_right⟩
  apply_xi a b _ := by
    change crossHomU (sdU a b) = _
    rw [crossHomU_sd]
    simp only [crossingValue, if_pos]
    by_cases h : 3 ≤ a + b
    · rw [show ((-DualNumber.eps) ^ a * DualNumber.eps ^ b : DualNumber ℚ) = 0 by
          rw [mul_comm]; exact eps_zero b a (by omega),
        Finset.sum_eq_zero fun f hf => sdU_zero _ _ (by
          simp only [Finset.mem_range] at hf; omega),
        Finset.sum_eq_zero fun f hf => sdU_zero _ _ (by
          simp only [Finset.mem_range] at hf; omega)]
      simp only [TrivSqZeroExt.snd_zero, neg_zero, map_zero, Fin.isValue, sub_self]
    · obtain ⟨t, hs⟩ : ∃ t : MU, ∀ p q, sdU p q = (-1) ^ q * t ^ (p + q) :=
        ⟨sdU 1 0, fun p q => by rw [sdU_pow, neg_pow, mul_left_comm, ← pow_add]⟩
      have ha : a ≤ 2 := by omega
      have hb : b ≤ 2 := by omega
      interval_cases a <;> interval_cases b <;> (try omega) <;>
        simp only [pow_zero, mul_one, TrivSqZeroExt.snd_one, neg_zero, map_zero, Fin.isValue,
          Finset.range_zero, add_zero, zero_tsub, hs, zero_add, Finset.sum_empty, sub_self, pow_one,
          one_mul, DualNumber.snd_eps, map_neg, map_one, tsub_self, Finset.range_one,
          Finset.sum_singleton, zero_sub, sq, DualNumber.eps_mul_eps, mul_zero,
          TrivSqZeroExt.snd_zero, Nat.add_one_sub_one, Finset.sum_range_succ, tsub_zero, neg_mul,
          add_neg_cancel, TrivSqZeroExt.snd_neg, neg_neg, sub_zero, Nat.reduceAdd, mul_neg]

end CrossUp

end NStepFlag.Sanity

namespace NStepFlag.Sanity

open CapOne

/-- The generating 1-morphism `H_k{0}` (empty word, shift `0`) of `Flag_2(k, k)`, `k = (0, 0, 2)`.
Catalogue: qt-def-the-additive-k-linear-2-category-flagn. -/
def genId002 : Flag.Gen k002 k002 := ⟨([], 0), rfl⟩

/-- `Flag_2((0,0,2), (0,0,2))` is neither empty nor a one-point type: the Karoubi object of the
generator `H_k{0}` and the zero object (the empty direct sum) are distinct.
Catalogue: qt-def-the-additive-k-linear-2-category-flagn. -/
theorem flagHom_k002_nontrivial : Nontrivial (Flag.Hom k002 k002) :=
  ⟨⟨(Idempotents.toKaroubi _).obj ((Mat_.embedding _).obj genId002),
    (Idempotents.toKaroubi _).obj { ι := Empty, X := Empty.elim }, fun h => by
      have h' : (PUnit : Type) = Empty := congrArg (fun A : Flag.Hom k002 k002 => A.X.ι) h
      exact (cast h' PUnit.unit).elim⟩⟩

end NStepFlag.Sanity

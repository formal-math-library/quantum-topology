/-
The parities of the crossings of two colours and the contraction with the sign characters.
-/
import Canon.Trisection.Diagram
import Canon.Trisection.Proofs.Move.SignTriplet
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Matrix.Mul
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# The parity kernel of a pair of colours

Two systems of curves give a matrix over the field with two elements, the parities of the numbers
of common points.  With the sign character on one pair of colours and the trivial one on the two
others, the contraction of the datum of a diagram is the number of elements of the kernel of this
matrix divided by `2 ^ g`.

## Main definitions and results

* `HandleCalculus.crossingParity`, `HandleCalculus.parityKernel`, `HandleCalculus.pairKernel`.
* `HandleCalculus.contraction_signPair`.
-/

open Set Function Module Matrix
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

/-- The parities of the numbers of common points of two families of sets. -/
def crossingParity {S : Type*} {m m' : ℕ} (a : Fin m → Set S) (b : Fin m' → Set S) :
    Matrix (Fin m) (Fin m') (ZMod 2) :=
  Matrix.of fun i j => (Nat.card ↥(a i ∩ b j) : ZMod 2)

/-- The number of vectors that such a matrix sends to zero. -/
def parityKernel {m m' : ℕ} (M : Matrix (Fin m) (Fin m') (ZMod 2)) : ℕ :=
  (Finset.univ.filter fun u : Fin m → ZMod 2 => u ᵥ* M = 0).card

/-- The parity kernel of the colours `c` and `c + 1` of a diagram. -/
def pairKernel (T : Trisection.Diagram) (c : Fin 3) : ℕ :=
  parityKernel (crossingParity (fun i => range (T.curve c i)) fun j => range (T.curve (c + 1) j))

/-- The group with two elements. -/
abbrev SignGroup : Type := Multiplicative (ZMod 2)

/-- The nontrivial character of the field with two elements. -/
def signAddChar : AddChar (ZMod 2) ℂ :=
  AddChar.zmodChar 2 (show (-1 : ℂ) ^ 2 = 1 by norm_num)

/-- The sign of the product of two elements. -/
def signChar (a b : SignGroup) : ℂ :=
  signAddChar (a.toAdd * b.toAdd)

/-- The character on the pair `j` of colours: the sign for `j = c`, one otherwise. -/
def pairChar (c j : Fin 3) : SignGroup → SignGroup → ℂ :=
  if j = c then signChar else fun _ _ => 1

/-- These are bicharacters. -/
theorem isBicharacter_pairChar (c j : Fin 3) : IsBicharacter (pairChar c j) := by
  unfold pairChar
  split_ifs
  · exact ⟨fun a a' b => by simp [signChar, add_mul, AddChar.map_add_eq_mul],
      fun a b b' => by simp [signChar, mul_add, AddChar.map_add_eq_mul],
      fun b => by simp [signChar], fun a => by simp [signChar]⟩
  · exact isBicharacter_one

/-- In the group with two elements a power with a unit exponent is the element. -/
theorem signGroup_zpow (a : SignGroup) (ε : ℤˣ) : a ^ (ε : ℤ) = a := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · simp only [Units.val_neg, Units.val_one, zpow_neg, zpow_one]
    revert a
    decide

variable {S : Type*} {g : ℕ}

/-- The row of a vector in the matrix of parities, over numbered crossings. -/
theorem vecMul_crossingParity {X : Type*} [Fintype X] {a b : Fin g → Set S}
    (iA iB : X → Fin g)
    (hcard : ∀ i j, Nat.card {x // iA x = i ∧ iB x = j} = Nat.card ↥(a i ∩ b j))
    (u : Fin g → ZMod 2) (j : Fin g) :
    (u ᵥ* crossingParity a b) j = ∑ x ∈ Finset.univ.filter (fun x => iB x = j), u (iA x) := by
  classical
  simp only [Matrix.vecMul, dotProduct]
  rw [← Finset.sum_fiberwise _ iA]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun x hx => congrArg u (Finset.mem_filter.1 hx).2, Finset.sum_const,
    Finset.filter_filter, nsmul_eq_mul, crossingParity, Matrix.of_apply, ← hcard,
    Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm]
  congr 3
  ext x
  simp [and_comm]

/-- The sum over the colourings of a family of the products of signs at the crossings. -/
theorem sum_prod_signChar {X : Type*} [Fintype X] {a b : Fin g → Set S}
    (iA iB : X → Fin g)
    (hcard : ∀ i j, Nat.card {x // iA x = i ∧ iB x = j} = Nat.card ↥(a i ∩ b j)) :
    ∑ u : Fin g → SignGroup, ∑ v : Fin g → SignGroup, ∏ x, signChar (u (iA x)) (v (iB x)) =
      2 ^ g * (parityKernel (crossingParity a b) : ℂ) := by
  classical
  have hone : ∀ L : ZMod 2, ∑ t : SignGroup, signAddChar (L * t.toAdd) =
      if L = 0 then 2 else 0 := fun L => by
    rw [← Multiplicative.ofAdd.sum_comp]
    simp only [toAdd_ofAdd]
    have h1 : signAddChar 1 = -1 := by
      rw [signAddChar, AddChar.zmodChar_apply, ZMod.val_one, pow_one]
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide, Finset.sum_pair (by decide),
      mul_zero, mul_one, AddChar.map_zero_eq_one]
    rcases (show L = 0 ∨ L = 1 by revert L; decide) with rfl | rfl
    · rw [if_pos rfl, AddChar.map_zero_eq_one]
      norm_num
    · rw [if_neg one_ne_zero, h1, add_neg_cancel]
  have hu : ∀ u : Fin g → SignGroup,
      ∑ v : Fin g → SignGroup, ∏ x, signChar (u (iA x)) (v (iB x)) =
        if (fun i => (u i).toAdd) ᵥ* crossingParity a b = 0 then 2 ^ g else 0 := fun u => by
    set L := (fun i => (u i).toAdd) ᵥ* crossingParity a b with hL
    have h : ∀ v : Fin g → SignGroup, ∏ x, signChar (u (iA x)) (v (iB x)) =
        ∏ j, signAddChar (L j * (v j).toAdd) := fun v => by
      rw [← Finset.prod_fiberwise Finset.univ iB]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hL, vecMul_crossingParity iA iB hcard, Finset.sum_mul]
      refine Eq.trans ?_ ((map_prod signAddChar.toMonoidHom
        (fun x => Multiplicative.ofAdd ((u (iA x)).toAdd * (v j).toAdd)) _).symm.trans
        (congrArg signAddChar.toMonoidHom (ofAdd_sum _ _).symm))
      exact Finset.prod_congr rfl fun x hx => by
        rw [signChar, (Finset.mem_filter.1 hx).2]
        rfl
    rw [Finset.sum_congr rfl fun v _ => h v,
      ← Fintype.prod_sum fun j (t : SignGroup) => signAddChar (L j * t.toAdd)]
    simp only [hone]
    split_ifs with h0
    · simp [h0]
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg (by simpa using hj))
  simp only [hu]
  rw [← (Equiv.piCongrRight fun _ : Fin g => Multiplicative.ofAdd).sum_comp, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

/-- The crossings of a pair code on two given curves correspond to their common points. -/
theorem card_crossings_of_isPairCode {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    {o : Manifold.Orientation (𝓡 2) F} {n : ℕ} {X Y : Type*} {a b : Fin g → Circle → F}
    {La : Fin g → List X} {Lb : Fin g → List Y} {ιa : Fin n → X} {ιb : Fin n → Y} {pa : X → ℝ}
    {pb : Y → ℝ} {ε : Fin n → ℤˣ} (h : Trisection.IsPairCode o a b La Lb ιa ιb pa pb ε)
    (ha : ∀ i, Injective (a i)) (hι : Injective ιa) (hpa : ∀ x, pa x ∈ Ico 0 (2 * π))
    (hord : ∀ i, (La i).Pairwise fun x y => pa x < pa y) {iA : X → Fin g} {iB : Y → Fin g}
    (hA : ∀ i x, x ∈ La i ↔ iA x = i) (hB : ∀ j y, y ∈ Lb j ↔ iB y = j) (i j : Fin g) :
    Nat.card {x // iA (ιa x) = i ∧ iB (ιb x) = j} = Nat.card ↥(range (a i) ∩ range (b j)) := by
  have hmem : ∀ x : {x // iA (ιa x) = i ∧ iB (ιb x) = j},
      a i (Circle.exp (pa (ιa x.1))) ∈ range (a i) ∩ range (b j) := fun x =>
    ⟨mem_range_self _, _, (h.1 i j x.1 ((hA _ _).2 x.2.1) ((hB _ _).2 x.2.2)).1.symm⟩
  refine Nat.card_congr (Equiv.ofBijective (fun x => ⟨_, hmem x⟩) ⟨fun x y e => ?_, fun p => ?_⟩)
  · have e' : pa (ιa x.1) = pa (ιa y.1) :=
      Circle.exp_injOn_Ico (by simp) (hpa _) (hpa _) (ha i (congrArg Subtype.val e))
    by_contra hne
    have : Std.Symm fun u v => pa u ≠ pa v := ⟨fun _ _ h => h.symm⟩
    exact ((hord i).imp fun hlt => hlt.ne).forall ((hA _ _).2 x.2.1)
      ((hA _ _).2 y.2.1) (fun e'' => hne (Subtype.ext (hι e''))) e'
  · obtain ⟨⟨u, hu⟩, v, hv⟩ := p.2
    obtain ⟨s', rfl⟩ := Circle.exp_surjective u
    obtain ⟨t', rfl⟩ := Circle.exp_surjective v
    obtain ⟨s, hs, es⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos s'
    obtain ⟨t, ht, et⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos t'
    rw [es] at hu
    rw [et] at hv
    obtain ⟨x, hxa, hxb, hxs, -⟩ := h.2 i j s hs t ht (hu.trans hv.symm)
    exact ⟨⟨x, (hA _ _).1 hxa, (hB _ _).1 hxb⟩,
      Subtype.ext ((congrArg (fun r => a i (Circle.exp r)) hxs).trans hu)⟩

/-- The element on every curve: half the sum of the group with two elements. -/
def signIntegral : MonoidAlgebra ℂ SignGroup :=
  (2 : ℂ)⁻¹ • Hopf.groupSum ℂ SignGroup

/-- **The contraction with the sign on one pair of colours** is the parity kernel of the pair
divided by `2 ^ g`. -/
theorem contraction_signPair (T : Trisection.Diagram) {D : Trisection.Code T.genus}
    (hD : Trisection.IsCode T D) (c : Fin 3) :
    D.stateSum (characterPairing (pairChar c 0)) (characterPairing (pairChar c 1))
        (characterPairing (pairChar c 2)) signIntegral signIntegral signIntegral =
      ((2 : ℂ) ^ T.genus)⁻¹ * pairKernel T c := by
  classical
  obtain ⟨pA, pB, pC, hpA, hpB, hpC, hA, hB, hC, hAB, hBC, hCA⟩ := hD
  have hex : ∀ {Y : Type} {L : Fin T.genus → List Y},
      (List.ofFn L).flatten.Nodup ∧ (∀ y, y ∈ (List.ofFn L).flatten) →
        ∃ idx : Y → Fin T.genus, ∀ i y, y ∈ L i ↔ idx y = i := fun {Y L} hL => by
    have h : ∀ y, ∃ i, y ∈ L i := fun y => by simpa using hL.2 y
    choose idx hidx using h
    refine ⟨idx, fun i y => ⟨fun hy => ?_, fun e => e ▸ hidx y⟩⟩
    have hp := List.pairwise_ofFn.1 (List.nodup_flatten.1 hL.1).2
    rcases lt_trichotomy (idx y) i with hlt | heq | hgt
    · exact ((hp hlt) (hidx y) hy).elim
    · exact heq
    · exact ((hp hgt) hy (hidx y)).elim
  obtain ⟨iA, hiA⟩ := hex D.curveA_once
  obtain ⟨iB, hiB⟩ := hex D.curveB_once
  obtain ⟨iC, hiC⟩ := hex D.curveC_once
  have hinj : ∀ c' i, Injective (T.curve c' i) := fun c' i =>
    (T.isSmoothEmbedding c' i).isEmbedding.injective
  have h0 := sum_prod_signChar (fun x => iA (Sum.inl x)) (fun x => iB (Sum.inl x))
    (card_crossings_of_isPairCode hAB (hinj 0) Sum.inl_injective hpA hA hiA hiB)
  have h1 := sum_prod_signChar (fun y => iB (Sum.inr y)) (fun y => iC (Sum.inl y))
    (card_crossings_of_isPairCode hBC (hinj 1) Sum.inr_injective hpB hB hiB hiC)
  have h2 := sum_prod_signChar (fun z => iC (Sum.inr z)) (fun z => iA (Sum.inr z))
    (card_crossings_of_isPairCode hCA (hinj 2) Sum.inr_injective hpC hC hiC hiA)
  rw [signIntegral, contraction_characterPairing D _ _ _ _ hiA hiB hiC]
  simp only [signGroup_zpow]
  have hscale : ∀ K : ℂ, (2 : ℂ)⁻¹ ^ (3 * T.genus) * (2 ^ T.genus * (2 ^ T.genus * K)) =
      ((2 : ℂ) ^ T.genus)⁻¹ * K := fun K => by
    rw [inv_pow, pow_mul', pow_three]
    field_simp
  simp only [inv_pow] at hscale
  fin_cases c
  · simp [pairChar, ← Finset.mul_sum, h0, hscale, pairKernel]
  · simp [pairChar, h1, hscale, pairKernel]
  · simp [pairChar, ← Finset.mul_sum]
    rw [Finset.sum_comm, h2, hscale, pairKernel]
    rfl

end HandleCalculus

end

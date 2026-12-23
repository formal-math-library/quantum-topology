import Canon.RingTheory.NilHecke.Affine
import Canon.Lemmas.NilAffineHecke.Bifiltration

noncomputable section

open Equiv MvPolynomial

namespace Equiv.Perm

private theorem isReducedWord_of_forall_le_aux (n : ℕ) (l : List (Fin n))
    (h : ∀ l' : List (Fin n), (l'.map (coxeterGen n)).prod = (l.map (coxeterGen n)).prod →
      l.length ≤ l'.length) : IsReducedWord n l := by
  show sInf {m | ∃ l' : List (Fin n), l'.length = m ∧
    (l'.map (coxeterGen n)).prod = (l.map (coxeterGen n)).prod} = l.length
  have hl : l.length ∈ {m | ∃ l' : List (Fin n), l'.length = m ∧
      (l'.map (coxeterGen n)).prod = (l.map (coxeterGen n)).prod} := ⟨l, rfl, rfl⟩
  obtain ⟨l', hl', hp⟩ := Nat.sInf_mem ⟨_, hl⟩
  refine le_antisymm (Nat.sInf_le hl) ?_
  rw [← hl']
  exact h l' hp

private theorem reducedWord_eq_aux (n : ℕ) (w : Perm (Fin (n + 1))) (l : List (Fin n))
    (hw : (l.map (coxeterGen n)).prod = w) (hred : IsReducedWord n l)
    (huniq : ∀ l' : List (Fin n), l'.length = l.length → (l'.map (coxeterGen n)).prod = w →
      l' = l) : reducedWord n w = l := by
  have hspec : IsReducedWord n (reducedWord n w) ∧
      ((reducedWord n w).map (coxeterGen n)).prod = w :=
    reducedWord_spec n w
  refine huniq _ ?_ hspec.2
  have h1 := hspec.1
  have h2 : coxeterLength n (l.map (coxeterGen n)).prod = l.length := hred
  unfold IsReducedWord at h1
  rw [hspec.2] at h1
  rw [hw] at h2
  exact h1.symm.trans h2

private theorem coxeterGen_ne_one_aux (n : ℕ) (i : Fin n) : coxeterGen n i ≠ 1 := by
  intro h
  have hfix : (coxeterGen n i) i.castSucc = i.castSucc := by rw [h, Perm.one_apply]
  rw [coxeterGen_eq_swap, swap_apply_left] at hfix
  exact (Fin.castSucc_lt_succ (i := i)).ne' hfix

private theorem coxeterGen_injective_aux (n : ℕ) : Function.Injective (coxeterGen n) := by
  intro j i h
  have := congrArg (fun σ : Perm (Fin (n + 1)) => σ j.castSucc) h
  simp only [coxeterGen_eq_swap, swap_apply_left, swap_apply_def] at this
  split_ifs at this with h1 h2 <;>
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at * <;> omega

private theorem isReducedWord_nil_aux (n : ℕ) : IsReducedWord n [] :=
  isReducedWord_of_forall_le_aux n [] fun _ _ => Nat.zero_le _

private theorem isReducedWord_single_aux (n : ℕ) (i : Fin n) : IsReducedWord n [i] := by
  refine isReducedWord_of_forall_le_aux n [i] fun l' hl' => ?_
  rcases l' with _ | ⟨a, l'⟩
  · exact absurd (by simpa using hl'.symm) (coxeterGen_ne_one_aux n i)
  · simp

private theorem reducedWord_coxeterGen_aux (n : ℕ) (i : Fin n) :
    reducedWord n (coxeterGen n i) = [i] := by
  refine reducedWord_eq_aux n _ [i] (by simp) (isReducedWord_single_aux n i) fun l' hlen hp => ?_
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hp
  rw [coxeterGen_injective_aux n hp]

private theorem reducedWord_zero_aux (w : Perm (Fin 1)) : reducedWord 0 w = [] := by
  cases h : reducedWord 0 w with
  | nil => rfl
  | cons a _ => exact a.elim0

private theorem longestElement_one_aux : longestElement 1 = coxeterGen 1 0 := by
  have hmax : coxeterLength 1 (coxeterGen 1 0) ≤ coxeterLength 1 (longestElement 1) :=
    Classical.choose_spec (Finite.exists_max (coxeterLength 1)) _
  have h1 : coxeterLength 1 (coxeterGen 1 0) = 1 := by
    simpa [IsReducedWord] using isReducedWord_single_aux 1 0
  have h0 : coxeterLength 1 1 = 0 := by
    simpa [IsReducedWord] using isReducedWord_nil_aux 1
  have key : ∀ w : Perm (Fin 2), w = 1 ∨ w = coxeterGen 1 0 := by decide
  rcases key (longestElement 1) with h | h
  · rw [h, h0, h1] at hmax
    omega
  · exact h

end Equiv.Perm

namespace MvPolynomial

variable (R : Type*) [CommRing R] [IsDomain R] {n : ℕ}

private theorem demazure_eq_of_aux {n : ℕ} (i : Fin n) (P Q : MvPolynomial (Fin (n + 1)) R)
    (h : (X i.succ - X i.castSucc) * Q = P - rename (Perm.coxeterGen n i) P) :
    demazure R i P = Q := by
  have hs : (X i.succ - X i.castSucc) * demazure R i P = P - rename (Perm.coxeterGen n i) P :=
    Classical.epsilon_spec (p := fun Q => (X i.succ - X i.castSucc) * Q =
      P - rename (Perm.coxeterGen n i) P) ⟨Q, h⟩
  refine mul_left_cancel₀ ?_ (hs.trans h.symm)
  exact sub_ne_zero.mpr fun e => (Fin.castSucc_lt_succ (i := i)).ne' (X_injective e)

private theorem demazure_X_castSucc_aux (i : Fin n) : demazure R i (X i.castSucc) = -1 :=
  demazure_eq_of_aux R i _ (-1) (by rw [rename_X, Perm.coxeterGen, swap_apply_left]; ring)

private theorem demazure_X_succ_aux (i : Fin n) : demazure R i (X i.succ) = 1 :=
  demazure_eq_of_aux R i _ 1 (by rw [rename_X, Perm.coxeterGen, swap_apply_right]; ring)

private theorem demazure_one_aux (i : Fin n) : demazure R i 1 = 0 :=
  demazure_eq_of_aux R i _ 0 (by rw [map_one]; ring)

end MvPolynomial

namespace NilAffineHecke

variable (R : Type*) [CommSemiring R] {n : ℕ}

/-- `Xᵢ` has degree `2`.
Catalogue: qt-con-grading-of-the-nil-affine-hecke-algebra. -/
theorem X_mem_gradedPart (i : Fin (n + 1)) :
    FreeAlgebra.ι R (Sum.inl i : Fin (n + 1) ⊕ Fin n) ∈ gradedPart R n 2 :=
  Submodule.subset_span ⟨[Sum.inl i], by norm_num, by simp⟩

/-- `Tⱼ` has degree `-2`.
Catalogue: qt-con-grading-of-the-nil-affine-hecke-algebra. -/
theorem T_mem_gradedPart (j : Fin n) :
    FreeAlgebra.ι R (Sum.inr j : Fin (n + 1) ⊕ Fin n) ∈ gradedPart R n (-2) :=
  Submodule.subset_span ⟨[Sum.inr j], by norm_num, by simp⟩

private theorem weight_sum_even_aux (l : List (Fin (n + 1) ⊕ Fin n)) :
    Even (l.map (Sum.elim (fun _ => (2 : ℤ)) fun _ => -2)).sum := by
  induction l with
  | nil => exact ⟨0, rfl⟩
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    rcases a with a | a
    · exact (even_two).add ih
    · exact (even_two.neg).add ih

/-- The grading is concentrated in even degrees: `gradedPart R n d = ⊥` for odd `d`.
Catalogue: qt-con-grading-of-the-nil-affine-hecke-algebra. -/
theorem gradedPart_eq_bot_of_odd {d : ℤ} (hd : Odd d) : gradedPart R n d = ⊥ := by
  rw [gradedPart, Submodule.span_eq_bot]
  rintro _ ⟨l, hl, rfl⟩
  exact absurd (hl ▸ weight_sum_even_aux l) (Int.not_even_iff_odd.2 hd)

private def weightEval : FreeAlgebra R (Fin (n + 1) ⊕ Fin n) →ₐ[R] AddMonoidAlgebra R ℤ :=
  FreeAlgebra.lift R (Sum.elim (fun _ => AddMonoidAlgebra.single 2 1) fun _ =>
    AddMonoidAlgebra.single (-2) 1)

private theorem weightEval_word_aux (l : List (Fin (n + 1) ⊕ Fin n)) :
    weightEval R (l.map (FreeAlgebra.ι R)).prod =
      AddMonoidAlgebra.single (l.map (Sum.elim (fun _ => (2 : ℤ)) fun _ => -2)).sum 1 := by
  induction l with
  | nil => simp [AddMonoidAlgebra.one_def]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, List.map_cons, List.sum_cons]
    rcases a with a | a <;> simp [weightEval, AddMonoidAlgebra.single_mul_single]

/-- `Xᵢ` is not of degree `0`.
Catalogue: qt-con-grading-of-the-nil-affine-hecke-algebra. -/
theorem X_not_mem_gradedPart_zero [Nontrivial R] (i : Fin (n + 1)) :
    FreeAlgebra.ι R (Sum.inl i : Fin (n + 1) ⊕ Fin n) ∉ gradedPart R n 0 := by
  intro h
  have hle : (gradedPart R n 0).map (weightEval R).toLinearMap ≤ Submodule.span R {1} := by
    rw [gradedPart, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    rw [AlgHom.toLinearMap_apply, weightEval_word_aux, hl, ← AddMonoidAlgebra.one_def]
    exact Submodule.subset_span rfl
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hle (Submodule.mem_map_of_mem h))
  rw [AlgHom.toLinearMap_apply, weightEval, FreeAlgebra.lift_ι_apply, Sum.elim_inl,
    AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one] at hr
  have h2 := congrArg (fun p : AddMonoidAlgebra R ℤ => p.coeff 2) hr
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h2
  rw [Finsupp.single_eq_of_ne (by decide)] at h2
  exact zero_ne_one h2

/-- The degenerate case `⁰H₁ = R[X₁]`: `b₁ = 1` (so `R[X₁] ≅ ⁰H₁ b₁ = ⁰H₁`).
Catalogue: qt-con-the-element-b-n-and-the-isomorphism-z-x-0h-n-b-n. -/
theorem bElement_zero : bElement R 0 = 1 := by
  rw [bElement, Perm.reducedWord_zero_aux]
  simp [List.ofFn_succ]

end NilAffineHecke

namespace NilAffineHecke

variable (R : Type*) [CommRing R] [IsDomain R] {n : ℕ}

omit [IsDomain R] in
/-- The mixed relation `TᵢX_{i+1} - XᵢTᵢ - 1` of `⁰Hₙ` is homogeneous of degree `0`, so the grading
descends to `⁰Hₙ`; it is not homogeneous unless `deg Tᵢ = -deg Xᵢ`.
Catalogue: qt-con-grading-of-the-nil-affine-hecke-algebra. -/
theorem mixedRelation_mem_gradedPart_zero (i : Fin n) :
    FreeAlgebra.ι R (Sum.inr i : Fin (n + 1) ⊕ Fin n) * FreeAlgebra.ι R (Sum.inl i.succ) -
      FreeAlgebra.ι R (Sum.inl i.castSucc) * FreeAlgebra.ι R (Sum.inr i) - 1 ∈
      gradedPart R n 0 :=
  sub_mem (sub_mem (Submodule.subset_span ⟨[Sum.inr i, Sum.inl i.succ], by norm_num, by simp⟩)
    (Submodule.subset_span ⟨[Sum.inl i.castSucc, Sum.inr i], by norm_num, by simp⟩))
    (Submodule.subset_span ⟨[], by simp, by simp⟩)

end NilAffineHecke

namespace NilAffineHecke

/-- `T₀` has degree `-2` in `⁰H₂`; a grading with `deg T₀ = 2` has nothing in degree `-2`.
Catalogue: qt-con-grading-of-the-nil-affine-hecke-algebra. -/
theorem T_mem_gradedPart_int :
    FreeAlgebra.ι ℤ (Sum.inr 0 : Fin 2 ⊕ Fin 1) ∈ gradedPart ℤ 1 (-2) :=
  T_mem_gradedPart ℤ 0

/-- Under the commutative shadow `Xᵢ ↦ Xᵢ`, `T₀ ↦ 1`, `b₂ = T₀X₀` goes to the staircase monomial
`X^δ = X₀` (not the reversed staircase `X₁`).
Catalogue: qt-con-the-element-b-n-and-the-isomorphism-z-x-0h-n-b-n. -/
theorem lift_bElement_int :
    FreeAlgebra.lift ℤ (Sum.elim (fun i : Fin 2 => (X i : MvPolynomial (Fin 2) ℤ)) fun _ : Fin 1 =>
      1) (bElement ℤ 1) = X 0 := by
  rw [bElement, map_mul, map_list_prod, map_list_prod, List.map_map, List.map_ofFn]
  simp [List.ofFn_succ, Function.comp_def]

end NilAffineHecke

/-! ### The bifiltration

The tests say that the pieces are a bifiltration of the ring `⁰H_{n+1}` (`bifiltration_mono_test`,
`mul_mem_bifiltration_test`, `exists_mem_bifiltration_test`), that they are the tensor products of
the source (`mem_bifiltration_test`), where the generators lie, and that the form `t` vanishes on
the pieces named in the source (`frobeniusForm_bifiltration_test`). -/

namespace ComplementaryLemmas.NilAffineBifiltration

open NilAffineHeckeRing NilAffineHecke Garside.Perm

/-- Every element of the nil affine Hecke algebra lies in a piece of the bifiltration. -/
theorem exists_mem_bifiltration_test : ∀ (n : ℕ) (h : NilAffineHeckeRing n),
    ∃ i j : ℤ, h ∈ bifiltration n i j :=
  fun _ h => exists_mem_bifiltration h

/-- The product `T_a X_k`, with the factors in the order opposite to the one in the definition,
lies in `F^{≤(2,2)}`. -/
theorem T_mul_X_mem_bifiltration : ∀ (n : ℕ) (a : Fin n) (k : Fin (n + 1)),
    NilAffineHeckeRing.T a * NilAffineHeckeRing.X k ∈ bifiltration n 2 2 :=
  fun _ a k => mul_mem_bifiltration (i := 0) (j := 2) (k := 2) (l := 0)
    ((T_mem_bifiltration_iff a).2 ⟨le_rfl, le_rfl⟩) ((X_mem_bifiltration_iff k).2 ⟨le_rfl, le_rfl⟩)

/-- The pieces respect products: `F^{≤(i,j)} F^{≤(k,l)} ⊆ F^{≤(i+k,j+l)}`. -/
theorem mul_mem_bifiltration_test : ∀ (n : ℕ) (i j k l : ℤ) (g h : NilAffineHeckeRing n),
    g ∈ bifiltration n i j → h ∈ bifiltration n k l → g * h ∈ bifiltration n (i + k) (j + l) :=
  fun _ _ _ _ _ _ _ hg hh => mul_mem_bifiltration hg hh

/-- The pieces grow with both indices. -/
theorem bifiltration_mono_test : ∀ (n : ℕ) (i j k l : ℤ), i ≤ k → j ≤ l →
    bifiltration n i j ≤ bifiltration n k l :=
  fun _ _ _ _ _ hik hjl => bifiltration_mono hik hjl

/-- The unit lies in `F^{≤(i,j)}` exactly when both indices are at least `0`. -/
theorem one_mem_bifiltration_test : ∀ (n : ℕ) (i j : ℤ),
    (1 : NilAffineHeckeRing n) ∈ bifiltration n i j ↔ 0 ≤ i ∧ 0 ≤ j :=
  fun _ _ _ => one_mem_bifiltration_iff

/-- The generator `X_k` lies in `F^{≤(i,j)}` exactly when `i ≥ 2` and `j ≥ 0`: the first index is
measured with `deg X_k = 2`. -/
theorem X_mem_bifiltration_test : ∀ (n : ℕ) (k : Fin (n + 1)) (i j : ℤ),
    NilAffineHeckeRing.X k ∈ bifiltration n i j ↔ 2 ≤ i ∧ 0 ≤ j :=
  fun _ k _ _ => X_mem_bifiltration_iff k

/-- The generator `T_a` lies in `F^{≤(i,j)}` exactly when `i ≥ 0` and `j ≥ 2`: the second index is
measured with `deg T_a = -2` and the opposite sign. -/
theorem T_mem_bifiltration_test : ∀ (n : ℕ) (a : Fin n) (i j : ℤ),
    NilAffineHeckeRing.T a ∈ bifiltration n i j ↔ 0 ≤ i ∧ 2 ≤ j :=
  fun _ a _ _ => T_mem_bifiltration_iff a

/-- The piece `F^{≤(i,j)}` is `ℤ[X₀, …, Xₙ]^{≤i} ⊗ (⁰Hᶠ)^{≥-j}` inside
`⁰H_{n+1} = ℤ[X₀, …, Xₙ] ⊗ ⁰Hᶠ`: in the basis `T_w` of `⁰Hᶠ`, where `T_w` has degree `-2 ℓ(w)`, it
consists of the sums `∑_w P_w T_w` in which every non-zero `P_w` has degree at most `i`, the
variables having degree `2`, and stands before a `T_w` of degree at least `-j`. -/
theorem mem_bifiltration_test (n : ℕ) (i j : ℤ)
    (b : Perm (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) ℤ) :
    (∑ w, ofPoly (b w) * permElement w) ∈ bifiltration n i j ↔
      ∀ w, b w ≠ 0 → 2 * ((b w).totalDegree : ℤ) ≤ i ∧ -j ≤ -(2 * (invCount w : ℤ)) := by
  rw [← polyPermSum_apply, mem_bifiltration_iff, coords_polyPermSum]
  exact forall₂_congr fun w _ => and_congr_right fun _ => neg_le_neg_iff.symm

/-- The form `t` of the source vanishes on `F^{≤(i,j)}` as soon as one of `i`, `j` is less than
`(n + 1) n`. -/
theorem frobeniusForm_bifiltration_test (n : ℕ) (i j : ℤ) (h : NilAffineHeckeRing n)
    (hh : h ∈ bifiltration n i j) (hij : i < (n + 1) * n ∨ j < (n + 1) * n) :
    frobeniusForm n h = 0 :=
  frobeniusForm_eq_zero_of_mem_bifiltration hh hij

end ComplementaryLemmas.NilAffineBifiltration

import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.PBWSimple
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.SymbolBound
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootVectorWeight

/-!
# Traces on the rescaled lattice

Let `V` be the lattice of elements of `U_ℏ` with divisible defects, so that `V / ℏ V` is a
commutative algebra with the bracket `ℏ⁻¹ [·, ·]`. A functional on `V / ℏ V` that kills all
brackets and the monomials in the `ℏ H i`, and is continuous, is zero: by descending induction on
the degree, a monomial with a root letter `y` is, up to monomials with fewer root letters, a
multiple of a bracket with `y`, as `y` has a weight that some `H i` sees.

## Main definitions

* `Canon.FormalQuantumGroup.IsStandardData.defectLayer`: the elements of `V` divisible by `ℏ ^ p`.
* `Canon.FormalQuantumGroup.letterLift`: the rescaled root vectors and Cartan generators.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.eq_zero_of_bracket_eq_zero`
-/

open PowerSeries

noncomputable section

-- equality of letters is decided by their decidable equality
attribute [local instance 1100] instBEqOfDecidableEq

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I}

variable (D d w) in
/-- A letter of the PBW monomials without its rescaling. -/
def letterVector : PBWLetter w → FormalQuantumGroup D.a d :=
  Sum.elim (rootVectorF D.a d w) (Sum.elim (H D.a d) (rootVectorE D.a d w))

variable (D d w) in
/-- A letter of the PBW monomials times `ℏ`. -/
def letterLift (b : PBWLetter w) : FormalQuantumGroup D.a d :=
  (X : PowerSeries k) • letterVector D d w b

omit [Fintype I] [DecidableEq I] [CharZero k] in
/-- A scalar acts as its constant series. -/
theorem C_smul_eq_smul (c : k) (x : FormalQuantumGroup D.a d) :
    (C c : PowerSeries k) • x = c • x :=
  (IsScalarTower.algebraMap_smul (PowerSeries k) c x)

omit [Fintype I] [CharZero k] in
/-- A product of scaled powers of letters, rescaled, is a scaled product of repeated letters. -/
private theorem X_pow_smul_prod_letters {β : Type*} (c : β → PowerSeries k)
    (f : β → PBWLetter w) (e : β → ℕ) : ∀ l : List β,
    (X : PowerSeries k) ^ (l.map e).sum • (l.map fun x ↦
      algebraMap (PowerSeries k) (FormalQuantumGroup D.a d) (c x) *
        letterVector D d w (f x) ^ e x).prod =
    (l.map c).prod • ((l.flatMap fun x ↦ List.replicate (e x) (f x)).map
      (letterLift D d w)).prod
  | [] => by simp
  | x :: l => by
    simp only [List.map_cons, List.sum_cons, List.prod_cons, List.flatMap_cons, List.map_append,
      List.prod_append, List.map_replicate, List.prod_replicate]
    rw [pow_add, ← smul_mul_smul_comm, X_pow_smul_prod_letters c f e l, ← Algebra.smul_def,
      smul_comm, letterLift, smul_pow, smul_mul_smul_comm]

namespace IsStandardData

variable (h : IsStandardData D d w)
include h

omit h in
/-- The elements with divisible defects that are divisible by `ℏ ^ p`. -/
def defectLayer (h : IsStandardData D d w) (p : ℕ) :
    Submodule (PowerSeries k) (FormalQuantumGroup D.a d) :=
  h.defectLattice ⊓ LinearMap.range
    (LinearMap.lsmul (PowerSeries k) (FormalQuantumGroup D.a d) ((X : PowerSeries k) ^ p))

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem mem_defectLayer_iff {p : ℕ} {x : FormalQuantumGroup D.a d} :
    x ∈ h.defectLayer p ↔ x ∈ h.defectLattice ∧ ∃ u, x = (X : PowerSeries k) ^ p • u := by
  simp [defectLayer, eq_comm]

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem defectLayer_zero : h.defectLayer 0 = h.defectLattice :=
  inf_eq_left.2 fun x _ ↦ ⟨x, by simp⟩

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem defectLayer_anti {p q : ℕ} (hpq : p ≤ q) : h.defectLayer q ≤ h.defectLayer p :=
    fun x hx ↦ by
  obtain ⟨hx, u, rfl⟩ := h.mem_defectLayer_iff.1 hx
  exact h.mem_defectLayer_iff.2
    ⟨hx, (X : PowerSeries k) ^ (q - p) • u, by rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hpq]⟩

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem mul_mem_defectLayer {p q : ℕ} {x y : FormalQuantumGroup D.a d} (hx : x ∈ h.defectLayer p)
    (hy : y ∈ h.defectLayer q) : x * y ∈ h.defectLayer (p + q) := by
  obtain ⟨hx, u, rfl⟩ := h.mem_defectLayer_iff.1 hx
  obtain ⟨hy, v, rfl⟩ := h.mem_defectLayer_iff.1 hy
  exact h.mem_defectLayer_iff.2 ⟨h.defectLattice_mul_mem hx hy, u * v,
    by rw [smul_mul_smul_comm, ← pow_add]⟩

/-- The rescaled letters have divisible defects. -/
theorem letterLift_mem_defectLayer (b : PBWLetter w) :
    letterLift D d w b ∈ h.defectLayer 1 := by
  refine h.mem_defectLayer_iff.2 ⟨?_, _, by rw [letterLift, pow_one]⟩
  have key : ∀ (l : List I) (s : I ⊕ I ⊕ I), (X : PowerSeries k) •
      FormalQuantumGroup.mk D.a d (braidWord D.a d l (FreeAlgebra.ι k s)) ∈ h.defectLattice :=
    fun l s ↦ by
      have e : (X : PowerSeries k) •
          FormalQuantumGroup.mk D.a d (braidWord D.a d l (FreeAlgebra.ι k s)) =
          FormalQuantumGroup.mk D.a d (X * braidWord D.a d l (FreeAlgebra.ι k s)) := by
        rw [Algebra.smul_def, map_mul]
        congr 1
        refine congrArg (FormalQuantumGroup.mk D.a d) ?_
        simp [scalarSeries, PowerSeries.map_X]
      rw [e]
      exact h.isRescaledSubring_defectSubring.braidWord_mem D.a d l s
  rcases b with r | i | r
  · exact key _ _
  · exact h.X_smul_H_mem_defectLattice i
  · exact key _ _

/-- A product of letters lies in the layer of its length. -/
theorem prod_letterLift_mem_defectLayer : ∀ l : List (PBWLetter w),
    (l.map (letterLift D d w)).prod ∈ h.defectLayer l.length
  | [] => by
    rw [List.map_nil, List.prod_nil, List.length_nil, defectLayer_zero]
    exact h.one_mem_defectLattice
  | b :: l => by
    rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
    exact h.mul_mem_defectLayer (h.letterLift_mem_defectLayer b)
      (prod_letterLift_mem_defectLayer l)

/-- Products of the letters in different orders differ by a multiple of `ℏ` in the lattice. -/
theorem exists_prod_sub_prod_of_perm {l l' : List (PBWLetter w)} (hp : l.Perm l') :
    ∃ z ∈ h.defectLattice, (l.map (letterLift D d w)).prod - (l'.map (letterLift D d w)).prod =
      (X : PowerSeries k) • z := by
  induction hp with
  | nil => exact ⟨0, zero_mem _, by simp⟩
  | cons b _ ih =>
    obtain ⟨z, hz, e⟩ := ih
    refine ⟨_, h.defectLattice_mul_mem (h.letterLift_mem_defectLayer b).1 hz, ?_⟩
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← mul_sub, e, mul_smul_comm]
  | swap a b l =>
    set u := letterVector D d w a with hu
    set v := letterVector D d w b with hv
    have hz : (X : PowerSeries k) • (v * u - u * v) ∈ h.defectLattice :=
      h.mem_defectLattice_of_X_smul_eq (h.letterLift_mem_defectLayer b).1
        (h.letterLift_mem_defectLayer a).1
        (by simp only [letterLift, hu, hv, smul_mul_smul_comm, smul_smul, smul_sub])
    refine ⟨_, h.defectLattice_mul_mem hz (h.prod_letterLift_mem_defectLayer l).1, ?_⟩
    simp only [List.map_cons, List.prod_cons, letterLift, ← hu, ← hv, smul_mul_assoc,
      mul_smul_comm, smul_smul, ← smul_sub, sub_mul, mul_assoc]
  | trans _ _ ih ih' =>
    obtain ⟨z, hz, e⟩ := ih
    obtain ⟨z', hz', e'⟩ := ih'
    exact ⟨_, add_mem hz hz', by rw [smul_add, ← e, ← e']; abel⟩

/-- A rescaled monomial is a multiple of the product of its letters, modulo the next layer. -/
theorem exists_pbwMonomial_sub_prod_mem (J : PBWIndex w) :
    ∃ s : PowerSeries k, constantCoeff s ≠ 0 ∧
      (X : PowerSeries k) ^ J.degree • pbwMonomial D d w J.1 J.2.1 J.2.2 -
        s • ((pbwLetters J).map (letterLift D d w)).prod ∈ h.defectLayer (J.degree + 1) := by
  classical
  obtain ⟨m, κ, n⟩ := J
  set PF : List (PBWLetter w) := (List.finRange w.length).reverse.flatMap
    fun r ↦ List.replicate (m r) (Sum.inl r) with hPF
  set PH : List (PBWLetter w) := Finset.univ.toList.flatMap
    fun i : I ↦ List.replicate (κ i) (Sum.inr (Sum.inl i)) with hPH
  set PE : List (PBWLetter w) := (List.finRange w.length).reverse.flatMap
    fun r ↦ List.replicate (n r) (Sum.inr (Sum.inr r)) with hPE
  have hlett : pbwLetters ((m, κ, n) : PBWIndex w) = PF ++ PH ++ PE := by
    simp [pbwLetters, letterOrder, List.flatMap_append, List.flatMap_map, -List.map_reverse,
      PF, PH, PE]
  set sF := ((List.finRange w.length).reverse.map fun r ↦ invFactorial d (w.get r) (m r)).prod
  set sE := ((List.finRange w.length).reverse.map fun r ↦ invFactorial d (w.get r) (n r)).prod
  set sH := (Finset.univ.toList.map fun i : I ↦ C ((d i : k) ^ κ i)).prod
  refine ⟨sF * sH * sE, ?_, ?_⟩
  · simp [sF, sH, sE, map_list_prod, List.prod_eq_zero_iff, Classical.constantCoeff_invFactorial,
      Finset.prod_eq_zero_iff,
      ExpAdjoint.invFact, Nat.factorial_ne_zero]
  have hsum : ∀ g : Fin w.length → ℕ,
      ((List.finRange w.length).reverse.map g).sum = ∑ r, g r := fun g ↦ by
    rw [List.map_reverse, List.sum_reverse, ← List.ofFn_eq_map, List.sum_ofFn]
  have eF : (X : PowerSeries k) ^ (∑ r, m r) • (List.ofFn fun r ↦
      algebraMap (PowerSeries k) (FormalQuantumGroup D.a d) (invFactorial d (w.get r) (m r)) *
        rootVectorF D.a d w r ^ m r).reverse.prod =
      sF • (PF.map (letterLift D d w)).prod := by
    rw [← hsum, List.ofFn_eq_map, ← List.map_reverse]
    exact X_pow_smul_prod_letters (fun r ↦ invFactorial d (w.get r) (m r)) Sum.inl m
      (List.finRange w.length).reverse
  have eE : (X : PowerSeries k) ^ (∑ r, n r) • (List.ofFn fun r ↦
      algebraMap (PowerSeries k) (FormalQuantumGroup D.a d) (invFactorial d (w.get r) (n r)) *
        rootVectorE D.a d w r ^ n r).reverse.prod =
      sE • (PE.map (letterLift D d w)).prod := by
    rw [← hsum, List.ofFn_eq_map, ← List.map_reverse]
    exact X_pow_smul_prod_letters (fun r ↦ invFactorial d (w.get r) (n r))
      (fun r ↦ Sum.inr (Sum.inr r)) n (List.finRange w.length).reverse
  have eH : (X : PowerSeries k) ^ (∑ i, κ i) • cartanMonomial D.a d κ =
      sH • (PH.map (letterLift D d w)).prod := by
    have hs : (Finset.univ.toList.map κ).sum = ∑ i, κ i := Finset.sum_map_toList _ _
    rw [← hs, ← X_pow_smul_prod_letters (fun i ↦ C ((d i : k) ^ κ i))
      (fun i ↦ Sum.inr (Sum.inl i)) κ Finset.univ.toList, cartanMonomial,
      ← Finset.noncommProd_toFinset (hl := Finset.nodup_toList Finset.univ)]
    · refine congrArg (_ • ·) (Finset.noncommProd_congr (Finset.toList_toFinset _).symm
        (fun i _ ↦ ?_) _)
      rw [← Algebra.smul_def, C_smul_eq_smul, smul_pow]
      rfl
    · exact fun i _ j _ _ ↦ (Algebra.commute_algebraMap_left _ _).mul_left
        ((Algebra.commute_algebraMap_right _ _).mul_right ((commute_H D.a d i j).pow_pow _ _))
  have eK : K D.a d (∑ r, m r • D.wordRoot w r) - 1 ∈ h.defectLayer 1 := by
    refine h.mem_defectLayer_iff.2
      ⟨sub_mem (h.K_mem_defectLattice _) h.one_mem_defectLattice, ?_⟩
    rw [pow_one]
    exact exists_eq_X_smul_of_classicalHom_eq_zero d (by
      rw [map_sub, map_one, K, classicalHom_mk, expSeries,
        ← coeff_zero_eq_constantCoeff_apply, coeff_mk]
      simp)
  have hdeg : PBWIndex.degree ((m, κ, n) : PBWIndex w) =
      (∑ r, m r) + (∑ i, κ i) + ∑ r, n r := by simp [PBWIndex.degree]
  have hmain : (X : PowerSeries k) ^ PBWIndex.degree ((m, κ, n) : PBWIndex w) •
      pbwMonomial D d w m κ n - (sF * sH * sE) •
        ((pbwLetters ((m, κ, n) : PBWIndex w)).map (letterLift D d w)).prod =
      (sF * sH * sE) • ((PF.map (letterLift D d w)).prod *
        (K D.a d (∑ r, m r • D.wordRoot w r) - 1) *
        ((PH ++ PE).map (letterLift D d w)).prod) := by
    rw [hdeg, pbwMonomial,
      show ∀ (a b c : ℕ) (F' K' H' E' : FormalQuantumGroup D.a d),
          (X : PowerSeries k) ^ (a + b + c) • (F' * K' * H' * E') =
            ((X : PowerSeries k) ^ a • F') * K' *
              ((X : PowerSeries k) ^ b • H') * ((X : PowerSeries k) ^ c • E') from fun a b c F' K'
                H' E' ↦ by
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]
        congr 2
        ring,
      eF, eH, eE, hlett]
    simp only [List.map_append, List.prod_append, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_sub, sub_mul, mul_one, mul_assoc, smul_sub]
    (congr 2; first | rfl | ring)
  refine hmain ▸ Submodule.smul_mem _ _ (h.defectLayer_anti (le_of_eq ?_)
    (h.mul_mem_defectLayer (h.mul_mem_defectLayer (h.prod_letterLift_mem_defectLayer PF) eK)
      (h.prod_letterLift_mem_defectLayer (PH ++ PE))))
  have := congrArg List.length hlett
  rw [length_pbwLetters] at this
  simp only [List.length_append] at this ⊢
  omega

/-- A functional killing `ℏ V` and the next layer kills a layer with all monomials of its degree. -/
theorem apply_eq_zero_of_monomial (ψ : FormalQuantumGroup D.a d →ₗ[k] k) {j : ℕ}
    (h0 : ∀ v ∈ h.defectLattice, ψ ((X : PowerSeries k) • v) = 0)
    (hnext : ∀ v ∈ h.defectLayer (j + 1), ψ v = 0)
    (hmon : ∀ J : PBWIndex w, J.degree = j →
      ψ ((pbwLetters J).map (letterLift D d w)).prod = 0)
    {v : FormalQuantumGroup D.a d} (hv : v ∈ h.defectLayer j) : ψ v = 0 := by
  classical
  have hscal : ∀ (r : PowerSeries k), ∀ x ∈ h.defectLattice,
      ψ (r • x) = constantCoeff r * ψ x := fun r x hx ↦ by
    conv_lhs => rw [eq_X_mul_shift_add_const r, add_smul, mul_smul, C_smul_eq_smul]
    rw [map_add, h0 _ (Submodule.smul_mem _ _ hx), map_smul, zero_add, smul_eq_mul]
  have hmem : ∀ J : PBWIndex w,
      (X : PowerSeries k) ^ J.degree • pbwMonomial D d w J.1 J.2.1 J.2.2 ∈ h.defectLattice :=
    h.isRescaledSubring_defectSubring.X_pow_smul_pbwMonomial_mem
  obtain ⟨hvV, u, rfl⟩ := h.mem_defectLayer_iff.1 hv
  obtain ⟨e, he, -⟩ := h.isTopologicalBasis.existsUnique u
  have hc : ∀ N : ℕ, ∃ s : Finset (PBWIndex w),
      (∀ J ∉ s, (X : PowerSeries k) ^ N ∣ X ^ j * e J) ∧ ∃ y, (X : PowerSeries k) ^ j • u -
        ∑ J ∈ s, (X ^ j * e J) • pbwMonomial D d w J.1 J.2.1 J.2.2 =
          (X : PowerSeries k) ^ N • y := fun N ↦ by
    obtain ⟨s, hs, y, hy⟩ := he N
    refine ⟨s, fun J hJ ↦ dvd_mul_of_dvd_right (hs J hJ) _, (X : PowerSeries k) ^ j • y, ?_⟩
    simp only [mul_smul, ← Finset.smul_sum, ← smul_sub, hy]
    exact smul_comm _ _ _
  choose c hc' using h.X_pow_dvd_coordinate_of_mem_defectLattice hmem hvV hc
  obtain ⟨s, -, y, hy⟩ := hc (j + 1)
  have hterm : ∀ J : PBWIndex w, (X ^ j * e J) • pbwMonomial D d w J.1 J.2.1 J.2.2 =
      c J • ((X : PowerSeries k) ^ J.degree • pbwMonomial D d w J.1 J.2.1 J.2.2) := fun J ↦ by
    rw [smul_smul, mul_comm (c J), ← hc']
  have hsum : ∑ J ∈ s, (X ^ j * e J) • pbwMonomial D d w J.1 J.2.1 J.2.2 ∈ h.defectLattice :=
    sum_mem fun J _ ↦ by rw [hterm]; exact Submodule.smul_mem _ _ (hmem J)
  have hy' : ψ ((X : PowerSeries k) ^ (j + 1) • y) = 0 :=
    hnext _ (h.mem_defectLayer_iff.2 ⟨hy ▸ sub_mem hvV hsum, y, rfl⟩)
  rw [sub_eq_iff_eq_add] at hy
  rw [hy, map_add, hy', zero_add, map_sum]
  refine Finset.sum_eq_zero fun J _ ↦ ?_
  rcases lt_trichotomy J.degree j with hlt | heq | hgt
  · have e1 : c J = X ^ (j - J.degree) * e J := by
      refine mul_left_cancel₀ (pow_ne_zero J.degree (X_ne_zero (R := k))) ?_
      rw [← hc', ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]
    rw [hterm, hscal _ _ (hmem J), e1, map_mul, map_pow, constantCoeff_X,
      zero_pow (by omega), zero_mul, zero_mul]
  · obtain ⟨r, -, hr⟩ := h.exists_pbwMonomial_sub_prod_mem J
    have := hnext _ (h.defectLayer_anti (by omega) hr)
    rw [map_sub, sub_eq_zero, hscal _ _ (h.prod_letterLift_mem_defectLayer _).1, hmon J heq,
      mul_zero] at this
    rw [hterm, hscal _ _ (hmem J), this, mul_zero]
  · rw [hterm, hscal _ _ (hmem J)]
    refine mul_eq_zero_of_right _ (hnext _ (h.mem_defectLayer_iff.2 ⟨hmem J,
      (X : PowerSeries k) ^ (J.degree - (j + 1)) • pbwMonomial D d w J.1 J.2.1 J.2.2, ?_⟩))
    rw [smul_smul, ← pow_add, Nat.add_sub_cancel' (by omega)]

/-- The weights of the letters that are root vectors. -/
theorem exists_letterWeight (b : PBWLetter w) (hb : ∀ i, b ≠ Sum.inr (Sum.inl i)) :
    ∃ (γ : I → k) (i : I), γ i ≠ 0 ∧ ∀ j, letterVector D d w b * H D.a d j -
      H D.a d j * letterVector D d w b = -γ j • letterVector D d w b := by
  have hT : ∀ i, ∃ f : FormalQuantumGroup D.a d →ₐ[k] FormalQuantumGroup D.a d, ∀ u,
      f (FormalQuantumGroup.mk D.a d u) =
        FormalQuantumGroup.mk D.a d (HAdic.extend (braidSymmetry D.a d i) u) := fun i ↦ by
    obtain ⟨T, hT⟩ := exists_braidSymmetry_hom_of_scaling h.isFiniteType (one_ne_zero (α := k))
      (fun j ↦ by rw [one_mul]; exact h.coe_scaling j) i
    exact ⟨T.restrictScalars k, hT⟩
  have hne : ∀ β : I →₀ ℤ, β ≠ 0 → ∃ i, (D.rootLattice.coroot i β : k) ≠ 0 := fun β hβ ↦ by
    by_contra hall
    push Not at hall
    refine hβ (h.isFiniteType.eq_zero_of_rootHom_eq_zero (funext fun i ↦ ?_))
    rw [D.weightLattice_rootHom_apply]
    exact_mod_cast hall i
  have hroot := H_mul_rootVector_of_descent hT w
  rcases b with r | i | r
  · obtain ⟨i, hi⟩ := hne _ (neg_ne_zero.2 (D.wordRoot_ne_zero w r))
    exact ⟨fun j ↦ (D.rootLattice.coroot j (-D.wordRoot w r) : k), i, hi, fun j ↦ by
      rw [letterVector, Sum.elim_inl, neg_smul, ← (hroot r j).2, neg_sub]⟩
  · exact absurd rfl (hb i)
  · obtain ⟨i, hi⟩ := hne _ (D.wordRoot_ne_zero w r)
    exact ⟨fun j ↦ (D.rootLattice.coroot j (D.wordRoot w r) : k), i, hi, fun j ↦ by
      rw [letterVector, Sum.elim_inr, Sum.elim_inr, neg_smul, ← (hroot r j).1, neg_sub]⟩

/-- **Vanishing of traces**: a functional of the lattice modulo `ℏ` that kills brackets and the
rescaled Cartan monomials and is continuous is zero. -/
theorem eq_zero_of_bracket_eq_zero (ψ : FormalQuantumGroup D.a d →ₗ[k] k)
    (h0 : ∀ v ∈ h.defectLattice, ψ ((X : PowerSeries k) • v) = 0)
    (hbr : ∀ a ∈ h.defectLattice, ∀ b ∈ h.defectLattice, ∀ z,
      (X : PowerSeries k) • z = a * b - b * a → ψ z = 0)
    (hcont : ∃ N, ∀ v ∈ h.defectLayer N, ψ v = 0)
    (hcartan : ∀ κ : I → ℕ,
      ψ ((X : PowerSeries k) ^ (∑ i, κ i) • cartanMonomial D.a d κ) = 0)
    {v : FormalQuantumGroup D.a d} (hv : v ∈ h.defectLattice) : ψ v = 0 := by
  classical
  obtain ⟨N, hN⟩ := hcont
  suffices key : ∀ m j, N ≤ j + m → ∀ v ∈ h.defectLayer j, ψ v = 0 from
    key N 0 (by omega) v (by rwa [h.defectLayer_zero])
  intro m
  induction m with
  | zero => exact fun j hj v hv ↦ hN v (h.defectLayer_anti (by omega) hv)
  | succ m ih =>
    intro j hj v hv
    have hnext := ih (j + 1) (by omega)
    let P : List (PBWLetter w) → FormalQuantumGroup D.a d :=
      fun l ↦ (l.map (letterLift D d w)).prod
    let root : PBWLetter w → Bool := Sum.elim (fun _ ↦ true) (Sum.elim (fun _ ↦ false) fun _ ↦ true)
    have hperm : ∀ l l' : List (PBWLetter w), l.Perm l' → ψ (P l) = ψ (P l') := fun l l' hp ↦ by
      obtain ⟨z, hz, e⟩ := h.exists_prod_sub_prod_of_perm hp
      rw [← sub_eq_zero, ← map_sub]
      exact (congrArg ψ e).trans (h0 z hz)
    suffices hall : ∀ c, ∀ l : List (PBWLetter w), l.countP root < c → l.length = j →
        ψ (P l) = 0 from
      h.apply_eq_zero_of_monomial ψ h0 hnext
        (fun J hJ ↦ hall _ _ (Nat.lt_succ_self _) (by rwa [length_pbwLetters])) hv
    intro c
    induction c with
    | zero => exact fun l hl ↦ absurd hl (Nat.not_lt_zero _)
    | succ c ihc =>
      intro l hl hlen
      -- the Cartan letters and the root letters of `l`
      set L := l.filter fun b ↦ !root b with hL
      set R := l.filter root with hR
      have hLR : (R ++ L).Perm l := List.filter_append_perm root l
      have hcount : R.length ≤ c := by
        rw [hR, ← List.countP_eq_length_filter]; omega
      rcases R with _ | ⟨r, R⟩
      · -- only Cartan letters
        rw [← hperm _ _ hLR, List.nil_append]
        let κ : I → ℕ := fun i ↦ L.count (Sum.inr (Sum.inl i))
        have hJ : (pbwLetters ((0, κ, 0) : PBWIndex w)).Perm L := by
          refine List.perm_iff_count.2 fun b ↦ ?_
          rw [count_pbwLetters]
          rcases b with r | i | r
          · exact (List.count_eq_zero.2 (by simp [L, root])).symm
          · rfl
          · exact (List.count_eq_zero.2 (by simp [L, root])).symm
        obtain ⟨s, hs, hmem⟩ := h.exists_pbwMonomial_sub_prod_mem ((0, κ, 0) : PBWIndex w)
        have hdeg : PBWIndex.degree ((0, κ, 0) : PBWIndex w) = j := by
          rw [← length_pbwLetters, hJ.length_eq, ← hlen, ← hLR.length_eq, List.nil_append]
        have e := hnext _ (h.defectLayer_anti (by omega) hmem)
        rw [show PBWIndex.degree ((0, κ, 0) : PBWIndex w) = ∑ i, κ i by simp [PBWIndex.degree],
          pbwMonomial_cartan, map_sub, hcartan, zero_sub, neg_eq_zero,
          eq_X_mul_shift_add_const s, add_smul, mul_smul, C_smul_eq_smul, map_add,
          h0 _ (Submodule.smul_mem _ _ (h.prod_letterLift_mem_defectLayer _).1), map_smul,
          zero_add, smul_eq_mul, mul_eq_zero, or_iff_right hs] at e
        rw [← hperm _ _ hJ]
        exact e
      · rw [← hperm _ _ hLR]
        have hr : root r = true := List.of_mem_filter (hR ▸ List.mem_cons_self)
        obtain ⟨γ, i, hγ, hweight⟩ := h.exists_letterWeight r fun i e ↦ by simp [e, root] at hr
        set x := letterVector D d w r
        -- the derivation `[x, ·]`
        let δ : FormalQuantumGroup D.a d → FormalQuantumGroup D.a d := fun u ↦ x * u - u * x
        have hδmul : ∀ a b, δ (a * b) = δ a * b + a * δ b := fun a b ↦ by
          simp only [δ, sub_mul, mul_sub, mul_assoc]; abel
        have hδH : ∀ m' : I, δ (letterLift D d w (Sum.inr (Sum.inl m'))) =
            -γ m' • letterLift D d w r := fun m' ↦ by
          simp only [δ, letterLift, mul_smul_comm, smul_mul_assoc, ← smul_sub]
          rw [show letterVector D d w (Sum.inr (Sum.inl m')) = H D.a d m' from rfl, hweight]
          exact smul_comm _ _ _
        have hδmem : ∀ b, δ (letterLift D d w b) ∈ h.defectLayer 1 := fun b ↦ by
          refine h.mem_defectLayer_iff.2 ⟨h.mem_defectLattice_of_X_smul_eq
            (h.letterLift_mem_defectLayer r).1 (h.letterLift_mem_defectLayer b).1 ?_,
            x * letterVector D d w b - letterVector D d w b * x, ?_⟩
          · simp only [δ, letterLift, smul_sub, smul_mul_assoc, mul_smul_comm]
            rfl
          · simp only [δ, letterLift, pow_one, smul_sub, smul_mul_assoc, mul_smul_comm]
        -- a bracket applied factor by factor
        have hderiv : ∀ (M A B : List (PBWLetter w)), (∀ M₁ b M₂, M = M₁ ++ b :: M₂ →
            ψ (P (A ++ M₁) * δ (letterLift D d w b) * P (M₂ ++ B)) = 0) →
            ψ (P A * δ (P M) * P B) = 0 := by
          intro M
          induction M with
          | nil => intro A B _; simp [P, δ]
          | cons b M ihM =>
            intro A B hM
            have e1 : P (b :: M) = letterLift D d w b * P M := rfl
            have e2 : ∀ a b : List (PBWLetter w), P (a ++ b) = P a * P b := fun a b ↦ by
              simp [P]
            rw [e1, hδmul, mul_add, add_mul, map_add]
            have t1 := hM [] b M rfl
            rw [List.append_nil, e2 M B] at t1
            have t2 := ihM (A ++ [b]) B fun M₁ b' M₂ eM ↦ by
              have := hM (b :: M₁) b' M₂ (by rw [eM]; rfl)
              simpa using this
            rw [e2 A [b], show P [b] = letterLift D d w b by simp [P]] at t2
            simp only [mul_assoc] at t1 t2 ⊢
            rw [t1, t2, add_zero]
        -- substituting any layer one element into a product with fewer root letters
        have hsubst : ∀ A B : List (PBWLetter w), (A ++ B).length + 1 = j →
            (A ++ B).countP root + 1 < c → ∀ z ∈ h.defectLayer 1, ψ (P A * z * P B) = 0 := by
          intro A B hlAB hcAB z hz
          refine h.apply_eq_zero_of_monomial (j := 1)
            (ψ ∘ₗ LinearMap.mulRight k (P B) ∘ₗ LinearMap.mulLeft k (P A)) (fun u hu ↦ ?_)
            (fun u hu ↦ ?_) (fun J hJ ↦ ?_) hz
          · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
              mul_smul_comm, smul_mul_assoc]
            exact h0 _ (h.defectLattice_mul_mem (h.defectLattice_mul_mem
              (h.prod_letterLift_mem_defectLayer A).1 hu) (h.prod_letterLift_mem_defectLayer B).1)
          · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
            refine hnext _ (h.defectLayer_anti (le_of_eq ?_) (h.mul_mem_defectLayer
              (h.mul_mem_defectLayer (h.prod_letterLift_mem_defectLayer A) hu)
              (h.prod_letterLift_mem_defectLayer B)))
            simp only [List.length_append] at hlAB
            omega
          · have e : P A * P (pbwLetters J) * P B = P (A ++ pbwLetters J ++ B) := by
              simp [P, mul_assoc]
            simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
            refine (congrArg ψ e).trans (ihc _ ?_ ?_)
            · have := (pbwLetters J).countP_le_length (p := root)
              rw [length_pbwLetters, hJ] at this
              simp only [List.countP_append] at hcAB ⊢
              omega
            · simp only [List.length_append, length_pbwLetters, hJ] at hlAB ⊢
              omega
        -- the induction on the Cartan letters
        suffices hM : ∀ s p, ∀ M : List I, M.length = s → p + M.length + R.length + 1 = j →
            ψ (P (r :: (List.replicate p (Sum.inr (Sum.inl i)) ++
              M.map (fun m' ↦ Sum.inr (Sum.inl m')) ++ R))) = 0 by
          have hLm : ∃ M : List I, L = M.map (fun m' ↦ Sum.inr (Sum.inl m')) := by
            refine ⟨L.filterMap (Sum.elim (fun _ ↦ none) (Sum.elim some fun _ ↦ none)), ?_⟩
            have hall : ∀ b ∈ L, root b = false := fun b hb ↦ by simpa using List.of_mem_filter hb
            clear_value L
            clear hLR hL
            induction L with
            | nil => rfl
            | cons b L ihL =>
              have hb := hall b List.mem_cons_self
              rcases b with b | b | b <;> simp [root] at hb ⊢
              exact ihL fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)
          obtain ⟨M, hMe⟩ := hLm
          have := hM M.length 0 M rfl (by
            have := hLR.length_eq
            simp only [List.length_append, List.length_cons, hMe, List.length_map] at this
            omega)
          rw [List.replicate_zero, List.nil_append, ← hMe] at this
          rw [← this]
          exact hperm _ _ (List.Perm.cons r List.perm_append_comm)
        have hRroot : ∀ b ∈ R, root b = true := fun b hb ↦
          List.of_mem_filter (hR ▸ List.mem_cons_of_mem r hb)
        have hcR : R.countP root = R.length := List.countP_eq_length.2 hRroot
        simp only [List.length_cons] at hcount
        intro s
        induction s using Nat.strong_induction_on with
        | _ s ihs =>
          intro p M hMs hlen'
          let cart : I → PBWLetter w := fun m' ↦ Sum.inr (Sum.inl m')
          set A : List (PBWLetter w) := List.replicate (p + 1) (cart i) with hA
          have hPapp : ∀ a b : List (PBWLetter w), P (a ++ b) = P a * P b := fun a b ↦ by simp [P]
          have hPlen : P (A ++ M.map cart ++ R) ∈ h.defectLattice :=
            (h.prod_letterLift_mem_defectLayer _).1
          -- the bracket with `r` vanishes
          have hzero : ψ (δ (P (A ++ M.map cart ++ R))) = 0 :=
            hbr _ (h.letterLift_mem_defectLayer r).1 _ hPlen _ (by
              simp only [δ, letterLift, smul_sub, smul_mul_assoc, mul_smul_comm]; rfl)
          rw [hPapp, hPapp, hδmul, hδmul, add_mul, map_add, map_add] at hzero
          -- on the root letters
          have t3 : ψ (P A * P (M.map cart) * δ (P R)) = 0 := by
            have := hderiv R (A ++ M.map cart) [] fun R₁ b R₂ eR ↦ by
              refine hsubst _ _ ?_ ?_ _ (hδmem b)
              · simp [A, eR] at hlen' ⊢; omega
              · have : R.countP root = R₁.countP root + (b :: R₂).countP root := by
                  rw [eR, List.countP_append]
                rw [List.countP_cons, hRroot b (eR ▸ List.mem_append_right _ List.mem_cons_self),
                  hcR] at this
                simp [A, cart, root, List.countP_replicate, List.countP_map, Function.comp_def]
                  at this ⊢
                omega
            simpa [hPapp, P] using this
          -- on the other Cartan letters
          have t2 : ψ (P A * δ (P (M.map cart)) * P R) = 0 := by
            refine hderiv _ A R fun M₁ b M₂ eM ↦ ?_
            obtain ⟨M₁', M₂'', rfl, rfl, hb⟩ := List.map_eq_append_iff.1 eM
            obtain ⟨m', M₂', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hb
            rw [hδH, mul_smul_comm, smul_mul_assoc, map_smul]
            refine smul_eq_zero_of_right _ ?_
            have := ihs (M₁' ++ M₂').length (by simp at hMs ⊢; omega) (p + 1) (M₁' ++ M₂') rfl
              (by simp at hlen' ⊢; omega)
            rw [← this, show P (A ++ M₁'.map cart) * letterLift D d w r *
              P (M₂'.map cart ++ R) = P (A ++ M₁'.map cart ++ r :: (M₂'.map cart ++ R)) by
                simp [P, mul_assoc]]
            refine hperm _ _ (List.perm_middle.trans ?_)
            simp [A, cart]
          -- on the chosen Cartan letter
          have t1 : ∀ n, ∀ B B' : List (PBWLetter w), ψ
            (P B * δ (P (List.replicate (n + 1) (cart i)))
              * P B') = -(((n + 1 : ℕ) : k) * γ i) *
                ψ (P (r :: (B ++ List.replicate n (cart i) ++ B'))) := by
            intro n
            induction n with
            | zero =>
              intro B B'
              rw [show P (List.replicate 1 (cart i)) = letterLift D d w (cart i) by simp [P], hδH,
                mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
              rw [show P B * letterLift D d w r * P B' = P (B ++ r :: B') by simp [P, mul_assoc],
                hperm _ _ List.perm_middle]
              simp
            | succ n ihn =>
              intro B B'
              rw [show P (List.replicate (n + 2) (cart i)) =
                letterLift D d w (cart i) * P (List.replicate (n + 1) (cart i)) from rfl, hδmul,
                mul_add, add_mul, map_add, hδH, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
                map_smul, smul_eq_mul]
              have e1 : P B * (letterLift D d w r * P (List.replicate (n + 1) (cart i))) * P B' =
                  P (B ++ r :: (List.replicate (n + 1) (cart i) ++ B')) := by simp [P, mul_assoc]
              have e2 : P B * (letterLift D d w (cart i) *
                  δ (P (List.replicate (n + 1) (cart i)))) * P B' =
                  P (B ++ [cart i]) * δ (P (List.replicate (n + 1) (cart i))) * P B' := by
                simp [P, mul_assoc]
              rw [e1, e2, ihn, hperm _ _ List.perm_middle]
              have hp : (r :: (B ++ [cart i] ++ List.replicate n (cart i) ++ B')).Perm
                  (r :: (B ++ List.replicate (n + 1) (cart i) ++ B')) := by
                simp [List.replicate_succ]
              rw [hperm _ _ hp, List.append_assoc B]
              push_cast
              ring
          have t1' := t1 p [] (M.map cart ++ R)
          rw [show P ([] : List (PBWLetter w)) = 1 from rfl, one_mul, hPapp, ← mul_assoc,
            List.nil_append, ← List.append_assoc] at t1'
          rw [t2, t3, add_zero, add_zero, hA, t1', mul_eq_zero] at hzero
          exact hzero.resolve_left
            (neg_ne_zero.2 (mul_ne_zero (Nat.cast_ne_zero.2 p.succ_ne_zero) hγ))

end IsStandardData

end Canon.FormalQuantumGroup

end

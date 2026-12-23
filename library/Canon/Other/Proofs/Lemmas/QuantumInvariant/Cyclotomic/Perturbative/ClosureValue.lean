import Canon.Other.Proofs.Lemmas.FiniteType.Tree.Word
import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Perturbative.ClosureDiagram
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Perturbative.ColourSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Perturbative.CurlOrder
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Perturbative.Phase
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Perturbative.StateSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Reduction
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyDivisors
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SlideExistence
import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold

/-!
# The alternating sum of WRT invariants over inserted Borromean braids

Let `r` be an odd prime and `z = ι ω` a primitive `4 r`-th root of unity, with `ι² = -1` and
`ω ^ r = 1`. The closures of a braid with Borromean braids inserted at some of `d` places have
one linking matrix, so one phase in `ι`, which depends on the parities of the colours, and one
pair of indices of inertia. The reflection of colours replaces the phase by a common factor, and
the rest is a sum over residues of a family of excess `d - 2 k`, `k` the number of components.
So the alternating sum of the invariants is a multiple of `(z⁴ - 1) ^ (d / 2)`.

## Main definitions

* `Canon.Perturbative.phaseExponent`: the exponent of `ι` at given colours

## Main results

* `Canon.Perturbative.exists_alternating_isWRTInvariant`
-/

noncomputable section

open Finset Function LaurentPolynomial Canon.KnotPolynomial

namespace Canon.Perturbative

open BraidGroup BraidWord FiniteType

/-- A symmetric matrix over the integers is determined by its quadratic form. -/
theorem eq_of_forall_quadratic_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℤ}
    (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ X : ι → ℤ, ∑ i, ∑ j, A i j * (X i * X j) = ∑ i, ∑ j, B i j * (X i * X j)) : A = B := by
  have hdiag : ∀ i, A i i = B i i := fun i => by
    simpa [Pi.single_apply] using h (Pi.single i 1)
  ext i j
  by_cases hij : i = j
  · rw [hij, hdiag]
  have e := h (Pi.single i 1 + Pi.single j 1)
  simp [Pi.single_apply, mul_add, sum_add_distrib] at e
  linarith [hdiag i, hdiag j, hA.apply i j, hB.apply i j]

variable {n k : ℕ}

/-- The exponent of `ι` in the term of the colours `m` of a closed word. -/
def phaseExponent (w : BraidWord n) (c : Fin n → Fin k) (u : Fin k → ℤ) (m : Fin k → ℤ) : ℤ :=
  ∑ i, u i * (m i ^ 2 - 1) + linkForm w c (fun i => m i - 1) +
    2 * ∑ p, (m (c p) - 1) + 2 * ∑ i, (m i - 1)

/-- The exponent modulo four depends on the parities of the colours only, if the form completed
by the diagonal terms has an integral symmetric matrix. -/
theorem four_dvd_phaseExponent_sub {w : BraidWord n} {c : Fin n → Fin k} {u : Fin k → ℤ}
    {A : Matrix (Fin k) (Fin k) ℤ} (hA : A.IsSymm)
    (hAq : ∀ X : Fin k → ℤ, ∑ i, ∑ j, A i j * (X i * X j) =
      linkForm w c X + ∑ i, u i * X i ^ 2)
    (m e : Fin k → ℤ) :
    (4 : ℤ) ∣ phaseExponent w c u (fun i => m i + 2 * e i) - phaseExponent w c u m := by
  have hE : ∀ m, phaseExponent w c u m = ∑ i, ∑ j, A i j * ((m i - 1) * (m j - 1)) +
      2 * (∑ i, u i * (m i - 1) + ∑ p, (m (c p) - 1) + ∑ i, (m i - 1)) := fun m => by
    rw [hAq, phaseExponent, mul_add, mul_add]
    have : ∑ i, u i * (m i ^ 2 - 1) =
        ∑ i, u i * (m i - 1) ^ 2 + 2 * ∑ i, u i * (m i - 1) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    linarith
  have hswap : ∑ i, ∑ j, A i j * ((m i - 1) * e j) = ∑ i, ∑ j, A i j * (e i * (m j - 1)) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hA.apply i j]; ring
  have hsplit : ∑ i, ∑ j, A i j * ((m i + 2 * e i - 1) * (m j + 2 * e j - 1)) =
      ∑ i, ∑ j, A i j * ((m i - 1) * (m j - 1)) + 4 * ∑ i, ∑ j, A i j * (e i * e j) +
        2 * ∑ i, ∑ j, A i j * ((m i - 1) * e j) +
        2 * ∑ i, ∑ j, A i j * (e i * (m j - 1)) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hlin : ∀ {κ : Type} [Fintype κ] (a x y : κ → ℤ),
      ∑ i, a i * (x i + 2 * y i - 1) = ∑ i, a i * (x i - 1) + 2 * ∑ i, a i * y i :=
    fun a x y => by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
  refine ⟨∑ i, ∑ j, A i j * (e i * e j) + ∑ i, ∑ j, A i j * (e i * (m j - 1)) +
    (∑ i, u i * e i + ∑ p, e (c p) + ∑ i, e i), ?_⟩
  rw [hE, hE, hsplit, hlin u m e]
  have h1 := hlin (fun _ => 1) (fun p => m (c p)) (fun p => e (c p))
  have h2 := hlin (fun _ => 1) m e
  simp only [one_mul] at h1 h2
  linarith

/-- The colours of a box, numbered differently. -/
theorem sum_piFinset_comp_equiv {C : Type*} [Fintype C] [DecidableEq C] (κ : C ≃ Fin k)
    (s : Finset ℕ) (f : (C → ℕ) → ℂ) :
    ∑ a ∈ Fintype.piFinset (fun _ : C => s), f a =
      ∑ m ∈ Fintype.piFinset (fun _ : Fin k => s), f (m ∘ κ) := by
  refine sum_nbij' (fun a => a ∘ κ.symm) (fun m => m ∘ κ) ?_ ?_ ?_ ?_ ?_
  · exact fun a ha => Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.1 ha _
  · exact fun m hm => Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.1 hm _
  all_goals simp [comp_assoc]

/-- The bracket at a root of the Kirby coloured diagram, as a sum of the terms of the colours. -/
theorem bracketEval_kirbyJones_eq_sum (D : LinkDiagram) (r : ℕ) (a : ℂˣ) :
    bracketEval a (D.kirbyJones r) =
      ∑ m ∈ Fintype.piFinset (fun _ : D.Component => Ico 1 r), D.kirbyTerm a m := by
  classical
  rw [LinkDiagram.kirbyJones, map_sum]
  refine sum_bij (fun c _ i => (c i : ℕ) + 1) ?_ ?_ ?_ ?_
  · intro c _
    refine Fintype.mem_piFinset.2 fun i => mem_Ico.2 ⟨by omega, ?_⟩
    have := (c i).2
    omega
  · exact fun c _ c' _ h => funext fun i => Fin.ext (by simpa using congrFun h i)
  · intro m hm
    have h := fun i => mem_Ico.1 (Fintype.mem_piFinset.1 hm i)
    exact ⟨fun i => ⟨m i - 1, by have := h i; omega⟩, mem_univ _,
      funext fun i => Nat.sub_add_cancel (h i).1⟩
  · intro c _
    simp only [LinkDiagram.kirbyTerm, map_mul, map_prod, ← Nat.cast_add_one,
      bracketEval_bracketQInt]

/-- At `ι ω` the term of the colours is a phase times the term at `ω`. -/
theorem kirbyTerm_unit_mul {D : LinkDiagram} {w : BraidWord n} {c : Fin n → Fin k}
    {u : Fin k → ℤ} (κ : D.Component ≃ Fin k) (hc : c ∘ toPerm (ofWord w) = c)
    (hJ : ∀ m : Fin k → ℕ, D.framedColoredJones (m ∘ κ) =
      T (∑ i, u i * ((m i : ℤ) ^ 2 - 1)) * braidValue (isUnit_T (R := ℤ) 1).unit w c m)
    {ι : ℂˣ} (hι : ι ^ 2 = -1) (ω : ℂˣ) (m : Fin k → ℕ) :
    D.kirbyTerm (ι * ω) (m ∘ κ) =
      ((ι ^ phaseExponent w c u (fun i => (m i : ℤ)) : ℂˣ) : ℂ) * D.kirbyTerm ω (m ∘ κ) := by
  have hval : ∀ a : ℂˣ, bracketEval a (D.framedColoredJones (m ∘ κ)) =
      ((a ^ ∑ i, u i * ((m i : ℤ) ^ 2 - 1) : ℂˣ) : ℂ) * braidValue a w c m := fun a => by
    have ha : Units.map (bracketEval a : ℤ[T;T⁻¹] →* ℂ) (isUnit_T (R := ℤ) 1).unit = a := by
      ext
      simp [bracketEval]
    rw [hJ, map_mul, map_braidValue, ha, bracketEval_T, Units.val_zpow_eq_zpow_val]
  have hq : ∀ N : ℕ, qNat ((ι * ω) ^ 2) N =
      ((ι ^ (2 * ((N : ℤ) - 1)) : ℂˣ) : ℂ) * qNat (ω ^ 2) N := fun N => by
    rw [qNat, qNat, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have h1 : ι ^ (-(4 * (j : ℤ))) = 1 := by
      rw [show -(4 * (j : ℤ)) = ((2 : ℕ) : ℤ) * (2 * -(j : ℤ)) by push_cast; ring, zpow_mul,
        zpow_natCast, hι, zpow_mul]
      simp
    rw [mul_pow, mul_zpow, Units.val_mul, ← zpow_natCast ι, ← zpow_mul,
      show ((2 : ℕ) : ℤ) * ((N : ℤ) - 1 - 2 * j) = 2 * ((N : ℤ) - 1) + -(4 * (j : ℤ)) by
        push_cast; ring,
      zpow_add, h1, mul_one]
  have hprod : ∀ (t : Finset (Fin k)) (f : Fin k → ℤ),
      ι ^ ∑ i ∈ t, f i = ∏ i ∈ t, ι ^ f i := fun t f => by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons i t hi ih => rw [sum_cons, prod_cons, zpow_add, ih]
  simp only [LinkDiagram.kirbyTerm]
  rw [← κ.symm.prod_comp, ← κ.symm.prod_comp]
  simp only [Function.comp_apply, Equiv.apply_symm_apply, hq, prod_mul_distrib, hval,
    mul_zpow, Units.val_mul, braidValue_unit_mul hι ω w c hc m]
  rw [phaseExponent, zpow_add, zpow_add, zpow_add, Units.val_mul, Units.val_mul, Units.val_mul,
    zpow_add, Units.val_mul, mul_sum _ _ (2 : ℤ), mul_sum _ _ (2 : ℤ), hprod univ fun i =>
      2 * ((m i : ℤ) - 1), Units.coe_prod]
  ring

/-- Integral powers of a square root of `-1` are algebraic integers. -/
theorem isIntegral_zpow_of_sq_eq_neg_one {ι : ℂˣ} (hι : ι ^ 2 = -1) (E : ℤ) :
    IsIntegral ℤ ((ι ^ E : ℂˣ) : ℂ) := by
  have h : IsIntegral ℤ (ι : ℂ) := IsIntegral.of_pow zero_lt_two (by
    rw [← Units.val_pow_eq_pow_val, hι, Units.val_neg, Units.val_one]
    exact isIntegral_one.neg)
  have hinv : ι⁻¹ = -ι := inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← pow_two, hι, neg_neg])
  obtain ⟨e, rfl | rfl⟩ := E.eq_nat_or_neg
  · rw [zpow_natCast, Units.val_pow_eq_pow_val]
    exact h.pow e
  · rw [zpow_neg, zpow_natCast, ← inv_pow, hinv, Units.val_pow_eq_pow_val, Units.val_neg]
    exact h.neg.pow e

/-- The product of quantum integers and a quadratic exponential in the dimensions has excess `-k`
with a family of excess zero in each. -/
theorem hasExcess_colourWeight (u : Fin k → ℤ) :
    HasExcess (-(k : ℤ)) fun v : Fin k → ℤ => (∏ i, qChoose (expUnit 2) (v i) 1) *
      (expUnit ((∑ i, u i * (v i ^ 2 - 1) : ℤ) : ℚ) : PowerSeries ℚ) := by
  have hlin : ∀ i, DegreeLT 2 fun v : Fin k → ℤ => (v i : ℚ) := fun i =>
    degreeLT_two_addMonoidHom ((Int.castAddHom ℚ).comp (Pi.evalAddMonoidHom (fun _ => ℤ) i))
  have hq := HasExcess.finsetProd (univ : Finset (Fin k)) (d := fun _ => (-(1 : ℕ) : ℤ))
    (F := fun i (v : Fin k → ℤ) => qChoose (expUnit 2) (v i) 1) fun i _ =>
      hasExcess_qChoose (hlin i) 1
  have hquad : DegreeLT 3 fun v : Fin k → ℤ => ((∑ i, u i * (v i ^ 2 - 1) : ℤ) : ℚ) := by
    convert DegreeLT.finsetSum (univ : Finset (Fin k))
      (f := fun i (v : Fin k → ℤ) => (u i : ℚ) * ((v i : ℚ) ^ 2 - 1)) (fun i _ =>
        (((hlin i).pow 2).sub ((degreeLT_one_const (1 : ℚ)).mono (by omega))).const_mul
          (u i : ℚ)) using 1
    funext v
    simp
  convert (hq.mul (hasExcess_rescale_exp hquad)).mono (e := -(k : ℤ)) (by simp) using 1
  funext v
  simp [expUnit, Finset.prod_apply]

variable {σ : Type*} [Fintype σ]

/-- A signed sum over closed words with one permutation and one form, of the brackets of their
Kirby coloured diagrams at `ι ω`, is up to a power of two a multiple of `(ω - 1) ^ K`, if the
signed state sums have excess `e` and `2 K ≤ k (r - 2) + e + 1`, `k` the number of components. -/
theorem exists_two_pow_mul_sum_kirbyJones_eq {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) {ω ι : ℂˣ}
    (hω : IsPrimitiveRoot (ω : ℂ) r) (hι : ι ^ 2 = -1) {c : Fin n → Fin k} {u : Fin k → ℤ}
    {A : Matrix (Fin k) (Fin k) ℤ} (hA : A.IsSymm) {w₀ : BraidWord n}
    (hAq : ∀ X : Fin k → ℤ, ∑ i, ∑ j, A i j * (X i * X j) =
      linkForm w₀ c X + ∑ i, u i * X i ^ 2)
    {w : σ → BraidWord n} (hc : ∀ s, c ∘ toPerm (ofWord (w s)) = c)
    (hlink : ∀ s X, linkForm (w s) c X = linkForm w₀ c X)
    {D : σ → LinkDiagram} {L : σ → SpatialFramedLink} (hD : ∀ s, (D s).RepresentsFramed (L s))
    (κ : ∀ s, (D s).Component ≃ Fin k)
    (hJ : ∀ s (m : Fin k → ℕ), (D s).framedColoredJones (m ∘ κ s) =
      T (∑ i, u i * ((m i : ℤ) ^ 2 - 1)) * braidValue (isUnit_T (R := ℤ) 1).unit (w s) c m)
    (sgn : σ → ℤ) {e : ℤ} {F : (Fin k → ℤ) → PowerSeries ℚ} (hF : HasExcess e F)
    (hFn : ∀ m : Fin k → ℕ, F (fun i => (m i : ℤ)) =
      ∑ s, sgn s • expSubst 1 (braidValue (isUnit_T (R := ℤ) 1).unit (w s) c m))
    {K : ℕ} (hK : 2 * (K : ℤ) ≤ k * ((r : ℤ) - 2) + e + 1) :
    ∃ W : ℂ, IsIntegral ℤ W ∧ (2 : ℂ) ^ k *
      ∑ s, (sgn s : ℂ) * bracketEval (ι * ω) ((D s).kirbyJones r) = ((ω : ℂ) - 1) ^ K * W := by
  set E := phaseExponent w₀ c u
  set Φ : (Fin k → ZMod 2) → ℂ :=
    fun p => ((ι ^ E (fun i => ((p i).val : ℤ)) : ℂˣ) : ℂ) with hΦ
  set H : σ → (Fin k → ℕ) → ℂ := fun s m => (D s).kirbyTerm ω (m ∘ κ s)
  have hsum : ∀ s, bracketEval (ι * ω) ((D s).kirbyJones r) =
      ∑ m ∈ Fintype.piFinset (fun _ : Fin k => Ico 1 r),
        Φ (fun i => (m i : ZMod 2)) * H s m := fun s => by
    rw [bracketEval_kirbyJones_eq_sum, sum_piFinset_comp_equiv (κ s)]
    refine sum_congr rfl fun m _ => ?_
    rw [kirbyTerm_unit_mul (κ s) (hc s) (hJ s) hι,
      show phaseExponent (w s) c u = E from funext fun X => by
        simp only [E, phaseExponent, hlink]]
    refine congrArg (· * H s m) (congrArg Units.val ?_)
    obtain ⟨z, hz⟩ := four_dvd_phaseExponent_sub hA hAq
      (fun i => (((m i : ZMod 2)).val : ℤ)) (fun i => ((m i / 2 : ℕ) : ℤ))
    rw [show (fun i => (((m i : ZMod 2)).val : ℤ) + 2 * ((m i / 2 : ℕ) : ℤ)) =
      fun i => (m i : ℤ) from funext fun i => by rw [ZMod.val_natCast]; omega] at hz
    simp only [E]
    rw [sub_eq_iff_eq_add.1 hz, zpow_add, show (4 : ℤ) * z = ((2 : ℕ) : ℤ) * (2 * z) by
      push_cast; ring, zpow_mul, zpow_natCast, hι, zpow_mul]
    simp
  obtain ⟨M, hM⟩ := hr.odd_of_ne_two hr2
  have hfactor : ∀ s, (2 : ℂ) ^ k * bracketEval (ι * ω) ((D s).kirbyJones r) =
      (∑ p, Φ p) * ∑ t ∈ Fintype.piFinset (fun _ : Fin k => range r), H s t := fun s => by
    have h := two_pow_card_mul_sum_parity_mul ⟨M, hM⟩ Φ (H s) fun m i h₀ h₁ => by
      simp only [H]
      subst hM
      rw [show update m i (2 * M + 1 - m i) ∘ κ s =
          update (m ∘ κ s) ((κ s).symm i) (2 * M + 1 - (m ∘ κ s) ((κ s).symm i)) by
        rw [update_comp_equiv]; simp]
      exact (hD s).kirbyTerm_update (by have := hr.two_le; omega) hω _ _
        (by simpa using h₀) (by simpa using h₁)
    rw [Fintype.card_fin, ← hsum] at h
    rw [h]
    refine congrArg _ (sum_subset (fun t ht => Fintype.mem_piFinset.2 fun i => mem_range.2
      (mem_Ico.1 (Fintype.mem_piFinset.1 ht i)).2) fun t ht hn => ?_)
    obtain ⟨i, hi⟩ : ∃ i, t i = 0 := by
      by_contra hall
      push Not at hall
      exact hn (Fintype.mem_piFinset.2 fun i => mem_Ico.2
        ⟨Nat.one_le_iff_ne_zero.2 (hall i), mem_range.1 (Fintype.mem_piFinset.1 ht i)⟩)
    simp only [H, LinkDiagram.kirbyTerm]
    rw [prod_eq_zero (mem_univ ((κ s).symm i)) (by simp [hi, qNat_zero]), zero_mul]
  set G : (Fin k → ℕ) → ℤ[T;T⁻¹] := fun t => (∏ i, bracketQInt (t i)) *
    T (∑ i, u i * ((t i : ℤ) ^ 2 - 1)) *
      ∑ s, sgn s • braidValue (isUnit_T (R := ℤ) 1).unit (w s) c t
  have hG : ∀ t, bracketEval ω (G t) = ∑ s, (sgn s : ℂ) * H s t := fun t => by
    simp only [G, H, LinkDiagram.kirbyTerm, hJ, map_mul, map_sum, map_prod,
      zsmul_eq_mul, map_intCast, mul_sum, bracketEval_bracketQInt]
    refine sum_congr rfl fun s _ => ?_
    rw [← (κ s).prod_comp]
    simp only [Function.comp_apply]
    ring
  obtain ⟨W, hW, hWsum⟩ := exists_sum_bracketEval_eq_sub_one_pow_mul (k := K) hr hω (G := G)
    ((hasExcess_colourWeight u).mul hF) (fun t => by
      have hb : ∀ N : ℕ, expSubst 1 (bracketQInt N) = qNat (expUnit 2) N := fun N => by
        rw [bracketQInt, qInt_natCast, map_qNat]
        congr 1
        refine Units.ext ?_
        show expSubst 1 ((isUnit_T (R := ℤ) 2).unit : ℤ[T;T⁻¹]) = _
        rw [IsUnit.unit_spec, expSubst_T]
        norm_num
      have hq : ∀ N : ℕ, qBinom (expUnit 2 : (PowerSeries ℚ)ˣ) N 1 = qNat (expUnit 2) N :=
        fun N => by
          simpa [qNat_one] using qNat_mul_qBinom (expUnit 2 : (PowerSeries ℚ)ˣ) N 0
      simp only [G, map_mul, map_sum, map_prod, map_zsmul, hb, expSubst_T, Pi.mul_apply, hFn,
        one_mul, qChoose, Nat.cast_nonneg, if_true, Int.toNat_natCast, hq])
    (by linarith)
  refine ⟨(∑ p, Φ p) * W, (IsIntegral.sum _ fun p _ =>
    isIntegral_zpow_of_sq_eq_neg_one hι _).mul hW, ?_⟩
  rw [mul_sum, sum_congr rfl fun s _ => show (2 : ℂ) ^ k * ((sgn s : ℂ) *
      bracketEval (ι * ω) ((D s).kirbyJones r)) = (∑ p, Φ p) *
        ((sgn s : ℂ) * ∑ t ∈ Fintype.piFinset (fun _ : Fin k => range r), H s t) by
      rw [mul_left_comm, hfactor, mul_left_comm],
    ← mul_sum]
  simp only [mul_sum (Fintype.piFinset fun _ : Fin k => range r)]
  rw [sum_comm]
  simp only [← hG, hWsum]
  ring

/-- A primitive `4 r`-th root, `r` odd, is a square root of `-1` times a primitive `r`-th root
that is a power of the fourth power. -/
theorem exists_unit_mul_eq_of_isPrimitiveRoot {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) {z : ℂˣ}
    (hz : IsPrimitiveRoot (z : ℂ) (4 * r)) :
    ∃ (ι ω : ℂˣ) (e : ℕ), ι ^ 2 = -1 ∧ IsPrimitiveRoot (ω : ℂ) r ∧ ι * ω = z ∧
      ω = (z ^ 4) ^ e := by
  obtain ⟨h, rfl⟩ := hr.odd_of_ne_two hr2
  set r := 2 * h + 1
  set e := (h * (h + 1)) * (2 * h)
  have h1 : z ^ (4 * r) = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, hz.pow_eq_one, Units.val_one])
  have h2 : z ^ (2 * r) = -1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    refine IsPrimitiveRoot.eq_neg_one_of_two_right ?_
    exact hz.pow (by omega) (show 4 * r = 2 * r * 2 by ring))
  refine ⟨z ^ (r * r), (z ^ 4) ^ e, e, ?_, ?_, ?_, rfl⟩
  · rw [← pow_mul, show r * r * 2 = 2 * r * r by ring, pow_mul, h2, Odd.neg_one_pow ⟨h, rfl⟩]
  · rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    refine (hz.pow (by omega) rfl).pow_of_coprime e ((hr.coprime_iff_not_dvd.2 fun hd => ?_).symm)
    have hle : 2 ≤ r := hr.two_le
    rcases hr.dvd_mul.1 hd with h' | h'
    · rcases hr.dvd_mul.1 h' with h' | h' <;>
      · have := Nat.le_of_dvd (by omega) h'
        omega
    · have := Nat.le_of_dvd (by omega) h'
      omega
  · rw [← pow_mul, ← pow_add, show r * r + 4 * e = 4 * r * (h * (h + 1)) + 1 by
      simp only [r, e]; ring, pow_add, pow_mul, h1, one_pow, one_mul, pow_one]

/-- The braid of the pieces chosen by `s`. -/
theorem ofWord_flatten_ofFn {n d : ℕ} (b : Fin d → BraidWord n) :
    ofWord (List.ofFn b).flatten = (List.ofFn fun i => ofWord (b i)).prod := by
  induction d with
  | zero => simp
  | succ d ih => simp [List.ofFn_succ, ofWord_append, ih]

/-- An algebraic integer that is, up to a power of two, a multiple of `(ω - 1) ^ k` is one. -/
theorem exists_eq_sub_one_pow_mul_of_two_pow_mul {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) {ω : ℂˣ}
    (hω : IsPrimitiveRoot (ω : ℂ) r) {X W : ℂ} (hX : IsIntegral ℤ X) (hW : IsIntegral ℤ W)
    {N k : ℕ} (h : (2 : ℂ) ^ N * X = ((ω : ℂ) - 1) ^ k * W) :
    ∃ W' : ℂ, IsIntegral ℤ W' ∧ X = ((ω : ℂ) - 1) ^ k * W' := by
  obtain ⟨u, hu⟩ := exists_units_natCast_eq_sub_one_pow hr hω
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, a * (2 ^ N : ℤ) + b * ((r : ℤ) ^ k) = 1 :=
    ((Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes Nat.prime_two hr).2 hr2.symm)).pow
      (m := N) (n := k))
  obtain ⟨j, hj⟩ : ∃ j, r - 1 = j + 1 := ⟨r - 2, by have := hr.two_le; omega⟩
  have hint : ∀ x : ℤ, IsIntegral ℤ (x : ℂ) := fun x => isIntegral_algebraMap (x := x)
  refine ⟨a * W + b * ((((ω : ℂ) - 1) ^ j) ^ k * ((u : integralClosure ℤ ℂ) : ℂ) ^ k) * X,
    ((hint a).mul hW).add (((hint b).mul
      ((((hω.isIntegral hr.pos).sub isIntegral_one).pow j |>.pow k).mul
        ((u : integralClosure ℤ ℂ).2.pow k))).mul hX), ?_⟩
  have hab' : (a : ℂ) * 2 ^ N + (b : ℂ) * (r : ℂ) ^ k = 1 := by exact_mod_cast hab
  rw [hu, hj, mul_pow, ← pow_mul, add_mul, one_mul, pow_add] at hab'
  rw [← pow_mul]
  linear_combination (-X) * hab' + (a : ℂ) * h

/-- **The estimate on the WRT invariants of inserted Borromean braids.** Over `d` insertions of
conjugates of the Borromean braid into a braid whose closure presents homology spheres, the
alternating sum of the invariants at a primitive `4 r`-th root `z`, `r` an odd prime, is a
multiple of `(z⁴ - 1) ^ k` among algebraic integers for `2 k ≤ d`. -/
theorem exists_alternating_isWRTInvariant {n d : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℤ)
    (β : BraidGroup n) (g : Fin d → BraidGroup n) (cls : (Fin d → Bool) → HomologySphereClass)
    (hcls : ∀ s, IsClosureClass
      (β * (List.ofFn fun i => if s i then 1 else g i * borromeanBraid n * (g i)⁻¹).prod) φ
      (cls s))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) {z : ℂˣ} (hz : IsPrimitiveRoot (z : ℂ) (4 * r))
    {k : ℕ} (hk : 2 * k ≤ d) :
    ∃ x : (Fin d → Bool) → ℂ,
      (∀ s, ∃ M : OrientedHomologySphere, M.toClass = cls s ∧ M.IsWRTInvariant r z (x s)) ∧
        ∃ w : ℂ, IsIntegral ℤ w ∧
          ∑ s, ((∏ i, if s i then (-1 : ℤ) else 1 : ℤ) : ℂ) * x s = ((z : ℂ) ^ 4 - 1) ^ k * w := by
  classical
  -- words
  obtain ⟨βw, rfl⟩ := ofWord_surjective β
  choose gw hgw using fun i => ofWord_surjective (g i)
  set t₀ : BraidWord n := [(⟨0, by omega⟩, true), (⟨0, by omega⟩, true)]
  set t₁ : BraidWord n := [(⟨1, by omega⟩, true), (⟨1, by omega⟩, true)]
  have ht₀ : ofWord t₀ = natGen n 0 ^ 2 := by
    rw [natGen_of_lt (show 0 < n - 1 by omega)]; simp [t₀, ofWord, pow_two]
  have ht₁ : ofWord t₁ = natGen n 1 ^ 2 := by
    rw [natGen_of_lt (show 1 < n - 1 by omega)]; simp [t₁, ofWord, pow_two]
  set w₀ := cancellingPairs n ++ βw
  set w : (Fin d → Bool) → BraidWord n := fun s =>
    w₀ ++ (List.ofFn fun i => if s i then [] else commutatorWord (gw i) t₀ t₁).flatten
  have hw : ∀ s, IsClosureClass (ofWord (w s)) φ (cls s) := fun s => by
    suffices e : ofWord (w s) = ofWord βw *
        (List.ofFn fun i => if s i then 1 else g i * borromeanBraid n * (g i)⁻¹).prod by
      rw [e]; exact hcls s
    simp only [w, w₀]
    rw [ofWord_append (cancellingPairs n ++ βw), (ofWord_cancellingPairs_append βw).1,
      ofWord_flatten_ofFn]
    refine congrArg (fun L => ofWord βw * List.prod L)
      (congrArg List.ofFn (funext fun i => ?_))
    split_ifs
    · rfl
    simp only [commutatorWord, ofWord_append, braid_invWord, ht₀, ht₁, hgw, borromeanBraid,
      commutatorElement_def]
    group
  have hpure : toPerm (ofWord t₀) = 1 ∧ toPerm (ofWord t₁) = 1 := by
    simp [t₀, t₁, ofWord, Equiv.swap_mul_self]
  have hperm := fun s : Fin d → Bool => toPerm_ofWord_append_insertions w₀ gw (fun _ => t₀)
    (fun _ => t₁) (fun _ => hpure.1) (fun _ => hpure.2) s
  -- components
  set C := w₀.closedLink.numComponents
  set c : Fin n → Fin C := w₀.componentAt
  have hsurj : Surjective c := componentAt_surjective w₀
  set rep := surjInv hsurj
  have hrep : ∀ i, c (rep i) = i := surjInv_eq hsurj
  have hc : c ∘ toPerm (ofWord w₀) = c := funext (componentAt_toPerm w₀)
  have hcycle : ∀ p, (toPerm (ofWord w₀)).SameCycle (rep (c p)) p := fun p =>
    (componentAt_eq_iff w₀ _ _).1 (hrep (c p))
  have hlink : ∀ s X, linkForm (w s) c X = linkForm w₀ c X := fun s X =>
    linkForm_append_insertions w₀ gw (fun _ => t₀) (fun _ => t₁) (fun _ => hpure.1)
      (fun _ => hpure.2) s c X
  have hcs : ∀ s, c ∘ toPerm (ofWord (w s)) = c := fun s => by rw [hperm s]; exact hc
  choose M L D κ hcl hsurg hrepF hquad hJ using fun s =>
    exists_representsFramed_braidValue (by omega : 0 < n) (w := w s)
      (by simpa [w, w₀] using isAscending_cancellingPairs_append _)
      (by simpa [w, w₀] using fun p => isTouched_cancellingPairs_append (by omega : 2 ≤ n) _ p)
      (hcs s) hrep (fun p => by rw [hperm s]; exact hcycle p) (hw s)
  simp only [hlink] at hquad hJ
  set u : Fin C → ℤ := fun i => φ (rep i) - linkForm w₀ c (Pi.single i 1)
  -- one linking matrix
  choose κL hκL using fun s => (hrepF s).exists_componentEquiv
  set Q : (Fin d → Bool) → Matrix (Fin C) (Fin C) ℤ := fun s =>
    (L s).linkingMatrix.submatrix ((κ s).symm.trans (κL s)) ((κ s).symm.trans (κL s))
  have hQ : ∀ s X, ∑ i, ∑ j, Q s i j * (X i * X j) = linkForm w₀ c X + ∑ i, u i * X i ^ 2 :=
    fun s X => by
      refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
      rw [← hquad s X, mul_sum, ← (κ s).sum_comp]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum, ← (κ s).sum_comp]
      refine sum_congr rfl fun b _ => ?_
      simp [Q, hκL s a b, mul_assoc]
  have hsymm : ∀ s, (Q s).IsSymm := fun s =>
    ((L s).isSymm_linkingMatrix).submatrix _
  set A := Q fun _ => true
  have hQA : ∀ s, Q s = A := fun s => eq_of_forall_quadratic_eq (hsymm s) (hsymm _) fun X => by
    rw [hQ, hQ]
  have hind : ∀ s, (D s).positiveIndex = sigPos (IntegralForm.realForm A) ∧
      (D s).negativeIndex = sigNeg (IntegralForm.realForm A) := fun s =>
    IntegralForm.indices_eq_of_apply_eq two_pos (κ s) 1 fun a b => by
      simp [← hQA s, Q, hκL s a b]
  set p := sigPos (IntegralForm.realForm A)
  set q := sigNeg (IntegralForm.realForm A)
  have hpq : p + q ≤ C := by
    have h := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := IntegralForm.realForm A)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  -- values
  have hr1 : r ≠ 1 := hr.ne_one
  have hwrt : ∀ s, (M s).IsWRTInvariant r z ((D s).wrtValue r z) := fun s =>
    ⟨⟨hr.one_le, hz⟩, L s, ⟨_, hsurg s, AreOrientedHomeomorphic.refl _⟩, by
      rw [if_neg hr1]; exact ⟨D s, hrepF s, rfl⟩⟩
  refine ⟨fun s => (D s).wrtValue r z, fun s => ⟨M s, hcl s, hwrt s⟩, ?_⟩
  have hxint : ∀ s, IsIntegral ℤ ((D s).wrtValue r z) := fun s =>
    IsIntegral.of_mem_of_fg _ ((hz.pow (by have := hr.pos; omega) rfl).isIntegral
      hr.pos).fg_adjoin_singleton _
      ((ClosedOrientedManifold.wrtInvariant_mem_adjoin_of_slide
        (fun L _ _ h => L.exists_slide h) (M s).toClosedOrientedManifold
        (M s).isIntegralHomologySphere ⟨L s, _, hsurg s, AreOrientedHomeomorphic.refl _⟩ r
        hr.pos z hz).2 _ (hwrt s))
  set sgn : (Fin d → Bool) → ℤ := fun s => ∏ i, if s i then (-1 : ℤ) else 1
  set X : ℂ := ∑ s, (sgn s : ℂ) * (D s).wrtValue r z
  have hX : IsIntegral ℤ X :=
    IsIntegral.sum _ fun s _ => (isIntegral_algebraMap (x := sgn s)).mul (hxint s)
  -- the numerators
  obtain ⟨ι, ω, e, hι, hω, hιω, he⟩ := exists_unit_mul_eq_of_isPrimitiveRoot hr hr2 hz
  subst hιω
  obtain ⟨F, hF, hFn⟩ := exists_hasExcess_alternating_braidValue w₀ gw (fun _ => t₀)
    (fun _ => t₁) (fun _ => hpure.1) (fun _ => hpure.2) hc hrep hcycle
  obtain ⟨h, hh⟩ : ∃ h, r = 2 * h + 3 := by
    obtain ⟨j, hj⟩ := hr.odd_of_ne_two hr2
    have := hr.two_le
    exact ⟨j - 1, by omega⟩
  obtain ⟨W, hW, hWsum⟩ := exists_two_pow_mul_sum_kirbyJones_eq hr hr2 hω hι (hsymm _)
    (hQ fun _ => true) hcs hlink hrepF κ hJ sgn hF hFn (K := C * h + k) (by
      subst hh; push_cast; nlinarith [show (2 * k : ℤ) ≤ d by exact_mod_cast hk])
  have hιC : (ι : ℂ) ^ 2 = -1 := by rw [← Units.val_pow_eq_pow_val, hι]; simp
  obtain ⟨⟨wP, hwP, eP⟩, ⟨wm, hwm, em⟩⟩ :=
    exists_bracketEval_kirbyJones_curls_mul_eq hr hr2 hω hιC hz
  rw [show (r - 3) / 2 = h by omega] at eP em
  have hne := LinkDiagram.bracketEval_kirbyJones_curl_ne_zero hz hr.two_le
  set SP := bracketEval (ι * ω) (LinkDiagram.curl.kirbyJones r)
  set Sm := bracketEval (ι * ω) (LinkDiagram.curl.mirror.kirbyJones r)
  have hnum : ∑ s, (sgn s : ℂ) * bracketEval (ι * ω) ((D s).kirbyJones r) =
      X * (SP ^ p * Sm ^ q) := by
    rw [sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [LinkDiagram.wrtValue, if_neg hr1, (hind s).1, (hind s).2, mul_assoc,
      div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hne.1) (pow_ne_zero _ hne.2))]
  rw [hnum] at hWsum
  set π : ℂ := (ω : ℂ) - 1
  have hπ0 : π ≠ 0 := sub_ne_zero.2 (hω.ne_one hr.one_lt)
  have hπi : IsIntegral ℤ π := (hω.isIntegral hr.pos).sub isIntegral_one
  have hmain : (2 : ℂ) ^ (C + p + q) * X =
      π ^ k * (π ^ (h * (C - p - q)) * (W * (wP ^ p * wm ^ q))) := by
    refine mul_right_cancel₀ (pow_ne_zero (h * (p + q)) hπ0) ?_
    have hCh : π ^ (h * (C - p - q)) * π ^ (h * (p + q)) = π ^ (C * h) := by
      rw [← pow_add, ← mul_add, show C - p - q + (p + q) = C by omega, mul_comm]
    calc (2 : ℂ) ^ (C + p + q) * X * π ^ (h * (p + q))
        = (2 : ℂ) ^ C * X * ((2 * π ^ h) ^ p * (2 * π ^ h) ^ q) := by ring
      _ = (2 : ℂ) ^ C * (X * (SP ^ p * Sm ^ q)) * (wP ^ p * wm ^ q) := by
        rw [show (2 * π ^ h) ^ p * (2 * π ^ h) ^ q = (SP * wP) ^ p * (Sm * wm) ^ q by rw [eP, em]]
        ring
      _ = π ^ k * π ^ (C * h) * W * (wP ^ p * wm ^ q) := by rw [hWsum, pow_add]; ring
      _ = _ := by rw [← hCh]; ring
  obtain ⟨W', hW', hXW⟩ := exists_eq_sub_one_pow_mul_of_two_pow_mul hr hr2 hω hX
    ((hπi.pow _).mul (hW.mul ((hwP.pow p).mul (hwm.pow q)))) hmain
  refine ⟨(∑ i ∈ range e, ((((ι * ω) ^ 4 : ℂˣ)) : ℂ) ^ i) ^ k * W',
    ((IsIntegral.sum _ fun i _ => (by
      rw [Units.val_pow_eq_pow_val]
      exact ((hz.isIntegral (by have := hr.pos; omega)).pow 4).pow i)).pow k).mul hW', ?_⟩
  refine hXW.trans ?_
  rw [← mul_assoc, ← mul_pow, mul_comm _ (∑ i ∈ range e, _), Units.val_pow_eq_pow_val,
    geom_sum_mul]
  refine congrArg (fun t => (t - 1) ^ k * W') ((congrArg Units.val he).trans ?_)
  simp only [Units.val_pow_eq_pow_val]

end Canon.Perturbative

end

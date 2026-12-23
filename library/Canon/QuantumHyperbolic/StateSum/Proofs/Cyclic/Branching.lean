/-
The cyclic state sum does not depend on the listing.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.ChargeInvariance
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Decoration
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.LocalIdentities
import Canon.Lemmas.SpineCalculus.Dilogarithm.Roots
import Canon.Lemmas.SpineCalculus.Dilogarithm.TetAction

/-!
# Independence of the listing

Two listings of one complex differ by a permutation of the places in every tetrahedron.  It acts
on the weight of the tetrahedron by one matrix on each face, and on the two sides of a face these
matrices are inverse transposed to each other.  When the roots are carried along with the sign of
the permutation, as those of vectors are, the cyclic state sum changes by an `N`-th root of unity
only, and with any signs by a `2N`-th root of unity.

## Main results

* `SpineCalculus.TetComplex.contraction_change`: the matrices of the sides cancel.
* `SpineCalculus.TetComplex.rootEq_cyclicWeight_listing`: one tetrahedron.
* `SpineCalculus.TetComplex.rootEq_cyclicSum_listing`, `phaseEq_cyclicSum_listing`: independence of
  the listing.
-/

noncomputable section

open Finset QuantumHyperbolic Matrix SpineCalculus.Dilogarithm
open scoped Classical

namespace SpineCalculus

namespace Dilogarithm

/-- The products of the values of a symmetric function on opposite pairs, read after a
permutation, are the permuted products. -/
theorem oppositeProd_perm {M : Type*} [CommMonoid M] (F : Fin 4 → Fin 4 → M)
    (hF : ∀ a b, F b a = F a b) (τ : Equiv.Perm (Fin 4)) (i : Fin 3) :
    F (τ (![0, 1, 0] i)) (τ (![1, 2, 2] i)) * F (τ (![2, 0, 1] i)) (τ (![3, 3, 3] i)) =
      ![F 0 1 * F 2 3, F 1 2 * F 0 3, F 0 2 * F 1 3] (pairPerm τ i) := by
  have hmem : τ ∈ Submonoid.closure
      (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  induction hmem using Submonoid.closure_induction_left generalizing F i with
  | one =>
    rw [show pairPerm (1 : Equiv.Perm (Fin 4)) i = i by revert i; decide]
    fin_cases i <;> rfl
  | mul_left g hg τ hτ ih =>
    obtain ⟨j, rfl⟩ := hg
    have hmul : ∀ (j : Fin 3) (τ : Equiv.Perm (Fin 4)) (i : Fin 3),
        pairPerm (Equiv.swap j.castSucc j.succ * τ) i =
          pairPerm (Equiv.swap j.castSucc j.succ) (pairPerm τ i) := by decide
    have h := ih (fun a b => F (Equiv.swap j.castSucc j.succ a) (Equiv.swap j.castSucc j.succ b))
      (fun a b => hF _ _) i
    simp only [Equiv.Perm.mul_apply, hmul] at h ⊢
    rw [h]
    generalize pairPerm τ i = k
    fin_cases j <;> fin_cases k <;>
      simp [pairPerm, pairIndex, Equiv.swap_apply_def, hF 0 1, hF 1 2, hF 2 3, mul_comm]

/-- A change of the order of four vectors permutes the roots of the numerators and multiplies
them by its sign. -/
theorem quadRoot_perm {N : ℕ} (hN : Odd N) (x : Fin 4 → Fin 2 → ℂ) (τ : Equiv.Perm (Fin 4))
    (i : Fin 3) :
    quadRoot N (x ∘ τ) i = ((Equiv.Perm.sign τ : ℤ) : ℂ) * quadRoot N x (pairPerm τ i) := by
  have hmem : τ ∈ Submonoid.closure
      (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  induction hmem using Submonoid.closure_induction_left generalizing x i with
  | one =>
    rw [show pairPerm (1 : Equiv.Perm (Fin 4)) i = i by revert i; decide]
    simp
  | mul_left g hg τ hτ ih =>
    obtain ⟨j, rfl⟩ := hg
    have hmul : ∀ (j : Fin 3) (τ : Equiv.Perm (Fin 4)) (i : Fin 3),
        pairPerm (Equiv.swap j.castSucc j.succ * τ) i =
          pairPerm (Equiv.swap j.castSucc j.succ) (pairPerm τ i) := by decide
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ih, hmul, map_mul,
      Equiv.Perm.sign_swap Fin.castSucc_lt_succ.ne]
    generalize pairPerm τ i = k
    fin_cases j <;> fin_cases k <;>
      simp [quadRoot, pairPerm, pairIndex, Equiv.swap_apply_def, edgeRoot_neg hN,
        det2_comm (x 0) (x 1), det2_comm (x 1) (x 2), det2_comm (x 2) (x 3)] <;>
      ring

end Dilogarithm

namespace TetComplex

variable {K : TetComplex} {ℓ ℓ' : K.Tet → Equiv.Perm (Fin 4)} {N : ℕ} [NeZero N]

/-- A change of listing makes the same change of order on the two sides of a face. -/
theorem facePerm_side (hℓ : K.IsListing ℓ) (hℓ' : K.IsListing ℓ') (f : K.Face) :
    facePerm ((ℓ' (K.side (f, true)).1)⁻¹ * ℓ (K.side (f, true)).1) (K.sidePlace ℓ f true) =
      facePerm ((ℓ' (K.side (f, false)).1)⁻¹ * ℓ (K.side (f, false)).1)
        (K.sidePlace ℓ f false) := by
  have hk : ∀ b, ((ℓ' (K.side (f, b)).1)⁻¹ * ℓ (K.side (f, b)).1) (K.sidePlace ℓ f b) =
      K.sidePlace ℓ' f b := fun b => by simp [sidePlace, Equiv.Perm.inv_def]
  refine Equiv.ext fun i => Fin.succAbove_right_injective (p := K.sidePlace ℓ' f true) ?_
  have h0 := facePerm_spec ((ℓ' (K.side (f, false)).1)⁻¹ * ℓ (K.side (f, false)).1)
    (K.sidePlace ℓ f false) i
  have h1 := facePerm_spec ((ℓ' (K.side (f, true)).1)⁻¹ * ℓ (K.side (f, true)).1)
    (K.sidePlace ℓ f true) i
  rw [hk] at h0 h1
  rw [h1]
  refine (ℓ' (K.side (f, true)).1).injective ?_
  rw [← perm_succAbove hℓ' f, h0]
  simp [Equiv.Perm.inv_def, perm_succAbove hℓ f]

/-- Weights on the places are contracted alike before and after a change of listing, as the
matrices on the two sides of each face cancel. -/
theorem contraction_change (hℓ : K.IsListing ℓ) (hℓ' : K.IsListing ℓ')
    (W : K.Tet → (Fin 4 → ZMod N) → ℂ) :
    ∑ σ : K.Face → ZMod N, ∏ t, opAct ((ℓ' t)⁻¹ * ℓ t)
        (fun k => faceKernel N (agree (decide (Equiv.Perm.sign (ℓ t) = 1)) k)
          (facePerm ((ℓ' t)⁻¹ * ℓ t) k)) (W t) (fun k => σ (K.listFace ℓ' t k)) =
      ∑ σ : K.Face → ZMod N, ∏ t, W t fun k => σ (K.listFace ℓ t k) := by
  let M : K.Tet → Fin 4 → Matrix (ZMod N) (ZMod N) ℂ := fun t k =>
    faceKernel N (agree (decide (Equiv.Perm.sign (ℓ t) = 1)) k) (facePerm ((ℓ' t)⁻¹ * ℓ t) k)
  have hface : ∀ t k, K.listFace ℓ' t (((ℓ' t)⁻¹ * ℓ t) k) = K.listFace ℓ t k := fun t k => by
    simp [listFace, Equiv.Perm.inv_def]
  simp only [opAct, hface, Fintype.prod_sum, prod_mul_distrib]
  rw [sum_comm]
  simp only [← sum_mul]
  let e : K.Face × Bool ≃ K.Tet × Fin 4 :=
    K.side.trans (Equiv.prodCongrRight fun t => (ℓ t).symm)
  have he : ∀ f b, e (f, b) = ((K.side (f, b)).1, K.sidePlace ℓ f b) := fun f b => rfl
  have hdelta : ∀ X : K.Tet → Fin 4 → ZMod N,
      ∑ σ : K.Face → ZMod N, ∏ t, ∏ k, M t k (σ (K.listFace ℓ t k)) (X t k) =
        ∏ f : K.Face, if X (e (f, false)).1 (e (f, false)).2 = X (e (f, true)).1 (e (f, true)).2
          then (1 : ℂ) else 0 := by
    intro X
    have hside : ∀ σ : K.Face → ZMod N,
        ∏ t, ∏ k, M t k (σ (K.listFace ℓ t k)) (X t k) =
          ∏ f, M (e (f, false)).1 (e (f, false)).2 (σ f) (X (e (f, false)).1 (e (f, false)).2) *
            M (e (f, true)).1 (e (f, true)).2 (σ f) (X (e (f, true)).1 (e (f, true)).2) := by
      intro σ
      rw [← Fintype.prod_prod_type', ← e.prod_comp, Fintype.prod_prod_type]
      refine prod_congr rfl fun f _ => ?_
      simp only [Fintype.prod_bool, he, listFace_sidePlace]
      ring
    simp only [hside]
    rw [← Fintype.prod_sum fun f y =>
      M (e (f, false)).1 (e (f, false)).2 y (X (e (f, false)).1 (e (f, false)).2) *
        M (e (f, true)).1 (e (f, true)).2 y (X (e (f, true)).1 (e (f, true)).2)]
    refine prod_congr rfl fun f _ => ?_
    have hagree : agree (decide (Equiv.Perm.sign (ℓ (K.side (f, true)).1) = 1))
        (K.sidePlace ℓ f true) = !agree (decide (Equiv.Perm.sign (ℓ (K.side (f, false)).1) = 1))
          (K.sidePlace ℓ f false) := by
      have h := sideSign_true hℓ f
      simp only [sideSign, sign_mul_eq_agree] at h
      generalize agree (decide (Equiv.Perm.sign (ℓ (K.side (f, true)).1) = 1))
        (K.sidePlace ℓ f true) = A at h ⊢
      generalize agree (decide (Equiv.Perm.sign (ℓ (K.side (f, false)).1) = 1))
        (K.sidePlace ℓ f false) = B at h ⊢
      cases A <;> cases B <;> simp at h ⊢
    have hM : (M (e (f, false)).1 (e (f, false)).2)ᵀ * M (e (f, true)).1 (e (f, true)).2 = 1 := by
      simp only [M, he, hagree, facePerm_side hℓ hℓ']
      exact transpose_faceKernel_mul _ _
    have := congrFun (congrFun hM (X (e (f, false)).1 (e (f, false)).2))
      (X (e (f, true)).1 (e (f, true)).2)
    simpa only [mul_apply, transpose_apply, one_apply] using this
  simp only [M] at hdelta
  simp only [hdelta]
  let glue : (K.Face → ZMod N) → K.Tet → Fin 4 → ZMod N := fun σ t k => σ (K.listFace ℓ t k)
  have hglue : ∀ σ f b, glue σ (e (f, b)).1 (e (f, b)).2 = σ f := fun σ f b => by
    simp [glue, he, listFace_sidePlace]
  have hinj : Function.Injective glue := fun σ σ' h => funext fun f => by
    rw [← hglue σ f false, ← hglue σ' f false, h]
  rw [← sum_subset (subset_univ (univ.image glue)) (fun X _ hX => ?_), sum_image hinj.injOn]
  · refine sum_congr rfl fun σ _ => ?_
    simp [hglue, glue]
  · have : ∃ f, X (e (f, false)).1 (e (f, false)).2 ≠ X (e (f, true)).1 (e (f, true)).2 := by
      by_contra h
      push Not at h
      refine hX (mem_image.2 ⟨fun f => X (e (f, false)).1 (e (f, false)).2, mem_univ _, ?_⟩)
      funext t k
      obtain ⟨⟨f, b⟩, hfb⟩ := e.surjective (t, k)
      have ht : (e (f, b)).1 = t := by rw [hfb]
      have hk : (e (f, b)).2 = k := by rw [hfb]
      rw [← ht, ← hk]
      refine (hglue (fun f => X (e (f, false)).1 (e (f, false)).2) f b).trans ?_
      cases b
      · rfl
      · exact h f
    obtain ⟨f, hf⟩ := this
    rw [prod_eq_zero (mem_univ f) (if_neg hf), zero_mul]

/-- The weight of one tetrahedron after a change of listing, the roots permuted with its sign. -/
theorem rootEq_cyclicWeight_listing (hN : Odd N) {q q' : K.Tet → Fin 3 → ℂ}
    {c : K.Tet → Fin 4 → Fin 4 → ZMod N} (hc : K.IsChargeMod N c) (t : K.Tet)
    (hsum : q t 0 ^ N + q t 1 ^ N + q t 2 ^ N = 0) (hne : ∀ i, q t i ≠ 0)
    (hq : ∀ i, q' t i = ((Equiv.Perm.sign ((ℓ' t)⁻¹ * ℓ t) : ℤ) : ℂ) *
      q t (pairPerm ((ℓ' t)⁻¹ * ℓ t)⁻¹ i)) :
    ∃ a : ℂ, a ^ N = 1 ∧ ∀ σ : K.Face → ZMod N,
      K.cyclicWeight N ℓ' q' c σ t = a * opAct ((ℓ' t)⁻¹ * ℓ t)
        (fun k => faceKernel N (agree (decide (Equiv.Perm.sign (ℓ t) = 1)) k)
          (facePerm ((ℓ' t)⁻¹ * ℓ t) k))
        (fun x => reducedEntry N (Equiv.Perm.sign (ℓ t) = 1) (q t)
          (c t (ℓ t 0) (ℓ t 1)) (c t (ℓ t 1) (ℓ t 2)) (x 3) (x 1) (x 2) (x 0))
        (fun k => σ (K.listFace ℓ' t k)) := by
  set ρ := (ℓ' t)⁻¹ * ℓ t with hρ
  set π := pairPerm ρ⁻¹ with hπ
  have hτ : ρ⁻¹ = (ℓ t)⁻¹ * ℓ' t := by rw [hρ, _root_.mul_inv_rev, inv_inv]
  have hbij : Function.Bijective π := pairPerm_bijective _
  -- the charges
  let ch : Fin 3 → ZMod N := fun i => c t (ℓ t (![0, 1, 0] i)) (ℓ t (![1, 2, 2] i))
  have h23 : c t (ℓ t 2) (ℓ t 3) = c t (ℓ t 0) (ℓ t 1) := ((hc.2.1 t (ℓ t)).1).symm
  have h03 : c t (ℓ t 0) (ℓ t 3) = c t (ℓ t 1) (ℓ t 2) := by
    simpa [Equiv.trans_apply, Equiv.swap_apply_def] using
      (hc.2.1 t (((Equiv.swap 2 3).trans (Equiv.swap 1 3)).trans (ℓ t))).1
  have h13 : c t (ℓ t 1) (ℓ t 3) = c t (ℓ t 0) (ℓ t 2) := by
    simpa [Equiv.trans_apply, Equiv.swap_apply_def] using
      ((hc.2.1 t ((Equiv.swap 1 2).trans (ℓ t))).1).symm
  have hsymm : ∀ a b, a ≠ b → c t (ℓ t b) (ℓ t a) = c t (ℓ t a) (ℓ t b) := fun a b h =>
    hc.1 t _ _ ((ℓ t).injective.ne h)
  have hch : ∀ a b, a ≠ b → c t (ℓ t a) (ℓ t b) = ch (pairIndex a b) := fun a b hab => by
    fin_cases a <;> fin_cases b <;>
      simp [ch, pairIndex, h23, h03, h13, hsymm 0 1 (by decide), hsymm 0 2 (by decide),
        hsymm 0 3 (by decide), hsymm 1 2 (by decide), hsymm 1 3 (by decide),
        hsymm 2 3 (by decide)] at hab ⊢
  have hch1 : ch 0 + ch 1 + ch 2 = 1 := by
    have := (hc.2.1 t (ℓ t)).2
    rw [h03] at this
    simp only [ch, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination this
  let d : Fin 3 → ℤ := ![((ch 0).val : ℤ), ((ch 1).val : ℤ),
    1 - ((ch 0).val : ℤ) - ((ch 1).val : ℤ)]
  have hd : ∀ i, (d i : ZMod N) = ch i := fun i => by
    fin_cases i <;> simp [d]
    linear_combination -hch1
  have hd1 : d 0 + d 1 + d 2 = 1 := by simp [d]
  have hd' : ∀ i, (d (π i) : ZMod N) =
      c t (ℓ' t (![0, 1, 0] i)) (ℓ' t (![1, 2, 2] i)) := fun i => by
    rw [hd, hπ, pairPerm, ← hch _ _ (ρ⁻¹.injective.ne (by revert i; decide)), hτ]
    simp [Equiv.Perm.inv_def]
  have hd1' : d (π 0) + d (π 1) + d (π 2) = 1 := by
    rw [← hd1, ← Fin.sum_univ_three, ← Fin.sum_univ_three fun j => d (π j), hbij.sum_comp d]
  -- the signs
  have hsign : decide (Equiv.Perm.sign (ℓ' t) = 1) =
      xor (decide (Equiv.Perm.sign (ℓ t) = 1)) (oddPerm ρ) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (ℓ t)) with e | e <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign (ℓ' t)) with e' | e' <;>
      simp [hρ, oddPerm, e, e']
  set s : ℂ := ((Equiv.Perm.sign ρ : ℤ) : ℂ) with hsρ
  have hs : s ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with e | e <;> simp [hsρ, e]
  -- the scalars
  have hT := pow_eq_chargeScalar_mul (N := N) hne hd1
  have hT' : s ^ (N / 2) * q t (π 2) ^ (N / 2) =
      chargeScalar N (q t ∘ π) (d (π 0)) (d (π 1)) *
        (permSign N ρ d * ((-1) ^ (d 2 + 1) * ∏ i, q t i ^ d i) ^ (N / 2)) := by
    refine (congrArg (s ^ (N / 2) * ·) (pow_eq_chargeScalar_mul (N := N) (q := q t ∘ π)
      (fun i => hne _) (c := d ∘ π) hd1')).trans ?_
    simp only [Function.comp_apply, hbij.prod_comp fun i => q t i ^ d i, permSign, ← hsρ, ← hπ]
    rw [mul_left_comm, ← mul_pow, ← mul_pow]
    congr 2
    have e : (-1 : ℂ) ^ (d (π 2) + 1) = (-1) ^ (d (π 2) + d 2) * (-1) ^ (d 2 + 1) := by
      rw [← zpow_add₀ (by norm_num),
        show d (π 2) + d 2 + (d 2 + 1) = d (π 2) + 1 + 2 * d 2 by ring,
        zpow_add₀ (by norm_num) _ (2 * d 2), zpow_mul]
      simp
    rw [e]
    ring
  obtain ⟨-, a, ha, H⟩ := tetWeight_perm hN hsum hne hd1
    (decide (Equiv.Perm.sign (ℓ t) = 1)) ρ
  refine ⟨a * permSign N ρ d, ?_, fun σ => ?_⟩
  · have h1 := permSign_mul_self (N := N) ρ d
    have hpow : permSign N ρ d ^ N = permSign N ρ d := by
      rcases mul_self_eq_one_iff.1 h1 with e | e <;> rw [e] <;> simp [hN.neg_one_pow]
    rw [mul_pow, ha, hpow, h1]
  have h := H fun k => σ (K.listFace ℓ' t k)
  rw [← hsign] at h
  have hdec : ∀ (P : Prop) [Decidable P] (x : Fin 3 → ℂ) (u v α β γ δ : ZMod N),
      chargeKernel N (decide P = true) x u v α β γ δ = chargeKernel N P x u v α β γ δ :=
    fun P _ x u v α β γ δ => by
      by_cases hp : P <;> simp [chargeKernel, hp]
  have hq' : q' t = fun i => s * (q t ∘ π) i := funext hq
  simp only [tetWeight, opAct, ← hπ, dilogEntry, Function.comp_apply, hdec, hd', hd, ch,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_left_comm (∏ k, faceKernel N _ _ _ _),
    ← mul_sum] at h
  simp only [cyclicWeight, hq', reducedEntry, chargeKernel_smul _ hs, opAct,
    mul_left_comm (∏ k, faceKernel N _ _ _ _), ← mul_sum, Function.comp_apply]
  rw [mul_pow, hT', hT, show (fun i => q t (π i)) = q t ∘ π from rfl]
  linear_combination (permSign N ρ d * ((-1) ^ (d 2 + 1) * ∏ i, q t i ^ d i) ^ (N / 2)) * h

/-- All listings of a complex give one cyclic state sum up to an `N`-th root of unity, when the
roots are permuted with the sign of the change. -/
theorem rootEq_cyclicSum_listing (hN : Odd N) (hℓ : K.IsListing ℓ) (hℓ' : K.IsListing ℓ')
    (r : K.Edge → ℂ) {q q' : K.Tet → Fin 3 → ℂ}
    (hsum : ∀ t, q t 0 ^ N + q t 1 ^ N + q t 2 ^ N = 0) (hne : ∀ t i, q t i ≠ 0)
    (hq : ∀ t i, q' t i = ((Equiv.Perm.sign ((ℓ' t)⁻¹ * ℓ t) : ℤ) : ℂ) *
      q t (pairPerm ((ℓ' t)⁻¹ * ℓ t)⁻¹ i))
    {c : K.Tet → Fin 4 → Fin 4 → ZMod N} (hc : K.IsChargeMod N c) :
    RootEq N (K.cyclicSum N ℓ' r q' c) (K.cyclicSum N ℓ r q c) := by
  choose a ha hw using fun t =>
    rootEq_cyclicWeight_listing (ℓ := ℓ) (ℓ' := ℓ') hN hc t (hsum t) (hne t) (hq t)
  refine ((RootEq.refl _).mul ⟨∏ t, a t, ?_, ?_⟩)
  · rw [← prod_pow]; exact prod_eq_one fun t _ => ha t
  simp only [cyclicContraction, hw, prod_mul_distrib, ← mul_sum]
  rw [contraction_change hℓ hℓ' fun t x =>
    reducedEntry N (Equiv.Perm.sign (ℓ t) = 1) (q t)
      (c t (ℓ t 0) (ℓ t 1)) (c t (ℓ t 1) (ℓ t 2)) (x 3) (x 1) (x 2) (x 0)]
  rfl

/-- All listings of a complex give one cyclic state sum up to a `2N`-th root of unity. -/
theorem phaseEq_cyclicSum_listing (hN : Odd N) (hℓ : K.IsListing ℓ) (hℓ' : K.IsListing ℓ')
    {r : K.Edge → ℂ} (hr : K.IsRootSystem N r) {c : K.Tet → Fin 4 → Fin 4 → ZMod N}
    (hc : K.IsChargeMod N c) :
    PhaseEq N (K.cyclicSum N ℓ' r (K.tetRoots N ℓ' r) c)
      (K.cyclicSum N ℓ r (K.tetRoots N ℓ r) c) := by
  have hsum := fun (m : K.Tet → Equiv.Perm (Fin 4)) t => (hr.tetRoots_spec hN m t).1
  have hsq : ∀ (m : K.Tet → Equiv.Perm (Fin 4)) t (i : Fin 3), K.tetRoots N m r t i ^ 2 =
      (r (K.edge t (m t (![0, 1, 0] i)) (m t (![1, 2, 2] i))) *
        r (K.edge t (m t (![2, 0, 1] i)) (m t (![3, 3, 3] i)))) ^ 2 := fun m t i => by
    rw [tetRoots, signedTriple_sq]
    fin_cases i <;> rfl
  have hne := fun (m : K.Tet → Equiv.Perm (Fin 4)) t => (hr.tetRoots_spec hN m t).2
  let q : K.Tet → Fin 3 → ℂ := fun t i => ((Equiv.Perm.sign ((ℓ' t)⁻¹ * ℓ t) : ℤ) : ℂ) *
    K.tetRoots N ℓ r t (pairPerm ((ℓ' t)⁻¹ * ℓ t)⁻¹ i)
  have hs : ∀ t, ((Equiv.Perm.sign ((ℓ' t)⁻¹ * ℓ t) : ℤ) : ℂ) ^ 2 = 1 := fun t => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign ((ℓ' t)⁻¹ * ℓ t)) with e | e <;> simp [e]
  refine (phaseEq_cyclicSum_of_sq_eq hN ℓ' r (q := q) (fun t i => ?_) (fun t i => ?_) (fun t => ?_)
    (hsum ℓ') c).trans (rootEq_cyclicSum_listing hN hℓ hℓ' r (hsum ℓ) (hne ℓ)
      (fun _ _ => rfl) hc).phaseEq
  · refine mul_ne_zero ?_ (hne ℓ t _)
    intro h
    have := hs t
    rw [h, zero_pow two_ne_zero] at this
    exact zero_ne_one this
  · have h := oppositeProd_perm (fun a b => r (K.edge t (ℓ t a) (ℓ t b)))
      (fun a b => by rw [K.edge_symm]) ((ℓ' t)⁻¹ * ℓ t)⁻¹ i
    rw [_root_.mul_inv_rev, inv_inv] at h
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
    simp only [q, hsq, h, mul_pow (_ : ℂ) (K.tetRoots N ℓ r t _), hs, one_mul]
    rw [_root_.mul_inv_rev, inv_inv, Equiv.Perm.inv_def]
    generalize pairPerm ((Equiv.symm (ℓ t)) * ℓ' t) i = j
    fin_cases j <;> rfl
  · have hsN : ((Equiv.Perm.sign ((ℓ' t)⁻¹ * ℓ t) : ℤ) : ℂ) ^ N =
        ((Equiv.Perm.sign ((ℓ' t)⁻¹ * ℓ t) : ℤ) : ℂ) := by
      obtain ⟨k, hk⟩ := hN
      rw [hk, pow_succ, pow_mul, hs, one_pow, one_mul]
    simp only [q, mul_pow, hsN]
    rw [← mul_add, ← mul_add, ← Fin.sum_univ_three fun i =>
      K.tetRoots N ℓ r t (pairPerm ((ℓ' t)⁻¹ * ℓ t)⁻¹ i) ^ N,
      (pairPerm_bijective _).sum_comp (fun i => K.tetRoots N ℓ r t i ^ N), Fin.sum_univ_three,
      hsum ℓ t, mul_zero]

/-- Roots with the squares of the signed roots and powers of sum zero give the sum of those up to
a phase. -/
theorem phaseEq_cyclicSum_tetRoots (hN : Odd N) {r : K.Edge → ℂ} (hr : K.IsRootSystem N r)
    (ℓ : K.Tet → Equiv.Perm (Fin 4)) {q : K.Tet → Fin 3 → ℂ}
    (hsum : ∀ t, q t 0 ^ N + q t 1 ^ N + q t 2 ^ N = 0)
    (hsq : ∀ t i, q t i ^ 2 = K.tetRoots N ℓ r t i ^ 2) (c : K.Tet → Fin 4 → Fin 4 → ZMod N) :
    PhaseEq N (K.cyclicSum N ℓ r q c) (K.cyclicSum N ℓ r (K.tetRoots N ℓ r) c) :=
  phaseEq_cyclicSum_of_sq_eq hN ℓ r (fun t => (hr.tetRoots_spec hN ℓ t).2) hsq
    (fun t => (hr.tetRoots_spec hN ℓ t).1) hsum c

namespace Decoration

/-- All listings give a lift one state sum up to an `N`-th root of unity. -/
theorem IsLift.rootEq_liftedSum_listing (hN : Odd N) {D : K.Decoration}
    {V : K.Vertex → Fin 2 → ℂ} (hV : D.IsLift V) (hD : D.IsFull) (hℓ : K.IsListing ℓ)
    (hℓ' : K.IsListing ℓ') {c : K.Tet → Fin 4 → Fin 4 → ZMod N} (hc : K.IsChargeMod N c) :
    RootEq N (D.liftedSum N ℓ' V c) (D.liftedSum N ℓ V c) := by
  refine rootEq_cyclicSum_listing hN hℓ hℓ' _ (fun t => (hV.liftRoots_spec hN hD ℓ t).1)
    (fun t => (hV.liftRoots_spec hN hD ℓ t).2) (fun t i => ?_) hc
  have h := quadRoot_perm hN (fun p => V (K.vertex t (ℓ t p))) ((ℓ' t)⁻¹ * ℓ t)⁻¹ i
  rw [Equiv.Perm.sign_inv] at h
  simp only [liftRoots, Pi.neg_apply, mul_neg]
  rw [← h]
  congr 2
  funext p
  simp [Equiv.Perm.inv_def]

end Decoration

end TetComplex

end SpineCalculus

end

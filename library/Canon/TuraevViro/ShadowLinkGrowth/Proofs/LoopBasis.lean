/-
The joint eigenfunctions of the loops on the colours of a sphere with three punctures.
-/
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.LoopAlgebra
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.OctahedralValue
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.ChebyshevQuantumInteger
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.Instances
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.Transfer

/-!
# The eigenfunctions of the loops

At an odd level the S-matrix on the even colours is orthogonal and diagonalises the fusion rules.
So the combinations `loopVec i` of loops are joint eigenfunctions with the eigenvalues of the
colours `i`; for admissible `i` they are an orthogonal basis of the functions supported on
admissible triples and for the other `i` they vanish.

Route: the eigenfunctions are shown to be a basis by counting, with no modular category.

## Main results

* `TuraevViro.ShadowLink.sum_sMat_mul_sMat`, `sMat_mul_sMat`: the S-matrix.
* `TuraevViro.ShadowLink.loopOp_loopVec`, `loopVec_zeroColour`, `sum_tripleWeight_mul_loopVec`,
  `loopVec_eq_zero`, `eq_sum_loopVec`: the eigenfunctions.
* `TuraevViro.ShadowLink.triInv_mul_loopVec`: the transform at a vertex.
* `TuraevViro.ShadowLink.loopVec_comp_perm`: symmetry in the three punctures.
-/

noncomputable section

open Finset
open Canon Canon.RobertsDouble

namespace TuraevViro.ShadowLink

variable {r : ℕ} {q : ℂˣ}

/-- The colours are even and at most `r - 2`. -/
theorem colour_le_and_even (x : Colour r) : x.1 ≤ r - 2 ∧ Even x.1 := by
  have h := x.2
  rw [mem_filter, mem_Iic] at h
  exact h

/-- A quantum integer as a quotient. -/
theorem sub_mul_qNat_eq (m : ℕ) :
    ((q : ℂ) - (q : ℂ)⁻¹) * qNat q m = (q : ℂ) ^ (m : ℤ) - (q : ℂ) ^ (-(m : ℤ)) := by
  have := sub_mul_qNat q m
  rwa [Units.val_inv_eq_inv_val, inv_pow, ← zpow_natCast, ← zpow_neg] at this

/-- A product of two quantum integers with a common factor. -/
theorem sq_sub_mul_sMat_mul (a x b : Colour r) :
    ((q : ℂ) - (q : ℂ)⁻¹) ^ 2 * (sMat q a x * sMat q b x) =
      ((q : ℂ) ^ (((a.1 + b.1 + 2) * (x.1 + 1) : ℤ)) +
          (q : ℂ) ^ (-(((a.1 + b.1 + 2) * (x.1 + 1) : ℤ)))) -
        ((q : ℂ) ^ (((a.1 : ℤ) - b.1) * (x.1 + 1)) +
          (q : ℂ) ^ (-(((a.1 : ℤ) - b.1) * (x.1 + 1)))) := by
  have h := q.ne_zero
  rw [sMat, sMat, sq, mul_mul_mul_comm, sub_mul_qNat_eq, sub_mul_qNat_eq]
  push_cast
  simp only [sub_mul, mul_sub, ← zpow_add₀ h]
  ring_nf

variable (hodd : Odd r) (hr : 3 ≤ r) (hq : IsPrimitiveRoot ((q : ℂ) ^ 2) r)

include hr hq in
/-- The parameter is not a fourth root of unity of order at most two. -/
theorem sub_inv_ne_zero : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0 := fun h => by
  refine hq.pow_ne_one_of_pos_of_lt one_ne_zero (by omega) ?_
  rw [pow_one, sq]
  nth_rewrite 2 [sub_eq_zero.1 h]
  exact mul_inv_cancel₀ q.ne_zero

include hodd hr hq in
/-- The sum of `q ^ j + q ^ (-j)` at the even multiples `j` of the odd numbers below `r - 1`. -/
theorem sum_colour_zpow (a : ℤ) :
    ∑ x : Colour r, ((q : ℂ) ^ (2 * a * (x.1 + 1)) + (q : ℂ) ^ (-(2 * a * (x.1 + 1)))) =
      (if (r : ℤ) ∣ a then (r : ℂ) else 0) - 1 := by
  obtain ⟨t, ht⟩ := hodd
  set z : ℂ := (q : ℂ) ^ (2 * a) with hz
  have hz' : z = (((q : ℂ) ^ 2) ^ a) := by
    rw [hz, zpow_mul]
    norm_cast
  have h1 : z = 1 ↔ (r : ℤ) ∣ a := by rw [hz']; exact hq.zpow_eq_one_iff_dvd a
  have hzr : z ^ r = 1 := by
    rw [hz', ← zpow_natCast, ← zpow_mul, hq.zpow_eq_one_iff_dvd]
    exact dvd_mul_left _ _
  have hgeom : ∑ k ∈ range r, z ^ k = if (r : ℤ) ∣ a then (r : ℂ) else 0 := by
    split_ifs with h
    · simp [h1.2 h]
    · rw [geom_sum_eq (fun e => h (h1.1 e)), hzr, sub_self, zero_div]
  have hterm : ∀ x : Colour r, (q : ℂ) ^ (2 * a * (x.1 + 1)) +
      (q : ℂ) ^ (-(2 * a * (x.1 + 1))) = z ^ (x.1 + 1) + z ^ (r - (x.1 + 1)) := fun x => by
    have hx := (colour_le_and_even x).1
    have hz0 : z ≠ 0 := zpow_ne_zero _ q.ne_zero
    rw [pow_sub₀ z hz0 (by omega), hzr, one_mul, hz, ← zpow_natCast, ← zpow_mul, ← zpow_neg]
    push_cast
    rfl
  have hsum : ∑ p : Colour r ⊕ Colour r,
      z ^ (Sum.elim (fun x => x.1 + 1) (fun x => r - (x.1 + 1)) p) = ∑ k ∈ Ico 1 r, z ^ k := by
    refine sum_nbij _ (fun p _ => ?_) (fun p _ p' _ e => ?_) (fun k hk => ?_) fun _ _ => rfl
    · rcases p with x | x <;>
        (have := (colour_le_and_even x).1; simp only [Sum.elim_inl, Sum.elim_inr, mem_Ico]; omega)
    · rcases p with x | x <;> rcases p' with y | y <;>
        (have hx := colour_le_and_even x; have hy := colour_le_and_even y
         simp only [Sum.elim_inl, Sum.elim_inr, Nat.even_iff] at e hx hy)
      · exact congrArg Sum.inl (Subtype.ext (by omega))
      · omega
      · omega
      · exact congrArg Sum.inr (Subtype.ext (by omega))
    · simp only [coe_Ico, Set.mem_Ico] at hk
      rcases Nat.even_or_odd k with ⟨l, hl⟩ | ⟨l, hl⟩
      · exact ⟨.inr ⟨r - k - 1, by simp [Nat.even_iff]; omega⟩, by simp, by simp; omega⟩
      · exact ⟨.inl ⟨k - 1, by simp [Nat.even_iff]; omega⟩, by simp, by simp; omega⟩
  rw [Fintype.sum_sum_type] at hsum
  simp only [Sum.elim_inl, Sum.elim_inr, ← sum_add_distrib] at hsum
  rw [sum_congr rfl fun x _ => hterm x, hsum, ← hgeom, sum_range_eq_add_Ico _ (by omega)]
  ring

include hr hq in
/-- The factor of a new vertex is `-r / (q - q⁻¹) ^ 2`. -/
theorem sq_sub_mul_vertexFactor :
    ((q : ℂ) - (q : ℂ)⁻¹) ^ 2 * vertexFactor q r = -(r : ℂ) := by
  have := sub_inv_ne_zero hr hq
  rw [vertexFactor, so3TuraevViroEta_sq_eq, Units.val_inv_eq_inv_val, inv_div, div_neg, mul_neg,
    mul_div_cancel₀ _ (pow_ne_zero 2 this)]

/-- The S-matrix is symmetric. -/
theorem sMat_comm (a b : Colour r) : sMat q a b = sMat q b a := by
  rw [sMat, sMat, mul_comm]

include hodd hr hq in
/-- **Orthogonality of the S-matrix.** -/
theorem sum_sMat_mul_sMat (a b : Colour r) :
    ∑ x, sMat q a x * sMat q x b = if a = b then vertexFactor q r else 0 := by
  refine mul_left_cancel₀ (pow_ne_zero 2 (sub_inv_ne_zero hr hq)) ?_
  obtain ⟨hale, ⟨u, hu⟩⟩ := colour_le_and_even a
  obtain ⟨hble, ⟨v, hv⟩⟩ := colour_le_and_even b
  have e₁ : ∀ x : ℤ, ((a.1 : ℤ) + b.1 + 2) * x = 2 * (u + v + 1 : ℤ) * x := fun x => by
    rw [hu, hv]; push_cast; ring
  have e₂ : ∀ x : ℤ, ((a.1 : ℤ) - b.1) * x = 2 * (u - v : ℤ) * x := fun x => by
    rw [hu, hv]; push_cast; ring
  rw [mul_sum]
  simp only [sMat_comm _ b, sq_sub_mul_sMat_mul, e₁, e₂]
  rw [sum_sub_distrib, sum_colour_zpow hodd hr hq, sum_colour_zpow hodd hr hq,
    if_neg (fun h => by have := Int.le_of_dvd (by omega) h; omega)]
  by_cases hab : a = b
  · have : u = v := by subst hab; omega
    subst this
    rw [if_pos hab, if_pos ⟨0, by ring⟩, sq_sub_mul_vertexFactor hr hq]
    ring
  · rw [if_neg hab, if_neg]
    · ring
    rintro h
    have h0 := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)
    exact hab (Subtype.ext (by omega))

include hr hq in
open Classical in
/-- **The Verlinde identity.** -/
theorem sMat_mul_sMat (i p s : Colour r) :
    sMat q i p * sMat q i s = colorWeight q i.1 *
      ∑ u : Colour r, if IsAdmissibleTriple r p.1 s.1 u.1 then sMat q i u else 0 := by
  refine mul_left_cancel₀ (pow_ne_zero 2 (sub_inv_ne_zero hr hq)) ?_
  obtain ⟨hple, hpe⟩ := colour_le_and_even p
  obtain ⟨hsle, hse⟩ := colour_le_and_even s
  rw [Nat.even_iff] at hpe hse
  obtain ⟨hile, hie⟩ := colour_le_and_even i
  let C : ℤ → ℂ := fun j => (q : ℂ) ^ j + (q : ℂ) ^ (-j)
  have hq2 : (q : ℂ) ^ (2 * r : ℤ) = 1 := by
    rw [zpow_mul]; norm_cast; exact_mod_cast hq.pow_eq_one
  have hper : ∀ j l : ℤ, C (2 * r * l - j) = C j := fun j l => by
    simp only [C, neg_sub]
    rw [zpow_sub₀ q.ne_zero, zpow_sub₀ q.ne_zero, zpow_mul, hq2, one_zpow, one_div, div_one,
      zpow_neg, add_comm]
  have hevenC : ∀ j, C (-j) = C j := fun j => by simp [C, add_comm]
  set a := (p.1 - s.1) + (s.1 - p.1) with ha
  set b := min (p.1 + s.1) (2 * (r - 2) - (p.1 + s.1)) with hb
  set L := (b - a) / 2 + 1 with hL
  have hbij : ∑ u ∈ univ.filter (fun u : Colour r => IsAdmissibleTriple r p.1 s.1 u.1),
      (C ((i.1 + 1) * (u.1 + 2)) - C ((i.1 + 1) * u.1)) =
        ∑ k ∈ range L, (C ((i.1 + 1) * ((a + 2 * (k + 1) : ℕ) : ℤ)) -
          C ((i.1 + 1) * ((a + 2 * k : ℕ) : ℤ))) := by
    refine sum_nbij (fun u => (u.1 - a) / 2) (fun u hu => ?_) (fun u hu u' hu' e => ?_)
      (fun k hk => ?_) fun u hu => ?_
    · simp only [mem_filter, mem_univ, true_and, IsAdmissibleTriple, Nat.even_iff] at hu
      simp only [mem_range]
      omega
    · simp only [coe_filter, mem_univ, true_and, IsAdmissibleTriple, Nat.even_iff,
        Set.mem_ofPred_eq] at hu hu'
      exact Subtype.ext (by simp only at e; omega)
    · simp only [coe_range, Set.mem_Iio] at hk
      refine ⟨⟨a + 2 * k, by simp [Nat.even_iff]; omega⟩, ?_, by simp⟩
      simp [IsAdmissibleTriple, Nat.even_iff]
      omega
    · simp only [mem_filter, mem_univ, true_and, IsAdmissibleTriple, Nat.even_iff] at hu
      have : a + 2 * ((u.1 - a) / 2) = u.1 := by omega
      simp only [mul_add, mul_one, ← add_assoc, this]
      push_cast
      ring_nf
  have hsign : colorWeight q i.1 = qNat q (i.1 + 1) := by
    rw [colorWeight, hie.neg_one_pow, one_mul, Canon.qInt, if_pos (by omega), Int.natAbs_natCast]
  have hright : ∀ u : Colour r, ((q : ℂ) - (q : ℂ)⁻¹) ^ 2 *
      (colorWeight q i.1 * sMat q i u) = C ((i.1 + 1) * (u.1 + 2)) - C ((i.1 + 1) * u.1) :=
    fun u => by
      rw [hsign, sMat, sq, mul_mul_mul_comm, sub_mul_qNat_eq, sub_mul_qNat_eq]
      simp only [C, sub_mul, mul_sub, ← zpow_add₀ q.ne_zero]
      push_cast
      ring_nf
  rw [sMat_comm i p, sMat_comm i s, sq_sub_mul_sMat_mul, ← sum_filter, mul_sum, mul_sum,
    sum_congr rfl fun u _ => hright u, hbij, sum_range_sub fun k =>
      C ((i.1 + 1) * ((a + 2 * k : ℕ) : ℤ))]
  show C _ - C _ = _
  congr 1
  · rcases le_total (p.1 + s.1) (2 * (r - 2) - (p.1 + s.1)) with h | h
    · rw [show a + 2 * L = p.1 + s.1 + 2 by omega]
      push_cast
      ring_nf
    · rw [show ((a + 2 * L : ℕ) : ℤ) = 2 * r - (p.1 + s.1 + 2) by omega,
        show ((i.1 : ℤ) + 1) * (2 * r - (p.1 + s.1 + 2)) =
          2 * r * (i.1 + 1) - (p.1 + s.1 + 2) * (i.1 + 1) by ring, hper]
  · rcases le_total p.1 s.1 with h | h
    · rw [show ((a + 2 * 0 : ℕ) : ℤ) = (s.1 : ℤ) - p.1 by omega, ← hevenC]
      ring_nf
    · rw [show ((a + 2 * 0 : ℕ) : ℤ) = (p.1 : ℤ) - s.1 by omega]
      ring_nf

/-! ### The loops -/

include hq in
/-- The quantum integers below `r` do not vanish. -/
theorem qInt_ne_zero_of_root : ∀ d : ℕ, 0 < d → d < r → Canon.qInt q d ≠ 0 := fun d h0 hd =>
  Canon.qInt_ne_zero q fun e =>
    hq.pow_ne_one_of_pos_of_lt h0.ne' hd (by rw [← pow_mul]; exact e)

include hr hq in
/-- The weights of the colours do not vanish. -/
theorem colorWeight_ne_zero_of_root (a : Colour r) : colorWeight q a.1 ≠ 0 :=
  colorWeight_ne_zero (by omega) (qInt_ne_zero_of_root hq) a

include hr hq in
/-- The factor of a new vertex does not vanish. -/
theorem vertexFactor_ne_zero : vertexFactor q r ≠ 0 := fun h => by
  have := sq_sub_mul_vertexFactor hr hq
  rw [h, mul_zero, eq_comm, neg_eq_zero] at this
  exact absurd (Nat.cast_eq_zero.1 this) (by omega)

include hodd hr hq in
/-- The move identities, with the factor of a new vertex. -/
theorem hasMoveIdentities_vertexFactor : HasMoveIdentities r q (vertexFactor q r) :=
  hasMoveIdentities_of_odd hodd hr hq

include hr hq in
/-- The reciprocal trihedral coefficient of a triple is not zero exactly when it is admissible. -/
theorem triInv_ne_zero_iff (x : Fin 3 → Colour r) : triInv q x ≠ 0 ↔ IsAdmTriple x :=
  triangleInv_ne_zero_iff (by omega) (qInt_ne_zero_of_root hq)

/-- A loop gives a function supported on admissible triples. -/
theorem loopOp_apply_eq_zero (j : Fin 3) (p : Colour r) (f : (Fin 3 → Colour r) → ℂ)
    {x : Fin 3 → Colour r} (hx : ¬IsAdmTriple x) : loopOp q j p f x = 0 := by
  have hn : ¬IsAdmissibleTriple r (x j).1 (x (j + 1)).1 (x (j + 2)).1 := fun h => hx (by
    simp only [IsAdmTriple, IsAdmissibleTriple, Nat.even_iff] at h ⊢
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zero_add, Fin.reduceAdd] at h <;>
      omega)
  refine sum_eq_zero fun b _ => sum_eq_zero fun c _ => ?_
  rw [tetrahedronTerm, if_neg fun h => hn h.1]
  ring

/-- A loop is additive. -/
theorem loopOp_sum {ι : Type*} (S : Finset ι) (j : Fin 3) (p : Colour r)
    (f : ι → (Fin 3 → Colour r) → ℂ) :
    loopOp q j p (∑ k ∈ S, f k) = ∑ k ∈ S, loopOp q j p (f k) := by
  funext x
  simp only [loopOp, Finset.sum_apply, mul_sum]
  rw [sum_comm (s := S)]
  exact sum_congr rfl fun b _ => sum_comm

/-- A loop commutes with scalars. -/
theorem loopOp_smul (j : Fin 3) (p : Colour r) (c : ℂ) (f : (Fin 3 → Colour r) → ℂ) :
    loopOp q j p (c • f) = c • loopOp q j p f := by
  funext x
  simp only [loopOp, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun b _ => sum_congr rfl fun d _ => by ring

/-- The eigenfunctions as combinations of functions. -/
theorem loopVec_eq_sum (i : Fin 3 → Colour r) :
    loopVec q i = ∑ p : Colour r, ∑ s : Colour r, ∑ u : Colour r,
      (sMat q (i 0) p * sMat q (i 1) s * sMat q (i 2) u) •
        loopOp q 0 p (loopOp q 1 s (loopOp q 2 u unitVec)) := by
  funext x
  simp only [loopVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The eigenfunctions are supported on admissible triples. -/
theorem loopVec_apply_eq_zero (i : Fin 3 → Colour r) {x : Fin 3 → Colour r}
    (hx : ¬IsAdmTriple x) : loopVec q i x = 0 :=
  sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by
    rw [loopOp_apply_eq_zero _ _ _ hx, mul_zero]

include hr hq in
open Classical in
/-- The S-matrix diagonalises the fusion rules. -/
theorem sum_sMat_smul_fusion {M : Type*} [AddCommGroup M] [Module ℂ M] (a t : Colour r)
    (G : Colour r → M) :
    ∑ p, sMat q a p • ∑ v ∈ univ.filter (fun v : Colour r => IsAdmissibleTriple r t.1 p.1 v.1),
      G v = (sMat q a t / colorWeight q a.1) • ∑ v, sMat q a v • G v := by
  simp only [sum_filter, smul_sum, smul_ite, smul_zero, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [show sMat q a t / colorWeight q a.1 * sMat q a v = ∑ p : Colour r,
    if IsAdmissibleTriple r t.1 p.1 v.1 then sMat q a p else 0 by
      rw [div_mul_eq_mul_div, sMat_mul_sMat hr hq, mul_comm,
        mul_div_assoc, div_self (colorWeight_ne_zero_of_root hr hq a), mul_one]
      refine sum_congr rfl fun p _ => if_congr ?_ rfl rfl
      simp only [IsAdmissibleTriple, Nat.even_iff]
      omega, sum_smul]
  simp only [ite_smul, zero_smul]

include hodd hr hq in
open Classical in
/-- **The loops act on `loopVec i` by scalars.** -/
theorem loopOp_loopVec (i : Fin 3 → Colour r) (j : Fin 3) (t : Colour r) :
    loopOp q j t (loopVec q i) = (sMat q (i j) t / colorWeight q (i j).1) • loopVec q i := by
  have hz := qInt_ne_zero_of_root hq
  have H := hasMoveIdentities_vertexFactor hodd hr hq
  have hfuse : ∀ k p s f, loopOp q k p (loopOp q k s f) =
      ∑ u ∈ univ.filter (fun u : Colour r => IsAdmissibleTriple r p.1 s.1 u.1),
        loopOp q k u f := fun k p s f => funext fun x => by
    rw [Finset.sum_apply]
    exact loopOp_loopOp (by omega) hz H k p s f x
  have hcomm := loopOp_comm (by omega : 2 ≤ r) hz H
  have key : ∀ (a : Colour r) (c : Colour r → ℂ) (d : ℂ)
      (G : Colour r → (Fin 3 → Colour r) → ℂ), (∀ p, c p = d * sMat q a p) →
      ∑ p, c p •
          ∑ v ∈ univ.filter (fun v : Colour r => IsAdmissibleTriple r t.1 p.1 v.1), G v =
        (sMat q a t / colorWeight q a.1) • ∑ v, c v • G v := fun a c d G hc => by
    simp only [hc, mul_smul, ← smul_sum]
    rw [sum_sMat_smul_fusion hr hq, smul_comm]
  have rot : ∀ F : Colour r → Colour r → Colour r → (Fin 3 → Colour r) → ℂ,
      ∑ p, ∑ s, ∑ u, F p s u = ∑ s, ∑ u, ∑ p, F p s u := fun F =>
    sum_comm.trans (sum_congr rfl fun s _ => sum_comm)
  simp only [loopVec_eq_sum, loopOp_sum, loopOp_smul]
  match j with
  | 0 =>
    rw [rot]
    conv_rhs => rw [rot, smul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [smul_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [hfuse]
    exact key _ _ (sMat q (i 1) s * sMat q (i 2) u)
      (fun v => loopOp q 0 v (loopOp q 1 s (loopOp q 2 u unitVec))) fun p => by ring
  | 1 =>
    rw [smul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    conv_rhs => rw [sum_comm, smul_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [hcomm 1 0 t p, hfuse, loopOp_sum]
    exact key _ _ (sMat q (i 0) p * sMat q (i 2) u)
      (fun v => loopOp q 0 p (loopOp q 1 v (loopOp q 2 u unitVec))) fun s => by ring
  | 2 =>
    rw [smul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [smul_sum]
    refine sum_congr rfl fun s _ => ?_
    simp only [hcomm 2 0 t p, hcomm 2 1 t s, hfuse, loopOp_sum]
    exact key _ _ (sMat q (i 0) p * sMat q (i 1) s)
      (fun v => loopOp q 0 p (loopOp q 1 s (loopOp q 2 v unitVec))) fun u => rfl

include hodd hr hq in
/-- Loops act by scalars inside the pairing with an eigenfunction. -/
theorem sum_loopVec_mul_loopOp (i : Fin 3 → Colour r) (j : Fin 3) (t : Colour r)
    (f : (Fin 3 → Colour r) → ℂ) :
    ∑ x, tripleWeight q x * loopVec q i x * loopOp q j t f x =
      sMat q (i j) t / colorWeight q (i j).1 *
        ∑ x, tripleWeight q x * loopVec q i x * f x := by
  rw [sum_tripleWeight_mul_loopOp, loopOp_loopVec hodd hr hq, mul_sum]
  exact sum_congr rfl fun x _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-! ### The transform at a vertex -/

/-- The square of the tetrahedral coefficient with the edges carried round a vertex. -/
theorem tetraSquare_relabel (a b c d e f : Colour r) :
    tetraSquare q ![e, f, a, b, c, d] = tetraSquare q ![a, b, c, d, e, f] := by
  have ht := tetrahedronTerm_perm (r := r) (q := q)
    (e := ![![0, a.1, b.1, f.1], ![a.1, 0, c.1, e.1], ![b.1, c.1, 0, d.1], ![f.1, e.1, d.1, 0]])
    (fun i j => by fin_cases i <;> fin_cases j <;> rfl) (Equiv.swap 0 2 * Equiv.swap 0 3)
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.reduceEq, if_true, if_false,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ht
  simp only [tetraSquare, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [ht, triangleInv_rotate e.1 f.1 a.1, triangleInv_swap f.1 a.1 e.1,
    triangleInv_rotate d.1 f.1 b.1, triangleInv_rotate c.1 a.1 b.1,
    show triangleInv r q e.1 d.1 c.1 = triangleInv r q e.1 c.1 d.1 by
      rw [triangleInv_rotate e.1, triangleInv_swap d.1, triangleInv_rotate c.1,
        triangleInv_rotate d.1]]
  ring

include hr hq in
open Classical in
/-- Two loops applied to the single function at the triple of zeros. -/
theorem loopOp_one_loopOp_two_unitVec (s u : Colour r) (y : Fin 3 → Colour r) :
    loopOp q 1 s (loopOp q 2 u unitVec) y =
      if y 1 = u ∧ y 2 = s ∧ IsAdmissibleTriple r (y 0).1 u.1 s.1 then
        (colorWeight q u.1)⁻¹ * (colorWeight q s.1)⁻¹ * (triangleInv r q (y 0).1 u.1 s.1)⁻¹
      else 0 := by
  have hr2 : 2 ≤ r := by omega
  have hz := qInt_ne_zero_of_root hq
  rw [loopOp_unitVec hr2 hz]
  have e : ∀ b c : Colour r,
      Function.update (Function.update y (2 : Fin 3) b) (0 : Fin 3) c =
          Function.update (fun _ => u) (2 : Fin 3) zeroColour ↔
        b = zeroColour ∧ c = u ∧ y 1 = u := fun b c => by
    simp [funext_iff, Fin.forall_fin_succ, Function.update_of_ne]
    tauto
  simp only [loopOp, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    Pi.single_apply, e]
  rw [sum_eq_single zeroColour (fun b _ hb => sum_eq_zero fun c _ => by simp [hb])
    (fun h => absurd (mem_univ _) h), sum_eq_single u (fun c _ hc => by simp [hc])
    (fun h => absurd (mem_univ _) h)]
  by_cases h1 : y 1 = u
  swap
  · simp [h1]
  subst h1
  have hw : ∀ a b : Colour r, triangleInv r q a.1 0 b.1 =
      if a = b then (colorWeight q a.1)⁻¹ else 0 := fun a b => by
    rw [triangleInv_swap, triangleInv_zero hr2 hz]
  simp only [zeroColour_val, colorWeight_zero, hw, true_and, if_true, mul_one]
  by_cases h2 : y 2 = s
  swap
  · simp [h2]
  subst h2
  by_cases h3 : IsAdmissibleTriple r (y 0).1 (y 1).1 (y 2).1
  swap
  · simp [h3, triangleInv]
  have h3' := (triangleInv_ne_zero_iff (q := q) hr2 hz).2 h3
  have hθ := triangleInv_mul_tetrahedronTerm_zero hr2 hz (y 1) (y 2) (y 0)
  rw [← triangleInv_rotate (y 0).1 (y 1).1 (y 2).1, if_pos h3'] at hθ
  have ht := tetrahedronTerm_perm (r := r) (q := q)
    (e := ![![0, (y 1).1, (y 2).1, 0], ![(y 1).1, 0, (y 0).1, (y 1).1],
      ![(y 2).1, (y 0).1, 0, (y 2).1], ![0, (y 1).1, (y 2).1, 0]])
    (fun i j => by fin_cases i <;> fin_cases j <;> rfl) (Equiv.swap 1 3 * Equiv.swap 2 3)
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.reduceEq, if_true, if_false,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ht
  rw [ht] at hθ
  simp only [if_true, true_and, if_pos h3]
  rw [eq_inv_of_mul_eq_one_right hθ]
  have := colorWeight_ne_zero_of_root hr hq (y 1)
  field_simp

include hr hq in
/-- The eigenfunctions are sums of squares of tetrahedral coefficients. -/
theorem triInv_mul_loopVec_eq_sum (i x : Fin 3 → Colour r) :
    triInv q x * loopVec q i x = ∑ p : Colour r, ∑ s : Colour r, ∑ u : Colour r,
      sMat q (i 0) p * sMat q (i 1) s * sMat q (i 2) u *
        tetraSquare q ![x 0, x 1, x 2, p, s, u] := by
  classical
  simp only [loopVec, mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun s _ => sum_congr rfl fun u _ => ?_
  rw [mul_left_comm]
  congr 1
  rw [loopOp]
  simp only [loopOp_one_loopOp_two_unitVec hr hq, zero_add,
    Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide), Function.update_self,
    Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide),
    Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide)]
  rw [sum_eq_single u (fun b _ hb => sum_eq_zero fun c _ => by simp [hb])
    (fun h => absurd (mem_univ u) h), sum_eq_single s (fun c _ hc => by simp [hc])
    (fun h => absurd (mem_univ s) h)]
  simp only [true_and, triInv, tetraSquare, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [show triangleInv r q u.1 (x 1).1 p.1 = triangleInv r q (x 1).1 u.1 p.1 from
      triangleInv_swap _ _ _,
    show triangleInv r q s.1 (x 2).1 p.1 = triangleInv r q (x 2).1 s.1 p.1 from
      triangleInv_swap _ _ _]
  by_cases h : IsAdmissibleTriple r (x 0).1 u.1 s.1
  · have h' := (triangleInv_ne_zero_iff (q := q) (by omega) (qInt_ne_zero_of_root hq)).2 h
    rw [if_pos h]
    have := colorWeight_ne_zero_of_root hr hq u
    have := colorWeight_ne_zero_of_root hr hq s
    field_simp
  · rw [if_neg h, show triangleInv r q (x 0).1 u.1 s.1 = 0 from if_neg h]
    ring

include hr hq in
/-- **The transform at a vertex**: the stage of the duality. -/
theorem triInv_mul_loopVec (i x : Fin 3 → Colour r) :
    triInv q x * loopVec q i x = ∑ l : Fin 3 → Colour r,
      (∏ n, sMat q (i n) (l n)) * tetraSquare q ![l 1, l 2, x 0, x 1, x 2, l 0] := by
  let E : Colour r × Colour r × Colour r ≃ (Fin 3 → Colour r) :=
    { toFun := fun z => ![z.1, z.2.1, z.2.2]
      invFun := fun l => (l 0, l 1, l 2)
      left_inv := fun _ => rfl
      right_inv := fun l => by funext k; fin_cases k <;> rfl }
  rw [triInv_mul_loopVec_eq_sum hr hq, ← E.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => sum_congr rfl fun s _ => sum_congr rfl fun u _ => ?_
  show _ = (∏ n, sMat q (i n) (![p, s, u] n)) * tetraSquare q ![s, u, x 0, x 1, x 2, p]
  rw [← tetraSquare_relabel (x 0) (x 1) (x 2) p s u, Fin.prod_univ_three]
  rfl

include hodd hr hq in
open Classical in
/-- **The value at the triple of zeros.** -/
theorem loopVec_zeroColour (i : Fin 3 → Colour r) :
    loopVec q i (fun _ => zeroColour) = if IsAdmTriple i then vertexFactor q r else 0 := by
  have hr2 : 2 ≤ r := by omega
  have hz := qInt_ne_zero_of_root hq
  have h000 : triangleInv r q 0 0 0 = 1 := by
    simpa [colorWeight_zero] using triangleInv_zero hr2 hz (zeroColour : Colour r) zeroColour
  have h := triInv_mul_loopVec_eq_sum hr hq i fun _ => zeroColour
  rw [triInv, zeroColour_val, h000, one_mul] at h
  have hval : ∀ p s u : Colour r, tetraSquare q ![zeroColour, zeroColour, zeroColour, p, s, u] =
      if s = p ∧ u = p then (colorWeight q p.1)⁻¹ else 0 := fun p s u => by
    simp only [tetraSquare, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zeroColour_val, h000, one_mul]
    rw [triangleInv_swap u.1, triangleInv_swap s.1, triangleInv_zero hr2 hz,
      triangleInv_zero hr2 hz, triangleInv_zero hr2 hz]
    by_cases hsp : s = p
    swap
    · simp [hsp]
    by_cases hup : u = p
    swap
    · simp [hup]
    rw [hsp, hup]
    have hw := colorWeight_ne_zero_of_root hr hq p
    have hθ := triangleInv_mul_tetrahedronTerm_zero hr2 hz zeroColour p p
    rw [zeroColour_val, triangleInv_zero hr2 hz, if_pos rfl,
      if_pos (inv_ne_zero hw)] at hθ
    simp only [if_true, and_self]
    rw [eq_inv_of_mul_eq_one_right hθ, inv_inv]
    field_simp
  simp only [hval, mul_ite, mul_zero] at h
  rw [h, sum_congr rfl fun p _ => (sum_eq_single p (fun s _ hs => by simp [hs])
    fun hp => absurd (mem_univ p) hp).trans (sum_eq_single p (fun u _ hu => by simp [hu])
      fun hp => absurd (mem_univ p) hp)]
  simp only [and_self, if_true]
  have hv : ∀ p : Colour r, sMat q (i 0) p * sMat q (i 1) p * sMat q (i 2) p *
      (colorWeight q p.1)⁻¹ = ∑ v : Colour r,
        if IsAdmissibleTriple r (i 0).1 (i 1).1 v.1 then sMat q v p * sMat q p (i 2) else 0 :=
    fun p => by
      rw [sMat_comm (i 0), sMat_comm (i 1), sMat_comm (i 2), sMat_mul_sMat hr hq]
      have := colorWeight_ne_zero_of_root hr hq p
      field_simp
      rw [sum_mul]
      refine sum_congr rfl fun v _ => ?_
      rw [sMat_comm v p]
      split_ifs <;> ring
  simp only [hv]
  rw [sum_comm, sum_eq_single (i 2)]
  · by_cases hi : IsAdmissibleTriple r (i 0).1 (i 1).1 (i 2).1
    · rw [if_pos (show IsAdmTriple i from hi)]
      simp only [if_pos hi, sum_sMat_mul_sMat hodd hr hq, if_true]
    · simp [IsAdmTriple, hi]
  · intro v _ hv
    split_ifs
    · rw [sum_sMat_mul_sMat hodd hr hq, if_neg hv]
    · exact sum_const_zero
  · exact fun h => absurd (mem_univ _) h

/-! ### The basis -/

include hodd hr hq in
/-- The eigenvalues tell the colours apart. -/
theorem eq_of_forall_sMat_div_eq {a b : Colour r}
    (h : ∀ t, sMat q a t / colorWeight q a.1 = sMat q b t / colorWeight q b.1) : a = b := by
  by_contra hab
  have ha := colorWeight_ne_zero_of_root hr hq a
  have hb := colorWeight_ne_zero_of_root hr hq b
  have h0 := sum_sMat_mul_sMat hodd hr hq a b
  have h1 := sum_sMat_mul_sMat hodd hr hq b b
  rw [if_neg hab] at h0
  rw [if_pos rfl] at h1
  have e : ∀ t, sMat q a t = colorWeight q a.1 / colorWeight q b.1 * sMat q b t := fun t => by
    rw [← div_mul_cancel₀ (sMat q a t) ha, h t]
    ring
  simp only [e, mul_assoc, ← mul_sum, h1] at h0
  exact mul_ne_zero (div_ne_zero ha hb) (vertexFactor_ne_zero hr hq) h0

include hodd hr hq in
/-- An eigenfunction is orthogonal to those with other eigenvalues. -/
theorem sum_tripleWeight_mul_eq_zero {i l : Fin 3 → Colour r} (hne : i ≠ l)
    {f : (Fin 3 → Colour r) → ℂ}
    (he : ∀ j t, loopOp q j t f = (sMat q (i j) t / colorWeight q (i j).1) • f) :
    ∑ x, tripleWeight q x * loopVec q l x * f x = 0 := by
  obtain ⟨n, hn⟩ := Function.ne_iff.1 hne
  by_contra h0
  refine hn (eq_of_forall_sMat_div_eq hodd hr hq fun t => ?_)
  have h1 := sum_loopVec_mul_loopOp hodd hr hq l n t f
  rw [he] at h1
  simp only [Pi.smul_apply, smul_eq_mul,
    mul_left_comm _ (sMat q (i n) t / colorWeight q (i n).1), ← mul_sum] at h1
  exact mul_right_cancel₀ h0 h1

include hodd hr hq in
open Classical in
/-- **Orthogonality.** -/
theorem sum_tripleWeight_mul_loopVec (a b : Fin 3 → Colour r) :
    ∑ x, tripleWeight q x * (loopVec q a x * loopVec q b x) =
      if a = b ∧ IsAdmTriple a then vertexFactor q r ^ 4 / ∏ n, colorWeight q (a n).1 else 0 := by
  simp only [← mul_assoc]
  by_cases hab : a = b
  swap
  · rw [if_neg fun h => hab h.1]
    exact sum_tripleWeight_mul_eq_zero hodd hr hq (Ne.symm hab) (loopOp_loopVec hodd hr hq b)
  subst hab
  simp only [true_and]
  calc ∑ x, tripleWeight q x * loopVec q a x * loopVec q a x
      = ∑ p : Colour r, ∑ s : Colour r, ∑ u : Colour r,
          sMat q (a 0) p * sMat q (a 1) s * sMat q (a 2) u *
            ∑ x, tripleWeight q x * loopVec q a x *
              loopOp q 0 p (loopOp q 1 s (loopOp q 2 u unitVec)) x := by
        conv_lhs => arg 2; ext x; arg 2; rw [loopVec]
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun p _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun s _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun u _ => sum_congr rfl fun x _ => by ring
    _ = ∑ p : Colour r, ∑ s : Colour r, ∑ u : Colour r,
          (sMat q (a 0) p * sMat q p (a 0)) * (sMat q (a 1) s * sMat q s (a 1)) *
            (sMat q (a 2) u * sMat q u (a 2)) *
              (loopVec q a (fun _ => zeroColour) / ∏ n, colorWeight q (a n).1) := by
        refine sum_congr rfl fun p _ => sum_congr rfl fun s _ => sum_congr rfl fun u _ => ?_
        rw [sum_loopVec_mul_loopOp hodd hr hq, sum_loopVec_mul_loopOp hodd hr hq,
          sum_loopVec_mul_loopOp hodd hr hq, sum_eq_single (fun _ => zeroColour)
            (fun x _ hx => by simp [unitVec, hx]) (fun h => absurd (mem_univ _) h)]
        have h0 : tripleWeight q (fun _ : Fin 3 => (zeroColour : Colour r)) = 1 := by
          simp [tripleWeight, triInv, colorWeight_zero,
            triangleInv, IsAdmissibleTriple, thetaCoefficient_zero]
        rw [h0, unitVec, if_pos rfl, sMat_comm p, sMat_comm s, sMat_comm u, Fin.prod_univ_three]
        ring
    _ = vertexFactor q r ^ 3 *
          (loopVec q a (fun _ => zeroColour) / ∏ n, colorWeight q (a n).1) := by
        simp only [← sum_mul, ← mul_sum, sum_sMat_mul_sMat hodd hr hq, if_true]
        ring
    _ = _ := by
        rw [loopVec_zeroColour hodd hr hq]
        split_ifs <;> ring

include hodd hr hq in
open Classical in
/-- The expansion over the admissible triples of colours. -/
theorem eq_sum_subtype_loopVec (f : (Fin 3 → Colour r) → ℂ)
    (hf : ∀ x, ¬IsAdmTriple x → f x = 0) (y : Fin 3 → Colour r) :
    f y = ∑ a : {a : Fin 3 → Colour r // IsAdmTriple a},
      (∑ x, tripleWeight q x * (f x * loopVec q a.1 x)) *
        (loopVec q a.1 y * ((∏ n, colorWeight q (a.1 n).1) / vertexFactor q r ^ 4)) := by
  by_cases hy : IsAdmTriple y
  swap
  · rw [hf y hy, sum_eq_zero fun a _ => ?_]
    rw [loopVec_apply_eq_zero _ hy]
    ring
  let c := fun a : Fin 3 → Colour r => (∏ n, colorWeight q (a n).1) / vertexFactor q r ^ 4
  let A := {a : Fin 3 → Colour r // IsAdmTriple a}
  let M : Matrix A A ℂ := fun a x => loopVec q a.1 x.1
  let N : Matrix A A ℂ := fun x a => tripleWeight q x.1 * loopVec q a.1 x.1 * c a.1
  have hsub : ∀ g : (Fin 3 → Colour r) → ℂ, (∀ x, ¬IsAdmTriple x → g x = 0) →
      ∑ x, g x = ∑ x : A, g x.1 := fun g hg => by
    rw [← sum_subtype (univ.filter IsAdmTriple) (by simp) g, sum_filter_of_ne]
    exact fun x _ hx => by_contra fun h => hx (hg x h)
  have hMN : M * N = 1 := Matrix.ext fun a b => by
    rw [Matrix.mul_apply, show ∑ x : A, M a x * N x b =
        (∑ x, tripleWeight q x * (loopVec q a.1 x * loopVec q b.1 x)) * c b.1 by
      rw [hsub _ fun x hx => by simp [loopVec_apply_eq_zero _ hx], sum_mul]
      exact sum_congr rfl fun x _ => by simp only [M, N]; ring]
    rw [sum_tripleWeight_mul_loopVec hodd hr hq, Matrix.one_apply]
    by_cases h : a = b
    · subst h
      rw [if_pos ⟨rfl, a.2⟩, if_pos rfl, div_mul_div_cancel₀]
      · exact div_self (pow_ne_zero 4 (vertexFactor_ne_zero hr hq))
      exact prod_ne_zero_iff.2 fun n _ => colorWeight_ne_zero_of_root hr hq _
    · rw [if_neg fun e => h (Subtype.ext e.1), if_neg h, zero_mul]
  have hNM := mul_eq_one_comm.1 hMN
  calc f y = ∑ x : A, f x.1 * (N * M) x ⟨y, hy⟩ := by simp [hNM, Matrix.one_apply, A]
    _ = _ := by
        simp only [Matrix.mul_apply, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [hsub _ fun x hx => by simp [loopVec_apply_eq_zero _ hx], sum_mul]
        exact sum_congr rfl fun x _ => by simp only [M, N, c]; ring

include hodd hr hq in
/-- **The eigenfunctions of inadmissible colours vanish.** -/
theorem loopVec_eq_zero {a : Fin 3 → Colour r} (ha : ¬IsAdmTriple a) : loopVec q a = 0 := by
  classical
  funext y
  rw [eq_sum_subtype_loopVec hodd hr hq _ (fun x => loopVec_apply_eq_zero a) y]
  refine sum_eq_zero fun l _ => ?_
  rw [sum_tripleWeight_mul_loopVec hodd hr hq, if_neg fun h => ha h.2]
  ring

include hodd hr hq in
/-- **The expansion in the eigenfunctions** of a function supported on admissible triples. -/
theorem eq_sum_loopVec (f : (Fin 3 → Colour r) → ℂ) (hf : ∀ x, ¬IsAdmTriple x → f x = 0)
    (y : Fin 3 → Colour r) :
    f y = ∑ a, (∑ x, tripleWeight q x * (f x * loopVec q a x)) *
      (loopVec q a y * ((∏ n, colorWeight q (a n).1) / vertexFactor q r ^ 4)) := by
  classical
  rw [eq_sum_subtype_loopVec hodd hr hq f hf y,
    ← sum_subtype (univ.filter IsAdmTriple) (by simp) fun a =>
      (∑ x, tripleWeight q x * (f x * loopVec q a x)) *
        (loopVec q a y * ((∏ n, colorWeight q (a n).1) / vertexFactor q r ^ 4))]
  refine sum_filter_of_ne fun a _ h => by_contra fun ha => h ?_
  simp [loopVec_eq_zero hodd hr hq ha]

include hodd hr hq in
/-- A joint eigenfunction with the eigenvalues of `i` is a multiple of `loopVec i`. -/
theorem eq_smul_loopVec (i : Fin 3 → Colour r) (f : (Fin 3 → Colour r) → ℂ)
    (hf : ∀ x, ¬IsAdmTriple x → f x = 0)
    (he : ∀ j t, loopOp q j t f = (sMat q (i j) t / colorWeight q (i j).1) • f) :
    f = (f (fun _ => zeroColour) / vertexFactor q r) • loopVec q i := by
  have hexp : ∀ y, f y = (∑ x, tripleWeight q x * (f x * loopVec q i x)) *
      (loopVec q i y * ((∏ n, colorWeight q (i n).1) / vertexFactor q r ^ 4)) := fun y => by
    conv_lhs => rw [eq_sum_loopVec hodd hr hq f hf y]
    refine sum_eq_single i (fun l _ hl => ?_) (fun h => absurd (mem_univ i) h)
    rw [show ∑ x, tripleWeight q x * (f x * loopVec q l x) = 0 from
      (sum_congr rfl fun x _ => by ring).trans
        (sum_tripleWeight_mul_eq_zero hodd hr hq hl.symm he)]
    ring
  funext y
  rw [Pi.smul_apply, smul_eq_mul, hexp fun _ => zeroColour, hexp y]
  by_cases ha : IsAdmTriple i
  · rw [loopVec_zeroColour hodd hr hq, if_pos ha]
    have := vertexFactor_ne_zero hr hq
    field_simp
  · simp [loopVec_eq_zero hodd hr hq ha]

/-- A loop does not see the names of the punctures. -/
theorem loopOp_comp_perm (π : Equiv.Perm (Fin 3)) (j : Fin 3) (p : Colour r)
    (f : (Fin 3 → Colour r) → ℂ) (x : Fin 3 → Colour r) :
    loopOp q j p (fun y => f (y ∘ π)) x = loopOp q (π.symm j) p f (x ∘ π) := by
  obtain ⟨k, rfl⟩ := π.surjective j
  rw [Equiv.symm_apply_apply]
  have hup : ∀ (g : Fin 3 → Colour r) a v,
      Function.update g (π a) v ∘ π = Function.update (g ∘ π) a v := fun g a v => by
    rw [Function.update_comp_eq_of_injective _ π.injective]
  have hπ : (π (k + 1) = π k + 1 ∧ π (k + 2) = π k + 2) ∨
      (π (k + 1) = π k + 2 ∧ π (k + 2) = π k + 1) := by
    clear hup
    revert k π
    decide
  rcases hπ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [loopOp, Function.comp_apply, ← h1, ← h2, hup]
  · simp only [loopOp, Function.comp_apply, ← h1, ← h2, hup]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    rw [tetrahedronTerm_swap01 (x (π k)).1 (x (π (k + 2))).1,
      show triangleInv r q (x (π k)).1 c.1 b.1 = triangleInv r q (x (π k)).1 b.1 c.1 by
        rw [triangleInv_rotate (x (π k)).1, triangleInv_swap c.1, triangleInv_rotate b.1,
          triangleInv_rotate c.1],
      Function.update_comm (show k + 1 ≠ k + 2 by simp)]
    ring

include hodd hr hq in
/-- **The eigenfunctions are symmetric in the three punctures.** -/
theorem loopVec_comp_perm (π : Equiv.Perm (Fin 3)) (i x : Fin 3 → Colour r) :
    loopVec q (i ∘ π) (x ∘ π) = loopVec q i x := by
  have hadm : ∀ y : Fin 3 → Colour r, IsAdmTriple (y ∘ π) ↔ IsAdmTriple y := by
    intro y
    have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
    have h02 : π 0 ≠ π 2 := π.injective.ne (by decide)
    have h12 : π 1 ≠ π 2 := π.injective.ne (by decide)
    simp only [IsAdmTriple, Function.comp_apply]
    revert h01 h02 h12
    generalize π 0 = a
    generalize π 1 = b
    generalize π 2 = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [IsAdmissibleTriple, Nat.even_iff] <;> omega
  set g : (Fin 3 → Colour r) → ℂ := fun y => loopVec q (i ∘ π) (y ∘ π)
  have hg := eq_smul_loopVec hodd hr hq i g
    (fun y hy => loopVec_apply_eq_zero _ fun h => hy ((hadm y).1 h))
    fun j t => funext fun y => by
      show loopOp q j t (fun y => loopVec q (i ∘ π) (y ∘ π)) y = _
      rw [loopOp_comp_perm, loopOp_loopVec hodd hr hq]
      simp [g]
  have := congrFun hg x
  simp only [g, Pi.smul_apply, smul_eq_mul] at this
  rw [this, show ((fun _ : Fin 3 => (zeroColour : Colour r)) ∘ π) = fun _ => zeroColour from rfl]
  by_cases h : IsAdmTriple i
  · rw [loopVec_zeroColour hodd hr hq, if_pos ((hadm i).2 h),
      div_self (vertexFactor_ne_zero hr hq), one_mul]
  · simp [loopVec_eq_zero hodd hr hq h]

end TuraevViro.ShadowLink

end

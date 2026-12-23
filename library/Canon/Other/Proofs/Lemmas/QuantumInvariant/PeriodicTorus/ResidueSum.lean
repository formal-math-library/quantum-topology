import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.TracelessForm
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fintype

/-!
# Sums over residues of integer vectors of given sum

A function on integer vectors of sum `j` that is invariant under `p` times the vectors of sum zero
is summed over the residues through the first coordinates; translations and permutations of the
coordinates permute these residues. Sums of periodic functions over boxes of different sides are
compared.

## Main results

* `Canon.sum_vectorOfSum_add`, `Canon.sum_vectorOfSum_comp_perm`
* `Canon.sum_box_mul`
-/

namespace Canon

variable {m n : ℕ}

/-- A box of side `k M` is cut into boxes of side `M`. -/
theorem sum_box_split {A : Type*} [AddCommMonoid A] (k M : ℕ) (g : (Fin n → ℤ) → A) :
    ∑ l : Fin n → Fin (k * M), g (fun i => (l i : ℤ)) =
      ∑ a : Fin n → Fin k, ∑ b : Fin n → Fin M,
        g ((fun i => (b i : ℤ)) + (M : ℤ) • fun i => (a i : ℤ)) := by
  rw [← Equiv.sum_comp ((Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin k)
    (fun _ => Fin M)).symm.trans (Equiv.arrowCongr (Equiv.refl _) finProdFinEquiv))
    (fun l : Fin n → Fin (k * M) => g fun i => (l i : ℤ)), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg g
    (funext fun i => by simp [finProdFinEquiv, Pi.add_apply])

/-- A box of side `k M` is `k ^ n` boxes of side `M`. -/
theorem sum_box_mul {R : Type*} [CommRing R] {k M : ℕ} {g : (Fin n → ℤ) → R}
    (hg : ∀ a b : Fin n → ℤ, g (a + (M : ℤ) • b) = g a) :
    ∑ l : Fin n → Fin (k * M), g (fun i => (l i : ℤ)) =
      (k : R) ^ n * ∑ l : Fin n → Fin M, g fun i => (l i : ℤ) := by
  rw [sum_box_split]
  simp only [hg]
  simp

/-- A translation permutes the terms of a sum of a periodic function over a box. -/
theorem sum_box_translate {A : Type*} [AddCommMonoid A] {M : ℕ} (hM : 0 < M)
    {g : (Fin n → ℤ) → A} (hg : ∀ a b : Fin n → ℤ, g (a + (M : ℤ) • b) = g a) (v : Fin n → ℤ) :
    ∑ l : Fin n → Fin M, g ((fun i => (l i : ℤ)) + v) =
      ∑ l : Fin n → Fin M, g fun i => (l i : ℤ) := by
  have : NeZero M := ⟨hM.ne'⟩
  refine Fintype.sum_equiv (Equiv.piCongrRight fun i => Equiv.addRight
    (⟨(v i % M).toNat, by
      have h1 := Int.emod_nonneg (v i) (Int.natCast_ne_zero.2 hM.ne')
      have h2 := Int.emod_lt_of_pos (v i) (Int.natCast_pos.2 hM)
      omega⟩ : Fin M)) _ _ fun l => ?_
  rw [← hg (fun i => ((Equiv.piCongrRight fun i => Equiv.addRight
    (⟨(v i % M).toNat, _⟩ : Fin M)) l i : ℤ)) fun i => ((l i : ℤ) + v i) / M]
  congr 1
  funext i
  simp only [Equiv.piCongrRight_apply, Pi.map_apply, Equiv.coe_addRight, Fin.val_add,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.natCast_mod, Nat.cast_add,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 hM.ne')), Int.add_emod_emod]
  exact (Int.emod_add_mul_ediv _ _).symm

/-- The first coordinates of an integer vector modulo `p`. -/
def residueCoords {p : ℕ} (hp : 0 < p) (v : Fin (m + 1) → ℤ) : Fin m → Fin p :=
  fun i => ⟨(v i.castSucc % p).toNat, by
    have h1 := Int.emod_nonneg (v i.castSucc) (Int.natCast_ne_zero.2 hp.ne')
    have h2 := Int.emod_lt_of_pos (v i.castSucc) (Int.natCast_pos.2 hp)
    omega⟩

/-- A vector of sum `j` differs from that of its residues by `p` times a vector of sum zero. -/
theorem exists_eq_vectorOfSum_residueCoords {p : ℕ} (hp : 0 < p) (v : Fin (m + 1) → ℤ) :
    ∃ b : Fin (m + 1) → ℤ, ∑ i, b i = 0 ∧
      v = vectorOfSum (∑ i, v i) (fun i => (residueCoords hp v i : ℤ)) + (p : ℤ) • b := by
  refine ⟨vectorOfSum 0 fun i => v i.castSucc / p, sum_vectorOfSum _ _, funext fun i => ?_⟩
  have h : ∀ k : Fin m, (residueCoords hp v k : ℤ) + (p : ℤ) * (v k.castSucc / p) =
      v k.castSucc := fun k => by
    simp only [residueCoords,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 hp.ne'))]
    exact Int.emod_add_mul_ediv _ _
  induction i using Fin.lastCases with
  | cast k =>
    simp only [vectorOfSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc, h]
  | last =>
    simp only [vectorOfSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_last, zero_sub,
      mul_neg, Finset.mul_sum, Fin.sum_univ_castSucc]
    rw [← Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => h k, Finset.sum_add_distrib]
    ring

theorem residueCoords_eq_self {p : ℕ} (hp : 0 < p) {v : Fin (m + 1) → ℤ} {j : ℤ}
    {x : Fin m → Fin p} {b : Fin (m + 1) → ℤ}
    (h : v = vectorOfSum j (fun i => (x i : ℤ)) + (p : ℤ) • b) : residueCoords hp v = x := by
  funext i
  apply Fin.ext
  have := (x i).isLt
  simp only [residueCoords, h, vectorOfSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Fin.snoc_castSucc, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.2 this), Int.toNat_natCast]

/-- A bijection of vectors of sum `j` with those of sum `j'` respecting the congruences modulo
`p` permutes the residues. -/
theorem sum_vectorOfSum_map {p : ℕ} (hp : 0 < p) {j j' : ℤ}
    (ψ φ : (Fin (m + 1) → ℤ) → Fin (m + 1) → ℤ)
    (hψ : ∀ v, ∑ i, v i = j → ∑ i, ψ v i = j') (hφ : ∀ v, ∑ i, v i = j' → ∑ i, φ v i = j)
    (hψφ : ∀ v, ψ (φ v) = v) (hφψ : ∀ v, φ (ψ v) = v)
    (hψp : ∀ v b, ∑ i, b i = 0 → ∃ b', ∑ i, b' i = 0 ∧ ψ (v + (p : ℤ) • b) = ψ v + (p : ℤ) • b')
    (hφp : ∀ v b, ∑ i, b i = 0 → ∃ b', ∑ i, b' i = 0 ∧ φ (v + (p : ℤ) • b) = φ v + (p : ℤ) • b')
    {A : Type*} [AddCommMonoid A] {f : (Fin (m + 1) → ℤ) → A}
    (hf : ∀ v b, ∑ i, b i = 0 → f (v + (p : ℤ) • b) = f v) :
    ∑ x : Fin m → Fin p, f (ψ (vectorOfSum j fun i => (x i : ℤ))) =
      ∑ x : Fin m → Fin p, f (vectorOfSum j' fun i => (x i : ℤ)) := by
  have key : ∀ {j j' : ℤ} (ψ φ : (Fin (m + 1) → ℤ) → Fin (m + 1) → ℤ),
      (∀ v, ∑ i, v i = j → ∑ i, ψ v i = j') → (∀ v, φ (ψ v) = v) →
      (∀ v b, ∑ i, b i = 0 → ∃ b', ∑ i, b' i = 0 ∧ φ (v + (p : ℤ) • b) = φ v + (p : ℤ) • b') →
      ∀ x : Fin m → Fin p, residueCoords hp (φ (vectorOfSum j' fun i =>
        (residueCoords hp (ψ (vectorOfSum j fun i => (x i : ℤ))) i : ℤ))) = x := by
    intro j j' ψ φ hψ hφψ hφp x
    obtain ⟨b, hb, e⟩ := exists_eq_vectorOfSum_residueCoords hp
      (ψ (vectorOfSum j fun i => (x i : ℤ)))
    rw [hψ _ (sum_vectorOfSum _ _)] at e
    obtain ⟨b', -, e'⟩ := hφp (ψ (vectorOfSum j fun i => (x i : ℤ))) (-b) (by simp [hb])
    rw [show ψ (vectorOfSum j fun i => (x i : ℤ)) + (p : ℤ) • (-b) = vectorOfSum j'
      (fun i => (residueCoords hp (ψ (vectorOfSum j fun i => (x i : ℤ))) i : ℤ)) by
        conv_lhs => rw [e]
        simp, hφψ] at e'
    exact residueCoords_eq_self hp e'
  refine Finset.sum_bij'
    (fun x _ => residueCoords hp (ψ (vectorOfSum j fun i => (x i : ℤ))))
    (fun x _ => residueCoords hp (φ (vectorOfSum j' fun i => (x i : ℤ))))
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun x _ => key ψ φ hψ hφψ hφp x) (fun x _ => key φ ψ hφ hψφ hψp x) fun x _ => ?_
  obtain ⟨b, hb, e⟩ := exists_eq_vectorOfSum_residueCoords hp
    (ψ (vectorOfSum j fun i => (x i : ℤ)))
  rw [hψ _ (sum_vectorOfSum _ _)] at e
  conv_lhs => rw [e]
  exact hf _ b hb

/-- A translation moves the residues of sum `j` to those of sum `j + ∑ β`. -/
theorem sum_vectorOfSum_add {p : ℕ} (hp : 0 < p) (j : ℤ) (β : Fin (m + 1) → ℤ)
    {A : Type*} [AddCommMonoid A] {f : (Fin (m + 1) → ℤ) → A}
    (hf : ∀ v b, ∑ i, b i = 0 → f (v + (p : ℤ) • b) = f v) :
    ∑ x : Fin m → Fin p, f (vectorOfSum j (fun i => (x i : ℤ)) + β) =
      ∑ x : Fin m → Fin p, f (vectorOfSum (j + ∑ i, β i) fun i => (x i : ℤ)) :=
  sum_vectorOfSum_map hp (j := j) (j' := j + ∑ i, β i) (fun v => v + β) (fun v => v - β)
    (fun v hv => by simp [Finset.sum_add_distrib, hv])
    (fun v hv => by simp [Finset.sum_sub_distrib, hv])
    (fun v => sub_add_cancel v β) (fun v => add_sub_cancel_right v β)
    (fun v b hb => ⟨b, hb, add_right_comm v _ β⟩)
    (fun v b hb => ⟨b, hb, (sub_add_eq_add_sub v β _).symm⟩) hf

/-- A permutation of the coordinates permutes the residues. -/
theorem sum_vectorOfSum_comp_perm {p : ℕ} (hp : 0 < p) (j : ℤ)
    (π : Equiv.Perm (Fin (m + 1))) {A : Type*} [AddCommMonoid A] {f : (Fin (m + 1) → ℤ) → A}
    (hf : ∀ v b, ∑ i, b i = 0 → f (v + (p : ℤ) • b) = f v) :
    ∑ x : Fin m → Fin p, f (vectorOfSum j (fun i => (x i : ℤ)) ∘ π) =
      ∑ x : Fin m → Fin p, f (vectorOfSum j fun i => (x i : ℤ)) :=
  sum_vectorOfSum_map hp (fun v => v ∘ π) (fun v => v ∘ π.symm)
    (fun v hv => (Equiv.sum_comp π v).trans hv) (fun v hv => (Equiv.sum_comp π.symm v).trans hv)
    (fun v => by funext i; simp) (fun v => by funext i; simp)
    (fun v b hb => ⟨b ∘ π, (Equiv.sum_comp π b).trans hb, rfl⟩)
    (fun v b hb => ⟨b ∘ π.symm, (Equiv.sum_comp π.symm b).trans hb, rfl⟩) hf

end Canon

import Canon.Other.Proofs.Lemmas.QuantumGroup.QuasiRMatrix
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Root vectors on finite-dimensional spaces

A root vector has non-zero weight, so in every representation on a finite-dimensional space it is
nilpotent, of order at most one more than the dimension of the endomorphism algebra. It kills the
vectors killed by all the generators of its half.

## Main statements

* `Canon.QuantumGroup.isRootNilpotent_of_finiteDimensional`: the bound on nilpotency.
* `Canon.QuantumGroup.rootVectorE_apply_of_singular`, `rootVectorF_apply_of_singular`.
-/

noncomputable section

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

variable {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M]

/-- An operator that an invertible operator conjugates to a multiple of itself by a scalar without
finite order is nilpotent on a finite-dimensional space. -/
theorem pow_eq_zero_of_conj [FiniteDimensional k M] {x g g' : Module.End k M} {t : k}
    (hg' : g * g' = 1) (h : g * x = t • (x * g))
    (ht : Function.Injective fun n : ℕ => t ^ n) {N : ℕ}
    (hN : Module.finrank k (Module.End k M) < N) : x ^ N = 0 := by
  have hpow : ∀ n : ℕ, g * x ^ n * g' = t ^ n • x ^ n := fun n => by
    have e : g * x ^ n = t ^ n • (x ^ n * g) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
          ← pow_succ, ← mul_assoc]
    rw [e, smul_mul_assoc, mul_assoc, hg', mul_one]
  by_contra hne
  have hn : ∀ n : Fin (N + 1), x ^ (n : ℕ) ≠ 0 := fun n h0 =>
    hne (pow_eq_zero_of_le (Nat.lt_succ_iff.1 n.isLt) h0)
  have hli := Module.End.eigenvectors_linearIndependent'
    (LinearMap.mulLeftRight k (g, g') : Module.End k (Module.End k M))
    (fun n : Fin (N + 1) => t ^ (n : ℕ)) (fun a b hab => Fin.ext (ht hab))
    (fun n => x ^ (n : ℕ))
    (fun n => ⟨Module.End.mem_eigenspace_iff.2 (by simpa using hpow n), hn n⟩)
  have := hli.fintype_card_le_finrank
  simp at this
  omega

variable {I : Type*} {D : CartanDatum I} {q : kˣ} {w : List I}
  {π π' : QuantumGroup D.rootLattice q →ₐ[k] Module.End k M}

/-- Root vectors act nilpotently on a finite-dimensional space. -/
theorem isRootNilpotent_of_finiteDimensional [FiniteDimensional k M]
    (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hD : D.IsFiniteType) (hw : D.IsReducedWord w) {N : ℕ}
    (hN : Module.finrank k (Module.End k M) < N) : IsRootNilpotent π π' N w := by
  obtain ⟨B⟩ := nonempty_wordBasis (k := k) (q := q) hq hD hw
  choose d _ hF using exists_rootVectorF_eq_smul_flipHom (q := q) hq hD hw
  intro r
  set β := D.wordRoot w r
  have hβ : D.form β β ≠ 0 := (hD.2 β (D.wordRoot_ne_zero w r)).ne'
  have hinj : Function.Injective fun n : ℕ => (((q ^ D.form β β : kˣ) : k)) ^ n := by
    intro a b hab
    replace hab : ((q ^ D.form β β) ^ a : kˣ) = (q ^ D.form β β) ^ b :=
        Units.ext (by simpa using hab)
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at hab
    have hz : ∀ z : ℤ, q ^ z = 1 → z = 0 := fun z hz => by
      by_contra h0
      rcases Int.natAbs_eq z with h | h <;>
        refine hq z.natAbs (Int.natAbs_pos.2 h0) ?_ <;> rw [h] at hz <;> simpa using hz
    have := hz (D.form β β * a - D.form β β * b) (by
      rw [zpow_sub, hab, mul_inv_cancel])
    rw [← mul_sub, mul_eq_zero, sub_eq_zero] at this
    exact_mod_cast this.resolve_left hβ
  have hconj : (K β : QuantumGroup D.rootLattice q) * rootVectorE D.rootLattice q w r =
      ((q ^ D.form β β : kˣ) : k) • (rootVectorE D.rootLattice q w r * K β) := by
    rw [← B.posHom_vec, K_mul_posHom, Pos.twist_of_mem (B.mem_degree r), map_smul, smul_mul_assoc]
  have hinv : ∀ (ρ : QuantumGroup D.rootLattice q →ₐ[k] Module.End k M) (γ : I →₀ ℤ),
      ρ (K (-γ)) * ρ (K γ) = 1 ∧ ρ (K γ) * ρ (K (-γ)) = 1 := fun ρ γ => by
    simp [← map_mul, K_mul_K]
  constructor
  · rw [map_pow]
    exact pow_eq_zero_of_conj (hinv π β).2
      (by rw [← map_mul, hconj, map_smul, map_mul]) hinj hN
  · rw [hF, smul_pow, map_smul, map_pow]
    refine smul_eq_zero_of_right _ ?_
    refine pow_eq_zero_of_conj (g := π' (K (-β))) (g' := π' (K β)) (hinv π' β).1
      ?_ hinj hN
    rw [← map_mul, ← flipHom_K, ← map_mul (flipHom D.rootLattice q), hconj, map_smul, map_smul,
      map_mul, map_mul]

/-- An element of the half of non-zero degree kills a vector that all generators kill. -/
private theorem posHom_apply_eq_zero (ρ : QuantumGroup D.rootLattice q →ₐ[k] Module.End k M)
    {β : I →₀ ℤ} (hβ : β ≠ 0) {x : Pos D q} (hx : x ∈ Pos.degreePart D q β) {v : M}
    (hv : ∀ i, ρ (E i) v = 0) : ρ (posHom D q x) v = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    have hne : u ≠ [] := fun h => hβ (by rw [← hu, h, Pos.wordDegree_nil])
    clear hu
    induction u with
    | nil => exact absurd rfl hne
    | cons i u ih =>
      rcases eq_or_ne u [] with rfl | h
      · simpa using hv i
      · rw [List.map_cons, List.prod_cons, map_mul, map_mul, Module.End.mul_apply, ih h, map_zero]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

/-- The root vectors in the `E i` kill a vector killed by every `E i`. -/
theorem rootVectorE_apply_of_singular (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hD : D.IsFiniteType)
    (hw : D.IsReducedWord w) {v : M} (hv : ∀ i, π (E i) v = 0) (r : Fin w.length) :
    π (rootVectorE D.rootLattice q w r) v = 0 := by
  obtain ⟨B⟩ := nonempty_wordBasis (k := k) (q := q) hq hD hw
  rw [← B.posHom_vec]
  exact posHom_apply_eq_zero π (D.wordRoot_ne_zero w r) (B.mem_degree r) hv

/-- The root vectors in the `F i` kill a vector killed by every `F i`. -/
theorem rootVectorF_apply_of_singular (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hD : D.IsFiniteType)
    (hw : D.IsReducedWord w) {v : M} (hv : ∀ i, π' (F i) v = 0) (r : Fin w.length) :
    π' (rootVectorF D.rootLattice q w r) v = 0 := by
  obtain ⟨B⟩ := nonempty_wordBasis (k := k) (q := q) hq hD hw
  obtain ⟨d, -, hF⟩ := exists_rootVectorF_eq_smul_flipHom (q := q) hq hD hw r
  rw [hF, map_smul, LinearMap.smul_apply, ← B.posHom_vec, ← AlgHom.comp_apply π',
    posHom_apply_eq_zero (π'.comp (flipHom D.rootLattice q)) (D.wordRoot_ne_zero w r)
      (B.mem_degree r) (by simpa using hv), smul_zero]

end Canon.QuantumGroup

end

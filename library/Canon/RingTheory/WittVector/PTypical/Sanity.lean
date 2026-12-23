import Canon.RingTheory.WittVector.PTypical
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.TensorProduct.Maps

open MvPolynomial
open scoped TensorProduct

/-- The prime field `𝔽_p = ℤ/pℤ` is a perfect ring of characteristic `p` (Mathlib's
`PerfectRing`, which requires bijectivity of `x ↦ x^p`).

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Appendix A, Definition A.31.
Catalogue: nt-def-perfect-ring-2. -/
theorem ZMod.perfectRing_self (p : ℕ) [Fact p.Prime] : PerfectRing (ZMod p) p :=
  inferInstance

namespace TruncatedWittVector

variable (p : ℕ) [hp : Fact p.Prime] {n : ℕ} {R : Type*} [CommRing R]

/-- Agreement: the truncated ghost map of the truncation of a Witt vector `x` has the ghost
components of `x` in degrees `< n` (Mathlib's `WittVector.ghostComponent`).

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Appendix A, p. 177-178, prose.
Catalogue: nt-def-ghost-map. -/
theorem ghostMap_truncate (x : WittVector p R) (i : Fin n) :
    ghostMap p (WittVector.truncate n x) i = WittVector.ghostComponent (i : ℕ) x := by
  simp only [ghostMap, WittVector.ghostComponent_apply, aeval_wittPolynomial]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < n := by simp at hj; omega
  have h := coeff_out (WittVector.truncate n x) ⟨j, hj'⟩
  simp only [WittVector.coeff_truncate] at h
  rw [h]

/-- Low degree: on `W_2(A)` the second ghost component is `w_1 = a_0^p + p a_1`.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Appendix A, p. 177-178, prose.
Catalogue: nt-def-ghost-map. -/
theorem ghostMap_two_one (x : TruncatedWittVector p 2 R) :
    ghostMap p x 1 = x.coeff 0 ^ p + p * x.coeff 1 := by
  have h0 := coeff_out x 0
  have h1 := coeff_out x 1
  simp only [Fin.val_zero, Fin.val_one] at h0 h1
  simp [ghostMap, WittVector.ghostComponent_apply, wittPolynomial_one, h0, h1, add_comm]

/-- Agreement: the truncated shift `W_n(A) → W_{n+1}(A)` is induced by Mathlib's Verschiebung
`V : W(A) → W(A)` on truncations.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Appendix A, p. 179-180, prose,
(1) The shift map V.
Catalogue: nt-def-verschiebung. -/
theorem verschiebung_truncate (x : WittVector p R) :
    verschiebung p (WittVector.truncate n x) =
      WittVector.truncate (n + 1) (WittVector.verschiebung x) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [verschiebung, coeff_mk, WittVector.coeff_truncate, WittVector.verschiebung_coeff_zero]
  · simp [verschiebung, coeff_mk, WittVector.coeff_truncate]

/-- Compatibility with the inverse system: the shift commutes with the truncations
`W_{n+1}(A) → W_n(A)`, so it is a map of inverse systems `(W_n)_n → (W_{n+1})_n`.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Appendix A, p. 179-180, prose,
(1) The shift map V.
Catalogue: nt-def-verschiebung. -/
theorem truncate_verschiebung (x : TruncatedWittVector p (n + 1) R) :
    truncate (Nat.le_succ (n + 1)) (verschiebung p x) =
      verschiebung p (truncate (Nat.le_succ n) x) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have h0 : Fin.castLE (Nat.le_succ (n + 1)) (0 : Fin (n + 1)) = 0 := Fin.ext (by simp)
    simp [verschiebung, coeff_truncate, coeff_mk, h0]
  · have hs : Fin.castLE (Nat.le_succ (n + 1)) j.succ = (Fin.castLE (Nat.le_succ n) j).succ :=
      Fin.ext (by simp)
    simp [verschiebung, coeff_truncate, coeff_mk, hs]

/-- Low degree: the comultiplication of `W_n` (`n ≥ 1`) sends `X_0` to `X_0 ⊗ 1 + 1 ⊗ X_0`, so the
first coordinate of `W_n` is the additive group `𝔾_a`.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Appendix A, Remark A.29.
Catalogue: nt-con-witt-vector-group-scheme. -/
theorem groupSchemeComul_X_zero (n : ℕ) :
    groupSchemeComul p (n + 1) (X 0) = X 0 ⊗ₜ 1 + 1 ⊗ₜ X 0 := by
  simp [groupSchemeComul, WittVector.wittAdd_zero]

/-- Agreement: evaluating the comultiplication at a pair of `A`-points `a, b ∈ W_n(A)` gives the
coordinates of the Witt vector sum `a + b` (Mathlib's addition on `TruncatedWittVector`): the
comultiplication represents the addition of `W_n`.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Appendix A, Remark A.29.
Catalogue: nt-con-witt-vector-group-scheme. -/
theorem groupSchemeComul_eval (a b : TruncatedWittVector p n R) (i : Fin n) :
    Algebra.TensorProduct.lift (aeval fun k => a.coeff k) (aeval fun k => b.coeff k)
      (fun _ _ => Commute.all _ _) (groupSchemeComul p n (X i)) = (a + b).coeff i := by
  rw [groupSchemeComul, aeval_X, ← AlgHom.comp_apply, comp_aeval,
    show a + b = WittVector.truncateFun n (a.out + b.out) from rfl, WittVector.coeff_truncateFun,
    WittVector.add_coeff, WittVector.peval, aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
  refine eval₂Hom_congr' rfl (fun jk hjk _ => ?_) rfl
  have hv := WittVector.wittAdd_vars p i hjk
  simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hv
  have hk : jk.2 < n := by omega
  obtain ⟨j, k⟩ := jk
  fin_cases j
  · simp [hk, (coeff_out a ⟨k, hk⟩).symm]
  · simp [hk, (coeff_out b ⟨k, hk⟩).symm]

/-- Agreement: evaluating the antipode at an `A`-point `a ∈ W_n(A)` gives the coordinates of
`-a`: the antipode represents the negation of `W_n`.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Appendix A, Remark A.29.
Catalogue: nt-con-witt-vector-group-scheme. -/
theorem groupSchemeAntipode_eval (a : TruncatedWittVector p n R) (i : Fin n) :
    aeval (fun k => a.coeff k) (groupSchemeAntipode p n (X i)) = (-a).coeff i := by
  rw [groupSchemeAntipode, aeval_X, ← AlgHom.comp_apply, comp_aeval,
    show -a = WittVector.truncateFun n (-a.out) from rfl, WittVector.coeff_truncateFun,
    WittVector.neg_coeff, WittVector.peval, aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
  refine eval₂Hom_congr' rfl (fun jk hjk _ => ?_) rfl
  have hv := WittVector.wittNeg_vars p i hjk
  simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hv
  have hk : jk.2 < n := by omega
  obtain ⟨j, k⟩ := jk
  fin_cases j
  simp [hk, (coeff_out a ⟨k, hk⟩).symm]

end TruncatedWittVector

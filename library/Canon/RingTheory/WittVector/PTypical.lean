import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.RingTheory.WittVector.Verschiebung

open MvPolynomial
open scoped TensorProduct

namespace TruncatedWittVector

variable (p : ℕ) [hp : Fact p.Prime] {n : ℕ} {R : Type*} [CommRing R]

/-- The ghost map on truncated Witt vectors, `ρ : W_n(A) → A^n`,
`(a_0, …, a_{n-1}) ↦ (w_0, …, w_{n-1})` with `w_i = a_0^{p^i} + p a_1^{p^{i-1}} + ⋯ + p^i a_i`
the `i`-th Witt polynomial evaluated at `a` (the coordinates beyond `n` do not occur, since
`i < n`).

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Appendix A, p. 177-178, prose.
Catalogue: nt-def-ghost-map. -/
noncomputable def ghostMap (x : TruncatedWittVector p n R) : Fin n → R :=
  fun i => WittVector.ghostComponent (i : ℕ) x.out

/-- The shift map `V : W_n(A) → W_{n+1}(A)`, `(a_0, …, a_{n-1}) ↦ (0, a_0, …, a_{n-1})`, induced
by the Verschiebung of `W(A)` by passage to the quotient.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Appendix A, p. 179-180, prose,
(1) The shift map V.
Catalogue: nt-def-verschiebung. -/
def verschiebung (x : TruncatedWittVector p n R) : TruncatedWittVector p (n + 1) R :=
  TruncatedWittVector.mk p (Fin.cons (0 : R) fun i => x.coeff i)

omit hp in
/-- The first coordinate of `V(a)` is `0`.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Appendix A, p. 179-180, prose,
(1) The shift map V.
Catalogue: nt-def-verschiebung. -/
@[simp]
theorem coeff_verschiebung_zero (x : TruncatedWittVector p n R) :
    (verschiebung p x).coeff 0 = 0 :=
  rfl

omit hp in
/-- The `(i+1)`-st coordinate of `V(a)` is `a_i`.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Appendix A, p. 179-180, prose,
(1) The shift map V.
Catalogue: nt-def-verschiebung. -/
@[simp]
theorem coeff_verschiebung_succ (x : TruncatedWittVector p n R) (i : Fin n) :
    (verschiebung p x).coeff i.succ = x.coeff i :=
  rfl

/-- The comultiplication `m* : B → B ⊗_ℤ B` of the affine group scheme `W_n = Spec B`,
`B = ℤ[X_0, …, X_{n-1}]`: `m*(X_i) = S_i(X_0 ⊗ 1, …, X_i ⊗ 1; 1 ⊗ X_0, …, 1 ⊗ X_i)` with `S_i`
the Witt addition polynomial (variables `X_k` with `k ≥ n` do not occur in `S_i`, `i < n`;
they are sent to `0`). It encodes the addition of `W_n(A) = Hom(B, A)`.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Appendix A, Remark A.29.
Catalogue: nt-con-witt-vector-group-scheme. -/
noncomputable def groupSchemeComul (n : ℕ) :
    MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ ⊗[ℤ] MvPolynomial (Fin n) ℤ :=
  aeval fun i => aeval (fun jk : Fin 2 × ℕ =>
      if h : jk.2 < n then ![X ⟨jk.2, h⟩ ⊗ₜ 1, 1 ⊗ₜ X ⟨jk.2, h⟩] jk.1 else 0)
    (WittVector.wittAdd p i)

/-- The counit `e* : B → ℤ` of the affine group scheme `W_n = Spec B`,
`B = ℤ[X_0, …, X_{n-1}]`, `X_i ↦ 0`: the zero Witt vector `(0, …, 0)` is the neutral element.
The Source line cites the group scheme `W_n` as a whole; this map is derived from the
requirement that `(0, …, 0)` be neutral, not quoted as a formula.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Appendix A, Remark A.29.
Catalogue: nt-con-witt-vector-group-scheme. -/
noncomputable def groupSchemeCounit (n : ℕ) : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℤ :=
  aeval fun _ => 0

/-- The antipode `i* : B → B` of the affine group scheme `W_n = Spec B`,
`B = ℤ[X_0, …, X_{n-1}]`, `X_i ↦ N_i(X_0, …, X_i)` with `N_i` the Witt negation polynomial: it
encodes `a ↦ -a` on `W_n(A)`.
The Source line cites the group scheme `W_n` as a whole; this map is derived from the
requirement that it encode negation, not quoted as a formula.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Appendix A, Remark A.29.
Catalogue: nt-con-witt-vector-group-scheme. -/
noncomputable def groupSchemeAntipode (n : ℕ) :
    MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ :=
  aeval fun i => aeval (fun jk : Fin 1 × ℕ => if h : jk.2 < n then X ⟨jk.2, h⟩ else 0)
    (WittVector.wittNeg p i)

end TruncatedWittVector

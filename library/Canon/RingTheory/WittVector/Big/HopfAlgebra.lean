import Canon.RingTheory.WittVector.Big.Lambda

noncomputable section

open PowerSeries

namespace PowerSeries

variable {A : Type*} [CommRing A]

/-- Hazewinkel's Verschiebung `v'_n : Λ(A) → Λ(A)`, `f(t) ↦ f(t^n)`: the coefficient of `t^m` is
that of `t^{m/n}` in `f` when `n ∣ m`, and `0` otherwise.
See more: Hazewinkel, Formal Groups and Applications, (17.3.4)-(17.3.8).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.2.11.
Catalogue: ht-def-verschiebung-operator. -/
def lambdaVerschiebung (n : ℕ+) (f : Lambda A) : Lambda A :=
  lambdaMk fun m ↦ if (n : ℕ) ∣ m then coeff (m / n) ((f : A⟦X⟧ˣ) : A⟦X⟧) else 0

/-- Hazewinkel's homothety `(c)^Λ : Λ(A) → Λ(A)`, `f(t) ↦ f(ct)` (Mathlib's `rescale c`), so
`1 + a_1 t + a_2 t^2 + ⋯ ↦ 1 + a_1 c t + a_2 c^2 t^2 + ⋯`.
See more: Hazewinkel, Formal Groups and Applications, (17.3.4)-(17.3.8).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.2.11.
Catalogue: ht-def-verschiebung-operator. -/
def lambdaHomothety (c : A) (f : Lambda A) : Lambda A :=
  lambdaMk fun m ↦ coeff m (rescale c ((f : A⟦X⟧ˣ) : A⟦X⟧))

end PowerSeries

namespace BigWittVector

variable {A : Type*} [CommRing A]

/-- The coordinates of `E_A⁻¹ f`, the unique `a_n` with `f(t) = ∏_{n ≥ 1} (1 - a_n t^n)`, by the
recursion `a_n = [t^n] ∏_{k < n} (1 - a_k t^k) - [t^n] f`; the value at `0` is `0`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.2.3.
Catalogue: ht-def-witt-component. -/
def exponentialInvCoeff (f : Lambda A) (n : ℕ) : A :=
  PowerSeries.coeff n (∏ k : Fin n, (1 - C (exponentialInvCoeff f k) * X ^ (k : ℕ))) -
    PowerSeries.coeff n ((f : A⟦X⟧ˣ) : A⟦X⟧)
termination_by n
decreasing_by all_goals exact Fin.isLt _

/-- The inverse `E_A⁻¹ : Λ(A) → W(A)` of the exponential `E_A(a) = ∏ (1 - a_i t^i)`: the Witt
vector of the factorisation `f(t) = ∏_{n ≥ 1} (1 - a_n t^n)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.2.3.
Catalogue: ht-def-witt-component. -/
def exponentialInv (f : Lambda A) : BigWittVector A := ⟨fun n ↦ exponentialInvCoeff f n⟩

/-- Hazewinkel's Verschiebung `V_n = E_A⁻¹ ∘ v'_n ∘ E_A` on `W(A)`.
See more: Hazewinkel, Formal Groups and Applications, (17.3.4)-(17.3.8).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.2.11.
Catalogue: ht-def-verschiebung-operator. -/
def verschiebung (n : ℕ+) (a : BigWittVector A) : BigWittVector A :=
  exponentialInv (lambdaVerschiebung n (exponential a))

/-- Hazewinkel's Frobenius `f_n = E_A⁻¹ ∘ f'_n ∘ E_A` on `W(A)`, the transport of the Frobenius
`f'_n` of `Λ(A)` (`PowerSeries.lambdaFrobenius`) along `E_A`.
See more: Hazewinkel, Formal Groups and Applications, (17.3.4)-(17.3.8).
Catalogue: ht-def-verschiebung-operator. -/
def frobenius (n : ℕ+) (a : BigWittVector A) : BigWittVector A :=
  exponentialInv (lambdaFrobenius n (exponential a))

/-- Hazewinkel's homothety `(c) = E_A⁻¹ ∘ (c)^Λ ∘ E_A` on `W(A)`.
See more: Hazewinkel, Formal Groups and Applications, (17.3.4)-(17.3.8).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.2.11.
Catalogue: ht-def-verschiebung-operator. -/
def homothety (c : A) (a : BigWittVector A) : BigWittVector A :=
  exponentialInv (lambdaHomothety c (exponential a))

namespace CoordRing

/-- The `n`-th Witt component `a_n ∈ Wt_Big` (`n ≥ 1`), from the universal factorisation
`1 + c_1 t + c_2 t^2 + ⋯ = ∏_{n > 0} (1 - a_n t^n)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.2.3.
Catalogue: ht-def-witt-component. -/
def wittComponent (n : ℕ+) : CoordRing :=
  (exponentialInv (toLambda (RingHom.id CoordRing))).coeff n

/-- The `n`-th ghost component `w_n ∈ Wt_Big` (`n ≥ 1`): `t f'(t)/f(t) = ∑ w_n t^n` for the
tautological `f(t) = 1 + c_1 t + c_2 t^2 + ⋯`; this is `-s_n(f)` in Hazewinkel's sign.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.2.4.
Catalogue: ht-def-ghost-components-ghost-map. -/
def ghostComponent (n : ℕ+) : CoordRing := -lambdaGhost n (toLambda (RingHom.id CoordRing))

/-- The subalgebra `Wt_S` of `Wt_Big` generated over `ℤ` by the coordinates `a_n`, `n ∈ S`
(the source takes `S` closed under divisibility; defined here for every `S`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.2.6.
Catalogue: ht-def-truncated-witt-vectors-2. -/
def truncated (S : Set ℕ+) : Subalgebra ℤ CoordRing := Algebra.adjoin ℤ (wittComponent '' S)

/-- The Hopf algebra of `p`-typical Witt vectors `Wt_{p^∞} = ℤ[a_1, a_p, a_{p^2}, …] = Wt_S` for
`S = {1, p, p^2, …}` (the source takes `p` prime; defined here for every `p`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Example 1.2.7.
Catalogue: ht-def-p-typical-witt-vectors. -/
def pTypical (p : ℕ) : Subalgebra ℤ CoordRing := truncated {n | ∃ k, (n : ℕ) = p ^ k}

/-- Hopkins–Lurie's Verschiebung `V_n : Wt_Big → Wt_Big`, `c_m ↦ c_{m/n}` if `n ∣ m`, else `0`:
the algebra map representing `f(t) ↦ f(t^n)` on `Λ(R) = Hom(Wt_Big, R)`.
See more: Hazewinkel, Formal Groups and Applications, (17.3.4)-(17.3.8).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.2.11.
Catalogue: ht-def-verschiebung-operator. -/
def verschiebung (n : ℕ+) : CoordRing →ₐ[ℤ] CoordRing :=
  MvPolynomial.aeval fun m : ℕ+ ↦ if (n : ℕ) ∣ m then c ((m : ℕ) / n) else 0

end CoordRing

end BigWittVector

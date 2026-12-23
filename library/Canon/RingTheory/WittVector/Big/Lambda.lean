/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/RingTheory/MvPowerSeries/Basic.lean
  Copyright (c) 2019 Johan Commelin. Authors: Johan Commelin, Kenny Lau
-/
import Canon.RingTheory.LambdaRing.Basic
import Canon.RingTheory.WittVector.Big.Basic
import Mathlib.RingTheory.Bialgebra.Basic

noncomputable section

open PowerSeries TensorProduct

namespace PowerSeries

variable {A : Type*} [CommRing A]

/-- The universal product polynomials `P_i(X; Y)` over `ℤ` (`X_j = X (0, j)`, `Y_j = X (1, j)`):
`∏_{i,j} (1 - ξ_i η_j t) = 1 + ∑ P_i t^i`, the coefficient of `t^i` computed as that of
`∏_{a < i} g(ξ_a t)` for the generic `g = 1 + Y_1 t + ⋯`, in `i` formal roots `ξ_a` of
`1 + X_1 t + ⋯`; `P_0 = 1`.
See more: Hazewinkel, Formal Groups and Applications, (17.2.1) Intermezzo concerning symmetric
functions.
Catalogue: ht-def-universal-polynomials-p-i-x-y-q-n-i-x-from-symmetric-functio. -/
def lambdaMulPoly (i : ℕ) : MvPolynomial (Fin 2 × ℕ+) ℤ :=
  evalSymmAtRoots
    (mk fun j ↦ if j = 0 then 1 else (MvPolynomial.X (0, j.toPNat') : MvPolynomial (Fin 2 × ℕ+) ℤ))
    (coeff i (∏ a : Fin i, rescale (MvPolynomial.X a : MvPolynomial (Fin i) _)
      (PowerSeries.map MvPolynomial.C (mk fun j ↦
        if j = 0 then 1 else (MvPolynomial.X (1, j.toPNat') : MvPolynomial (Fin 2 × ℕ+) ℤ)))))

/-- The universal Frobenius polynomials `Q_{n,i}(X)` over `ℤ` (`n ≥ 1`):
`∏ (1 - ξ_a^n t) = 1 + ∑ Q_{n,i} t^i`, the coefficient of `t^i` computed in `n i` formal roots
`ξ_a` of `1 + X_1 t + X_2 t^2 + ⋯`; `Q_{n,0} = 1`.
See more: Hazewinkel, Formal Groups and Applications, (17.2.1) Intermezzo concerning symmetric
functions.
Catalogue: ht-def-universal-polynomials-p-i-x-y-q-n-i-x-from-symmetric-functio. -/
def lambdaFrobeniusPoly (n : ℕ+) (i : ℕ) : MvPolynomial ℕ+ ℤ :=
  evalSymmAtRoots (mk fun j ↦ if j = 0 then 1 else (MvPolynomial.X j.toPNat' : MvPolynomial ℕ+ ℤ))
    (coeff i (∏ a : Fin ((n : ℕ) * i),
      (1 - C (MvPolynomial.X a ^ (n : ℕ) :
        MvPolynomial (Fin ((n : ℕ) * i)) (MvPolynomial ℕ+ ℤ)) * X)))

/-- The product `∗` of `Λ(A)`: `PowerSeries.lambdaMul`, `f ∗ g = ∏_{i,j} (1 - ξ_i η_j t)`; in
Hazewinkel's form `(1 + a_1 t + ⋯) ∗ (1 + b_1 t + ⋯) = 1 + ∑ P_i(a; b) t^i`.
See more: Hazewinkel, Formal Groups and Applications, (17.2.2)-(17.2.4).
See more: Hazewinkel, Formal Groups and Applications, §15.3, unnumbered (before (15.3.12)).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.2.1.
Catalogue: ht-def-group-of-principal-units-power-series. -/
instance : Mul (Lambda A) := ⟨lambdaMul⟩

/-- The unit element `1 - t` of `Λ(A)` for `∗`.
See more: Hazewinkel, Formal Groups and Applications, (17.2.2)-(17.2.4).
See more: Hazewinkel, Formal Groups and Applications, §15.3, unnumbered (before (15.3.12)).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.2.1.
Catalogue: ht-def-group-of-principal-units-power-series. -/
instance : One (Lambda A) := ⟨lambdaLinear A 1⟩

/-- The ghost maps `s_n : Λ(A) → A` (`n ≥ 1`): `∑ s_n(f) t^n = -t f'(t)/f(t) = -t (d/dt) log f(t)`.
See more: Hazewinkel, Formal Groups and Applications, (17.2.2)-(17.2.4).
See more: Hazewinkel, Formal Groups and Applications, §15.3, unnumbered (before (15.3.12)).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.2.1.
Catalogue: ht-def-group-of-principal-units-power-series. -/
def lambdaGhost (n : ℕ+) (f : Lambda A) : A :=
  coeff n (-(X * d⁄dX A ((f : A⟦X⟧ˣ) : A⟦X⟧)) * (((f : A⟦X⟧ˣ)⁻¹ : A⟦X⟧ˣ) : A⟦X⟧))

/-- The Frobenius operators `f'_n : Λ(A) → Λ(A)` (`n ≥ 1`):
`f'_n(1 + a_1 t + ⋯) = 1 + ∑ Q_{n,i}(a) t^i`,
i.e. `∏ (1 - ξ_i t) ↦ ∏ (1 - ξ_i^n t)`.
See more: Hazewinkel, Formal Groups and Applications, (17.3.1)-(17.3.3).
Catalogue: ht-def-frobenius-operator-on-witt-vectors-lambda-rings. -/
def lambdaFrobenius (n : ℕ+) (f : Lambda A) : Lambda A :=
  lambdaMk fun i ↦ MvPolynomial.aeval (fun j : ℕ+ ↦ coeff j ((f : A⟦X⟧ˣ) : A⟦X⟧))
    (lambdaFrobeniusPoly n i)

end PowerSeries

namespace BigWittVector

variable {A : Type*} [CommRing A]

/-- The exponential `E_A : W(A) → Λ(A)`, `(a_1, a_2, …) ↦ ∏_{i ≥ 1} (1 - a_i t^i)`; the coefficient
of `t^n` is that of the finite product over `i ≤ n`.
See more: Hazewinkel, Formal Groups and Applications, (17.2.7).
Catalogue: ht-con-the-exponential-map-e-a-w-a-lambda-a. -/
def exponential (a : BigWittVector A) : Lambda A :=
  lambdaMk fun n ↦ PowerSeries.coeff n
    (∏ i ∈ Finset.range n, (1 - PowerSeries.C (a.coeff i.succPNat) * PowerSeries.X ^ (i + 1)))

/-- Hopkins–Lurie's `Wt_Big = ℤ[c_1, c_2, …]`, the representing ring of `R ↦ Λ(R)` (reducible:
it carries the ring and `ℤ`-algebra structure of `MvPolynomial ℕ+ ℤ`).
See more: Hazewinkel, Formal Groups and Applications, (17.2.2)-(17.2.4).
See more: Hazewinkel, Formal Groups and Applications, §15.3, unnumbered (before (15.3.12)).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.2.1.
Catalogue: ht-def-group-of-principal-units-power-series. -/
abbrev CoordRing : Type := MvPolynomial ℕ+ ℤ

namespace CoordRing

/-- The generator `c_n` of `Wt_Big` (`c_0 = 1`).
See more: Hazewinkel, Formal Groups and Applications, (17.2.2)-(17.2.4).
See more: Hazewinkel, Formal Groups and Applications, §15.3, unnumbered (before (15.3.12)).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.2.1.
Catalogue: ht-def-group-of-principal-units-power-series. -/
def c (n : ℕ) : CoordRing := if n = 0 then 1 else (MvPolynomial.X n.toPNat' : MvPolynomial ℕ+ ℤ)

/-- The comultiplication `Δ(c_n) = ∑_{i+j=n} c_i ⊗ c_j` of `Wt_Big` (power series product in `Λ`).
See more: Hazewinkel, Formal Groups and Applications, (17.2.2)-(17.2.4).
See more: Hazewinkel, Formal Groups and Applications, §15.3, unnumbered (before (15.3.12)).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.2.1.
Catalogue: ht-def-group-of-principal-units-power-series. -/
def coproduct : CoordRing →ₐ[ℤ] CoordRing ⊗[ℤ] CoordRing :=
  MvPolynomial.aeval fun n : ℕ+ ↦ ∑ p ∈ Finset.antidiagonal (n : ℕ), c p.1 ⊗ₜ[ℤ] c p.2

/-- The counit `c_n ↦ 0` of `Wt_Big` (the zero `1 ∈ Λ(ℤ)`).
See more: Hazewinkel, Formal Groups and Applications, (17.2.2)-(17.2.4).
See more: Hazewinkel, Formal Groups and Applications, §15.3, unnumbered (before (15.3.12)).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.2.1.
Catalogue: ht-def-group-of-principal-units-power-series. -/
def augmentation : CoordRing →ₐ[ℤ] ℤ := MvPolynomial.aeval fun _ ↦ 0

/-- The bialgebra `Wt_Big` over `ℤ`, with comultiplication `coproduct` and counit `augmentation`
(scoped: `MvPolynomial ℕ+ ℤ` carries no global coalgebra structure).
See more: Hazewinkel, Formal Groups and Applications, (17.2.2)-(17.2.4).
See more: Hazewinkel, Formal Groups and Applications, §15.3, unnumbered (before (15.3.12)).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.2.1.
Catalogue: ht-def-group-of-principal-units-power-series. -/
scoped instance : Bialgebra ℤ CoordRing := by
  have hX (n : ℕ+) : (MvPolynomial.X n : CoordRing) = c n := by
    simp only [c, PNat.ne_zero, ↓reduceIte, PNat.coe_toPNat']
  have hΔ (k : ℕ) : coproduct (c k) = ∑ p ∈ Finset.antidiagonal k, c p.1 ⊗ₜ[ℤ] c p.2 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [c, ↓reduceIte, map_one, Algebra.TensorProduct.one_def,
        Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton]
    · simp only [coproduct, c, hk.ne', ↓reduceIte, MvPolynomial.aeval_X, Nat.toPNat'_coe, hk]
  have hε (k : ℕ) : augmentation (c k) = if k = 0 then 1 else 0 := by
    by_cases hk : k = 0
    · simp only [augmentation, c, hk, ↓reduceIte, map_one]
    · simp only [augmentation, c, hk, ↓reduceIte, MvPolynomial.aeval_X]
  refine Bialgebra.ofAlgHom coproduct augmentation ?_ ?_ ?_ <;>
    refine MvPolynomial.algHom_ext fun n ↦ ?_ <;>
    simp only [AlgHom.comp_apply, hX, hΔ, map_sum, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, sum_tmul, tmul_sum, hε]
  · simp only [Finset.sum_sigma']
    apply Finset.sum_nbij' (fun ⟨⟨_i, j⟩, ⟨k, l⟩⟩ ↦ ⟨(k, l + j), (l, j)⟩)
      (fun ⟨⟨i, _j⟩, ⟨k, l⟩⟩ ↦ ⟨(i + k, l), (i, k)⟩)
    · rintro ⟨⟨i, j⟩, ⟨k, l⟩⟩ h
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true] at h ⊢
      omega
    · rintro ⟨⟨i, j⟩, ⟨k, l⟩⟩ h
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true] at h ⊢
      omega
    · rintro ⟨⟨i, j⟩, ⟨k, l⟩⟩ h
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
      obtain ⟨-, rfl⟩ := h
      rfl
    · rintro ⟨⟨i, j⟩, ⟨k, l⟩⟩ h
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
      obtain ⟨-, rfl⟩ := h
      rfl
    · rintro ⟨⟨i, j⟩, ⟨k, l⟩⟩ -
      simp only [AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.assoc_tmul]
  · rw [Finset.sum_eq_single_of_mem ((0 : ℕ), (n : ℕ)) (Finset.mem_antidiagonal.2 (zero_add _))]
    · simp only [↓reduceIte, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.lid_symm_apply]
    · rintro ⟨i, j⟩ h hne
      have : i ≠ 0 := by
        rintro rfl
        simp only [Finset.mem_antidiagonal, zero_add] at h
        exact hne (by rw [h])
      simp only [this, ↓reduceIte, zero_tmul]
  · rw [Finset.sum_eq_single_of_mem ((n : ℕ), (0 : ℕ)) (Finset.mem_antidiagonal.2 (add_zero _))]
    · simp only [↓reduceIte, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.rid_symm_apply]
    · rintro ⟨i, j⟩ h hne
      have : j ≠ 0 := by
        rintro rfl
        simp only [Finset.mem_antidiagonal, add_zero] at h
        exact hne (by rw [h])
      simp only [this, ↓reduceIte, tmul_zero]

/-- The element `1 + φ(c_1) t + φ(c_2) t^2 + ⋯ ∈ Λ(R)` classified by a ring map `φ : Wt_Big → R`.
See more: Hazewinkel, Formal Groups and Applications, (17.2.2)-(17.2.4).
See more: Hazewinkel, Formal Groups and Applications, §15.3, unnumbered (before (15.3.12)).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.2.1.
Catalogue: ht-def-group-of-principal-units-power-series. -/
def toLambda {R : Type*} [CommRing R] (φ : CoordRing →+* R) : Lambda R := lambdaMk fun n ↦ φ (c n)

end CoordRing

end BigWittVector

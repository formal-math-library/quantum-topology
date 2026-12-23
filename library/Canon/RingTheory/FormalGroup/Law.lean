import Canon.RingTheory.FormalGroup.Groupoid

noncomputable section

open MvPowerSeries

namespace MvFormalGroup

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The `n`-tuple `P(a, b)` obtained by substituting the `n`-tuples `a` for `X` and `b` for `Y` in
an `n`-tuple `P(X, Y)` of power series in `X (0, j) = X_j` and `X (1, j) = Y_j`.
See more: Hazewinkel, Formal Groups and Applications, §9.1, Definitions.
Catalogue: ht-def-formal-group-law-2. -/
def subst₂ {τ : Type*} (P : Fin n → MvPowerSeries (Fin 2 × Fin n) A)
    (a b : Fin n → MvPowerSeries τ A) : Fin n → MvPowerSeries τ A :=
  fun i ↦ (P i).subst fun p ↦ ![a, b] p.1 p.2

end MvFormalGroup

/-- An `n`-dimensional formal group law over `A`: an `n`-tuple `F(X, Y)` of power series in
`X_1, …, X_n, Y_1, …, Y_n` with `F(X, Y) ≡ X + Y` modulo degree `2` and
`F(F(X, Y), Z) = F(X, F(Y, Z))`. Commutativity is the separate class `MvFormalGroup.IsComm`.
See more: Hazewinkel, Formal Groups and Applications, §9.1, Definitions.
Catalogue: ht-def-formal-group-law-2. -/
@[ext]
structure MvFormalGroup (A : Type*) [CommRing A] (n : ℕ) where
  /-- The components `F⁽ⁱ⁾(X, Y)`, in `X_j = X (0, j)` and `Y_j = X (1, j)`. -/
  toFun : Fin n → MvPowerSeries (Fin 2 × Fin n) A
  /-- `F⁽ⁱ⁾(X, Y) ≡ X_i + Y_i` modulo degree `2`. -/
  truncTotal_two (i : Fin n) : truncTotal 2 (toFun i) =
    truncTotal 2 (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × Fin n) A)
  /-- `F(F(X, Y), Z) = F(X, F(Y, Z))`, in `X_j = X (0, j)`, `Y_j = X (1, j)`, `Z_j = X (2, j)`. -/
  assoc : MvFormalGroup.subst₂ toFun
      (MvFormalGroup.subst₂ toFun (fun j ↦ (X (0, j) : MvPowerSeries (Fin 3 × Fin n) A))
        fun j ↦ X (1, j)) (fun j ↦ X (2, j)) =
    MvFormalGroup.subst₂ toFun (fun j ↦ (X (0, j) : MvPowerSeries (Fin 3 × Fin n) A))
      (MvFormalGroup.subst₂ toFun (fun j ↦ X (1, j)) fun j ↦ X (2, j))

namespace MvFormalGroup

variable {A : Type*} [CommRing A] {n : ℕ}

/-- A formal group law is commutative when `F(Y, X) = F(X, Y)`.
See more: Hazewinkel, Formal Groups and Applications, §9.1, Definitions.
Catalogue: ht-def-formal-group-law-2. -/
class IsComm (F : MvFormalGroup A n) : Prop where
  /-- `F(Y, X) = F(X, Y)`. -/
  comm : subst₂ F.toFun (fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × Fin n) A))
    (fun j ↦ X (0, j)) = F.toFun

/-- The `n`-dimensional additive formal group law `G_a^n(X, Y) = X + Y`, over any ring `A`.
See more: Hazewinkel, Formal Groups and Applications, §9.2, (9.2.1).
Catalogue: ht-def-additive-formal-group-law. -/
def additive (A : Type*) [CommRing A] (n : ℕ) : MvFormalGroup A n where
  toFun i := X (0, i) + X (1, i)
  truncTotal_two _ := rfl
  assoc := by
    have h {τ : Type} (a b : Fin n → MvPowerSeries τ A) :
        subst₂ (fun i ↦ X (0, i) + X (1, i)) a b = a + b := by
      funext i
      have e : (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × Fin n) A) =
          ((MvPolynomial.X (0, i) + MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × Fin n) A) :
            MvPowerSeries (Fin 2 × Fin n) A) := by
        rw [MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_X]
      simp only [subst₂]
      rw [e, subst_coe]
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_add, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply]
    simp only [h, add_assoc]

/-- `ι(X)` is a formal inverse of `F`: an `n`-tuple of power series in `X_1, …, X_n` without
constant terms such that `F(X, ι(X)) = 0`.
See more: Hazewinkel, Formal Groups and Applications, §9.1, unnumbered (prose, 'easy exercise').
Catalogue: ht-def-formal-inverse-power-series. -/
def IsInverse (F : MvFormalGroup A n) (ι : Fin n → MvPowerSeries (Fin n) A) : Prop :=
  (∀ i, (ι i).constantCoeff = 0) ∧ subst₂ F.toFun (X : Fin n → MvPowerSeries (Fin n) A) ι = 0

/-- See more: Hazewinkel, Formal Groups and Applications, §9.1, unnumbered (prose, 'easy exercise').
Catalogue: ht-def-formal-inverse-power-series. -/
def inverse (F : MvFormalGroup A n) : Fin n → MvPowerSeries (Fin n) A :=
  Classical.epsilon F.IsInverse

/-- `[m]_F(X)` for `m ∈ ℕ`: `[0]_F(X) = 0`, `[1]_F(X) = X` and `[m]_F(X) = F(X, [m - 1]_F(X))`
for `m ≥ 2`.
See more: Hazewinkel, Formal Groups and Applications, (9.4.2).
Catalogue: ht-not-multiplication-by-n-endomorphism-of-a-formal-group-law. -/
def nsmulSeries (F : MvFormalGroup A n) : ℕ → Fin n → MvPowerSeries (Fin n) A
  | 0 => 0
  | 1 => X
  | k + 2 => subst₂ F.toFun X (F.nsmulSeries (k + 1))

/-- The multiplication-by-`m` series `[m]_F(X)` for `m ∈ ℤ`: `F.nsmulSeries m` for `m ≥ 0`, and
the formal inverse `ι` of `F` applied to `[-m]_F(X)` for `m < 0`.
See more: Hazewinkel, Formal Groups and Applications, (9.4.2).
Catalogue: ht-not-multiplication-by-n-endomorphism-of-a-formal-group-law. -/
def zsmulSeries (F : MvFormalGroup A n) : ℤ → Fin n → MvPowerSeries (Fin n) A
  | .ofNat k => F.nsmulSeries k
  | .negSucc k => fun i ↦ (F.inverse i).subst (F.nsmulSeries (k + 1))

/-- A curve `γ(t)` in `F`: an `n`-tuple of power series in one variable `t` with
`γ(t) ≡ 0` modulo degree `1`. The curves of `F` under `γ₁ +_F γ₂ = F(γ₁, γ₂)` form `𝒞(F)`.
See more: Hazewinkel, Formal Groups and Applications, §9.3, unnumbered.
Catalogue: ht-def-group-of-curves-of-a-formal-group. -/
@[ext]
structure Curve (F : MvFormalGroup A n) where
  /-- The components `γ_i(t)`. -/
  toFun : Fin n → PowerSeries A
  /-- `γ(t) ≡ 0` modulo degree `1`. -/
  constantCoeff_eq_zero (i : Fin n) : (toFun i).constantCoeff = 0

/-- The sum `γ₁(t) +_F γ₂(t) = F(γ₁(t), γ₂(t))` of two curves in `F`.
See more: Hazewinkel, Formal Groups and Applications, §9.3, unnumbered.
Catalogue: ht-def-group-of-curves-of-a-formal-group. -/
instance (F : MvFormalGroup A n) : Add F.Curve where
  add γ δ := ⟨subst₂ F.toFun γ.toFun δ.toFun, fun i ↦ by
    have hF := congrArg MvPolynomial.constantCoeff (F.truncTotal_two i)
    simp only [constantCoeff_truncTotal_eq_ite, Order.lt_two_iff, zero_le, ↓reduceIte,
      Fin.isValue, map_add, constantCoeff_X, add_zero] at hF
    have hc : ∀ p : Fin 2 × Fin n, (![γ.toFun, δ.toFun] p.1 p.2).constantCoeff = 0 := by
      rintro ⟨k, j⟩
      fin_cases k
      exacts [γ.constantCoeff_eq_zero j, δ.constantCoeff_eq_zero j]
    exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hc) hc hF⟩

/-- The zero curve `γ(t) = 0`.
See more: Hazewinkel, Formal Groups and Applications, §9.3, unnumbered.
Catalogue: ht-def-group-of-curves-of-a-formal-group. -/
instance (F : MvFormalGroup A n) : Zero F.Curve where
  zero := ⟨0, fun _ ↦ map_zero _⟩

end MvFormalGroup

/-
Tests for the idempotented quantum group and its integral form.
-/
import Canon.QuantumGroup.Idempotented
import Canon.Lemmas.QuantumGroup.Idempotented
import Canon.Lemmas.QuantumGroup.IdempotentedFormExists
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.IdempotentedRankTwo
import Canon.Lemmas.QuantumGroup.IdempotentedCommutation
import Canon.Lemmas.QuantumGroup.IdempotentedBarIntegral
import Canon.Lemmas.QuantumGroup.IdempotentedOmega
import Canon.Lemmas.QuantumGroup.IdempotentedAnti
import Canon.Lemmas.QuantumGroup.IdempotentedEndomorphism
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# Tests for the idempotented quantum group `U̇` and its integral form `AU̇`

* General data: the sum of `AU̇` is that of `U̇`, and the variable `T` acts as the indeterminate
  `q` (`val_add`, `val_T_smul`, `val_C_smul`); `AU̇` is a category (`comp_assoc_eq`,
  `one_comp_eq`, `comp_one_eq`); products of
  divided powers multiply by concatenation and the empty one is the idempotent; the relations
  `(E_i F_i - F_i E_i) 1_λ = [⟨h_i, λ⟩]_(q_i) 1_λ`, `E_i F_j 1_λ = F_j E_i 1_λ` for `i ≠ j` and the
  quantum Serre relations, with the quantum integers and binomial coefficients read in
  `ℤ[T, T⁻¹]`; `[a]! E_i^(a) 1_λ = E_i^a 1_λ`; the integral form spans `U̇` over `ℚ(q)`.
* Rank one (any Cartan datum `C` on one index, which has Cartan matrix `(2)`; weights `ℤ`, simple
  root `2`, simple coroot the identity; `sl₂` is the case of the symmetrizer `d = 1`): the
  idempotents `1_λ` and all `E^n 1_λ`, `F^n 1_λ`, `E^(a) 1_λ` are non-zero (seen in Verma-type
  ladder modules); `E F 1_λ ≠ F E 1_λ` for `λ ≠ 0`; the values of the commutator at `λ = 2` and
  `λ = -1`, and `T (E F - F E) 1_2 = (q² + 1) 1_2` in `U̇` (`sl2_T_smul_commutator_two`);
  `(T + T⁻¹) E^(2) 1_λ = E E 1_λ`; there are no non-zero elements between weights of
  different parity; for the symmetrizer `d = 2` the commutator at `λ = 2` is `(T² + T⁻²) 1_λ`.
* Integrality: a multiple `c 1_1` of the idempotent lies in `AU̇` exactly when `c` is a Laurent
  polynomial in `q` with integer coefficients (seen in the two-dimensional module); `(1/2) 1_1`
  is not in `AU̇`; the Laurent polynomials act faithfully on `1_λ`.
* The ambient spaces `1_μ U̇ 1_λ` in rank one: `1_λ U̇ 1_λ` is not zero, `1_μ U̇ 1_λ` is zero for
  `μ - λ` odd, and `1_1 U̇ 1_1` contains a half of the idempotent, which `AU̇` does not.
* The product of `AU̇` on the generators: `(E_i 1_μ) (F_i 1_λ) - (F_i 1_ν) (E_i 1_λ)` is
  `[⟨h_i, λ⟩]_(q_i) 1_λ`; `E_i^(a) E_i^(b) 1_λ = [a + b choose a]_(q_i) E_i^(a + b) 1_λ`; in
  `AU̇(sl₂)` the products `(E 1_μ) (F 1_λ)` and `(F 1_ν) (E 1_λ)` differ for `λ ≠ 0`.
* The weight spaces of `U̇`: `1_μ U̇ 1_λ` is zero unless `μ - λ` lies in the subgroup generated
  by the simple roots, and in rank one it is not zero exactly when `μ - λ` is even; over `ℚ(q)`
  the idempotent `1_λ` is a combination of `E_i F_i 1_λ` and `F_i E_i 1_λ` when `⟨h_i, λ⟩ ≠ 0`.
* Two indices `i ≠ j`: the quantum Serre relations in divided powers,
  `∑_l (-1)^l E_i^(n-l) E_j E_i^(l) 1_λ = 0` with `n = 1 - a_ij` (`serre_relation_dividedPower`);
  for a root datum `E_i E_j 1_λ ≠ E_j E_i 1_λ` when `a_ij ≠ 0` (seen in Lusztig's form), while
  `E_i E_j 1_λ = E_j E_i 1_λ` when `a_ij = 0`; in `AU̇(𝔰𝔩₃)` `E_1 E_2 1_λ ≠ E_2 E_1 1_λ` and
  `E_1^(2) E_2 1_λ - E_1 E_2 E_1 1_λ + E_2 E_1^(2) 1_λ = 0`; in type `B₂` the relation has
  exponent `3` for the short root against the long one and exponent `2` the other way round.
* Commutation of divided powers, for all `a`, `b`:
  `E_i^(a) F_i^(b) 1_λ = ∑_t [a - b + ⟨h_i, λ⟩ choose t]_(q_i) F_i^(b-t) E_i^(a-t) 1_λ` and
  `F_i^(a) E_i^(b) 1_λ = ∑_t [a - b - ⟨h_i, λ⟩ choose t]_(q_i) E_i^(b-t) F_i^(a-t) 1_λ`, as
  elements (`divWord_E_F`, `divWord_F_E`) and as products (`comp_divWord_E_F`,
  `comp_divWord_F_E`), with the Gaussian binomial coefficients of integer upper argument read in
  `ℤ[T, T⁻¹]`; the cases `E_i^(2) F_i 1_λ` and `E_i F_i^(2) 1_λ` written out.
* The bar involution `ψ` on `AU̇` (`bar`, the restriction of `Udot.bar`): `ψ(1_λ) = 1_λ`,
  `ψ(E_w 1_λ) = E_w 1_λ`, `ψ(x y) = ψ(x) ψ(y)`, `ψ(c x) = c̄ ψ(x)` with `c̄(T) = c(T⁻¹)`,
  `ψ(ψ(x)) = x`; in `AU̇(sl₂)` it is not the identity.
* The involution `ω` on `AU̇` (`omega`, exchanging `E_i` and `F_i`): `ω(1_λ) = 1_{-λ}`,
  `ω(E_i^(a) 1_λ) = F_i^(a) 1_{-λ}`, `ω(x y) = ω(x) ω(y)`, and `ω` is linear over `ℤ[q, q⁻¹]`.
* The anti-automorphism `τ = ψ ρ` on `AU̇` (`tau`): `τ(1_λ) = 1_λ`, `τ(x y) = τ(y) τ(x)`,
  `τ(1_{λ+α_i} E_i 1_λ) = q_i^(-1-⟨h_i, λ⟩) 1_λ F_i 1_{λ+α_i}`,
  `τ(1_λ F_i 1_{λ+α_i}) = q_i^(1+⟨h_i, λ⟩) 1_{λ+α_i} E_i 1_λ`, its values on the divided powers,
  `τ(c x + y) = c̄ τ(x) + τ(y)`, and `τ` is a bijection; the map `σ` (`sigma`) reverses the
  products of divided powers, `σ(E_w 1_λ) = E_{w.reverse} 1_{-μ}`, with `σ(1_λ) = 1_{-λ}` and
  `σ(x y) = σ(y) σ(x)`; the anti-involution `ρ` (`rho`): `ρ(1_λ) = 1_λ`, `ρ(x y) = ρ(y) ρ(x)`,
  `ρ(E_i^(a) 1_λ) = q_i^(a² + a ⟨h_i, λ⟩) F_i^(a) 1_{λ + a α_i}`,
  `ρ(1_{λ+α_i} E_i 1_λ) = q_i^(1+⟨h_i, λ⟩) 1_λ F_i 1_{λ+α_i}`,
  `ρ(1_λ F_i 1_{λ+α_i}) = q_i^(-1-⟨h_i, λ⟩) 1_{λ+α_i} E_i 1_λ`, `ρ(ρ(x)) = x`, and
  `τ(x) = ψ(ρ(x))`; `σ` and `ρ` are linear over `ℤ[q, q⁻¹]`.
* Lusztig's form of `U̇` on `AU̇`, for a root datum: `(1_λ, 1_λ) = 1` (`form_one_one`) and
  `(E_w 1_λ, E_{w'} 1_λ) = (θ_w, θ_{w'})`, the form of `f`, on the products of the `E_i`
  (`form_divWord_pos`).
* The order of the factors inside one weight space: for the affine Cartan datum `A₁⁽¹⁾` with the
  weights `ℤ` and the simple roots `2`, `-2`, a root datum whose simple roots are linearly
  dependent, `E_0 E_1 1_λ` and `E_1 E_0 1_λ` lie in `1_λ (AU̇) 1_λ` and
  `(E_0 E_1 1_λ) (E_1 E_0 1_λ) ≠ E_1 E_0 E_0 E_1 1_λ` (`affineA1_comp_ne`, seen in Lusztig's form).
* Root data: the idempotent `1_λ` is not zero exactly when `⟨h_i, α_j⟩ = a_ij` for all `i`, `j`
  (`one_ne_zero_iff_rootDatum`): it is not zero for every root datum (`one_ne_zero_of_rootDatum`,
  seen in Lusztig's form), and for all other families the weight spaces of `U̇` and of `AU̇` are
  zero, the stated default (`udot_eq_zero_of_not_rootDatum`, `eq_zero_of_not_rootDatum`); in rank
  one the idempotents vanish for the simple root `1` and for the simple root `0`, where the
  pairing with the coroot is not `2`.
-/

namespace QuantumGroup

namespace AUdot

/-- The indeterminate of `ℚ(q)` is not a root of unity. -/
theorem indeterminate_zpow_eq_one (n : ℤ) (hn : Udot.indeterminate ^ n = 1) : n = 0 :=
  ratFuncX_zpow_eq_one n hn

section General

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The sum of `1_mu (AU̇) 1_lam` is the sum of the `ℚ(q)`-vector space `1_mu U̇ 1_lam`. -/
theorem val_add (lam mu : X) (x y : Hom C α h lam mu) :
    (x + y).1 = (x.1 + y.1 : Udot.Hom C α h lam mu) :=
  rfl

/-- The zero of `1_mu (AU̇) 1_lam` is the zero of `1_mu U̇ 1_lam`. -/
theorem val_zero (lam mu : X) : (0 : Hom C α h lam mu).1 = (0 : Udot.Hom C α h lam mu) :=
  rfl

/-- The variable `T` of `ℤ[T, T⁻¹]` acts on `AU̇` as the indeterminate `q` of `ℚ(q)`, not as its
inverse: the element `T ^ n • x` of `1_mu (AU̇) 1_lam` is `q ^ n • x` in the `ℚ(q)`-vector space
`1_mu U̇ 1_lam`. -/
theorem val_T_smul (lam mu : X) (n : ℤ) (x : Hom C α h lam mu) :
    ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • x).1 =
      (((Udot.indeterminate ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) • x.1 : Udot.Hom C α h lam mu) := by
  change UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate (LaurentPolynomial.T n) • x.1 = _
  rw [UdotOver.laurentEval_T]

/-- An integer acts on `AU̇` as it does on `U̇`. -/
theorem val_C_smul (lam mu : X) (n : ℤ) (x : Hom C α h lam mu) :
    ((LaurentPolynomial.C n : LaurentPolynomial ℤ) • x).1 =
      ((n : RatFunc ℚ) • x.1 : Udot.Hom C α h lam mu) := by
  change UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate (LaurentPolynomial.C n) • x.1 = _
  rw [UdotOver.laurentEval_C]

/-- The product of `AU̇` is associative. -/
theorem comp_assoc_eq (lam mu nu ξ : X) (x : Hom C α h nu ξ) (y : Hom C α h mu nu)
    (z : Hom C α h lam mu) :
    comp C α h lam mu ξ (comp C α h mu nu ξ x y) z =
      comp C α h lam nu ξ x (comp C α h lam mu nu y z) :=
  AUdotOver.comp_assoc C α h (RatFunc ℚ) Udot.indeterminate lam mu nu ξ x y z

/-- `1_mu x = x` for `x` in `1_mu (AU̇) 1_lam`. -/
theorem one_comp_eq (lam mu : X) (x : Hom C α h lam mu) :
    comp C α h lam mu mu (one C α h mu) x = x :=
  AUdotOver.one_comp C α h (RatFunc ℚ) Udot.indeterminate lam mu x

/-- `x 1_lam = x` for `x` in `1_mu (AU̇) 1_lam`. -/
theorem comp_one_eq (lam mu : X) (x : Hom C α h lam mu) :
    comp C α h lam lam mu x (one C α h lam) = x :=
  AUdotOver.comp_one C α h (RatFunc ℚ) Udot.indeterminate lam mu x

/-- The empty product of divided powers is the idempotent `1_lam`. -/
theorem divWord_nil_eq_one (lam : X) (hw : lam + Udot.wtDiv α ([] : List (ℤˣ × I × ℕ)) = lam) :
    divWord C α h [] lam lam hw = one C α h lam :=
  AUdotOver.divWord_nil C α h (RatFunc ℚ) Udot.indeterminate lam hw

/-- Products of divided powers multiply by concatenation of the sequences. -/
theorem comp_divWord_eq (lam mu nu : X) (u v : List (ℤˣ × I × ℕ))
    (hu : mu + Udot.wtDiv α u = nu) (hv : lam + Udot.wtDiv α v = mu)
    (huv : lam + Udot.wtDiv α (u ++ v) = nu) :
    comp C α h lam mu nu (divWord C α h u mu nu hu) (divWord C α h v lam mu hv) =
      divWord C α h (u ++ v) lam nu huv :=
  AUdotOver.comp_divWord' C α h (RatFunc ℚ) Udot.indeterminate lam mu nu u v hu hv huv

/-- A divided power with exponent `0` is the factor `1`: such letters can be dropped from a
sequence. -/
theorem divWord_cons_zero (e : ℤˣ) (i : I) (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + Udot.wtDiv α ((e, i, 0) :: w) = mu) (hw' : lam + Udot.wtDiv α w = mu) :
    divWord C α h ((e, i, 0) :: w) lam mu hw = divWord C α h w lam mu hw' :=
  AUdotOver.divWord_cons_zero C α h (RatFunc ℚ) Udot.indeterminate e i w lam mu hw hw'

/-- The relation `(E_i F_i - F_i E_i) 1_lam = [⟨h_i, lam⟩]_(q_i) 1_lam` in `AU̇`, the quantum
integer being taken in `ℤ[T, T⁻¹]` at `T ^ d i`. -/
theorem commutator_relation (i : I) (lam : X)
    (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), i, 1)] = lam)
    (hw' : lam + Udot.wtDiv α [((-1 : ℤˣ), i, 1), ((1 : ℤˣ), i, 1)] = lam) :
    divWord C α h [(1, i, 1), (-1, i, 1)] lam lam hw -
        divWord C α h [(-1, i, 1), (1, i, 1)] lam lam hw' =
      qInt ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i) (h i lam) • one C α h lam :=
  AUdotOver.commutator_relation C α h (RatFunc ℚ) Udot.indeterminate i lam hw hw'

/-- The relation `E_i F_j 1_lam = F_j E_i 1_lam` for `i ≠ j` in `AU̇`. -/
theorem commutator_relation_of_ne {i j : I} (hij : i ≠ j) (lam mu : X)
    (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), j, 1)] = mu)
    (hw' : lam + Udot.wtDiv α [((-1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1)] = mu) :
    divWord C α h [(1, i, 1), (-1, j, 1)] lam mu hw =
      divWord C α h [(-1, j, 1), (1, i, 1)] lam mu hw' :=
  AUdotOver.commutator_relation_of_ne C α h (RatFunc ℚ) Udot.indeterminate hij lam mu hw hw'

/-- The quantum Serre relations in `AU̇`: for `i ≠ j` and `n = 1 - a i j`,
`∑_l (-1)^l [n choose l]_(q_i) E_i^(n-l) E_j E_i^l 1_lam = 0` and the same for the `F`s, with the
Gaussian binomial coefficients taken in `ℤ[T, T⁻¹]` at `T ^ d i`. -/
theorem serre_relation (e : ℤˣ) {i j : I} (hij : i ≠ j) (lam mu : X)
    (hw : ∀ l : Fin (C.serreExp i j + 1), lam + Udot.wtDiv α
      (List.replicate (C.serreExp i j - l) (e, i, 1) ++ (e, j, 1) :: List.replicate l (e, i, 1)) =
        mu) :
    ∑ l : Fin (C.serreExp i j + 1),
      ((-1) ^ (l : ℕ) * qBinomial ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i)
          (C.serreExp i j) l) •
        divWord C α h
          (List.replicate (C.serreExp i j - l) (e, i, 1) ++ (e, j, 1) :: List.replicate l (e, i, 1))
          lam mu (hw l) = 0 :=
  AUdotOver.serre_relation C α h (RatFunc ℚ) Udot.indeterminate e hij lam mu hw

/-- `[a]! E_i^(a) 1_lam = E_i^a 1_lam` in `AU̇` (and the same for `F_i`), with the quantum
factorial taken in `ℤ[T, T⁻¹]` at `T ^ d i`. -/
theorem qFactorial_smul_divWord (e : ℤˣ) (i : I) (a : ℕ) (lam mu : X)
    (hw : lam + Udot.wtDiv α [(e, i, a)] = mu)
    (hw' : lam + Udot.wtDiv α (List.replicate a (e, i, 1)) = mu) :
    qFactorial ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i) a •
        divWord C α h [(e, i, a)] lam mu hw =
      divWord C α h (List.replicate a (e, i, 1)) lam mu hw' :=
  AUdotOver.qFactorial_smul_divWord C α h (RatFunc ℚ) Udot.indeterminate e i a lam mu hw hw'
    (qFactorial_ne_zero _
      (pow_zpow_eq_one _ indeterminate_zpow_eq_one (C.d_pos i).ne') a)

/-- The integral form spans `1_mu U̇ 1_lam` over `ℚ(q)`: every element of `1_mu U̇ 1_lam` is a
linear combination over `ℚ(q)` of elements of `1_mu (AU̇) 1_lam`. -/
theorem span_eq_top (lam mu : X) :
    Submodule.span (RatFunc ℚ)
      {y : Udot.Hom C α h lam mu | ∃ x : Hom C α h lam mu, x.1 = y} = ⊤ :=
  AUdotOver.span_eq_top C α h (RatFunc ℚ) Udot.indeterminate lam mu

end General

section RankOne

variable (C : CartanDatum (Fin 1))

/-- In rank one the idempotents `1_lam` are not zero. -/
theorem sl2_one_ne_zero (lam : ℤ) :
    one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam ≠ 0 :=
  AUdotOver.sl2_one_ne_zero (RatFunc ℚ) Udot.indeterminate C lam

/-- In rank one all powers `E^n 1_lam` are non-zero. -/
theorem sl2_E_pow_ne_zero (n : ℕ) (lam mu : ℤ)
    (hw : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      (List.replicate n ((1 : ℤˣ), (0 : Fin 1), 1)) = mu) :
    divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (List.replicate n (1, 0, 1)) lam mu hw ≠ 0 :=
  AUdotOver.sl2_E_pow_ne_zero (RatFunc ℚ) Udot.indeterminate C n lam mu hw

/-- In rank one all powers `F^n 1_lam` are non-zero. -/
theorem sl2_F_pow_ne_zero (n : ℕ) (lam mu : ℤ)
    (hw : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      (List.replicate n ((-1 : ℤˣ), (0 : Fin 1), 1)) = mu) :
    divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (List.replicate n (-1, 0, 1)) lam mu hw ≠ 0 :=
  AUdotOver.sl2_F_pow_ne_zero (RatFunc ℚ) Udot.indeterminate C n lam mu hw

/-- In rank one all divided powers `E^(a) 1_lam` are non-zero. -/
theorem sl2_divided_power_ne_zero (a : ℕ) (lam mu : ℤ)
    (hw : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), (0 : Fin 1), a)] = mu) :
    divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0, a)] lam mu hw ≠ 0 := by
  intro h0
  have hw' : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      (List.replicate a ((1 : ℤˣ), (0 : Fin 1), 1)) = mu := by
    rw [UdotOver.wtDiv_replicate, hw]
  have h1 := qFactorial_smul_divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1 0 a
    lam mu hw hw'
  rw [h0, smul_zero] at h1
  exact sl2_E_pow_ne_zero C a lam mu hw' h1.symm

/-- In `U̇(sl₂)` (symmetrizer `1`) the elements `E F 1_lam` and `F E 1_lam` differ for every
weight `lam ≠ 0`. -/
theorem sl2_EF_ne_FE (hd : C.d 0 = 1) (lam : ℤ) (hlam : lam ≠ 0)
    (hw : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      [((1 : ℤˣ), (0 : Fin 1), 1), ((-1 : ℤˣ), (0 : Fin 1), 1)] = lam)
    (hw' : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      [((-1 : ℤˣ), (0 : Fin 1), 1), ((1 : ℤˣ), (0 : Fin 1), 1)] = lam) :
    divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0, 1), (-1, 0, 1)] lam lam hw ≠
      divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(-1, 0, 1), (1, 0, 1)] lam lam
        hw' :=
  AUdotOver.sl2_EF_ne_FE (RatFunc ℚ) Udot.indeterminate C hd lam
    (qInt_ne_zero _ indeterminate_zpow_eq_one hlam) hw hw'

/-- In rank one there are no non-zero elements between weights whose difference is odd. -/
theorem sl2_eq_zero_of_odd (lam mu : ℤ) (hodd : ¬ 2 ∣ mu - lam)
    (x : Hom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam mu) : x = 0 :=
  AUdotOver.sl2_eq_zero_of_odd (RatFunc ℚ) Udot.indeterminate C lam mu hodd x

/-- In `AU̇(sl₂)` at the weight `2`: `(E F - F E) 1_2 = (T + T⁻¹) 1_2`. -/
theorem sl2_commutator_two (hd : C.d 0 = 1)
    (hw : (2 : ℤ) + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      [((1 : ℤˣ), (0 : Fin 1), 1), ((-1 : ℤˣ), (0 : Fin 1), 1)] = 2)
    (hw' : (2 : ℤ) + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      [((-1 : ℤˣ), (0 : Fin 1), 1), ((1 : ℤˣ), (0 : Fin 1), 1)] = 2) :
    divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0, 1), (-1, 0, 1)] 2 2 hw -
      divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(-1, 0, 1), (1, 0, 1)] 2 2 hw' =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
        one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 2 :=
  AUdotOver.sl2_commutator_two (RatFunc ℚ) Udot.indeterminate C hd hw hw'

/-- In `AU̇(sl₂)` at the weight `2` the element `T (E F - F E) 1_2` of the integral form is
`(q² + 1) 1_2` in `U̇(sl₂)`, a coefficient that is not invariant under `q ↦ q⁻¹`: the variable
`T` acts as `q`, and neither as `q⁻¹`, which would give `(1 + q⁻²) 1_2`, nor as `q²`. -/
theorem sl2_T_smul_commutator_two (hd : C.d 0 = 1)
    (hw : (2 : ℤ) + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      [((1 : ℤˣ), (0 : Fin 1), 1), ((-1 : ℤˣ), (0 : Fin 1), 1)] = 2)
    (hw' : (2 : ℤ) + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      [((-1 : ℤˣ), (0 : Fin 1), 1), ((1 : ℤˣ), (0 : Fin 1), 1)] = 2) :
    ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) •
        (divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0, 1), (-1, 0, 1)] 2 2
            hw -
          divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(-1, 0, 1), (1, 0, 1)] 2 2
            hw')).1 =
      ((((Udot.indeterminate ^ (2 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) + 1) •
        (one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 2).1 :
          Udot.Hom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 2 2) := by
  rw [sl2_commutator_two C hd hw hw', smul_smul, mul_add, ← LaurentPolynomial.T_add,
    ← LaurentPolynomial.T_add, add_smul, add_smul]
  norm_num only [Int.reduceAdd, Int.reduceNeg]
  change ((LaurentPolynomial.T 2 : LaurentPolynomial ℤ) •
      one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 2).1 +
    ((LaurentPolynomial.T 0 : LaurentPolynomial ℤ) •
      one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 2).1 = _
  rw [val_T_smul, val_T_smul, zpow_zero, Units.val_one, one_smul]

/-- In rank one at the weight `-1`: `(E F - F E) 1_(-1) = - 1_(-1)`. -/
theorem sl2_commutator_neg_one
    (hw : (-1 : ℤ) + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      [((1 : ℤˣ), (0 : Fin 1), 1), ((-1 : ℤˣ), (0 : Fin 1), 1)] = -1)
    (hw' : (-1 : ℤ) + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      [((-1 : ℤˣ), (0 : Fin 1), 1), ((1 : ℤˣ), (0 : Fin 1), 1)] = -1) :
    divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0, 1), (-1, 0, 1)] (-1) (-1)
        hw -
      divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(-1, 0, 1), (1, 0, 1)] (-1) (-1)
        hw' =
      -one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (-1) :=
  AUdotOver.sl2_commutator_neg_one (RatFunc ℚ) Udot.indeterminate C hw hw'

/-- The indeterminate `q` of `ℚ(q)` satisfies `q + q⁻¹ ≠ 0`. -/
theorem indeterminate_add_inv_ne_zero :
    (Udot.indeterminate : RatFunc ℚ) + ((Udot.indeterminate⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ≠ 0 := by
  have h2 := qInt_ne_zero Udot.indeterminate indeterminate_zpow_eq_one (n := 2) (by norm_num)
  rwa [qInt_two] at h2

/-- In `AU̇(sl₂)`: `(T + T⁻¹) E^(2) 1_lam = E E 1_lam`. -/
theorem sl2_two_smul_divided_square (hd : C.d 0 = 1) (lam mu : ℤ)
    (hw : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), (0 : Fin 1), 2)] = mu)
    (hw' : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      [((1 : ℤˣ), (0 : Fin 1), 1), ((1 : ℤˣ), (0 : Fin 1), 1)] = mu) :
    (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
        divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0, 2)] lam mu hw =
      divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0, 1), (1, 0, 1)] lam mu
        hw' :=
  AUdotOver.sl2_two_smul_divided_square (RatFunc ℚ) Udot.indeterminate C hd lam mu
    indeterminate_add_inv_ne_zero hw hw'

/-- In `AU̇(sl₂)` the product of `E 1_mu` and `E 1_lam` is `(T + T⁻¹) E^(2) 1_lam`. -/
theorem sl2_comp_E_E (hd : C.d 0 = 1) (lam mu nu : ℤ)
    (h1 : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), (0 : Fin 1), 1)] = mu)
    (h2 : mu + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), (0 : Fin 1), 1)] = nu)
    (h3 : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), (0 : Fin 1), 2)] = nu) :
    comp C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam mu nu
        (divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0, 1)] mu nu h2)
        (divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0, 1)] lam mu h1) =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
        divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0, 2)] lam nu h3 :=
  AUdotOver.sl2_comp_E_E (RatFunc ℚ) Udot.indeterminate C hd lam mu nu
    indeterminate_add_inv_ne_zero h1 h2 h3

/-- In rank one with symmetrizer `d = 2` the commutator relation is taken at `q²`: at the weight
`2`, `(E F - F E) 1_2 = (T² + T⁻²) 1_2`. -/
theorem rankOne_commutator_two (hd : C.d 0 = 2)
    (hw : (2 : ℤ) + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      [((1 : ℤˣ), (0 : Fin 1), 1), ((-1 : ℤˣ), (0 : Fin 1), 1)] = 2)
    (hw' : (2 : ℤ) + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      [((-1 : ℤˣ), (0 : Fin 1), 1), ((1 : ℤˣ), (0 : Fin 1), 1)] = 2) :
    divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0, 1), (-1, 0, 1)] 2 2 hw -
      divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(-1, 0, 1), (1, 0, 1)] 2 2 hw' =
      (LaurentPolynomial.T 2 + LaurentPolynomial.T (-2) : LaurentPolynomial ℤ) •
        one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 2 :=
  AUdotOver.rankOne_commutator_two (RatFunc ℚ) Udot.indeterminate C hd hw hw'

end RankOne

section Integrality

variable (C : CartanDatum (Fin 1))

/-- The integral form is smaller than `U̇`: in rank one a multiple `c 1_1` of the idempotent of
the weight `1`, with `c` in `ℚ(q)`, lies in `AU̇` exactly when `c` is the value at the
indeterminate `q` of a Laurent polynomial with integer coefficients. -/
theorem sl2_smul_one_mem_iff (c : RatFunc ℚ) :
    (∃ x : Hom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1 1,
        x.1 = c • (one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1).1) ↔
      ∃ f : LaurentPolynomial ℤ,
        LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
          (Units.mk0 RatFunc.X RatFunc.X_ne_zero) f = c :=
  AUdotOver.sl2_smul_one_mem_iff (RatFunc ℚ) Udot.indeterminate C c

/-- Half of the idempotent `1_1` does not lie in the integral form. -/
theorem sl2_half_one_not_mem :
    ¬ ∃ x : Hom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1 1,
      x.1 = (2 : RatFunc ℚ)⁻¹ • (one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1).1 := by
  intro hx
  obtain ⟨f, hf⟩ := (sl2_smul_one_mem_iff C _).1 hx
  exact UdotOver.ratFunc_laurentEval_ne_half f hf

/-- The Laurent polynomials act faithfully on the idempotents of the integral form in rank
one. -/
theorem sl2_smul_one_eq_zero_iff (lam : ℤ) (c : LaurentPolynomial ℤ) :
    c • one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam = 0 ↔ c = 0 := by
  constructor
  · intro h0
    have h2 : UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate c •
        UdotOver.one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (RatFunc ℚ)
          Udot.indeterminate lam = 0 := congrArg Subtype.val h0
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact UdotOver.ratFunc_laurentEval_injective (h3.trans (map_zero _).symm)
    · exact absurd h3 (UdotOver.rankOne_one_ne_zero _ C lam)
  · rintro rfl
    exact zero_smul _ _

end Integrality

section Ambient

variable (C : CartanDatum (Fin 1))

/-- In rank one the space `1_lam U̇ 1_lam` is not zero. -/
theorem sl2_udot_exists_ne_zero (lam : ℤ) :
    ∃ y : Udot.Hom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam lam, y ≠ 0 :=
  ⟨UdotOver.one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (RatFunc ℚ)
    Udot.indeterminate lam, UdotOver.rankOne_one_ne_zero _ C lam⟩

/-- In rank one the space `1_mu U̇ 1_lam` is zero when `mu - lam` is odd. -/
theorem sl2_udot_eq_zero_of_odd (lam mu : ℤ) (hodd : ¬ 2 ∣ mu - lam)
    (y : Udot.Hom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam mu) : y = 0 :=
  UdotOver.rankOne_hom_eq_zero_of_odd Udot.indeterminate C lam mu hodd y

/-- `U̇` is strictly bigger than its integral form: in rank one there is an element `y` of
`1_1 U̇ 1_1` with `2 y = 1_1`, and it does not lie in `1_1 (AU̇) 1_1`. -/
theorem sl2_udot_half_one :
    ∃ y : Udot.Hom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1 1,
      (2 : RatFunc ℚ) • y = (one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1).1 ∧
      ¬ ∃ x : Hom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1 1, x.1 = y := by
  refine ⟨(2 : RatFunc ℚ)⁻¹ • (one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1).1, ?_,
    sl2_half_one_not_mem C⟩
  exact (smul_smul (2 : RatFunc ℚ) (2 : RatFunc ℚ)⁻¹
    (UdotOver.one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (RatFunc ℚ)
      Udot.indeterminate 1)).trans (by rw [mul_inv_cancel₀ two_ne_zero, one_smul]; rfl)

end Ambient

section Product

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The commutator relation as a relation between products of the generators: in `AU̇`, with
`mu = lam - α_i` and `nu = lam + α_i`,
`(E_i 1_mu) (F_i 1_lam) - (F_i 1_nu) (E_i 1_lam) = [⟨h_i, lam⟩]_(q_i) 1_lam`. -/
theorem comp_E_F_sub_comp_F_E (i : I) (lam mu nu : X)
    (hF : lam + Udot.wtDiv α [((-1 : ℤˣ), i, 1)] = mu)
    (hE : mu + Udot.wtDiv α [((1 : ℤˣ), i, 1)] = lam)
    (hE' : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1)] = nu)
    (hF' : nu + Udot.wtDiv α [((-1 : ℤˣ), i, 1)] = lam) :
    comp C α h lam mu lam (divWord C α h [(1, i, 1)] mu lam hE)
        (divWord C α h [(-1, i, 1)] lam mu hF) -
      comp C α h lam nu lam (divWord C α h [(-1, i, 1)] nu lam hF')
        (divWord C α h [(1, i, 1)] lam nu hE') =
      qInt ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i) (h i lam) • one C α h lam := by
  have hw : lam + Udot.wtDiv α ([((1 : ℤˣ), i, 1)] ++ [((-1 : ℤˣ), i, 1)]) = lam := by
    rw [UdotOver.wtDiv_append, add_comm (Udot.wtDiv α _), ← add_assoc, hF, hE]
  have hw' : lam + Udot.wtDiv α ([((-1 : ℤˣ), i, 1)] ++ [((1 : ℤˣ), i, 1)]) = lam := by
    rw [UdotOver.wtDiv_append, add_comm (Udot.wtDiv α _), ← add_assoc, hE', hF']
  rw [comp_divWord_eq C α h lam mu lam _ _ hE hF hw,
    comp_divWord_eq C α h lam nu lam _ _ hF' hE' hw']
  exact commutator_relation C α h i lam hw hw'

/-- The product of divided powers of one generator: in `AU̇`,
`(E_i^(a) 1_mu) (E_i^(b) 1_lam) = [a + b choose a]_(q_i) E_i^(a + b) 1_lam`, and the same for
`F_i`, with the Gaussian binomial coefficient taken in `ℤ[T, T⁻¹]` at `T ^ d i`. -/
theorem comp_dividedPower_dividedPower (e : ℤˣ) (i : I) (a b : ℕ) (lam mu nu : X)
    (hb : lam + Udot.wtDiv α [(e, i, b)] = mu) (ha : mu + Udot.wtDiv α [(e, i, a)] = nu)
    (hab : lam + Udot.wtDiv α [(e, i, a + b)] = nu) :
    comp C α h lam mu nu (divWord C α h [(e, i, a)] mu nu ha)
        (divWord C α h [(e, i, b)] lam mu hb) =
      qBinomial ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i) (a + b) a •
        divWord C α h [(e, i, a + b)] lam nu hab := by
  have hw : lam + Udot.wtDiv α ([(e, i, a)] ++ [(e, i, b)]) = nu := by
    rw [UdotOver.wtDiv_append, add_comm (Udot.wtDiv α _), ← add_assoc, hb, ha]
  change AUdotOver.comp C α h (RatFunc ℚ) Udot.indeterminate lam mu nu
      (AUdotOver.divWord C α h (RatFunc ℚ) Udot.indeterminate [(e, i, a)] mu nu ha)
      (AUdotOver.divWord C α h (RatFunc ℚ) Udot.indeterminate [(e, i, b)] lam mu hb) =
    qBinomial ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i) (a + b) a •
      AUdotOver.divWord C α h (RatFunc ℚ) Udot.indeterminate [(e, i, a + b)] lam nu hab
  rw [AUdotOver.comp_divWord' C α h (RatFunc ℚ) Udot.indeterminate lam mu nu _ _ ha hb hw]
  apply AUdotOver.val_injective
  apply UdotOver.valₗ_injective
  rw [map_smul, AUdotOver.val_divWord, AUdotOver.val_divWord, UdotOver.laurent_smul_def,
    UdotOver.laurentEval_qBinomial, map_smul, UdotOver.valₗ_divWord, UdotOver.valₗ_divWord,
    ← UdotOver.mkFrom_smul, UdotOver.divWordFree_append, UdotOver.divWordFree_singleton,
    UdotOver.divWordFree_singleton, UdotOver.divWordFree_singleton,
    dividedPower_mul_dividedPower _ _ (qFactorial_ne_zero _
      (pow_zpow_eq_one _ indeterminate_zpow_eq_one (C.d_pos i).ne') (a + b))]

end Product

section ProductRankOne

variable (C : CartanDatum (Fin 1))

/-- The product of `AU̇` is not commutative: in `AU̇(sl₂)`, for a weight `lam ≠ 0`, the products
`(E 1_(lam - 2)) (F 1_lam)` and `(F 1_(lam + 2)) (E 1_lam)` are different elements of
`1_lam (AU̇) 1_lam`. -/
theorem sl2_comp_E_F_ne_comp_F_E (hd : C.d 0 = 1) (lam : ℤ) (hlam : lam ≠ 0) :
    comp C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam (lam - 2) lam
        (divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0, 1)] (lam - 2) lam
          (by simp [Udot.wtDiv]))
        (divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(-1, 0, 1)] lam (lam - 2)
          (by simp [Udot.wtDiv]; ring)) ≠
      comp C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam (lam + 2) lam
        (divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(-1, 0, 1)] (lam + 2) lam
          (by simp [Udot.wtDiv]))
        (divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0, 1)] lam (lam + 2)
          (by simp [Udot.wtDiv])) := by
  have hF : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((-1 : ℤˣ), (0 : Fin 1), 1)] =
      lam - 2 := by
    simp [Udot.wtDiv]
    ring
  have hE : lam - 2 + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), (0 : Fin 1), 1)] =
      lam := by
    simp [Udot.wtDiv]
  have hE' : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), (0 : Fin 1), 1)] =
      lam + 2 := by
    simp [Udot.wtDiv]
  have hF' : lam + 2 + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((-1 : ℤˣ), (0 : Fin 1), 1)] =
      lam := by
    simp [Udot.wtDiv]
  have hw : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      ([((1 : ℤˣ), (0 : Fin 1), 1)] ++ [((-1 : ℤˣ), (0 : Fin 1), 1)]) = lam := by
    rw [UdotOver.wtDiv_append, add_comm (Udot.wtDiv _ _), ← add_assoc, hF, hE]
  have hw' : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      ([((-1 : ℤˣ), (0 : Fin 1), 1)] ++ [((1 : ℤˣ), (0 : Fin 1), 1)]) = lam := by
    rw [UdotOver.wtDiv_append, add_comm (Udot.wtDiv _ _), ← add_assoc, hE', hF']
  rw [comp_divWord_eq C _ _ lam (lam - 2) lam _ _ hE hF hw,
    comp_divWord_eq C _ _ lam (lam + 2) lam _ _ hF' hE' hw']
  exact sl2_EF_ne_FE C hd lam hlam hw hw'

end ProductRankOne

section WeightSpaces

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The space `1_mu U̇ 1_lam` is zero unless `mu - lam` lies in the subgroup of the weights
generated by the simple roots: the generators `E_i 1_λ`, `F_i 1_λ` change the weight by `± α_i`. -/
theorem udot_eq_zero_of_not_mem_closure (lam mu : X)
    (hmu : mu - lam ∉ AddSubgroup.closure (Set.range α)) (y : Udot.Hom C α h lam mu) : y = 0 := by
  have hwt : ∀ v : List (ℤˣ × I), UdotOver.wt α v ∈ AddSubgroup.closure (Set.range α) := by
    intro v
    induction v with
    | nil => simp [UdotOver.wt]
    | cons s v ih =>
      have h1 : UdotOver.wt α (s :: v) = ((s.1 : ℤˣ) : ℤ) • α s.2 + UdotOver.wt α v := by
        simp [UdotOver.wt]
      rw [h1]
      exact add_mem (zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self s.2)) _) ih
  have hbot : UdotOver.homSubmodule C α h (RatFunc ℚ) Udot.indeterminate lam mu = ⊥ := by
    rw [UdotOver.homSubmodule, Submodule.span_eq_bot]
    rintro x ⟨v, hv, -⟩
    exact absurd (by rw [← hv, add_sub_cancel_left]; exact hwt v) hmu
  have hy : y.1 ∈ (⊥ : Submodule (RatFunc ℚ)
      (UdotOver.From C α h (RatFunc ℚ) Udot.indeterminate lam)) := by
    rw [← hbot]
    exact y.2
  exact Subtype.ext ((Submodule.mem_bot _).mp hy)

/-- In `U̇` the idempotent `1_lam` is a combination over `ℚ(q)` of `E_i F_i 1_lam` and
`F_i E_i 1_lam` whenever `⟨h_i, lam⟩ ≠ 0`: it is `[⟨h_i, lam⟩]_(q_i)⁻¹ (E_i F_i - F_i E_i) 1_lam`,
the quantum integer being invertible in `ℚ(q)`. -/
theorem udot_one_mem_span (i : I) (lam : X) (hlam : h i lam ≠ 0)
    (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), i, 1)] = lam)
    (hw' : lam + Udot.wtDiv α [((-1 : ℤˣ), i, 1), ((1 : ℤˣ), i, 1)] = lam) :
    (one C α h lam).1 ∈ Submodule.span (RatFunc ℚ)
      ({(divWord C α h [(1, i, 1), (-1, i, 1)] lam lam hw).1,
        (divWord C α h [(-1, i, 1), (1, i, 1)] lam lam hw').1} :
        Set (Udot.Hom C α h lam lam)) := by
  have aux : ∀ (a b o : Udot.Hom C α h lam lam) (c : RatFunc ℚ), c ≠ 0 → a - b = c • o →
      o ∈ Submodule.span (RatFunc ℚ) ({a, b} : Set (Udot.Hom C α h lam lam)) := by
    intro a b o c hc hab
    refine Submodule.mem_span_pair.mpr ⟨c⁻¹, -c⁻¹, ?_⟩
    rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, hab, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hrel := congrArg (AUdotOver.val C α h (RatFunc ℚ) Udot.indeterminate lam lam)
    (AUdotOver.commutator_relation C α h (RatFunc ℚ) Udot.indeterminate i lam hw hw')
  rw [map_sub, map_smul, UdotOver.laurent_smul_def, UdotOver.laurentEval_qInt] at hrel
  exact aux _ _ _ _ (qInt_ne_zero _
    (pow_zpow_eq_one _ indeterminate_zpow_eq_one (C.d_pos i).ne') hlam) hrel

end WeightSpaces

section WeightSpacesRankOne

variable (C : CartanDatum (Fin 1))

/-- In rank one the space `1_mu U̇ 1_lam` is not zero exactly when `mu - lam` is even: it
contains a power of `E` or of `F`, which is not zero. -/
theorem sl2_udot_exists_ne_zero_iff (lam mu : ℤ) :
    (∃ y : Udot.Hom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam mu, y ≠ 0) ↔
      2 ∣ mu - lam := by
  constructor
  · rintro ⟨y, hy⟩
    by_contra hodd
    exact hy (sl2_udot_eq_zero_of_odd C lam mu hodd y)
  · rintro ⟨c, hc⟩
    rcases le_total 0 c with h0 | h0
    · have hw : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
          (List.replicate c.toNat ((1 : ℤˣ), (0 : Fin 1), 1)) = mu := by
        rw [UdotOver.wtDiv_replicate]
        simp [Udot.wtDiv]
        omega
      exact ⟨_, UdotOver.rankOne_divWord_E_ne_zero Udot.indeterminate C c.toNat lam mu hw⟩
    · have hw : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
          (List.replicate (-c).toNat ((-1 : ℤˣ), (0 : Fin 1), 1)) = mu := by
        rw [UdotOver.wtDiv_replicate]
        simp [Udot.wtDiv]
        omega
      exact ⟨_, UdotOver.rankOne_divWord_F_ne_zero Udot.indeterminate C (-c).toNat lam mu hw⟩

end WeightSpacesRankOne

section RankTwo

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The quantum Serre relations of `AU̇` in divided powers: for `i ≠ j` and `n = 1 - a i j`,
`∑_l (-1)^l E_i^(n-l) E_j E_i^(l) 1_lam = 0`, and the same for the `F`s. -/
theorem serre_relation_dividedPower (e : ℤˣ) {i j : I} (hij : i ≠ j) (n : ℕ)
    (hn : C.serreExp i j = n) (lam mu : X)
    (hw : ∀ l : Fin (n + 1),
      lam + Udot.wtDiv α [(e, i, n - l), (e, j, 1), (e, i, (l : ℕ))] = mu) :
    ∑ l : Fin (n + 1), (-1 : ℤ) ^ (l : ℕ) •
      divWord C α h [(e, i, n - l), (e, j, 1), (e, i, (l : ℕ))] lam mu (hw l) = 0 := by
  subst hn
  refine AUdotOver.serre_relation_dividedPower C α h (RatFunc ℚ) Udot.indeterminate e hij
    (fun n hn hv => hn ?_) lam mu hw
  rw [← zpow_natCast] at hv
  exact_mod_cast pow_zpow_eq_one _ indeterminate_zpow_eq_one (C.d_pos i).ne' n hv

/-- For a root datum and `i ≠ j` with `a i j ≠ 0`, the generators `E_i` and `E_j` do not commute:
`E_i E_j 1_lam ≠ E_j E_i 1_lam` in `AU̇`.  The two elements are separated by Lusztig's form. -/
theorem E_E_ne_of_cartan_ne_zero (hα : ∀ i j, h i (α j) = C.cartan i j) {i j : I} (hij : i ≠ j)
    (ha : C.cartan i j ≠ 0) (lam mu : X)
    (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1), ((1 : ℤˣ), j, 1)] = mu)
    (hw' : lam + Udot.wtDiv α [((1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1)] = mu) :
    divWord C α h [(1, i, 1), (1, j, 1)] lam mu hw ≠
      divWord C α h [(1, j, 1), (1, i, 1)] lam mu hw' := fun heq =>
  Udot.divWord_pos_pos_ne C α h hα hij ha lam mu hw hw' (congrArg Subtype.val heq)

/-- For `i ≠ j` with `a i j = 0` the quantum Serre relation has exponent `1` and says that `E_i`
and `E_j` commute: `E_i E_j 1_lam = E_j E_i 1_lam` in `AU̇`. -/
theorem E_E_eq_of_cartan_eq_zero {i j : I} (hij : i ≠ j) (ha : C.cartan i j = 0) (lam mu : X)
    (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1), ((1 : ℤˣ), j, 1)] = mu)
    (hw' : lam + Udot.wtDiv α [((1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1)] = mu) :
    divWord C α h [(1, i, 1), (1, j, 1)] lam mu hw =
      divWord C α h [(1, j, 1), (1, i, 1)] lam mu hw' := by
  have hn : C.serreExp i j = 1 := by rw [CartanDatum.serreExp, ha]; rfl
  have hS := UdotOver.qSerre_mem_relIdeal C α h (RatFunc ℚ) Udot.indeterminate 1 hij lam
  rw [hn, qSerre, Finset.sum_range_succ, Finset.sum_range_one, qBinomial_zero_right,
    qBinomial_self] at hS
  simp only [pow_zero, pow_one, mul_one, one_smul, Nat.sub_zero, Nat.sub_self, one_mul,
    neg_smul] at hS
  rw [← sub_eq_add_neg, ← UdotOver.mkFrom_eq_zero_iff, map_sub, sub_eq_zero] at hS
  refine Subtype.ext (Subtype.ext ?_)
  change UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam _ =
    UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam _
  simpa [UdotOver.divWordFree, dividedPower_one] using hS

/-- In `AU̇(𝔰𝔩₃)`, with the weights `ℤ²` given by their values on the two simple coroots and the
simple roots the columns `(2, -1)`, `(-1, 2)` of the Cartan matrix:
`E_1 E_2 1_lam ≠ E_2 E_1 1_lam`. -/
theorem typeA2_E_E_ne (lam mu : Fin 2 → ℤ)
    (hw : lam + Udot.wtDiv (fun j i : Fin 2 => (CartanDatum.typeA 2).cartan i j)
      [((1 : ℤˣ), (0 : Fin 2), 1), ((1 : ℤˣ), (1 : Fin 2), 1)] = mu)
    (hw' : lam + Udot.wtDiv (fun j i : Fin 2 => (CartanDatum.typeA 2).cartan i j)
      [((1 : ℤˣ), (1 : Fin 2), 1), ((1 : ℤˣ), (0 : Fin 2), 1)] = mu) :
    divWord (CartanDatum.typeA 2) (fun j i : Fin 2 => (CartanDatum.typeA 2).cartan i j)
        (fun i => Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) i) [(1, 0, 1), (1, 1, 1)] lam mu hw ≠
      divWord (CartanDatum.typeA 2) (fun j i : Fin 2 => (CartanDatum.typeA 2).cartan i j)
        (fun i => Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) i) [(1, 1, 1), (1, 0, 1)] lam mu hw' :=
  E_E_ne_of_cartan_ne_zero _ _ _ (fun _ _ => rfl) (by decide) (by decide) lam mu hw hw'

/-- The simple roots of the root data on two indices used in the tests with numerals: the weights
are `ℤ²`, a weight being given by its values on the two simple coroots, and the simple root
`α_j` is the `j`-th column `(a_0j, a_1j)` of the Cartan matrix. -/
def columnRoots (C : CartanDatum (Fin 2)) : Fin 2 → Fin 2 → ℤ := fun j i => C.cartan i j

/-- The simple coroots of these root data: the two coordinates of `ℤ²`. -/
def coordCoroots : Fin 2 → (Fin 2 → ℤ) →+ ℤ := fun i => Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) i

/-- With the column roots and the coordinate coroots, `⟨h_i, α_j⟩ = a_ij`: a root datum. -/
theorem coordCoroots_columnRoots (C : CartanDatum (Fin 2)) (i j : Fin 2) :
    coordCoroots i (columnRoots C j) = C.cartan i j :=
  rfl

/-- The quantum Serre relation of `AU̇(𝔰𝔩₃)`, of exponent `2`:
`E_1^(2) E_2 1_lam - E_1 E_2 E_1 1_lam + E_2 E_1^(2) 1_lam = 0`. -/
theorem typeA2_serre (lam mu : Fin 2 → ℤ)
    (hw₀ : lam + Udot.wtDiv (columnRoots (CartanDatum.typeA 2))
      [((1 : ℤˣ), (0 : Fin 2), 2), ((1 : ℤˣ), (1 : Fin 2), 1)] = mu) :
    divWord (CartanDatum.typeA 2) (columnRoots (CartanDatum.typeA 2))
        coordCoroots [(1, 0, 2), (1, 1, 1)] lam mu hw₀ -
      divWord (CartanDatum.typeA 2) (columnRoots (CartanDatum.typeA 2))
        coordCoroots [(1, 0, 1), (1, 1, 1), (1, 0, 1)]
        lam mu
        (by rw [← hw₀]; simp [Udot.wtDiv]; ring) +
      divWord (CartanDatum.typeA 2) (columnRoots (CartanDatum.typeA 2))
        coordCoroots [(1, 1, 1), (1, 0, 2)] lam mu
        (by rw [← hw₀]; simp [Udot.wtDiv]; ring) =
      0 := by
  have hw₁ : lam + Udot.wtDiv (columnRoots (CartanDatum.typeA 2))
      [((1 : ℤˣ), (0 : Fin 2), 1), ((1 : ℤˣ), (1 : Fin 2), 1), ((1 : ℤˣ), (0 : Fin 2), 1)] =
      mu := by
    rw [← hw₀]
    simp [Udot.wtDiv]
    ring
  have hw₂ : lam + Udot.wtDiv (columnRoots (CartanDatum.typeA 2))
      [((1 : ℤˣ), (1 : Fin 2), 1), ((1 : ℤˣ), (0 : Fin 2), 2)] =
      mu := by
    rw [← hw₀]
    simp [Udot.wtDiv]
    ring
  have hw : ∀ l : Fin (2 + 1),
      lam + Udot.wtDiv (columnRoots (CartanDatum.typeA 2))
        [((1 : ℤˣ), (0 : Fin 2), 2 - l), ((1 : ℤˣ), (1 : Fin 2), 1),
          ((1 : ℤˣ), (0 : Fin 2), (l : ℕ))] = mu := by
    intro l
    fin_cases l
    · rw [← hw₀]
      simp [Udot.wtDiv]
    · exact hw₁
    · rw [← hw₂]
      simp [Udot.wtDiv]
  have key := serre_relation_dividedPower (CartanDatum.typeA 2)
    (columnRoots (CartanDatum.typeA 2))
    coordCoroots 1 (i := 0) (j := 1) (by decide) 2
    (by decide) lam mu hw
  rw [Fin.sum_univ_three] at key
  have e₀ : divWord (CartanDatum.typeA 2) (columnRoots (CartanDatum.typeA 2))
      coordCoroots
      [(1, 0, 2 - ((0 : Fin (2 + 1)) : ℕ)), (1, 1, 1), (1, 0, ((0 : Fin (2 + 1)) : ℕ))] lam mu
      (hw 0) = divWord (CartanDatum.typeA 2)
      (columnRoots (CartanDatum.typeA 2))
      coordCoroots [(1, 0, 2), (1, 1, 1)] lam mu hw₀ :=
    Subtype.ext (Subtype.ext (congrArg (UdotOver.mkFrom _ _ _ (RatFunc ℚ) Udot.indeterminate lam)
      (by simp [UdotOver.divWordFree, dividedPower_zero])))
  have e₂ : divWord (CartanDatum.typeA 2) (columnRoots (CartanDatum.typeA 2))
      coordCoroots
      [(1, 0, 2 - ((2 : Fin (2 + 1)) : ℕ)), (1, 1, 1), (1, 0, ((2 : Fin (2 + 1)) : ℕ))] lam mu
      (hw 2) = divWord (CartanDatum.typeA 2)
      (columnRoots (CartanDatum.typeA 2))
      coordCoroots [(1, 1, 1), (1, 0, 2)] lam mu hw₂ :=
    Subtype.ext (Subtype.ext (congrArg (UdotOver.mkFrom _ _ _ (RatFunc ℚ) Udot.indeterminate lam)
      (by simp [UdotOver.divWordFree, dividedPower_zero])))
  rw [e₀, e₂] at key
  rw [← key]
  simp [sub_eq_add_neg]

/-- The quantum Serre relation of `AU̇` in type `B₂` for the short simple root `α_1` and the long
simple root `α_2`, where `a_12 = -2`: it has exponent `3`,
`E_1^(3) E_2 1_lam - E_1^(2) E_2 E_1 1_lam + E_1 E_2 E_1^(2) 1_lam - E_2 E_1^(3) 1_lam = 0`.  The
weights are `ℤ²`, given by their values on the simple coroots, and the simple roots are the
columns `(2, -1)`, `(-2, 2)` of the Cartan matrix. -/
theorem typeB2_serre_short (lam mu : Fin 2 → ℤ)
    (hw₀ : lam + Udot.wtDiv (columnRoots CartanDatum.typeB2)
      [((1 : ℤˣ), (0 : Fin 2), 3), ((1 : ℤˣ), (1 : Fin 2), 1)] = mu) :
    divWord CartanDatum.typeB2 (columnRoots CartanDatum.typeB2)
        coordCoroots [(1, 0, 3), (1, 1, 1)] lam mu hw₀ -
      divWord CartanDatum.typeB2 (columnRoots CartanDatum.typeB2)
        coordCoroots [(1, 0, 2), (1, 1, 1), (1, 0, 1)]
        lam mu
        (by rw [← hw₀]; simp [Udot.wtDiv]; ring) +
      divWord CartanDatum.typeB2 (columnRoots CartanDatum.typeB2)
        coordCoroots [(1, 0, 1), (1, 1, 1), (1, 0, 2)]
        lam mu
        (by rw [← hw₀]; simp [Udot.wtDiv]; ring) -
      divWord CartanDatum.typeB2 (columnRoots CartanDatum.typeB2)
        coordCoroots [(1, 1, 1), (1, 0, 3)] lam mu
        (by rw [← hw₀]; simp [Udot.wtDiv]; ring) =
      0 := by
  have hw₁ : lam + Udot.wtDiv (columnRoots CartanDatum.typeB2)
      [((1 : ℤˣ), (0 : Fin 2), 2), ((1 : ℤˣ), (1 : Fin 2), 1), ((1 : ℤˣ), (0 : Fin 2), 1)] =
      mu := by
    rw [← hw₀]
    simp [Udot.wtDiv]
    ring
  have hw₂ : lam + Udot.wtDiv (columnRoots CartanDatum.typeB2)
      [((1 : ℤˣ), (0 : Fin 2), 1), ((1 : ℤˣ), (1 : Fin 2), 1), ((1 : ℤˣ), (0 : Fin 2), 2)] =
      mu := by
    rw [← hw₀]
    simp [Udot.wtDiv]
    ring
  have hw₃ : lam + Udot.wtDiv (columnRoots CartanDatum.typeB2)
      [((1 : ℤˣ), (1 : Fin 2), 1), ((1 : ℤˣ), (0 : Fin 2), 3)] = mu := by
    rw [← hw₀]
    simp [Udot.wtDiv]
    ring
  have hw : ∀ l : Fin (3 + 1),
      lam + Udot.wtDiv (columnRoots CartanDatum.typeB2)
        [((1 : ℤˣ), (0 : Fin 2), 3 - l), ((1 : ℤˣ), (1 : Fin 2), 1),
          ((1 : ℤˣ), (0 : Fin 2), (l : ℕ))] = mu := by
    intro l
    fin_cases l
    · rw [← hw₀]
      simp [Udot.wtDiv]
    · exact hw₁
    · exact hw₂
    · rw [← hw₃]
      simp [Udot.wtDiv]
  have key := serre_relation_dividedPower CartanDatum.typeB2
    (columnRoots CartanDatum.typeB2)
    coordCoroots 1 (i := 0) (j := 1) (by decide) 3
    (by decide) lam mu hw
  rw [Fin.sum_univ_four] at key
  have e₀ : divWord CartanDatum.typeB2 (columnRoots CartanDatum.typeB2)
      coordCoroots
      [(1, 0, 3 - ((0 : Fin (3 + 1)) : ℕ)), (1, 1, 1), (1, 0, ((0 : Fin (3 + 1)) : ℕ))] lam mu
      (hw 0) = divWord CartanDatum.typeB2 (columnRoots CartanDatum.typeB2)
      coordCoroots [(1, 0, 3), (1, 1, 1)] lam mu hw₀ :=
    Subtype.ext (Subtype.ext (congrArg (UdotOver.mkFrom _ _ _ (RatFunc ℚ) Udot.indeterminate lam)
      (by simp [UdotOver.divWordFree, dividedPower_zero])))
  have e₃ : divWord CartanDatum.typeB2 (columnRoots CartanDatum.typeB2)
      coordCoroots
      [(1, 0, 3 - ((3 : Fin (3 + 1)) : ℕ)), (1, 1, 1), (1, 0, ((3 : Fin (3 + 1)) : ℕ))] lam mu
      (hw 3) = divWord CartanDatum.typeB2 (columnRoots CartanDatum.typeB2)
      coordCoroots [(1, 1, 1), (1, 0, 3)] lam mu hw₃ :=
    Subtype.ext (Subtype.ext (congrArg (UdotOver.mkFrom _ _ _ (RatFunc ℚ) Udot.indeterminate lam)
      (by simp [UdotOver.divWordFree, dividedPower_zero])))
  rw [e₀, e₃] at key
  rw [← key]
  simp [sub_eq_add_neg, pow_succ]

/-- The quantum Serre relation of `AU̇` in type `B₂` for the long simple root `α_2` and the short
simple root `α_1`, where `a_21 = -1`: it has exponent `2`,
`E_2^(2) E_1 1_lam - E_2 E_1 E_2 1_lam + E_1 E_2^(2) 1_lam = 0`, the divided square being taken at
`q_2 = q²`. -/
theorem typeB2_serre_long (lam mu : Fin 2 → ℤ)
    (hw₀ : lam + Udot.wtDiv (columnRoots CartanDatum.typeB2)
      [((1 : ℤˣ), (1 : Fin 2), 2), ((1 : ℤˣ), (0 : Fin 2), 1)] = mu) :
    divWord CartanDatum.typeB2 (columnRoots CartanDatum.typeB2)
        coordCoroots [(1, 1, 2), (1, 0, 1)] lam mu hw₀ -
      divWord CartanDatum.typeB2 (columnRoots CartanDatum.typeB2)
        coordCoroots [(1, 1, 1), (1, 0, 1), (1, 1, 1)]
        lam mu
        (by rw [← hw₀]; simp [Udot.wtDiv]; ring) +
      divWord CartanDatum.typeB2 (columnRoots CartanDatum.typeB2)
        coordCoroots [(1, 0, 1), (1, 1, 2)] lam mu
        (by rw [← hw₀]; simp [Udot.wtDiv]; ring) =
      0 := by
  have hw₁ : lam + Udot.wtDiv (columnRoots CartanDatum.typeB2)
      [((1 : ℤˣ), (1 : Fin 2), 1), ((1 : ℤˣ), (0 : Fin 2), 1), ((1 : ℤˣ), (1 : Fin 2), 1)] =
      mu := by
    rw [← hw₀]
    simp [Udot.wtDiv]
    ring
  have hw₂ : lam + Udot.wtDiv (columnRoots CartanDatum.typeB2)
      [((1 : ℤˣ), (0 : Fin 2), 1), ((1 : ℤˣ), (1 : Fin 2), 2)] = mu := by
    rw [← hw₀]
    simp [Udot.wtDiv]
    ring
  have hw : ∀ l : Fin (2 + 1),
      lam + Udot.wtDiv (columnRoots CartanDatum.typeB2)
        [((1 : ℤˣ), (1 : Fin 2), 2 - l), ((1 : ℤˣ), (0 : Fin 2), 1),
          ((1 : ℤˣ), (1 : Fin 2), (l : ℕ))] = mu := by
    intro l
    fin_cases l
    · rw [← hw₀]
      simp [Udot.wtDiv]
    · exact hw₁
    · rw [← hw₂]
      simp [Udot.wtDiv]
  have key := serre_relation_dividedPower CartanDatum.typeB2
    (columnRoots CartanDatum.typeB2)
    coordCoroots 1 (i := 1) (j := 0) (by decide) 2
    (by decide) lam mu hw
  rw [Fin.sum_univ_three] at key
  have e₀ : divWord CartanDatum.typeB2 (columnRoots CartanDatum.typeB2)
      coordCoroots
      [(1, 1, 2 - ((0 : Fin (2 + 1)) : ℕ)), (1, 0, 1), (1, 1, ((0 : Fin (2 + 1)) : ℕ))] lam mu
      (hw 0) = divWord CartanDatum.typeB2 (columnRoots CartanDatum.typeB2)
      coordCoroots [(1, 1, 2), (1, 0, 1)] lam mu hw₀ :=
    Subtype.ext (Subtype.ext (congrArg (UdotOver.mkFrom _ _ _ (RatFunc ℚ) Udot.indeterminate lam)
      (by simp [UdotOver.divWordFree, dividedPower_zero])))
  have e₂ : divWord CartanDatum.typeB2 (columnRoots CartanDatum.typeB2)
      coordCoroots
      [(1, 1, 2 - ((2 : Fin (2 + 1)) : ℕ)), (1, 0, 1), (1, 1, ((2 : Fin (2 + 1)) : ℕ))] lam mu
      (hw 2) = divWord CartanDatum.typeB2 (columnRoots CartanDatum.typeB2)
      coordCoroots [(1, 0, 1), (1, 1, 2)] lam mu hw₂ :=
    Subtype.ext (Subtype.ext (congrArg (UdotOver.mkFrom _ _ _ (RatFunc ℚ) Udot.indeterminate lam)
      (by simp [UdotOver.divWordFree, dividedPower_zero])))
  rw [e₀, e₂] at key
  rw [← key]
  simp [sub_eq_add_neg]

end RankTwo

section Commutation

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The commutation formula for divided powers in `AU̇`:
`E_i^(a) F_i^(b) 1_lam = ∑_t [a - b + ⟨h_i, lam⟩ choose t]_(q_i) F_i^(b-t) E_i^(a-t) 1_lam`,
the sum over `0 ≤ t ≤ min a b`, with the Gaussian binomial coefficients, whose upper argument is
an integer, taken in `ℤ[T, T⁻¹]` at `T ^ d i`. -/
theorem divWord_E_F (i : I) (a b : ℕ) (lam mu : X)
    (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, a), ((-1 : ℤˣ), i, b)] = mu)
    (hw' : ∀ t : Fin (min a b + 1),
      lam + Udot.wtDiv α [((-1 : ℤˣ), i, b - t), ((1 : ℤˣ), i, a - t)] = mu) :
    divWord C α h [(1, i, a), (-1, i, b)] lam mu hw =
      ∑ t : Fin (min a b + 1),
        qBinomialInt ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i)
            ((a : ℤ) - b + h i lam) t •
          divWord C α h [(-1, i, b - t), (1, i, a - t)] lam mu (hw' t) :=
  AUdotOver.divWord_E_F C α h (RatFunc ℚ) Udot.indeterminate indeterminate_zpow_eq_one i a b lam
    mu hw hw'

/-- The mirror commutation formula for divided powers in `AU̇`:
`F_i^(a) E_i^(b) 1_lam = ∑_t [a - b - ⟨h_i, lam⟩ choose t]_(q_i) E_i^(b-t) F_i^(a-t) 1_lam`,
the sum over `0 ≤ t ≤ min a b`. -/
theorem divWord_F_E (i : I) (a b : ℕ) (lam mu : X)
    (hw : lam + Udot.wtDiv α [((-1 : ℤˣ), i, a), ((1 : ℤˣ), i, b)] = mu)
    (hw' : ∀ t : Fin (min a b + 1),
      lam + Udot.wtDiv α [((1 : ℤˣ), i, b - t), ((-1 : ℤˣ), i, a - t)] = mu) :
    divWord C α h [(-1, i, a), (1, i, b)] lam mu hw =
      ∑ t : Fin (min a b + 1),
        qBinomialInt ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i)
            ((a : ℤ) - b - h i lam) t •
          divWord C α h [(1, i, b - t), (-1, i, a - t)] lam mu (hw' t) :=
  AUdotOver.divWord_F_E C α h (RatFunc ℚ) Udot.indeterminate indeterminate_zpow_eq_one i a b lam
    mu hw hw'

/-- The commutation formula as a product in `AU̇`: `(E_i^(a) 1_mu) (F_i^(b) 1_lam)` is
`∑_t [a - b + ⟨h_i, lam⟩ choose t]_(q_i) F_i^(b-t) E_i^(a-t) 1_lam`, the sum over
`0 ≤ t ≤ min a b`. -/
theorem comp_divWord_E_F (i : I) (a b : ℕ) (lam mu nu : X)
    (hb : lam + Udot.wtDiv α [((-1 : ℤˣ), i, b)] = mu)
    (ha : mu + Udot.wtDiv α [((1 : ℤˣ), i, a)] = nu)
    (hw' : ∀ t : Fin (min a b + 1),
      lam + Udot.wtDiv α [((-1 : ℤˣ), i, b - t), ((1 : ℤˣ), i, a - t)] = nu) :
    comp C α h lam mu nu (divWord C α h [(1, i, a)] mu nu ha)
        (divWord C α h [(-1, i, b)] lam mu hb) =
      ∑ t : Fin (min a b + 1),
        qBinomialInt ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i)
            ((a : ℤ) - b + h i lam) t •
          divWord C α h [(-1, i, b - t), (1, i, a - t)] lam nu (hw' t) :=
  AUdotOver.comp_divWord_E_F C α h (RatFunc ℚ) Udot.indeterminate indeterminate_zpow_eq_one i a b
    lam mu nu hb ha hw'

/-- The mirror commutation formula as a product in `AU̇`: `(F_i^(a) 1_mu) (E_i^(b) 1_lam)` is
`∑_t [a - b - ⟨h_i, lam⟩ choose t]_(q_i) E_i^(b-t) F_i^(a-t) 1_lam`, the sum over
`0 ≤ t ≤ min a b`. -/
theorem comp_divWord_F_E (i : I) (a b : ℕ) (lam mu nu : X)
    (hb : lam + Udot.wtDiv α [((1 : ℤˣ), i, b)] = mu)
    (ha : mu + Udot.wtDiv α [((-1 : ℤˣ), i, a)] = nu)
    (hw' : ∀ t : Fin (min a b + 1),
      lam + Udot.wtDiv α [((1 : ℤˣ), i, b - t), ((-1 : ℤˣ), i, a - t)] = nu) :
    comp C α h lam mu nu (divWord C α h [(-1, i, a)] mu nu ha)
        (divWord C α h [(1, i, b)] lam mu hb) =
      ∑ t : Fin (min a b + 1),
        qBinomialInt ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i)
            ((a : ℤ) - b - h i lam) t •
          divWord C α h [(1, i, b - t), (-1, i, a - t)] lam nu (hw' t) :=
  AUdotOver.comp_divWord_F_E C α h (RatFunc ℚ) Udot.indeterminate indeterminate_zpow_eq_one i a b
    lam mu nu hb ha hw'

/-- `E_i^(2) F_i 1_lam = F_i E_i^(2) 1_lam + [⟨h_i, lam⟩ + 1]_(q_i) E_i 1_lam` in `AU̇`, the
quantum integer being taken in `ℤ[T, T⁻¹]` at `T ^ d i`. -/
theorem divWord_E_two_F (i : I) (lam mu : X)
    (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, 2), ((-1 : ℤˣ), i, 1)] = mu)
    (hw₁ : lam + Udot.wtDiv α [((-1 : ℤˣ), i, 1), ((1 : ℤˣ), i, 2)] = mu)
    (hw₂ : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1)] = mu) :
    divWord C α h [(1, i, 2), (-1, i, 1)] lam mu hw =
      divWord C α h [(-1, i, 1), (1, i, 2)] lam mu hw₁ +
        qInt ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i) (h i lam + 1) •
          divWord C α h [(1, i, 1)] lam mu hw₂ :=
  AUdotOver.divWord_E_two_F C α h (RatFunc ℚ) Udot.indeterminate indeterminate_zpow_eq_one i lam
    mu hw hw₁ hw₂

/-- `E_i F_i^(2) 1_lam = F_i^(2) E_i 1_lam + [⟨h_i, lam⟩ - 1]_(q_i) F_i 1_lam` in `AU̇`, the
quantum integer being taken in `ℤ[T, T⁻¹]` at `T ^ d i`. -/
theorem divWord_E_F_two (i : I) (lam mu : X)
    (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), i, 2)] = mu)
    (hw₁ : lam + Udot.wtDiv α [((-1 : ℤˣ), i, 2), ((1 : ℤˣ), i, 1)] = mu)
    (hw₂ : lam + Udot.wtDiv α [((-1 : ℤˣ), i, 1)] = mu) :
    divWord C α h [(1, i, 1), (-1, i, 2)] lam mu hw =
      divWord C α h [(-1, i, 2), (1, i, 1)] lam mu hw₁ +
        qInt ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i) (h i lam - 1) •
          divWord C α h [(-1, i, 1)] lam mu hw₂ :=
  AUdotOver.divWord_E_F_two C α h (RatFunc ℚ) Udot.indeterminate indeterminate_zpow_eq_one i lam
    mu hw hw₁ hw₂

end Commutation

section Bar

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The bar involution `ψ` on the integral form `AU̇`: the restriction to `1_mu (AU̇) 1_lam` of
the bar involution `Udot.bar` of `U̇`, which maps the integral form into itself. -/
noncomputable def bar (lam mu : X) (x : Hom C α h lam mu) : Hom C α h lam mu :=
  ⟨Udot.bar C α h lam mu x.1, bar_val_mem C α h lam mu x⟩

/-- The bar involution fixes the idempotents: `ψ(1_lam) = 1_lam`. -/
theorem bar_one (lam : X) : bar C α h lam lam (one C α h lam) = one C α h lam :=
  Subtype.ext (bar_val_one C α h lam)

/-- The bar involution fixes every product of divided powers: `ψ(E_w 1_lam) = E_w 1_lam`; in
particular `ψ(E_i 1_lam) = E_i 1_lam` and `ψ(F_i 1_lam) = F_i 1_lam`. -/
theorem bar_divWord (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + Udot.wtDiv α w = mu) :
    bar C α h lam mu (divWord C α h w lam mu hw) = divWord C α h w lam mu hw :=
  Subtype.ext (bar_val_divWord C α h w lam mu hw)

/-- The bar involution respects the product of `AU̇`: `ψ(x y) = ψ(x) ψ(y)`. -/
theorem bar_comp (lam mu nu : X) (x : Hom C α h mu nu) (y : Hom C α h lam mu) :
    bar C α h lam nu (comp C α h lam mu nu x y) =
      comp C α h lam mu nu (bar C α h mu nu x) (bar C α h lam mu y) :=
  Subtype.ext (bar_val_comp C α h lam mu nu x y)

/-- The bar involution is additive. -/
theorem bar_add (lam mu : X) (x y : Hom C α h lam mu) :
    bar C α h lam mu (x + y) = bar C α h lam mu x + bar C α h lam mu y :=
  Subtype.ext (map_add (Udot.bar C α h lam mu) x.1 y.1)

/-- The bar involution is antilinear: `ψ(c x) = c̄ ψ(x)` for a Laurent polynomial `c`, where
`c̄` is `c` with `T⁻¹` substituted for `T`. -/
theorem bar_smul (lam mu : X) (c : LaurentPolynomial ℤ) (x : Hom C α h lam mu) :
    bar C α h lam mu (c • x) = LaurentPolynomial.invert c • bar C α h lam mu x :=
  Subtype.ext (bar_val_smul C α h lam mu c x)

/-- The bar involution turns multiplication by `q` into multiplication by `q⁻¹`. -/
theorem bar_T_smul (lam mu : X) (x : Hom C α h lam mu) :
    bar C α h lam mu ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • x) =
      (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) • bar C α h lam mu x := by
  rw [bar_smul, LaurentPolynomial.invert_T]

/-- The bar involution is an involution: `ψ(ψ(x)) = x`. -/
theorem bar_bar (lam mu : X) (x : Hom C α h lam mu) :
    bar C α h lam mu (bar C α h lam mu x) = x :=
  Subtype.ext (bar_val_bar C α h lam mu x)

/-- In `AU̇(sl₂)` the bar involution is not the identity: `ψ(q 1_lam) = q⁻¹ 1_lam ≠ q 1_lam`. -/
theorem sl2_bar_ne (C : CartanDatum (Fin 1)) (lam : ℤ) :
    bar C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam lam
        ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) •
          one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam) ≠
      (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) •
        one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam := by
  rw [bar_T_smul, bar_one]
  intro h1
  have h2 : ((LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) - LaurentPolynomial.T 1) •
      one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam = 0 := by
    rw [sub_smul, h1, sub_self]
  have h3 := (sl2_smul_one_eq_zero_iff C lam _).1 h2
  have h4 := congrArg
    (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)) h3
  rw [map_sub, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T, map_zero,
    Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, Units.val_mk0] at h4
  norm_num at h4

end Bar

section Omega

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The involution `ω` on the integral form `AU̇`, from `1_mu (AU̇) 1_lam` to
`1_{-mu} (AU̇) 1_{-lam}`: the restriction of the linear map of `U̇` that exchanges `E_i` and `F_i`
in every product of generators, which is defined since this exchange maps the relations at the
weight `lam` to relations at `-lam`, and which maps the integral form into itself. -/
noncomputable def omega (lam mu : X) (x : Hom C α h lam mu) : Hom C α h (-lam) (-mu) :=
  ⟨UdotOver.omega C α h (RatFunc ℚ) Udot.indeterminate lam mu x.1,
    AUdotOver.omega_mem C α h (RatFunc ℚ) Udot.indeterminate lam mu x.2⟩

/-- `ω(1_lam) = 1_{-lam}`. -/
theorem omega_one (lam : X) : omega C α h lam lam (one C α h lam) = one C α h (-lam) :=
  Subtype.ext (UdotOver.omega_one C α h (RatFunc ℚ) Udot.indeterminate lam)

/-- `ω` sends a product of divided powers `E_w 1_lam` to the product of the divided powers of
the exchanged letters at `-lam`; in particular `ω(E_i^(a) 1_lam) = F_i^(a) 1_{-lam}` and
`ω(F_i^(a) 1_lam) = E_i^(a) 1_{-lam}`. -/
theorem omega_divWord (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + Udot.wtDiv α w = mu)
    (hw' : -lam + Udot.wtDiv α (w.map fun s => (-s.1, s.2)) = -mu) :
    omega C α h lam mu (divWord C α h w lam mu hw) =
      divWord C α h (w.map fun s => (-s.1, s.2)) (-lam) (-mu) hw' :=
  Subtype.ext (UdotOver.omega_divWord C α h (RatFunc ℚ) Udot.indeterminate w lam mu hw)

/-- `ω(E_i^(a) 1_lam) = F_i^(a) 1_{-lam}`. -/
theorem omega_dividedPower_E (i : I) (a : ℕ) (lam mu : X)
    (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, a)] = mu)
    (hw' : -lam + Udot.wtDiv α [((-1 : ℤˣ), i, a)] = -mu) :
    omega C α h lam mu (divWord C α h [(1, i, a)] lam mu hw) =
      divWord C α h [(-1, i, a)] (-lam) (-mu) hw' :=
  omega_divWord C α h [(1, i, a)] lam mu hw hw'

/-- `ω` respects the product of `AU̇`: `ω(x y) = ω(x) ω(y)`. -/
theorem omega_comp (lam mu nu : X) (x : Hom C α h mu nu) (y : Hom C α h lam mu) :
    omega C α h lam nu (comp C α h lam mu nu x y) =
      comp C α h (-lam) (-mu) (-nu) (omega C α h mu nu x) (omega C α h lam mu y) :=
  Subtype.ext (UdotOver.omega_comp C α h (RatFunc ℚ) Udot.indeterminate lam mu nu x.1 y.1)

/-- `ω` is linear over `ℤ[q, q⁻¹]`. -/
theorem omega_smul (lam mu : X) (c : LaurentPolynomial ℤ) (x : Hom C α h lam mu) :
    omega C α h lam mu (c • x) = c • omega C α h lam mu x :=
  Subtype.ext ((UdotOver.omega C α h (RatFunc ℚ) Udot.indeterminate lam mu).map_smul
    (UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate c) x.1)

/-- `ω` is additive. -/
theorem omega_add (lam mu : X) (x y : Hom C α h lam mu) :
    omega C α h lam mu (x + y) = omega C α h lam mu x + omega C α h lam mu y :=
  Subtype.ext ((UdotOver.omega C α h (RatFunc ℚ) Udot.indeterminate lam mu).map_add x.1 y.1)

end Omega

section Anti

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The anti-automorphism `τ = ψ ρ` on the integral form `AU̇`, from `1_mu (AU̇) 1_lam` to
`1_lam (AU̇) 1_mu`: the restriction of the map of `U̇` that applies first the linear
anti-involution `ρ`, which reverses products, fixes the idempotents and sends `E_i 1_λ` to
`q_i ^ (1 + ⟨h_i, λ⟩) 1_λ F_i` and `F_i 1_λ` to `q_i ^ (1 - ⟨h_i, λ⟩) 1_λ E_i`, and then the bar
involution `ψ`; it maps the integral form into itself. -/
noncomputable def tau (lam mu : X) (x : Hom C α h lam mu) : Hom C α h mu lam :=
  ⟨Udot.tau C α h lam mu x.1, tau_val_mem C α h lam mu x⟩

/-- `τ(1_lam) = 1_lam`. -/
theorem tau_one (lam : X) : tau C α h lam lam (one C α h lam) = one C α h lam :=
  Subtype.ext (tau_val_one C α h lam)

/-- `τ` reverses the product of `AU̇`: `τ(x y) = τ(y) τ(x)`. -/
theorem tau_comp (lam mu nu : X) (x : Hom C α h mu nu) (y : Hom C α h lam mu) :
    tau C α h lam nu (comp C α h lam mu nu x y) =
      comp C α h nu mu lam (tau C α h lam mu y) (tau C α h mu nu x) :=
  Subtype.ext (tau_val_comp C α h lam mu nu x y)

/-- `τ(1_{lam + α i} E_i 1_lam) = q_i ^ (-1 - ⟨h_i, lam⟩) 1_lam F_i 1_{lam + α i}`, where
`q_i = q ^ d i` and `q` is the variable `T`. -/
theorem tau_E (i : I) (lam mu : X) (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1)] = mu)
    (hw' : mu + Udot.wtDiv α [((-1 : ℤˣ), i, 1)] = lam) :
    tau C α h lam mu (divWord C α h [(1, i, 1)] lam mu hw) =
      (LaurentPolynomial.T ((C.d i : ℤ) * (-1 - h i lam)) : LaurentPolynomial ℤ) •
        divWord C α h [(-1, i, 1)] mu lam hw' :=
  Subtype.ext (tau_val_E C α h i lam mu hw hw')

/-- `τ(1_lam F_i 1_{lam + α i}) = q_i ^ (1 + ⟨h_i, lam⟩) 1_{lam + α i} E_i 1_lam`, where
`q_i = q ^ d i` and `q` is the variable `T`. -/
theorem tau_F (i : I) (lam mu : X) (hw : mu + Udot.wtDiv α [((-1 : ℤˣ), i, 1)] = lam)
    (hw' : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1)] = mu) :
    tau C α h mu lam (divWord C α h [(-1, i, 1)] mu lam hw) =
      (LaurentPolynomial.T ((C.d i : ℤ) * (1 + h i lam)) : LaurentPolynomial ℤ) •
        divWord C α h [(1, i, 1)] lam mu hw' :=
  Subtype.ext (tau_val_F C α h i lam mu hw hw')

/-- The value of `τ` on a divided power: `τ(E_i^(a) 1_lam)` is
`q_i ^ (-(a ^ 2 + a ⟨h_i, lam⟩)) F_i^(a) 1_{lam + a α i}`, and likewise for `F_i^(a) 1_lam` with
`-⟨h_i, lam⟩` in place of `⟨h_i, lam⟩`; so `τ` maps the generators of the integral form to
multiples of generators by powers of `q`. -/
theorem tau_dividedPower (e : ℤˣ) (i : I) (a : ℕ) (lam mu : X)
    (hw : lam + Udot.wtDiv α [(e, i, a)] = mu) (hw' : mu + Udot.wtDiv α [(-e, i, a)] = lam) :
    tau C α h lam mu (divWord C α h [(e, i, a)] lam mu hw) =
      (LaurentPolynomial.T (-((C.d i : ℤ) * ((a : ℤ) ^ 2 + a * (((e : ℤˣ) : ℤ) * h i lam)))) :
        LaurentPolynomial ℤ) • divWord C α h [(-e, i, a)] mu lam hw' :=
  Subtype.ext (tau_val_divWord_single C α h e i a lam mu hw hw')

/-- `τ` is antilinear: `τ(c x + y) = c̄ τ(x) + τ(y)` for a Laurent polynomial `c`, where `c̄` is
`c` with `T⁻¹` substituted for `T`. -/
theorem tau_smul_add (lam mu : X) (c : LaurentPolynomial ℤ) (x y : Hom C α h lam mu) :
    tau C α h lam mu (c • x + y) =
      LaurentPolynomial.invert c • tau C α h lam mu x + tau C α h lam mu y :=
  Subtype.ext (((Udot.tau C α h lam mu).map_add (c • x).1 y.1).trans
    (congrArg (· + Udot.tau C α h lam mu y.1) (tau_val_smul C α h lam mu c x)))

/-- `τ` is a bijection from `1_mu (AU̇) 1_lam` onto `1_lam (AU̇) 1_mu`: it is an
anti-automorphism of `AU̇`. -/
theorem tau_bijective (lam mu : X) : Function.Bijective (tau C α h lam mu) :=
  ⟨fun _ _ hxy => tau_val_injective C α h lam mu (congrArg Subtype.val hxy),
    fun y => (tau_val_surjective C α h lam mu y).imp fun _ hx => Subtype.ext hx⟩

/-- The map `σ` on the integral form `AU̇`, from `1_mu (AU̇) 1_lam` to
`1_{-lam} (AU̇) 1_{-mu}`: the restriction of the linear map of `U̇` that reverses the order of
the letters in every product of the generators `E_i`, `F_i`, which maps the integral form into
itself. -/
noncomputable def sigma (lam mu : X) (x : Hom C α h lam mu) : Hom C α h (-mu) (-lam) :=
  ⟨UdotOver.sigma C α h (RatFunc ℚ) Udot.indeterminate lam mu x.1,
    AUdotOver.sigma_mem C α h (RatFunc ℚ) Udot.indeterminate lam mu x.2⟩

/-- `σ` sends a product of divided powers `E_w 1_lam` in `1_mu (AU̇) 1_lam` to the product
`E_{w.reverse} 1_{-mu}` of the same divided powers in the reverse order; in particular
`σ(1_lam) = 1_{-lam}`, `σ(E_i 1_lam) = E_i 1_{-lam - α i}`, and `σ` reverses the products of
these elements. -/
theorem sigma_divWord (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + Udot.wtDiv α w = mu)
    (hw' : -mu + Udot.wtDiv α w.reverse = -lam) :
    sigma C α h lam mu (divWord C α h w lam mu hw) = divWord C α h w.reverse (-mu) (-lam) hw' :=
  Subtype.ext (UdotOver.sigma_divWord C α h (RatFunc ℚ) Udot.indeterminate w lam mu hw hw')

/-- `σ(1_lam) = 1_{-lam}`. -/
theorem sigma_one (lam : X) : sigma C α h lam lam (one C α h lam) = one C α h (-lam) :=
  Subtype.ext (UdotOver.antiHom_one C α h (RatFunc ℚ) Udot.indeterminate 1 _ lam (-lam) _ _)

/-- `σ` reverses the product of `AU̇`: `σ(x y) = σ(y) σ(x)`. -/
theorem sigma_comp (lam mu nu : X) (x : Hom C α h mu nu) (y : Hom C α h lam mu) :
    sigma C α h lam nu (comp C α h lam mu nu x y) =
      comp C α h (-nu) (-mu) (-lam) (sigma C α h lam mu y) (sigma C α h mu nu x) :=
  Subtype.ext (UdotOver.antiHom_comp C α h (RatFunc ℚ) Udot.indeterminate 1 _ lam mu nu
    (-lam) (-mu) (-nu) _ _ _ _ _ x.1 y.1)

/-- The anti-involution `ρ` on the integral form `AU̇`, from `1_mu (AU̇) 1_lam` to
`1_lam (AU̇) 1_mu`: the restriction of the linear anti-involution `ρ` of `U̇`, which maps the
integral form into itself. -/
noncomputable def rho (lam mu : X) (x : Hom C α h lam mu) : Hom C α h mu lam :=
  ⟨UdotOver.rho C α h (RatFunc ℚ) Udot.indeterminate lam mu x.1,
    AUdotOver.rho_mem C α h (RatFunc ℚ) Udot.indeterminate lam mu x.2⟩

/-- `ρ(1_lam) = 1_lam`. -/
theorem rho_one (lam : X) : rho C α h lam lam (one C α h lam) = one C α h lam :=
  Subtype.ext (UdotOver.rho_one C α h (RatFunc ℚ) Udot.indeterminate lam)

/-- `ρ` reverses the product of `AU̇`: `ρ(x y) = ρ(y) ρ(x)`. -/
theorem rho_comp (lam mu nu : X) (x : Hom C α h mu nu) (y : Hom C α h lam mu) :
    rho C α h lam nu (comp C α h lam mu nu x y) =
      comp C α h nu mu lam (rho C α h lam mu y) (rho C α h mu nu x) :=
  Subtype.ext (UdotOver.rho_comp C α h (RatFunc ℚ) Udot.indeterminate lam mu nu x.1 y.1)

/-- The value of `ρ` on a divided power: `ρ(E_i^(a) 1_lam)` is
`q_i ^ (a ^ 2 + a ⟨h_i, lam⟩) F_i^(a) 1_{lam + a α i}`, and likewise for `F_i^(a) 1_lam` with
`-⟨h_i, lam⟩` in place of `⟨h_i, lam⟩`; for `a = 1` these are the values
`ρ(E_i 1_lam) = q_i ^ (1 + ⟨h_i, lam⟩) 1_lam F_i` and
`ρ(F_i 1_lam) = q_i ^ (1 - ⟨h_i, lam⟩) 1_lam E_i`. -/
theorem rho_dividedPower (e : ℤˣ) (i : I) (a : ℕ) (lam mu : X)
    (hw : lam + Udot.wtDiv α [(e, i, a)] = mu) (hw' : mu + Udot.wtDiv α [(-e, i, a)] = lam) :
    rho C α h lam mu (divWord C α h [(e, i, a)] lam mu hw) =
      (LaurentPolynomial.T ((C.d i : ℤ) * ((a : ℤ) ^ 2 + a * (((e : ℤˣ) : ℤ) * h i lam))) :
        LaurentPolynomial ℤ) • divWord C α h [(-e, i, a)] mu lam hw' := by
  apply Subtype.ext
  change UdotOver.rho C α h (RatFunc ℚ) Udot.indeterminate lam mu
    (UdotOver.divWord C α h (RatFunc ℚ) Udot.indeterminate [(e, i, a)] lam mu hw) = _
  rw [UdotOver.rho_divWord_single C α h _ _ e i a lam mu hw hw', ← zpow_natCast, ← zpow_mul,
    ← UdotOver.T_smul]
  rfl

/-- `ρ` is an involution: `ρ(ρ(x)) = x`. -/
theorem rho_rho (lam mu : X) (x : Hom C α h lam mu) :
    rho C α h mu lam (rho C α h lam mu x) = x :=
  Subtype.ext (UdotOver.rho_rho C α h (RatFunc ℚ) Udot.indeterminate lam mu x.1)

/-- `ρ` is linear over `ℤ[q, q⁻¹]`: `ρ(c x + y) = c ρ(x) + ρ(y)`. -/
theorem rho_smul_add (lam mu : X) (c : LaurentPolynomial ℤ) (x y : Hom C α h lam mu) :
    rho C α h lam mu (c • x + y) = c • rho C α h lam mu x + rho C α h lam mu y :=
  Subtype.ext (((UdotOver.rho C α h (RatFunc ℚ) Udot.indeterminate lam mu).map_add
    (c • x).1 y.1).trans (congrArg
      (· + UdotOver.rho C α h (RatFunc ℚ) Udot.indeterminate lam mu y.1)
      ((UdotOver.rho C α h (RatFunc ℚ) Udot.indeterminate lam mu).map_smul
        (UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate c) x.1)))

/-- `σ` is linear over `ℤ[q, q⁻¹]`: `σ(c x + y) = c σ(x) + σ(y)`. -/
theorem sigma_smul_add (lam mu : X) (c : LaurentPolynomial ℤ) (x y : Hom C α h lam mu) :
    sigma C α h lam mu (c • x + y) = c • sigma C α h lam mu x + sigma C α h lam mu y :=
  Subtype.ext (((UdotOver.sigma C α h (RatFunc ℚ) Udot.indeterminate lam mu).map_add
    (c • x).1 y.1).trans (congrArg
      (· + UdotOver.sigma C α h (RatFunc ℚ) Udot.indeterminate lam mu y.1)
      ((UdotOver.sigma C α h (RatFunc ℚ) Udot.indeterminate lam mu).map_smul
        (UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate c) x.1)))

/-- `τ = ψ ρ`: the anti-automorphism `τ` is the anti-involution `ρ` followed by the bar
involution `ψ`. -/
theorem tau_eq_bar_rho (lam mu : X) (x : Hom C α h lam mu) :
    tau C α h lam mu x = bar C α h mu lam (rho C α h lam mu x) :=
  rfl

/-- `ρ(1_{lam + α i} E_i 1_lam) = q_i ^ (1 + ⟨h_i, lam⟩) 1_lam F_i 1_{lam + α i}`, where
`q_i = q ^ d i` and `q` is the variable `T`: the value of `ρ(E_i) = q_i K̃_i F_i` on the weight
space. -/
theorem rho_E (i : I) (lam mu : X) (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1)] = mu)
    (hw' : mu + Udot.wtDiv α [((-1 : ℤˣ), i, 1)] = lam) :
    rho C α h lam mu (divWord C α h [(1, i, 1)] lam mu hw) =
      (LaurentPolynomial.T ((C.d i : ℤ) * (1 + h i lam)) : LaurentPolynomial ℤ) •
        divWord C α h [(-1, i, 1)] mu lam hw' := by
  have h1 := congrArg (bar C α h mu lam) (tau_E C α h i lam mu hw hw')
  rw [tau_eq_bar_rho, bar_bar, bar_smul, LaurentPolynomial.invert_T, bar_divWord] at h1
  rw [h1]
  congr 2
  ring

/-- `ρ(1_lam F_i 1_{lam + α i}) = q_i ^ (-1 - ⟨h_i, lam⟩) 1_{lam + α i} E_i 1_lam`, where
`q_i = q ^ d i` and `q` is the variable `T`: the value of `ρ(F_i) = q_i K̃_{-i} E_i` on the
weight space. -/
theorem rho_F (i : I) (lam mu : X) (hw : mu + Udot.wtDiv α [((-1 : ℤˣ), i, 1)] = lam)
    (hw' : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1)] = mu) :
    rho C α h mu lam (divWord C α h [(-1, i, 1)] mu lam hw) =
      (LaurentPolynomial.T ((C.d i : ℤ) * (-1 - h i lam)) : LaurentPolynomial ℤ) •
        divWord C α h [(1, i, 1)] lam mu hw' := by
  have h1 := congrArg (bar C α h lam mu) (tau_F C α h i lam mu hw hw')
  rw [tau_eq_bar_rho, bar_bar, bar_smul, LaurentPolynomial.invert_T, bar_divWord] at h1
  rw [h1]
  congr 2
  ring

end Anti

section Form

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- For a root datum, Lusztig's form of `U̇` takes the value `1` on every idempotent:
`(1_lam, 1_lam) = 1`. -/
theorem form_one_one (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X) :
    Udot.form C α h lam lam (one C α h lam).1 (one C α h lam).1 = 1 := by
  have hw : lam + UdotOver.wt α ([] : List (ℤˣ × I)) = lam := by
    rw [UdotOver.wt_nil, add_zero]
  have h1 := (Udot.isLusztigForm_form hα).one_one lam hw
  have h2 : Udot.wordClass C α h lam lam [] hw = (one C α h lam).1 :=
    Subtype.ext (congrArg (UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam)
      (UdotOver.word_nil (RatFunc ℚ)))
  rw [h2] at h1
  exact h1

/-- For a root datum, Lusztig's form of `U̇` restricts on the products of the `E_i` to Lusztig's
form of the algebra `f`: `(E_w 1_lam, E_{w'} 1_lam) = (θ_w, θ_{w'})` for words `w`, `w'` in the
indices. -/
theorem form_divWord_pos (hα : ∀ i j, h i (α j) = C.cartan i j) (lam mu : X) (w w' : List I)
    (hw : lam + Udot.wtDiv α (w.map fun i => ((1 : ℤˣ), i, 1)) = mu)
    (hw' : lam + Udot.wtDiv α (w'.map fun i => ((1 : ℤˣ), i, 1)) = mu) :
    Udot.form C α h lam mu (divWord C α h (w.map fun i => (1, i, 1)) lam mu hw).1
        (divWord C α h (w'.map fun i => (1, i, 1)) lam mu hw').1 =
      LusztigFree.form C (LusztigFree.word w) (LusztigFree.word w') := by
  have e : ∀ v : List I, Udot.wtDiv α (v.map fun i => ((1 : ℤˣ), i, 1)) =
      UdotOver.wt α (v.map fun i => ((1 : ℤˣ), i)) := fun v => by
    induction v with
    | nil => simp [Udot.wtDiv, UdotOver.wt]
    | cons i v ih => simp_all [Udot.wtDiv, UdotOver.wt]
  have f : ∀ v : List I, UdotOver.divWordFree C (RatFunc ℚ) Udot.indeterminate
      (v.map fun i => ((1 : ℤˣ), i, 1)) =
      UdotOver.word (RatFunc ℚ) (v.map fun i => ((1 : ℤˣ), i)) := fun v => by
    induction v with
    | nil => simp [UdotOver.divWordFree, UdotOver.word]
    | cons i v ih => simp_all [UdotOver.divWordFree, UdotOver.word, dividedPower_one]
  have h1 := (Udot.isLusztigForm_form hα).restrict_pos lam mu w w'
    (by rw [← e]; exact hw) (by rw [← e]; exact hw')
  rw [← h1]
  congr 2 <;>
    exact Subtype.ext (congrArg (UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam) (f _))

end Form

section Order

/-- The simple roots `2` and `-2` of the affine Cartan datum `A₁⁽¹⁾` in the weights `ℤ`. -/
def affineRoots : Fin 2 → ℤ := ![2, -2]

/-- The simple coroots of the affine Cartan datum `A₁⁽¹⁾` on the weights `ℤ`: the identity and
its negative. -/
def affineCoroots : Fin 2 → ℤ →+ ℤ := ![AddMonoidHom.id ℤ, -AddMonoidHom.id ℤ]

/-- The simple coroots `affineCoroots` and the simple roots `affineRoots` pair to the Cartan
matrix `(2, -2; -2, 2)` of `A₁⁽¹⁾`: they form a root datum. -/
theorem affineCoroots_affineRoots (i j : Fin 2) :
    affineCoroots i (affineRoots j) = CartanDatum.affineA1.cartan i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The order of the factors matters in the product of `AU̇`, also inside one weight space
`1_lam (AU̇) 1_lam`.  For the affine Cartan datum `A₁⁽¹⁾` with the weights `ℤ`, the simple roots
`2` and `-2` and the simple coroots `id` and `-id`, the elements `E_0 E_1 1_lam` and
`E_1 E_0 1_lam` lie in `1_lam (AU̇) 1_lam`, and the product `(E_0 E_1 1_lam) (E_1 E_0 1_lam)`
is not `E_1 E_0 E_0 E_1 1_lam`, the product of the two in the other order. -/
theorem affineA1_comp_ne (lam : ℤ) :
    comp CartanDatum.affineA1 affineRoots affineCoroots lam lam lam
        (divWord CartanDatum.affineA1 affineRoots affineCoroots [(1, 0, 1), (1, 1, 1)] lam lam
          (by simp [Udot.wtDiv, affineRoots]))
        (divWord CartanDatum.affineA1 affineRoots affineCoroots [(1, 1, 1), (1, 0, 1)] lam lam
          (by simp [Udot.wtDiv, affineRoots])) ≠
      divWord CartanDatum.affineA1 affineRoots affineCoroots
        [(1, 1, 1), (1, 0, 1), (1, 0, 1), (1, 1, 1)] lam lam
        (by simp [Udot.wtDiv, affineRoots]) := by
  have h01 : lam + Udot.wtDiv affineRoots [((1 : ℤˣ), (0 : Fin 2), 1), (1, 1, 1)] = lam := by
    simp [Udot.wtDiv, affineRoots]
  have h10 : lam + Udot.wtDiv affineRoots [((1 : ℤˣ), (1 : Fin 2), 1), (1, 0, 1)] = lam := by
    simp [Udot.wtDiv, affineRoots]
  have hw : lam + Udot.wtDiv affineRoots
      [((1 : ℤˣ), (1 : Fin 2), 1), (1, 0, 1), (1, 0, 1), (1, 1, 1)] = lam := by
    simp [Udot.wtDiv, affineRoots]
  have hw' : lam + Udot.wtDiv affineRoots
      ([((1 : ℤˣ), (0 : Fin 2), 1), (1, 1, 1)] ++ [((1 : ℤˣ), (1 : Fin 2), 1), (1, 0, 1)]) =
      lam := by
    simp [Udot.wtDiv, affineRoots]
  rw [comp_divWord_eq CartanDatum.affineA1 affineRoots affineCoroots lam lam lam _ _ h01 h10 hw']
  intro heq
  exact Udot.divWord_pos_four_ne CartanDatum.affineA1 affineRoots affineCoroots
    affineCoroots_affineRoots (i := 0) (j := 1) (by decide) rfl rfl rfl rfl lam lam hw' hw
    (congrArg Subtype.val heq)

end Order

section LatticeDatum

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- For a root datum, `⟨h_i, α_j⟩ = a_ij`, the idempotents `1_lam` of `AU̇` are not zero: Lusztig's
form exists and takes the value `1` on `1_lam`. -/
theorem one_ne_zero_of_rootDatum (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X) :
    one C α h lam ≠ 0 := by
  obtain ⟨B, hB⟩ := Udot.exists_isLusztigForm C α h hα
  have hw : lam + UdotOver.wt α ([] : List (ℤˣ × I)) = lam := by
    rw [UdotOver.wt_nil, add_zero]
  have h1 := hB.one_one lam hw
  intro h0
  have h2 : Udot.wordClass C α h lam lam [] hw = (one C α h lam).1 :=
    Subtype.ext (congrArg (UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam)
      (UdotOver.word_nil (RatFunc ℚ)))
  rw [h2, h0] at h1
  change B lam lam 0 0 = 1 at h1
  rw [map_zero] at h1
  exact zero_ne_one h1

/-- The stated default of `U̇`: for families `α`, `h` with `⟨h_i, α_j⟩ ≠ a_ij` for some `i`, `j`,
which are not the simple roots and coroots of a root datum, every weight space `1_mu U̇ 1_lam` is
zero. -/
theorem udot_eq_zero_of_not_rootDatum (hα : ¬ ∀ i j, h i (α j) = C.cartan i j) (lam mu : X)
    (x : Udot.Hom C α h lam mu) : x = 0 := by
  obtain ⟨a, ha⟩ := UdotOver.mkFrom_surjective C α h (RatFunc ℚ) Udot.indeterminate lam x.1
  refine Subtype.ext (ha.symm.trans ?_)
  exact (UdotOver.mkFrom_eq_zero_iff C α h (RatFunc ℚ) Udot.indeterminate lam a).2
    (Submodule.subset_span (Or.inr hα))

/-- The stated default of `AU̇`: outside root data every weight space `1_mu (AU̇) 1_lam` is
zero. -/
theorem eq_zero_of_not_rootDatum (hα : ¬ ∀ i j, h i (α j) = C.cartan i j) (lam mu : X)
    (x : Hom C α h lam mu) : x = 0 :=
  Subtype.ext (udot_eq_zero_of_not_rootDatum C α h hα lam mu x.1)

/-- The idempotent `1_lam` of `AU̇` is not zero exactly for root data: when the simple coroots
and the simple roots pair to the Cartan matrix, `⟨h_i, α_j⟩ = a_ij`. -/
theorem one_ne_zero_iff_rootDatum (lam : X) :
    one C α h lam ≠ 0 ↔ ∀ i j, h i (α j) = C.cartan i j := by
  refine ⟨fun h1 => ?_, fun hα => one_ne_zero_of_rootDatum C α h hα lam⟩
  by_contra hα
  exact h1 (eq_zero_of_not_rootDatum C α h hα lam lam _)

/-- In rank one with weights `ℤ` and simple coroot the identity, the simple root `1` does not
give a root datum, since its pairing with the coroot is `1` and not `2`: the idempotents `1_lam`
vanish, while they do not for the simple root `2` (`sl2_one_ne_zero`). -/
theorem rankOne_one_eq_zero_of_root_one (C : CartanDatum (Fin 1)) (lam : ℤ) :
    one C (fun _ => (1 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam = 0 := by
  refine eq_zero_of_not_rootDatum C _ _ (fun hα => ?_) lam lam _
  have h1 := hα 0 0
  rw [C.cartan_diag] at h1
  exact absurd h1 (by decide)

/-- In rank one with weights `ℤ` and simple coroot the identity, the simple root `0` does not
give a root datum: the idempotent `1_0` vanishes. -/
theorem rankOne_one_eq_zero_of_root_zero (C : CartanDatum (Fin 1)) :
    one C (fun _ => (0 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 0 = 0 := by
  refine eq_zero_of_not_rootDatum C _ _ (fun hα => ?_) 0 0 _
  have h1 := hα 0 0
  rw [C.cartan_diag] at h1
  exact absurd h1 (by decide)

end LatticeDatum

end AUdot

end QuantumGroup

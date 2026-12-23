/-
Tests for Lusztig's bilinear form on the idempotented quantum group.
-/
import Canon.QuantumGroup.IdempotentedForm
import Canon.QuantumGroup.IdempotentedBar.Sanity
import Canon.Lemmas.QuantumGroup.IdempotentedForm
import Canon.Lemmas.QuantumGroup.IdempotentedFormExists
import Canon.Lemmas.QuantumGroup.IdempotentedFormValues
import Canon.Lemmas.QuantumGroup.LusztigForm
import Canon.Lemmas.QuantumGroup.GenericParameter

/-!
# Tests for Lusztig's form on `U̇`

The form `form` of `U̇` is the family of forms with the properties `IsLusztigForm`.

* The form itself, for a root datum (`⟨h_i, α_j⟩ = a_ij`): it has the properties (`form_spec`):
  the adjoint of a generator (`form_adjoint`), the form of `f` on the products of the `E_i`
  (`form_restrict_pos`) and of the `F_i` (`form_restrict_neg`); it is symmetric (`form_symm`,
  for every datum); its values `(1_λ, 1_λ) = 1` (`form_one`),
  `(E_i 1_λ, E_i 1_λ) = (F_i 1_λ, F_i 1_λ) = 1 / (1 - q_i²)` (`form_E`, `form_F`, and
  `sl2_form_F` in rank one), `(E_i F_i 1_λ, 1_λ) = q_i^(1 - ⟨h_i, λ⟩) / (1 - q_i²)` (`form_EF`);
  it is not zero (`form_ne_zero`), and it is the form constructed on the tensor square of `f`
  (`form_eq_lusztigForm_apply`).  On words mixing two indices `i ≠ j` it takes the value (2.23)
  of Khovanov and Lauda: `(F_j E_i E_j F_i 1_λ, E_i F_i 1_λ) =
  (q_i^(2 (1 - ⟨h_i, λ⟩)) q_j^(1 + ⟨h_j, λ⟩) q^(-i·j) + q_j^(1 + ⟨h_j, λ⟩) q^(-i·j)) /
  ((1 - q_i²)² (1 - q_j²))` (`form_FEEF_EF`).
* Uniqueness: every family with the properties is the form (`form_unique`), and two such
  families are equal (`isLusztigForm_unique`), for every datum: the family taken in the
  definition is the only one.
* The stated default: a family with the properties exists only where the simple coroots and the
  simple roots pair to the Cartan matrix (`isLusztigForm_cartan`).  Elsewhere the form is zero
  (`form_eq_zero_of_not_cartan`), and no other value is possible, since the weight spaces of
  `U̇` are zero there (`hom_eq_zero_of_not_cartan`, `eq_form_of_not_cartan`); for instance where
  a simple coroot does not pair to `2` with its simple root (`form_eq_zero_of_pairing_ne`,
  `isLusztigForm_pairing_self`).
* Existence: for every Cartan datum whose simple roots and coroots pair to the Cartan matrix,
  a family with the properties exists (`isLusztigForm_exists`), and exactly one
  (`isLusztigForm_existsUnique`); in rank one `sl2_isLusztigForm_exists`.  This is Theorem 26.1.2
  of Lusztig's book.
* The symmetry condition follows from the two adjunctions and the normalisation, when the simple
  coroots pair to `2` with their simple roots (`isLusztigForm_of_core`).
* Values for every family with the properties: `(1_λ, 1_λ) = 1` (`form_one_one`),
  `(E_i 1_λ, E_i 1_λ) = 1 / (1 - q_i²)` (`form_E_E`) and `(F_i 1_λ, F_i 1_λ) = 1 / (1 - q_i²)`
  (`form_F_F`): the normalisation on the `E`s gives the same on the `F`s, whatever the weight;
  more generally the form restricts to the form of `f` on the products of the `F_i`
  (`form_F_words`).  The square lengths of `E_i F_i 1_λ` and `F_i E_i 1_λ` are
  `(1 + q_i^(2 ∓ 2 ⟨h_i, λ⟩)) / (1 - q_i²)²` (`form_EF_EF`, `form_FE_FE`), and their products
  with `1_λ` are `q_i^(1 ∓ ⟨h_i, λ⟩) / (1 - q_i²)` (`form_EF_one`, `form_FE_one`).
* The semilinear form `⟨x, y⟩ = (ψ x, y)`, with `ψ` the bar involution of `U̇`: it is semilinear
  (`semilinear_smul`), the adjoint of a generator (`semilinear_adjoint`), its values `(ψ x, y)`
  on the products of the `E_i` (`semilinear_restrict_pos`) and `⟨x, y⟩ = ⟨ψ y, ψ x⟩`
  (`semilinear_symm`); for the form of `U̇` itself `form_semilinear_adjoint` and
  `form_semilinear_symm`.
* The form is not `ℤ[q, q⁻¹]`-valued on the integral form `AU̇`: `(E_i 1_λ, E_i 1_λ)` is not a
  Laurent polynomial (`form_E_E_ne_laurentEval`).
* Failing: the zero family and the double of a family with the properties do not have them
  (`not_isLusztigForm_zero`, `not_isLusztigForm_two_smul`).
* The product of `U̇` that enters the adjunction property: products of generators multiply by
  concatenation of words (`comp_wordClass`), the element of the empty word is a two-sided unit
  (`wordClass_nil_comp`, `comp_wordClass_nil`), and the product is associative (`comp_comp`).
-/

namespace QuantumGroup

namespace Udot

open UdotOver

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X}
  {h : I → X →+ ℤ}

/-! ### The product of `U̇` -/

/-- The product of `U̇` that enters the first property of `IsLusztigForm` multiplies the products
of generators by concatenation of words: `(E_v 1_mu) (E_w 1_lam) = E_{v ++ w} 1_lam`. -/
theorem comp_wordClass (lam mu nu : X) (v w : List (ℤˣ × I)) (hv : mu + wt α v = nu)
    (hw : lam + wt α w = mu) (hvw : lam + wt α (v ++ w) = nu) :
    comp C α h (RatFunc ℚ) indeterminate lam mu nu (wordClass C α h mu nu v hv)
        (wordClass C α h lam mu w hw) = wordClass C α h lam nu (v ++ w) hvw := by
  apply Subtype.ext
  change word (RatFunc ℚ) v • mkFrom C α h (RatFunc ℚ) indeterminate lam (word (RatFunc ℚ) w) =
    mkFrom C α h (RatFunc ℚ) indeterminate lam (word (RatFunc ℚ) (v ++ w))
  rw [smul_mkFrom, word_append]

/-- The element of the empty word is the idempotent `1_mu`, a left unit of the product of
`U̇`: `1_mu x = x` for `x` in `1_mu U̇ 1_lam`. -/
theorem wordClass_nil_comp (lam mu : X) (x : Hom C α h lam mu)
    (h0 : mu + wt α ([] : List (ℤˣ × I)) = mu) :
    comp C α h (RatFunc ℚ) indeterminate lam mu mu (wordClass C α h mu mu [] h0) x = x :=
  UdotOver.one_comp C α h (RatFunc ℚ) indeterminate lam mu x

/-- The element of the empty word is a right unit of the product of `U̇`: `x 1_lam = x` for `x`
in `1_mu U̇ 1_lam`. -/
theorem comp_wordClass_nil (lam mu : X) (x : Hom C α h lam mu)
    (h0 : lam + wt α ([] : List (ℤˣ × I)) = lam) :
    comp C α h (RatFunc ℚ) indeterminate lam lam mu x (wordClass C α h lam lam [] h0) = x :=
  UdotOver.comp_one C α h (RatFunc ℚ) indeterminate lam mu x

/-- The product of `U̇` is associative. -/
theorem comp_comp (lam mu nu ξ : X) (x : Hom C α h nu ξ) (y : Hom C α h mu nu)
    (z : Hom C α h lam mu) :
    comp C α h (RatFunc ℚ) indeterminate lam mu ξ
        (comp C α h (RatFunc ℚ) indeterminate mu nu ξ x y) z =
      comp C α h (RatFunc ℚ) indeterminate lam nu ξ x
        (comp C α h (RatFunc ℚ) indeterminate lam mu nu y z) :=
  UdotOver.comp_assoc C α h (RatFunc ℚ) indeterminate lam mu nu ξ x y z

/-! ### Families with the properties of Lusztig's form -/

/-- Lusztig's form on `U̇` is unique. -/
theorem isLusztigForm_unique {B B' : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (hB' : IsLusztigForm C α h B') : B = B' :=
  hB.eq hB'

/-- The value `(1_lam, 1_lam) = 1` of every Lusztig form. -/
theorem form_one_one {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (lam : X) (hw : lam + wt α ([] : List (ℤˣ × I)) = lam) :
    B lam lam (wordClass C α h lam lam [] hw) (wordClass C α h lam lam [] hw) = 1 :=
  hB.one_one lam hw

/-- The zero family is not a Lusztig form. -/
theorem not_isLusztigForm_zero :
    ¬ IsLusztigForm C α h (fun _ _ => 0) := by
  intro hB
  have h1 := form_one_one hB (0 : X) (by simp [wt])
  simp at h1

/-- The double of a Lusztig form is not a Lusztig form. -/
theorem not_isLusztigForm_two_smul {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) :
    ¬ IsLusztigForm C α h (fun lam mu => (2 : RatFunc ℚ) • B lam mu) := by
  intro hB2
  have hw : (0 : X) + wt α ([] : List (ℤˣ × I)) = 0 := by simp [wt]
  have h1 := form_one_one hB (0 : X) hw
  have h2 := form_one_one hB2 (0 : X) hw
  simp only [LinearMap.smul_apply, smul_eq_mul] at h2
  rw [h1] at h2
  norm_num at h2

/-- The value `(E_i 1_lam, E_i 1_lam) = 1 / (1 - q_i²)` of every Lusztig form. -/
theorem form_E_E {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (i : I) (lam mu : X)
    (hw : lam + wt α [((1 : ℤˣ), i)] = mu) :
    B lam mu (wordClass C α h lam mu [(1, i)] hw) (wordClass C α h lam mu [(1, i)] hw) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ := by
  classical
  have h1 := hB.restrict_pos lam mu [i] [i] hw hw
  have h2 : LusztigFree.form C (LusztigFree.word [i]) (LusztigFree.word [i]) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ := by
    rw [LusztigFree.word_cons, LusztigFree.word_nil, LusztigFree.form_ι_mul,
      LusztigFree.der_ι_mul, LusztigFree.der_one]
    simp
  exact h1.trans h2

/-- The symmetry condition is redundant: a family of forms with the two adjunctions and the
normalisation on the products of the `E_i` is a Lusztig form, when every simple coroot pairs to
`2` with its simple root. -/
theorem isLusztigForm_of_core (hα : ∀ i, h i (α i) = 2) {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigFormCore C α h B) : IsLusztigForm C α h B :=
  hB.isLusztigForm hα

/-- A computation in a field behind `form_F_F`. -/
theorem form_F_F_aux {K : Type*} [Field K] (Q t : K) (hQ : Q ≠ 0) (ht : t ≠ 0)
    (h1 : 1 - Q ^ 2 ≠ 0) :
    Q⁻¹ * t * ((1 - Q ^ 2)⁻¹ * (Q * t) + (t - t⁻¹) / (Q - Q⁻¹)) = (1 - Q ^ 2)⁻¹ := by
  have h2 : Q - Q⁻¹ ≠ 0 := by
    intro h0
    apply h1
    have : Q * Q = 1 := by
      have h3 : Q = Q⁻¹ := sub_eq_zero.1 h0
      nth_rewrite 2 [h3]
      exact mul_inv_cancel₀ hQ
    rw [pow_two, this, sub_self]
  have h3 : Q ^ 2 - 1 ≠ 0 := fun h0 => h1 (by rw [← neg_sub, h0, neg_zero])
  field_simp
  ring

/-- The value `(F_i 1_lam, F_i 1_lam) = 1 / (1 - q_i²)` of every Lusztig form: the normalisation
imposed on the `E`s holds for the `F`s as well, at every weight. -/
theorem form_F_F {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (i : I) (lam mu : X)
    (hw : lam + wt α [((-1 : ℤˣ), i)] = mu) :
    B lam mu (wordClass C α h lam mu [(-1, i)] hw) (wordClass C α h lam mu [(-1, i)] hw) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ := by
  classical
  have h0 : lam + wt α ([] : List (ℤˣ × I)) = lam := by simp [wt]
  have hE : mu + wt α [((1 : ℤˣ), i)] = lam := by rw [← hw]; simp [wt]
  have hF' : lam + wt α [((1 : ℤˣ), i)] + wt α [((-1 : ℤˣ), i)] = lam := by simp [wt]
  have hFE : lam + wt α [((-1 : ℤˣ), i), ((1 : ℤˣ), i)] = lam := by simp [wt]
  have hEF : lam + wt α [((1 : ℤˣ), i), ((-1 : ℤˣ), i)] = lam := by simp [wt]
  have hF1 := wordClass_cons C α h lam lam mu (-1, i) [] h0 hw hw
  have hE1 := wordClass_cons C α h lam lam (lam + wt α [((1 : ℤˣ), i)]) (1, i) [] h0 rfl rfl
  have hEF1 := wordClass_cons C α h lam mu lam (1, i) [(-1, i)] hw hE hEF
  have hFE1 := wordClass_cons C α h lam (lam + wt α [((1 : ℤˣ), i)]) lam (-1, i) [(1, i)]
    rfl hF' hFE
  have hswap : wordClass C α h lam lam [(1, i), (-1, i)] hEF =
      wordClass C α h lam lam [(-1, i), (1, i)] hFE +
        qInt (indeterminate ^ C.d i) (h i lam) • wordClass C α h lam lam [] h0 := by
    apply Subtype.ext
    have h1 := mkFrom_swap C α h (RatFunc ℚ) indeterminate lam 1 i i []
    rw [if_pos rfl, wt_nil, add_zero, Units.val_one, Int.cast_one, one_mul] at h1
    exact (eq_add_of_sub_eq h1.symm)
  have a1 := hB.adjoint_F i lam lam mu hw hE (wordClass C α h lam lam [] h0)
    (wordClass C α h lam mu [(-1, i)] hw)
  have a2 := hB.adjoint_E i lam lam (lam + wt α [((1 : ℤˣ), i)]) rfl hF'
    (wordClass C α h lam lam [] h0) (wordClass C α h lam (lam + wt α [((1 : ℤˣ), i)]) [(1, i)] rfl)
  rw [← hF1, ← hEF1, hswap, map_add, map_smul, form_one_one hB lam h0] at a1
  rw [← hE1, ← hFE1, form_E_E hB i lam _ rfl] at a2
  -- the scalars
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hQ : ((RatFunc.X : RatFunc ℚ) ^ C.d i) ≠ 0 := pow_ne_zero _ hX
  have ht : ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (h i lam) ≠ 0 := zpow_ne_zero _ hQ
  have h1Q : 1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2 ≠ 0 := LusztigFree.one_sub_sq_ne_zero C i
  have hval : ((indeterminate ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) = RatFunc.X ^ C.d i := by
    simp [indeterminate]
  have hQQ : ((RatFunc.X : RatFunc ℚ) ^ C.d i) - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ ≠ 0 := by
    intro h0'
    apply h1Q
    have h3 : (RatFunc.X : RatFunc ℚ) ^ C.d i = ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ :=
      sub_eq_zero.1 h0'
    have h4 : (RatFunc.X : RatFunc ℚ) ^ C.d i * (RatFunc.X : RatFunc ℚ) ^ C.d i = 1 := by
      nth_rewrite 2 [h3]
      exact mul_inv_cancel₀ hQ
    rw [pow_two, h4, sub_self]
  have hqint : qInt (indeterminate ^ C.d i) (h i lam) =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (h i lam) -
        (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (h i lam))⁻¹) /
        (((RatFunc.X : RatFunc ℚ) ^ C.d i) - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹) := by
    rw [qInt_eq_div _ (by rw [hval]; exact hQQ), hval, zpow_neg]
  have hp1 : (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 + h i lam)) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ * (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (h i lam))⁻¹ := by
    rw [show -(C.d i : ℤ) * (1 + h i lam) = (C.d i : ℤ) * (-(1 + h i lam)) by ring, zpow_mul,
      zpow_natCast, zpow_neg, zpow_add₀ hQ, zpow_one, mul_inv]
  have hp2 : (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 - h i lam)) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ * ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (h i lam) := by
    rw [show -(C.d i : ℤ) * (1 - h i lam) = (C.d i : ℤ) * (-1 + h i lam) by ring, zpow_mul,
      zpow_natCast, zpow_add₀ hQ, zpow_neg, zpow_one]
  have hFEval : B lam lam (wordClass C α h lam lam [] h0)
      (wordClass C α h lam lam [(-1, i), (1, i)] hFE) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ *
        (((RatFunc.X : RatFunc ℚ) ^ C.d i) * ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (h i lam)) := by
    rw [hp1] at a2
    rw [a2]
    field_simp
  rw [a1, hFEval, hp2, hqint, smul_eq_mul, mul_one]
  exact form_F_F_aux _ _ hQ ht h1Q

/-- Lusztig's form exists, for every Cartan datum whose simple coroots and simple roots pair to
the Cartan matrix. -/
theorem isLusztigForm_exists (hα : ∀ i j, h i (α j) = C.cartan i j) :
    ∃ B : ∀ lam mu : X,
      Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ,
      IsLusztigForm C α h B :=
  exists_isLusztigForm C α h hα

/-- There is exactly one Lusztig form, for every Cartan datum whose simple coroots and simple
roots pair to the Cartan matrix. -/
theorem isLusztigForm_existsUnique (hα : ∀ i j, h i (α j) = C.cartan i j) :
    ∃! B : ∀ lam mu : X,
      Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ,
      IsLusztigForm C α h B := by
  obtain ⟨B, hB⟩ := exists_isLusztigForm C α h hα
  exact ⟨B, hB, fun B' hB' => hB'.eq hB⟩

/-- Lusztig's form exists in rank one, on `U̇(sl₂)` with weights the integers. -/
theorem sl2_isLusztigForm_exists (C : CartanDatum (Fin 1)) :
    ∃ B : ∀ lam mu : ℤ,
      Hom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam mu →ₗ[RatFunc ℚ]
        Hom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam mu →ₗ[RatFunc ℚ] RatFunc ℚ,
      IsLusztigForm C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) B :=
  exists_isLusztigForm C _ _ fun i j => by
    rw [Subsingleton.elim j i, C.cartan_diag]
    rfl

/-- Every Lusztig form restricts on the products of the `F_i` to the form of `f`:
`(F_w 1_lam, F_{w'} 1_lam) = (θ_w, θ_{w'})` for words `w`, `w'` in the indices. -/
theorem form_F_words (hα : ∀ i j, h i (α j) = C.cartan i j) {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (lam mu : X) (w w' : List I)
    (hw : lam + wt α (w.map fun i => ((-1 : ℤˣ), i)) = mu)
    (hw' : lam + wt α (w'.map fun i => ((-1 : ℤˣ), i)) = mu) :
    B lam mu (wordClass C α h lam mu (w.map fun i => ((-1 : ℤˣ), i)) hw)
        (wordClass C α h lam mu (w'.map fun i => ((-1 : ℤˣ), i)) hw') =
      LusztigFree.form C (LusztigFree.word w) (LusztigFree.word w') :=
  hB.F_words hα lam mu w w' hw hw'

/-- The square length of `E_i F_i 1_lam` for every Lusztig form:
`(1 + q_i^(2 - 2 ⟨h_i, lam⟩)) / (1 - q_i²)²`. -/
theorem form_EF_EF (hα : ∀ i j, h i (α j) = C.cartan i j) {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (i : I) (lam : X)
    (hw : lam + wt α [((1 : ℤˣ), i), ((-1 : ℤˣ), i)] = lam) :
    B lam lam (wordClass C α h lam lam [(1, i), (-1, i)] hw)
        (wordClass C α h lam lam [(1, i), (-1, i)] hw) =
      (1 + (RatFunc.X : RatFunc ℚ) ^ (2 * (C.d i : ℤ) * (1 - h i lam))) *
        ((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) ^ 2 :=
  hB.EF_EF hα i lam hw

/-- The square length of `F_i E_i 1_lam` for every Lusztig form:
`(1 + q_i^(2 + 2 ⟨h_i, lam⟩)) / (1 - q_i²)²`. -/
theorem form_FE_FE (hα : ∀ i j, h i (α j) = C.cartan i j) {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (i : I) (lam : X)
    (hw : lam + wt α [((-1 : ℤˣ), i), ((1 : ℤˣ), i)] = lam) :
    B lam lam (wordClass C α h lam lam [(-1, i), (1, i)] hw)
        (wordClass C α h lam lam [(-1, i), (1, i)] hw) =
      (1 + (RatFunc.X : RatFunc ℚ) ^ (2 * (C.d i : ℤ) * (1 + h i lam))) *
        ((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) ^ 2 :=
  hB.FE_FE hα i lam hw

/-- The value `(E_i F_i 1_lam, 1_lam) = q_i^(1 - ⟨h_i, lam⟩) / (1 - q_i²)` of every Lusztig
form. -/
theorem form_EF_one (hα : ∀ i j, h i (α j) = C.cartan i j) {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (i : I) (lam : X)
    (hw : lam + wt α [((1 : ℤˣ), i), ((-1 : ℤˣ), i)] = lam)
    (h0 : lam + wt α ([] : List (ℤˣ × I)) = lam) :
    B lam lam (wordClass C α h lam lam [(1, i), (-1, i)] hw) (wordClass C α h lam lam [] h0) =
      (RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * (1 - h i lam)) *
        (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ := by
  rw [hB.eq_lusztigForm hα]
  exact lusztigForm_EF_one C α h hα i lam hw h0

/-- The value `(F_i E_i 1_lam, 1_lam) = q_i^(1 + ⟨h_i, lam⟩) / (1 - q_i²)` of every Lusztig
form. -/
theorem form_FE_one (hα : ∀ i j, h i (α j) = C.cartan i j) {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (i : I) (lam : X)
    (hw : lam + wt α [((-1 : ℤˣ), i), ((1 : ℤˣ), i)] = lam)
    (h0 : lam + wt α ([] : List (ℤˣ × I)) = lam) :
    B lam lam (wordClass C α h lam lam [(-1, i), (1, i)] hw) (wordClass C α h lam lam [] h0) =
      (RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * (1 + h i lam)) *
        (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ := by
  rw [hB.eq_lusztigForm hα]
  exact lusztigForm_FE_one C α h hα i lam hw h0

/-- The conditions force every simple coroot to pair to `2` with its simple root: a Lusztig form
exists only if `⟨h_i, α_i⟩ = 2` for all `i`. -/
theorem isLusztigForm_pairing_self {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (i : I) : h i (α i) = 2 := by
  classical
  have h0 : (0 : X) + wt α ([] : List (ℤˣ × I)) = 0 := by simp [wt]
  have hF : (0 : X) + wt α [((1 : ℤˣ), i)] + wt α [((-1 : ℤˣ), i)] = 0 := by simp [wt]
  have hmu : h i ((0 : X) + wt α [((1 : ℤˣ), i)]) = h i (α i) := by simp [wt]
  have hcomp := wordClass_cons C α h 0 0 ((0 : X) + wt α [((1 : ℤˣ), i)]) (1, i) [] h0 rfl rfl
  have a1 := hB.adjoint_E i 0 0 _ rfl hF (wordClass C α h 0 0 [] h0)
    (wordClass C α h 0 _ [(1, i)] rfl)
  have a2 := hB.adjoint_F i 0 _ 0 hF rfl (wordClass C α h 0 _ [(1, i)] rfl)
    (wordClass C α h 0 0 [] h0)
  rw [← hcomp] at a1 a2
  have s := hB.symm 0 0 (wordClass C α h 0 0 [] h0)
    (comp C α h (RatFunc ℚ) indeterminate 0 ((0 : X) + wt α [((1 : ℤˣ), i)]) 0
      (wordClass C α h _ 0 [(-1, i)] hF) (wordClass C α h 0 _ [(1, i)] rfl))
  have v := form_E_E hB i 0 _ rfl
  have e := v.symm.trans (a1.trans (congrArg (fun z => _ * z)
    (s.trans (a2.trans (congrArg (fun z => _ * z) v)))))
  rw [← mul_assoc, ← zpow_add₀ RatFunc.X_ne_zero, map_zero, hmu] at e
  have hN : (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ ≠ 0 :=
    inv_ne_zero (LusztigFree.one_sub_sq_ne_zero C i)
  have h1 : (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 + 0) + -(C.d i : ℤ) * (1 - h i (α i))) =
      1 := mul_right_cancel₀ hN (e.symm.trans (one_mul _).symm)
  have h2 := congrArg RatFunc.intDegree h1
  rw [intDegree_X_zpow, RatFunc.intDegree_one] at h2
  have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  have h3 : (C.d i : ℤ) * (h i (α i) - 2) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 hd
  · linarith

/-- The form does not take its values in `ℤ[q, q⁻¹]` on the integral form `AU̇`: the square
length `(E_i 1_lam, E_i 1_lam) = 1 / (1 - q_i²)` is not the value at `q` of a Laurent polynomial
with integer coefficients. -/
theorem form_E_E_ne_laurentEval {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (i : I) (lam mu : X)
    (hw : lam + wt α [((1 : ℤˣ), i)] = mu) (p : LaurentPolynomial ℤ) :
    B lam mu (wordClass C α h lam mu [(1, i)] hw) (wordClass C α h lam mu [(1, i)] hw) ≠
      laurentEval (RatFunc ℚ) indeterminate p := by
  intro hp
  rw [form_E_E hB i lam mu hw] at hp
  have h1 : laurentEval (RatFunc ℚ) indeterminate
      ((1 - LaurentPolynomial.T ((2 * C.d i : ℕ) : ℤ)) * p) =
      laurentEval (RatFunc ℚ) indeterminate 1 := by
    rw [map_mul, map_sub, map_one, laurentEval_T, ← hp, zpow_natCast]
    have h2 : ((indeterminate ^ (2 * C.d i) : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
        ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2 := by
      rw [← pow_mul, mul_comm, Units.val_pow_eq_pow_val]
      rfl
    rw [h2]
    exact mul_inv_cancel₀ (LusztigFree.one_sub_sq_ne_zero C i)
  have h3 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ))
    (ratFunc_laurentEval_injective h1)
  rw [map_mul, map_sub, map_one, LaurentPolynomial.eval₂_T, one_zpow, Units.val_one, sub_self,
    zero_mul] at h3
  exact zero_ne_one h3

/-- The form `⟨x, y⟩ = (ψ x, y)` of a family of bilinear forms on `U̇`, such as a Lusztig form,
is semilinear: `⟨f x, y⟩ = f̄ ⟨x, y⟩` and `⟨x, f y⟩ = f ⟨x, y⟩`. -/
theorem semilinear_smul (B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ)
    (lam mu : X) (f : RatFunc ℚ) (x y : Hom C α h lam mu) :
    B lam mu (bar C α h lam mu (f • x)) y = ratFuncBar f * B lam mu (bar C α h lam mu x) y ∧
      B lam mu (bar C α h lam mu x) (f • y) = f * B lam mu (bar C α h lam mu x) y := by
  refine ⟨?_, ?_⟩
  · rw [bar_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  · rw [map_smul, smul_eq_mul]

/-- The adjoint of a generator for the semilinear form `⟨x, y⟩ = (ψ x, y)` of a Lusztig form,
`ψ` the bar involution of `U̇`: `⟨E_{e i} x, y⟩ = q_i ^ (-1 - e ⟨h_i, mu⟩) ⟨x, E_{-e i} y⟩` for
`x` of left weight `mu`. -/
theorem semilinear_adjoint {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (e : ℤˣ) (i : I) (lam mu mu' : X)
    (hs : mu + wt α [(e, i)] = mu') (hs' : mu' + wt α [(-e, i)] = mu)
    (x : Hom C α h lam mu) (y : Hom C α h lam mu') :
    B lam mu' (bar C α h lam mu' (comp C α h (RatFunc ℚ) indeterminate lam mu mu'
        (wordClass C α h mu mu' [(e, i)] hs) x)) y =
      (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 + (e : ℤ) * h i mu)) *
        B lam mu (bar C α h lam mu x) (comp C α h (RatFunc ℚ) indeterminate lam mu' mu
          (wordClass C α h mu' mu [(-e, i)] hs') y) :=
  bar_semilinear_adjoint hB e i lam mu mu' hs hs' x y

/-- The semilinear form `⟨x, y⟩ = (ψ x, y)` of a Lusztig form on the products of the `E_i`:
`⟨x⁺ 1_lam, y⁺ 1_lam⟩ = (ψ x, y)`, the value of Lusztig's form of the algebra `f`, for elements
`x`, `y` of the free algebra on the `θ_i`, where `x⁺` replaces every `θ_i` by `E_i`. -/
theorem semilinear_restrict_pos (hα : ∀ i j, h i (α j) = C.cartan i j) {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (lam mu : X) (a b : FreeAlgebra (RatFunc ℚ) I)
    (ha : mkFrom C α h (RatFunc ℚ) indeterminate lam (FreeAlgebra.lift (RatFunc ℚ)
        (fun i => FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), i)) a) ∈
      homSubmodule C α h (RatFunc ℚ) indeterminate lam mu)
    (hb : mkFrom C α h (RatFunc ℚ) indeterminate lam (FreeAlgebra.lift (RatFunc ℚ)
        (fun i => FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), i)) b) ∈
      homSubmodule C α h (RatFunc ℚ) indeterminate lam mu) :
    B lam mu (bar C α h lam mu ⟨_, ha⟩) ⟨_, hb⟩ = LusztigFree.form C (LusztigFree.bar a) b :=
  bar_semilinear_restrict_pos hα hB lam mu a b ha hb

/-- The semilinear form `⟨x, y⟩ = (ψ x, y)` of a Lusztig form satisfies
`⟨x, y⟩ = ⟨ψ y, ψ x⟩`. -/
theorem semilinear_symm {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (lam mu : X) (x y : Hom C α h lam mu) :
    B lam mu (bar C α h lam mu x) y =
      B lam mu (bar C α h lam mu (bar C α h lam mu y)) (bar C α h lam mu x) :=
  bar_semilinear_symm hB lam mu x y

/-! ### The form `form` itself -/

/-- The form of `U̇` has the properties of Lusztig's form when the simple coroots and the simple
roots pair to the Cartan matrix. -/
theorem form_spec (hα : ∀ i j, h i (α j) = C.cartan i j) : IsLusztigForm C α h (form C α h) :=
  isLusztigForm_form hα

/-- Uniqueness: every family of forms with the properties of Lusztig's form is the form of
`U̇`. -/
theorem form_unique {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) : B = form C α h :=
  hB.eq_form

/-- The form of `U̇` is the form constructed on the tensor square of the algebra `f`. -/
theorem form_eq_lusztigForm_apply (hα : ∀ i j, h i (α j) = C.cartan i j) (lam mu : X)
    (x y : Hom C α h lam mu) : form C α h lam mu x y = lusztigForm C α h hα lam mu x y := by
  rw [form_eq_lusztigForm hα]

/-- The adjoint of a generator for the form of `U̇`:
`(E_{e i} x, y) = q_i ^ (-1 - e ⟨h_i, mu⟩) (x, E_{-e i} y)` for `x` of left weight `mu`. -/
theorem form_adjoint (hα : ∀ i j, h i (α j) = C.cartan i j) (e : ℤˣ) (i : I) (lam mu mu' : X)
    (hs : mu + wt α [(e, i)] = mu') (hs' : mu' + wt α [(-e, i)] = mu)
    (x : Hom C α h lam mu) (y : Hom C α h lam mu') :
    form C α h lam mu' (comp C α h (RatFunc ℚ) indeterminate lam mu mu'
        (wordClass C α h mu mu' [(e, i)] hs) x) y =
      (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 + (e : ℤ) * h i mu)) *
        form C α h lam mu x (comp C α h (RatFunc ℚ) indeterminate lam mu' mu
          (wordClass C α h mu' mu [(-e, i)] hs') y) :=
  (isLusztigForm_form hα).adjoint e i lam mu mu' hs hs' x y

/-- The form of `U̇` on the products of the `E_i` is the form of the algebra `f`:
`(E_w 1_lam, E_{w'} 1_lam) = (θ_w, θ_{w'})`. -/
theorem form_restrict_pos (hα : ∀ i j, h i (α j) = C.cartan i j) (lam mu : X) (w w' : List I)
    (hw : lam + wt α (w.map fun i => ((1 : ℤˣ), i)) = mu)
    (hw' : lam + wt α (w'.map fun i => ((1 : ℤˣ), i)) = mu) :
    form C α h lam mu (wordClass C α h lam mu (w.map fun i => ((1 : ℤˣ), i)) hw)
        (wordClass C α h lam mu (w'.map fun i => ((1 : ℤˣ), i)) hw') =
      LusztigFree.form C (LusztigFree.word w) (LusztigFree.word w') :=
  (isLusztigForm_form hα).restrict_pos lam mu w w' hw hw'

/-- The form of `U̇` on the products of the `F_i` is the form of the algebra `f` as well:
`(F_w 1_lam, F_{w'} 1_lam) = (θ_w, θ_{w'})`. -/
theorem form_restrict_neg (hα : ∀ i j, h i (α j) = C.cartan i j) (lam mu : X) (w w' : List I)
    (hw : lam + wt α (w.map fun i => ((-1 : ℤˣ), i)) = mu)
    (hw' : lam + wt α (w'.map fun i => ((-1 : ℤˣ), i)) = mu) :
    form C α h lam mu (wordClass C α h lam mu (w.map fun i => ((-1 : ℤˣ), i)) hw)
        (wordClass C α h lam mu (w'.map fun i => ((-1 : ℤˣ), i)) hw') =
      LusztigFree.form C (LusztigFree.word w) (LusztigFree.word w') :=
  form_F_words hα (isLusztigForm_form hα) lam mu w w' hw hw'

/-- The form of `U̇` is symmetric, for every datum. -/
theorem form_symm (lam mu : X) (x y : Hom C α h lam mu) :
    form C α h lam mu x y = form C α h lam mu y x := by
  by_cases H : ∃ B, IsLusztigForm C α h B
  · exact (isLusztigForm_form_of_exists H).symm lam mu x y
  · rw [form_eq_zero_of_not_exists H]
    rfl

/-- The value `(1_lam, 1_lam) = 1` of the form of `U̇`. -/
theorem form_one (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X)
    (hw : lam + wt α ([] : List (ℤˣ × I)) = lam) :
    form C α h lam lam (wordClass C α h lam lam [] hw) (wordClass C α h lam lam [] hw) = 1 :=
  form_one_one (isLusztigForm_form hα) lam hw

/-- The value `(E_i 1_lam, E_i 1_lam) = 1 / (1 - q_i²)` of the form of `U̇`. -/
theorem form_E (hα : ∀ i j, h i (α j) = C.cartan i j) (i : I) (lam mu : X)
    (hw : lam + wt α [((1 : ℤˣ), i)] = mu) :
    form C α h lam mu (wordClass C α h lam mu [(1, i)] hw) (wordClass C α h lam mu [(1, i)] hw) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ :=
  form_E_E (isLusztigForm_form hα) i lam mu hw

/-- The value `(F_i 1_lam, F_i 1_lam) = 1 / (1 - q_i²)` of the form of `U̇`, whatever the
weight `lam`. -/
theorem form_F (hα : ∀ i j, h i (α j) = C.cartan i j) (i : I) (lam mu : X)
    (hw : lam + wt α [((-1 : ℤˣ), i)] = mu) :
    form C α h lam mu (wordClass C α h lam mu [(-1, i)] hw)
        (wordClass C α h lam mu [(-1, i)] hw) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ :=
  form_F_F (isLusztigForm_form hα) i lam mu hw

/-- The value `(E_i F_i 1_lam, 1_lam) = q_i^(1 - ⟨h_i, lam⟩) / (1 - q_i²)` of the form of `U̇`:
the power of `q` in the adjunction, seen on a value. -/
theorem form_EF (hα : ∀ i j, h i (α j) = C.cartan i j) (i : I) (lam : X)
    (hw : lam + wt α [((1 : ℤˣ), i), ((-1 : ℤˣ), i)] = lam)
    (h0 : lam + wt α ([] : List (ℤˣ × I)) = lam) :
    form C α h lam lam (wordClass C α h lam lam [(1, i), (-1, i)] hw)
        (wordClass C α h lam lam [] h0) =
      (RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * (1 - h i lam)) *
        (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ :=
  form_EF_one hα (isLusztigForm_form hα) i lam hw h0

/-- The example (2.23) of Khovanov and Lauda, for two indices `i ≠ j`:
`(F_j E_i E_j F_i 1_lam, E_i F_i 1_lam) = (q_i^(2 (1 - ⟨h_i, lam⟩)) q_j^(1 + ⟨h_j, lam⟩) q^(-i·j)
+ q_j^(1 + ⟨h_j, lam⟩) q^(-i·j)) / ((1 - q_i²)² (1 - q_j²))`.  This value sees the powers of `q`
in both adjunctions, the normalisation on `f` and the twist `q^(-i·j)` of the product on
`f ⊗ f`. -/
theorem form_FEEF_EF (hα : ∀ i j, h i (α j) = C.cartan i j) {i j : I} (hij : i ≠ j) (lam : X)
    (hw : lam + wt α [((-1 : ℤˣ), j), ((1 : ℤˣ), i), ((1 : ℤˣ), j), ((-1 : ℤˣ), i)] = lam)
    (hw' : lam + wt α [((1 : ℤˣ), i), ((-1 : ℤˣ), i)] = lam) :
    form C α h lam lam (wordClass C α h lam lam [(-1, j), (1, i), (1, j), (-1, i)] hw)
        (wordClass C α h lam lam [(1, i), (-1, i)] hw') =
      ((RatFunc.X : RatFunc ℚ) ^ (2 * (C.d i : ℤ) * (1 - h i lam)) *
          (RatFunc.X : RatFunc ℚ) ^ ((C.d j : ℤ) * (1 + h j lam)) *
          (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j) +
        (RatFunc.X : RatFunc ℚ) ^ ((C.d j : ℤ) * (1 + h j lam)) *
          (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) *
        (((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) ^ 2 *
          (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d j) ^ 2)⁻¹) :=
  (isLusztigForm_form hα).FEEF_EF hα hij lam hw hw'

/-- The semilinear form `⟨x, y⟩ = (ψ x, y)` of the form of `U̇`, `ψ` the bar involution: the
adjoint of a generator, `⟨E_{e i} x, y⟩ = q_i ^ (-1 - e ⟨h_i, mu⟩) ⟨x, E_{-e i} y⟩` for `x` of
left weight `mu`. -/
theorem form_semilinear_adjoint (hα : ∀ i j, h i (α j) = C.cartan i j) (e : ℤˣ) (i : I)
    (lam mu mu' : X) (hs : mu + wt α [(e, i)] = mu') (hs' : mu' + wt α [(-e, i)] = mu)
    (x : Hom C α h lam mu) (y : Hom C α h lam mu') :
    form C α h lam mu' (bar C α h lam mu' (comp C α h (RatFunc ℚ) indeterminate lam mu mu'
        (wordClass C α h mu mu' [(e, i)] hs) x)) y =
      (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 + (e : ℤ) * h i mu)) *
        form C α h lam mu (bar C α h lam mu x) (comp C α h (RatFunc ℚ) indeterminate lam mu' mu
          (wordClass C α h mu' mu [(-e, i)] hs') y) :=
  semilinear_adjoint (isLusztigForm_form hα) e i lam mu mu' hs hs' x y

/-- The semilinear form `⟨x, y⟩ = (ψ x, y)` of the form of `U̇` satisfies
`⟨x, y⟩ = ⟨ψ y, ψ x⟩`. -/
theorem form_semilinear_symm (hα : ∀ i j, h i (α j) = C.cartan i j) (lam mu : X)
    (x y : Hom C α h lam mu) :
    form C α h lam mu (bar C α h lam mu x) y =
      form C α h lam mu (bar C α h lam mu (bar C α h lam mu y)) (bar C α h lam mu x) :=
  semilinear_symm (isLusztigForm_form hα) lam mu x y

/-- The form of `U̇` is not zero on `1_lam U̇ 1_lam`, for a root datum. -/
theorem form_ne_zero (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X) :
    form C α h lam lam ≠ 0 := by
  intro h0
  have h1 := form_one hα lam (by simp [wt])
  rw [h0] at h1
  simp at h1

/-- A family of forms with the properties of Lusztig's form exists only where the simple coroots
and the simple roots pair to the Cartan matrix. -/
theorem isLusztigForm_cartan {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) : ∀ i j, h i (α j) = C.cartan i j :=
  hB.cartan

/-- Where the simple coroots and the simple roots do not pair to the Cartan matrix, the weight
spaces of `U̇` are zero: there the zero form is the only bilinear form. -/
theorem hom_eq_zero_of_not_cartan (H : ¬ ∀ i j, h i (α j) = C.cartan i j) (lam mu : X)
    (x : Hom C α h lam mu) : x = 0 := by
  have hle : Submodule.span (RatFunc ℚ) {y : Hom C α h lam mu | ∃ (u v : List I)
      (hw : lam + wt α (sortedWord 1 u v) = mu),
        y = wordClass C α h lam mu (sortedWord 1 u v) hw} ≤ ⊥ := by
    refine Submodule.span_le.2 ?_
    rintro y ⟨u, v, hw, rfl⟩
    exact wordClass_eq_zero C α h H lam mu _ hw
  rw [span_wordClass_sortedWord] at hle
  exact (Submodule.mem_bot _).1 (hle Submodule.mem_top)

/-- The stated default is forced: where the simple coroots and the simple roots do not pair to
the Cartan matrix, the weight spaces of `U̇` are zero, so every bilinear form on them is the form
of `U̇`. -/
theorem eq_form_of_not_cartan (H : ¬ ∀ i j, h i (α j) = C.cartan i j) (lam mu : X)
    (b : Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ) :
    b = form C α h lam mu := by
  refine LinearMap.ext fun x => ?_
  rw [hom_eq_zero_of_not_cartan H lam mu x, map_zero, map_zero]

/-- The stated default: where the simple coroots and the simple roots do not pair to the Cartan
matrix, the form of `U̇` is the zero family. -/
theorem form_eq_zero_of_not_cartan (H : ¬ ∀ i j, h i (α j) = C.cartan i j) (lam mu : X) :
    form C α h lam mu = 0 :=
  form_eq_zero_of_not_exists (fun ⟨_, hB⟩ => H hB.cartan) lam mu

/-- The stated default: where a simple coroot does not pair to `2` with its simple root, no
family has the properties of Lusztig's form, and the form of `U̇` is the zero family. -/
theorem form_eq_zero_of_pairing_ne (i : I) (hi : h i (α i) ≠ 2) (lam mu : X) :
    form C α h lam mu = 0 :=
  form_eq_zero_of_not_exists (fun ⟨_, hB⟩ => hi (isLusztigForm_pairing_self hB i)) lam mu

/-- In rank one, on `U̇(sl₂)` with weights the integers: `(F 1_n, F 1_n) = 1 / (1 - q²)` for the
form of `U̇`, for every integer `n` (here `q² = q_i²` is written with the symmetrizer `d`). -/
theorem sl2_form_F (C : CartanDatum (Fin 1)) (n m : ℤ)
    (hw : n + wt (fun _ : Fin 1 => (2 : ℤ)) [((-1 : ℤˣ), (0 : Fin 1))] = m) :
    form C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) n m
        (wordClass C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) n m [(-1, 0)] hw)
        (wordClass C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) n m [(-1, 0)] hw) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d 0) ^ 2)⁻¹ :=
  form_F (fun i j => by rw [Subsingleton.elim j i, C.cartan_diag]; rfl) 0 n m hw

end Udot

end QuantumGroup

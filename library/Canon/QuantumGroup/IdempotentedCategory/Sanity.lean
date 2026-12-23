/-
Tests for Lusztig's category `U̇` in its three versions and for the integral modified quantum
group.
-/
import Canon.QuantumGroup.IdempotentedCategory
import Canon.Lemmas.QuantumGroup.IdempotentedFormExists
import Canon.Lemmas.QuantumGroup.IdempotentedEndomorphism
import Canon.Lemmas.QuantumGroup.IdempotentedAlgebra
import Canon.Lemmas.QuantumGroup.IdempotentedSpecialization
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.GenericParameter

/-!
# Tests for Lusztig's category `U̇`

The objects of the version `k` are written `LusztigCategory.of k C α h lam`.

## Version `0`, the category over `ℚ(q)`

* The structure read on the weight spaces: identities are the idempotents, composites are
  products in the other order, sums and scalar multiples are those of the weight spaces
  (`LusztigCategory.rational_id_eq`, `rational_comp_eq`, `rational_add_eq`,
  `rational_smul_eq`).
* Generators and relations: products of generators compose by concatenation of their sequences
  (`LusztigCategory.rationalWord_comp`, `rationalWord_nil`);
  `(E_i F_i - F_i E_i) 1_λ = [⟨h_i, λ⟩]_(q_i) 1_λ` (`LusztigCategory.rational_commutator`) and
  `E_i F_j 1_λ = F_j E_i 1_λ` for `i ≠ j` (`LusztigCategory.rational_commutator_of_ne`).
* Root data: the identities are not zero (`LusztigCategory.rational_id_ne_zero_of_rootDatum`);
  for other families all morphism spaces are zero, the stated default
  (`LusztigCategory.rational_subsingleton_hom_of_not_rootDatum`).  There are no morphisms but
  zero between weights that do not differ by a combination of simple roots
  (`LusztigCategory.rational_subsingleton_hom_of_not_mem_closure`).
* Rank one, weights `ℤ`, simple root `2`: `E^n 1_λ ≠ 0`
  (`LusztigCategory.rational_rankOne_E_pow_ne_zero`), and there is no morphism but zero from `0`
  to `1` (`LusztigCategory.rational_rankOne_subsingleton_hom`).
* The order of composition: for the affine Cartan datum `A₁⁽¹⁾` with weights `ℤ` the composite
  of `E_0 E_1 1_λ` followed by `E_1 E_0 1_λ` is `E_1 E_0 E_0 E_1 1_λ` and not
  `E_0 E_1 E_1 E_0 1_λ` (`LusztigCategory.rational_affineA1_comp_eq`,
  `rational_affineA1_comp_ne`).
* The commutator relation at a computed value: for `𝔰𝔩_2` the generating arrows satisfy
  `(E F - F E) 1_2 = (q + q⁻¹) 1_2`, with the quantum integer `[2]` at `q`, and this is not
  `2 · 1_2`, the value in the enveloping algebra
  (`LusztigCategory.rational_slTwo_commutator_two`, `rational_slTwo_commutator_two_ne`).

## Version `1`, the category over `ℤ[q, q⁻¹]`

* The structure read on the weight spaces of the integral form
  (`LusztigCategory.integral_id_eq`, `integral_comp_eq`, `integral_add_eq`,
  `integral_smul_eq`); the variable `T` of the Laurent polynomials acts on morphisms as `q`
  (`LusztigCategory.integral_T_smul_id`).
* It is a subcategory of version `0`: the inclusion is a faithful functor that is the identity
  on objects and additive (`LusztigCategory.inclusion`, `inclusion_obj`, `inclusion_faithful`,
  `inclusion_map_add`), and the morphisms are the combinations over `ℤ[q, q⁻¹]` of the products
  of divided powers (`LusztigCategory.integral_span_word`).  It is smaller: in rank one a
  multiple `c 1_1` of an identity is a morphism of version `1` only when `c` is a Laurent
  polynomial with integer coefficients, and `(1/2) 1_1` is not
  (`LusztigCategory.integral_rankOne_smul_id_mem_range_iff`,
  `integral_rankOne_half_smul_id_not_mem_range`).
* Divided powers: products of divided powers compose by concatenation
  (`LusztigCategory.integralWord_comp`, `integralWord_nil`), `[n]! E_i^(n) 1_λ` is the `n`-fold
  composite of `E_i` (`LusztigCategory.integral_qFactorial_smul_word`), the commutator relation
  (`LusztigCategory.integral_commutator`) and the quantum Serre relations
  (`LusztigCategory.integral_serre`).
* Root data and the default (`LusztigCategory.integral_id_ne_zero_of_rootDatum`,
  `integral_subsingleton_hom_of_not_rootDatum`); rank one
  (`LusztigCategory.integral_rankOne_E_ne_zero`); the order of composition
  (`LusztigCategory.integral_affineA1_comp_eq`, `integral_affineA1_comp_ne`).

## Version `2`, the specialization at `q = 1`

* Specialization `x ↦ 1 ⊗ x` from version `1` (`LusztigCategory.specialize`) preserves
  identities, composites and sums (`specialize_id`, `specialize_comp`, `specialize_add`), takes
  the action of a Laurent polynomial to that of its class modulo `T - 1` (`specialize_smul`), so
  that `T` acts trivially (`specialize_T_smul`); it is onto (`specialize_surjective`) and kills
  exactly the multiples of `T - 1` (`specialize_eq_zero_iff`).  It is a full functor that is the
  identity on objects (`LusztigCategory.specialization`, `specialization_obj`,
  `specialization_full`).
* At `q = 1` the commutator relation has the integer `⟨h_i, λ⟩` on its right-hand side, as the
  source prints it (`LusztigCategory.classical_commutator`), and `n! E_i^(n) 1_λ` is the
  `n`-fold composite of `E_i` (`LusztigCategory.classical_factorial_smul_word`).
* The default (`LusztigCategory.classical_subsingleton_hom_of_not_rootDatum`).  The
  specialization is not zero and has characteristic zero: in rank one `n 1_1 = 0` only for
  `n = 0`, so that the commutator `(E F - F E) 1_1 = 1_1` is not zero
  (`LusztigCategory.classical_rankOne_zsmul_id_eq_zero_iff`).

## The integral modified quantum group (`QuantumGroup.AUdot.Total`)

* The product of homogeneous elements is the composite when the middle weights agree and zero
  otherwise (`AUdot.Total.ofHom_mul_ofHom`, `ofHom_mul_ofHom_eq_comp`,
  `ofHom_mul_ofHom_of_ne`); the identities of the weights are orthogonal idempotents
  (`AUdot.Total.idem_mul_idem`) that cut out the morphism modules
  (`AUdot.Total.idem_mul_ofHom`, `ofHom_mul_idem`), which embed (`AUdot.Total.ofHom_injective`).
* The product is bilinear over `ℤ[q, q⁻¹]` (`AUdot.Total.smul_mul_eq`, `mul_smul_eq`).
* The ring is not zero for a root datum (`AUdot.Total.idem_ne_zero_of_rootDatum`) and is zero
  otherwise (`AUdot.Total.eq_zero_of_not_rootDatum`); it has no unit when there are infinitely
  many weights (`AUdot.Total.not_exists_left_unit`).
* Rank one: `1_(lam + 2) E 1_lam = E 1_lam ≠ 0` (`AUdot.Total.rankOne_idem_mul_E`), and the ring
  is not commutative (`AUdot.Total.rankOne_not_commutative`).  The order of the factors matters
  inside one summand (`AUdot.Total.affineA1_mul_eq`, `affineA1_mul_ne`).
-/

namespace QuantumGroup

open CategoryTheory TensorProduct

namespace LusztigCategory

section Rational

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The identity of a weight is the idempotent `1_lam`. -/
theorem rational_id_eq (lam : X) :
    𝟙 (of 0 C α h lam) = UdotOver.one C α h (RatFunc ℚ) Udot.indeterminate lam :=
  rfl

/-- The composite of `f : lam → mu` followed by `g : mu → nu` is the product `g f` of `U̇`. -/
theorem rational_comp_eq (lam mu nu : X) (f : of 0 C α h lam ⟶ of 0 C α h mu)
    (g : of 0 C α h mu ⟶ of 0 C α h nu) : f ≫ g = Udot.comp C α h lam mu nu g f :=
  rfl

/-- The sum of two morphisms is their sum in the weight space. -/
theorem rational_add_eq (lam mu : X) (f g : of 0 C α h lam ⟶ of 0 C α h mu) :
    f + g = (f : Udot.Hom C α h lam mu) + (g : Udot.Hom C α h lam mu) :=
  rfl

/-- The multiple of a morphism by an element of `ℚ(q)` is its multiple in the weight space. -/
theorem rational_smul_eq (lam mu : X) (r : RatFunc ℚ) (f : of 0 C α h lam ⟶ of 0 C α h mu) :
    r • f = r • (f : Udot.Hom C α h lam mu) :=
  rfl

/-- Products of generators compose by concatenation: `E_v 1_lam` followed by `E_u 1_mu` is
`E_(u ++ v) 1_lam`. -/
theorem rationalWord_comp (lam mu nu : X) (u v : List (ℤˣ × I × ℕ))
    (hu : mu + Udot.wtDiv α u = nu) (hv : lam + Udot.wtDiv α v = mu)
    (huv : lam + Udot.wtDiv α (u ++ v) = nu) :
    rationalWord C α h v lam mu hv ≫ rationalWord C α h u mu nu hu =
      rationalWord C α h (u ++ v) lam nu huv :=
  UdotOver.comp_divWord C α h (RatFunc ℚ) Udot.indeterminate lam mu nu u v hu hv huv

/-- The empty product of generators is the identity. -/
theorem rationalWord_nil (lam : X) (hw : lam + Udot.wtDiv α ([] : List (ℤˣ × I × ℕ)) = lam) :
    rationalWord C α h [] lam lam hw = 𝟙 (of 0 C α h lam) :=
  UdotOver.divWord_nil C α h (RatFunc ℚ) Udot.indeterminate lam hw

/-- The relation `(E_i F_i - F_i E_i) 1_lam = [⟨h_i, lam⟩]_(q_i) 1_lam` between the composites
of the generating arrows, with `q_i = q ^ d i`. -/
theorem rational_commutator (i : I) (lam mu nu : X)
    (hF : lam + Udot.wtDiv α [((-1 : ℤˣ), i, 1)] = mu)
    (hE : mu + Udot.wtDiv α [((1 : ℤˣ), i, 1)] = lam)
    (hE' : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1)] = nu)
    (hF' : nu + Udot.wtDiv α [((-1 : ℤˣ), i, 1)] = lam) :
    rationalWord C α h [(-1, i, 1)] lam mu hF ≫ rationalWord C α h [(1, i, 1)] mu lam hE -
        rationalWord C α h [(1, i, 1)] lam nu hE' ≫ rationalWord C α h [(-1, i, 1)] nu lam hF' =
      qInt (Udot.indeterminate ^ C.d i) (h i lam) • 𝟙 (of 0 C α h lam) := by
  have h1 : lam + Udot.wtDiv α ([((1 : ℤˣ), i, 1)] ++ [((-1 : ℤˣ), i, 1)]) = lam := by
    rw [UdotOver.wtDiv_append, add_comm (Udot.wtDiv α _), ← add_assoc, hF, hE]
  have h2 : lam + Udot.wtDiv α ([((-1 : ℤˣ), i, 1)] ++ [((1 : ℤˣ), i, 1)]) = lam := by
    rw [UdotOver.wtDiv_append, add_comm (Udot.wtDiv α _), ← add_assoc, hE', hF']
  rw [rationalWord_comp C α h lam mu lam _ _ hE hF h1,
    rationalWord_comp C α h lam nu lam _ _ hF' hE' h2]
  exact UdotOver.divWord_EF_sub_FE C α h (RatFunc ℚ) Udot.indeterminate i lam h1 h2

/-- The relation `E_i F_j 1_lam = F_j E_i 1_lam` for `i ≠ j` between the composites of the
generating arrows. -/
theorem rational_commutator_of_ne {i j : I} (hij : i ≠ j) (lam mu nu xi : X)
    (hF : lam + Udot.wtDiv α [((-1 : ℤˣ), j, 1)] = mu)
    (hE : mu + Udot.wtDiv α [((1 : ℤˣ), i, 1)] = xi)
    (hE' : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1)] = nu)
    (hF' : nu + Udot.wtDiv α [((-1 : ℤˣ), j, 1)] = xi) :
    rationalWord C α h [(-1, j, 1)] lam mu hF ≫ rationalWord C α h [(1, i, 1)] mu xi hE =
      rationalWord C α h [(1, i, 1)] lam nu hE' ≫ rationalWord C α h [(-1, j, 1)] nu xi hF' := by
  have h1 : lam + Udot.wtDiv α ([((1 : ℤˣ), i, 1)] ++ [((-1 : ℤˣ), j, 1)]) = xi := by
    rw [UdotOver.wtDiv_append, add_comm (Udot.wtDiv α _), ← add_assoc, hF, hE]
  have h2 : lam + Udot.wtDiv α ([((-1 : ℤˣ), j, 1)] ++ [((1 : ℤˣ), i, 1)]) = xi := by
    rw [UdotOver.wtDiv_append, add_comm (Udot.wtDiv α _), ← add_assoc, hE', hF']
  rw [rationalWord_comp C α h lam mu xi _ _ hE hF h1,
    rationalWord_comp C α h lam nu xi _ _ hF' hE' h2]
  exact UdotOver.divWord_EF_eq_FE C α h (RatFunc ℚ) Udot.indeterminate hij lam xi h1 h2

/-- For a root datum, `⟨h_i, α_j⟩ = a_ij`, the identities of the weights are not zero. -/
theorem rational_id_ne_zero_of_rootDatum (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X) :
    𝟙 (of 0 C α h lam) ≠ 0 := by
  obtain ⟨B, hB⟩ := Udot.exists_isLusztigForm C α h hα
  have hw : lam + UdotOver.wt α ([] : List (ℤˣ × I)) = lam := by
    rw [UdotOver.wt_nil, add_zero]
  have h1 := hB.one_one lam hw
  intro h0
  have h2 : Udot.wordClass C α h lam lam [] hw =
      UdotOver.one C α h (RatFunc ℚ) Udot.indeterminate lam :=
    Subtype.ext (congrArg (UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam)
      (UdotOver.word_nil (RatFunc ℚ)))
  have h3 : UdotOver.one C α h (RatFunc ℚ) Udot.indeterminate lam = 0 := h0
  rw [h2, h3] at h1
  change B lam lam 0 0 = 1 at h1
  rw [map_zero] at h1
  exact zero_ne_one h1

/-- Outside root data, where `⟨h_i, α_j⟩ ≠ a_ij` for some `i`, `j`, all morphism spaces are
zero: the stated default. -/
theorem rational_subsingleton_hom_of_not_rootDatum (hα : ¬ ∀ i j, h i (α j) = C.cartan i j)
    (lam mu : X) : Subsingleton (of 0 C α h lam ⟶ of 0 C α h mu) := by
  have key : ∀ x : Udot.Hom C α h lam mu, x = 0 := by
    intro x
    obtain ⟨a, ha⟩ := UdotOver.mkFrom_surjective C α h (RatFunc ℚ) Udot.indeterminate lam x.1
    refine Subtype.ext (ha.symm.trans ?_)
    exact (UdotOver.mkFrom_eq_zero_iff C α h (RatFunc ℚ) Udot.indeterminate lam a).2
      (Submodule.subset_span (Or.inr hα))
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- There are no morphisms but zero between two weights whose difference is not a combination
of simple roots: the generating arrows change the weight by `± α_i`. -/
theorem rational_subsingleton_hom_of_not_mem_closure (lam mu : X)
    (hmu : mu - lam ∉ AddSubgroup.closure (Set.range α)) :
    Subsingleton (of 0 C α h lam ⟶ of 0 C α h mu) := by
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
  have key : ∀ y : Udot.Hom C α h lam mu, y = 0 := by
    intro y
    have hy : y.1 ∈ (⊥ : Submodule (RatFunc ℚ)
        (UdotOver.From C α h (RatFunc ℚ) Udot.indeterminate lam)) := by
      rw [← hbot]
      exact y.2
    exact Subtype.ext ((Submodule.mem_bot _).mp hy)
  exact ⟨fun x y => (key x).trans (key y).symm⟩

end Rational

section RationalRankOne

variable (C : CartanDatum (Fin 1))

/-- In rank one, with the weights `ℤ` and the simple root `2`, the `n`-fold composites
`E^n 1_lam` of the generating arrows are not zero. -/
theorem rational_rankOne_E_pow_ne_zero (n : ℕ) (lam mu : ℤ)
    (hw : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
        (List.replicate n ((1 : ℤˣ), (0 : Fin 1), 1)) =
      mu) :
    rationalWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (List.replicate n (1, 0, 1))
      lam mu hw ≠ 0 :=
  UdotOver.rankOne_divWord_E_ne_zero Udot.indeterminate C n lam mu hw

/-- In rank one, with the weights `ℤ` and the simple root `2`, there are no morphisms but zero
between two weights of different parity, for instance from `0` to `1`. -/
theorem rational_rankOne_subsingleton_hom (lam mu : ℤ) (hodd : ¬ 2 ∣ mu - lam) :
    Subsingleton (of 0 C (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam ⟶
      of 0 C (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) mu) :=
  ⟨fun x y => (UdotOver.rankOne_hom_eq_zero_of_odd Udot.indeterminate C lam mu hodd x).trans
    (UdotOver.rankOne_hom_eq_zero_of_odd Udot.indeterminate C lam mu hodd y).symm⟩

end RationalRankOne

section RationalOrder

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

/-- The order of composition.  For the affine Cartan datum `A₁⁽¹⁾` with the weights `ℤ`, the
simple roots `2`, `-2` and the simple coroots `id`, `-id`, the morphisms `E_0 E_1 1_lam` and
`E_1 E_0 1_lam` are endomorphisms of `lam`, and `E_0 E_1 1_lam` followed by `E_1 E_0 1_lam` is
`E_1 E_0 E_0 E_1 1_lam`. -/
theorem rational_affineA1_comp_eq (lam : ℤ) :
    @CategoryStruct.comp (LusztigCategory.linear CartanDatum.affineA1 affineRoots affineCoroots 0) _
        lam lam lam
        (UdotOver.divWord CartanDatum.affineA1 affineRoots affineCoroots (RatFunc ℚ)
          Udot.indeterminate [(1, 0, 1), (1, 1, 1)] lam lam (by simp [Udot.wtDiv, affineRoots]))
        (UdotOver.divWord CartanDatum.affineA1 affineRoots affineCoroots (RatFunc ℚ)
          Udot.indeterminate [(1, 1, 1), (1, 0, 1)] lam lam (by simp [Udot.wtDiv, affineRoots])) =
      UdotOver.divWord CartanDatum.affineA1 affineRoots affineCoroots (RatFunc ℚ)
        Udot.indeterminate [(1, 1, 1), (1, 0, 1), (1, 0, 1), (1, 1, 1)] lam lam
        (by simp [Udot.wtDiv, affineRoots]) :=
  UdotOver.comp_divWord CartanDatum.affineA1 affineRoots affineCoroots (RatFunc ℚ)
    Udot.indeterminate lam lam lam [(1, 1, 1), (1, 0, 1)] [(1, 0, 1), (1, 1, 1)] _ _ _

/-- The composite of `E_0 E_1 1_lam` followed by `E_1 E_0 1_lam` is not `E_0 E_1 E_1 E_0 1_lam`,
the product of the two in the order of composition. -/
theorem rational_affineA1_comp_ne (lam : ℤ) :
    @CategoryStruct.comp (LusztigCategory.linear CartanDatum.affineA1 affineRoots affineCoroots 0) _
        lam lam lam
        (UdotOver.divWord CartanDatum.affineA1 affineRoots affineCoroots (RatFunc ℚ)
          Udot.indeterminate [(1, 0, 1), (1, 1, 1)] lam lam (by simp [Udot.wtDiv, affineRoots]))
        (UdotOver.divWord CartanDatum.affineA1 affineRoots affineCoroots (RatFunc ℚ)
          Udot.indeterminate [(1, 1, 1), (1, 0, 1)] lam lam (by simp [Udot.wtDiv, affineRoots])) ≠
      UdotOver.divWord CartanDatum.affineA1 affineRoots affineCoroots (RatFunc ℚ)
        Udot.indeterminate [(1, 0, 1), (1, 1, 1), (1, 1, 1), (1, 0, 1)] lam lam
        (by simp [Udot.wtDiv, affineRoots]) := by
  rw [rational_affineA1_comp_eq]
  exact (Udot.divWord_pos_four_ne CartanDatum.affineA1 affineRoots affineCoroots
    affineCoroots_affineRoots (i := 0) (j := 1) (by decide) rfl rfl rfl rfl lam lam _ _).symm

end RationalOrder

section Integral

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The identity of a weight is the idempotent `1_lam` of the integral form. -/
theorem integral_id_eq (lam : X) : 𝟙 (of 1 C α h lam) = AUdot.one C α h lam :=
  rfl

/-- The composite of `f : lam → mu` followed by `g : mu → nu` is the product `g f` of `AU̇`. -/
theorem integral_comp_eq (lam mu nu : X) (f : of 1 C α h lam ⟶ of 1 C α h mu)
    (g : of 1 C α h mu ⟶ of 1 C α h nu) : f ≫ g = AUdot.comp C α h lam mu nu g f :=
  rfl

/-- The sum of two morphisms is their sum in the weight space of the integral form. -/
theorem integral_add_eq (lam mu : X) (f g : of 1 C α h lam ⟶ of 1 C α h mu) :
    f + g = (f : AUdot.Hom C α h lam mu) + (g : AUdot.Hom C α h lam mu) :=
  rfl

/-- The multiple of a morphism by a Laurent polynomial is its multiple in the weight space of
the integral form. -/
theorem integral_smul_eq (lam mu : X) (r : LaurentPolynomial ℤ)
    (f : of 1 C α h lam ⟶ of 1 C α h mu) :
    r • f = r • (f : AUdot.Hom C α h lam mu) :=
  rfl

/-- The variable `T` of the Laurent polynomials acts on the morphisms as the indeterminate `q`
of `ℚ(q)`: `T 1_lam = q 1_lam` in `1_lam U̇ 1_lam`. -/
theorem integral_T_smul_id (lam : X) :
    (((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • 𝟙 (of 1 C α h lam) :
        of 1 C α h lam ⟶ of 1 C α h lam) : AUdot.Hom C α h lam lam).1 =
      (Udot.indeterminate : RatFunc ℚ) • (AUdot.one C α h lam).1 := by
  have h1 := UdotOver.T_smul C α h (RatFunc ℚ) Udot.indeterminate lam lam 1 (AUdot.one C α h lam).1
  rw [zpow_one] at h1
  exact h1

/-- The inclusion of Lusztig's category over `ℤ[q, q⁻¹]` into the category over `ℚ(q)`: the
identity on the weights, and on morphisms the inclusion of `1_mu (AU̇) 1_lam` into
`1_mu U̇ 1_lam`. -/
noncomputable def inclusion : LusztigCategory.linear C α h 1 ⥤ LusztigCategory.linear C α h 0 where
  obj lam := lam
  map f := AUdotOver.val C α h (RatFunc ℚ) Udot.indeterminate _ _ f
  map_id lam := AUdotOver.val_one C α h (RatFunc ℚ) Udot.indeterminate lam
  map_comp f g := AUdotOver.val_comp C α h (RatFunc ℚ) Udot.indeterminate _ _ _ g f

/-- The inclusion is the identity on objects. -/
theorem inclusion_obj (lam : X) :
    (inclusion C α h).obj (of 1 C α h lam) = of 0 C α h lam :=
  rfl

/-- The inclusion is faithful: the category over `ℤ[q, q⁻¹]` is a subcategory of the category
over `ℚ(q)`. -/
theorem inclusion_faithful : (inclusion C α h).Faithful :=
  ⟨fun {lam mu} _ _ hfg =>
    AUdotOver.val_injective C α h (RatFunc ℚ) Udot.indeterminate lam mu hfg⟩

/-- The inclusion is additive. -/
theorem inclusion_map_add (lam mu : X) (f g : of 1 C α h lam ⟶ of 1 C α h mu) :
    (inclusion C α h).map (f + g) = (inclusion C α h).map f + (inclusion C α h).map g :=
  rfl

/-- The product of divided powers `E_w 1_lam` attached to a signed sequence with divided powers
`w`, as a morphism from `lam` to `mu = lam + wtDiv α w`.  The divided powers
`E_i^(r) 1_lam : lam → lam + r α i` and `F_i^(r) 1_lam : lam → lam - r α i` are the cases
`w = [(1, i, r)]` and `w = [(-1, i, r)]`. -/
noncomputable def integralWord (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + Udot.wtDiv α w = mu) : of 1 C α h lam ⟶ of 1 C α h mu :=
  AUdot.divWord C α h w lam mu hw

/-- The morphisms from `lam` to `mu` are the combinations over `ℤ[q, q⁻¹]` of the products of
divided powers. -/
theorem integral_span_word (lam mu : X) :
    Submodule.span (LaurentPolynomial ℤ)
      {x : of 1 C α h lam ⟶ of 1 C α h mu | ∃ (w : List (ℤˣ × I × ℕ))
        (hw : lam + Udot.wtDiv α w = mu), x = integralWord C α h w lam mu hw} = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  have key : ∀ y (hy : y ∈ AUdotOver.homSubmodule C α h (RatFunc ℚ) Udot.indeterminate lam mu),
      (⟨y, hy⟩ : AUdot.Hom C α h lam mu) ∈ Submodule.span (LaurentPolynomial ℤ)
        {x : AUdot.Hom C α h lam mu | ∃ (w : List (ℤˣ × I × ℕ)) (hw : lam + Udot.wtDiv α w = mu),
          x = AUdot.divWord C α h w lam mu hw} := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, hw, rfl⟩ := hy
      exact Submodule.subset_span ⟨w, hw, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
    | smul c y _ hy => exact Submodule.smul_mem _ c hy
  exact key x hx

/-- Products of divided powers compose by concatenation: `E_v 1_lam` followed by `E_u 1_mu` is
`E_(u ++ v) 1_lam`. -/
theorem integralWord_comp (lam mu nu : X) (u v : List (ℤˣ × I × ℕ))
    (hu : mu + Udot.wtDiv α u = nu) (hv : lam + Udot.wtDiv α v = mu)
    (huv : lam + Udot.wtDiv α (u ++ v) = nu) :
    integralWord C α h v lam mu hv ≫ integralWord C α h u mu nu hu =
      integralWord C α h (u ++ v) lam nu huv :=
  AUdotOver.comp_divWord' C α h (RatFunc ℚ) Udot.indeterminate lam mu nu u v hu hv huv

/-- The empty product of divided powers is the identity. -/
theorem integralWord_nil (lam : X) (hw : lam + Udot.wtDiv α ([] : List (ℤˣ × I × ℕ)) = lam) :
    integralWord C α h [] lam lam hw = 𝟙 (of 1 C α h lam) :=
  AUdotOver.divWord_nil C α h (RatFunc ℚ) Udot.indeterminate lam hw

/-- The divided power is the power divided by the quantum factorial: `[n]_i! E_i^(n) 1_lam` is
the product `E_i ⋯ E_i 1_lam` of `n` generating arrows, and likewise for `F_i`; the quantum
factorial is taken in `ℤ[T, T⁻¹]` at `T ^ d i`. -/
theorem integral_qFactorial_smul_word (e : ℤˣ) (i : I) (n : ℕ) (lam mu : X)
    (hw : lam + Udot.wtDiv α [(e, i, n)] = mu)
    (hw' : lam + Udot.wtDiv α (List.replicate n (e, i, 1)) = mu) :
    qFactorial ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i) n •
        integralWord C α h [(e, i, n)] lam mu hw =
      integralWord C α h (List.replicate n (e, i, 1)) lam mu hw' :=
  AUdotOver.qFactorial_smul_divWord C α h (RatFunc ℚ) Udot.indeterminate e i n lam mu hw hw'
    (qFactorial_ne_zero _ (pow_zpow_eq_one _ ratFuncX_zpow_eq_one (C.d_pos i).ne') n)

/-- The relation `(E_i F_i - F_i E_i) 1_lam = [⟨h_i, lam⟩]_i 1_lam` between the composites of
the generating arrows, the quantum integer being taken in `ℤ[T, T⁻¹]` at `T ^ d i`. -/
theorem integral_commutator (i : I) (lam mu nu : X)
    (hF : lam + Udot.wtDiv α [((-1 : ℤˣ), i, 1)] = mu)
    (hE : mu + Udot.wtDiv α [((1 : ℤˣ), i, 1)] = lam)
    (hE' : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1)] = nu)
    (hF' : nu + Udot.wtDiv α [((-1 : ℤˣ), i, 1)] = lam) :
    integralWord C α h [(-1, i, 1)] lam mu hF ≫ integralWord C α h [(1, i, 1)] mu lam hE -
        integralWord C α h [(1, i, 1)] lam nu hE' ≫ integralWord C α h [(-1, i, 1)] nu lam hF' =
      qInt ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i) (h i lam) •
        𝟙 (of 1 C α h lam) := by
  have h1 : lam + Udot.wtDiv α ([((1 : ℤˣ), i, 1)] ++ [((-1 : ℤˣ), i, 1)]) = lam := by
    rw [UdotOver.wtDiv_append, add_comm (Udot.wtDiv α _), ← add_assoc, hF, hE]
  have h2 : lam + Udot.wtDiv α ([((-1 : ℤˣ), i, 1)] ++ [((1 : ℤˣ), i, 1)]) = lam := by
    rw [UdotOver.wtDiv_append, add_comm (Udot.wtDiv α _), ← add_assoc, hE', hF']
  rw [integralWord_comp C α h lam mu lam _ _ hE hF h1,
    integralWord_comp C α h lam nu lam _ _ hF' hE' h2]
  exact AUdotOver.commutator_relation C α h (RatFunc ℚ) Udot.indeterminate i lam h1 h2

/-- The quantum Serre relations: for `i ≠ j` and `n = 1 - a i j`,
`∑_l (-1)^l [n choose l]_i E_i^(n-l) E_j E_i^l 1_lam = 0`, and the same for the `F`s, with the
Gaussian binomial coefficients taken in `ℤ[T, T⁻¹]` at `T ^ d i`. -/
theorem integral_serre (e : ℤˣ) {i j : I} (hij : i ≠ j) (lam mu : X)
    (hw : ∀ l : Fin (C.serreExp i j + 1), lam + Udot.wtDiv α
      (List.replicate (C.serreExp i j - l) (e, i, 1) ++ (e, j, 1) :: List.replicate l (e, i, 1)) =
        mu) :
    ∑ l : Fin (C.serreExp i j + 1),
      ((-1) ^ (l : ℕ) * qBinomial ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i)
          (C.serreExp i j) l) •
        integralWord C α h
          (List.replicate (C.serreExp i j - l) (e, i, 1) ++ (e, j, 1) :: List.replicate l (e, i, 1))
          lam mu (hw l) = 0 :=
  AUdotOver.serre_relation C α h (RatFunc ℚ) Udot.indeterminate e hij lam mu hw

/-- For a root datum, `⟨h_i, α_j⟩ = a_ij`, the identities of the weights are not zero. -/
theorem integral_id_ne_zero_of_rootDatum (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X) :
    𝟙 (of 1 C α h lam) ≠ 0 := fun h0 =>
  rational_id_ne_zero_of_rootDatum C α h hα lam
    (congrArg (AUdotOver.val C α h (RatFunc ℚ) Udot.indeterminate lam lam) h0)

/-- Outside root data, where `⟨h_i, α_j⟩ ≠ a_ij` for some `i`, `j`, all morphism modules are
zero: the stated default. -/
theorem integral_subsingleton_hom_of_not_rootDatum (hα : ¬ ∀ i j, h i (α j) = C.cartan i j)
    (lam mu : X) : Subsingleton (of 1 C α h lam ⟶ of 1 C α h mu) := by
  have hsub := rational_subsingleton_hom_of_not_rootDatum C α h hα lam mu
  exact ⟨fun x y => AUdotOver.val_injective C α h (RatFunc ℚ) Udot.indeterminate lam mu
    (hsub.elim _ _)⟩

end Integral

section IntegralRankOne

variable (C : CartanDatum (Fin 1))

/-- In rank one, with the weights `ℤ` and the simple root `2`, the divided powers `E^(n) 1_lam`
are not zero. -/
theorem integral_rankOne_E_ne_zero (n : ℕ) (lam mu : ℤ)
    (hw : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), (0 : Fin 1), n)] = mu) :
    integralWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0, n)] lam mu hw ≠ 0 := by
  intro h0
  have hw' : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      (List.replicate n ((1 : ℤˣ), (0 : Fin 1), 1)) = mu := by
    rw [UdotOver.wtDiv_replicate, hw]
  have h1 := integral_qFactorial_smul_word C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1 0 n
    lam mu hw hw'
  rw [h0, smul_zero] at h1
  exact AUdotOver.sl2_E_pow_ne_zero (RatFunc ℚ) Udot.indeterminate C n lam mu hw' h1.symm

/-- The category over `ℤ[q, q⁻¹]` is smaller than the category over `ℚ(q)`: in rank one a
multiple `c 1_1` of the identity of the weight `1` is the image of a morphism of version `1`
exactly when `c` is the value at `q` of a Laurent polynomial with integer coefficients. -/
theorem integral_rankOne_smul_id_mem_range_iff (c : RatFunc ℚ) :
    (∃ f : of 1 C (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1 ⟶
          of 1 C (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1,
        (inclusion C (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)).map f =
          c • 𝟙 (of 0 C (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1)) ↔
      ∃ p : LaurentPolynomial ℤ, UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate p = c :=
  AUdotOver.sl2_smul_one_mem_iff (RatFunc ℚ) Udot.indeterminate C c

/-- In rank one the morphism `(1/2) 1_1` of version `0` is not a morphism of version `1`: the
inclusion is not full. -/
theorem integral_rankOne_half_smul_id_not_mem_range :
    ¬ ∃ f : of 1 C (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1 ⟶
          of 1 C (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1,
        (inclusion C (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)).map f =
          (2⁻¹ : RatFunc ℚ) •
            𝟙 (of 0 C (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1) := by
  rw [integral_rankOne_smul_id_mem_range_iff]
  rintro ⟨p, hp⟩
  exact UdotOver.ratFunc_laurentEval_ne_half p hp

end IntegralRankOne

section IntegralOrder

/-- The order of composition.  For the affine Cartan datum `A₁⁽¹⁾` with the weights `ℤ`, the
simple roots `2`, `-2` and the simple coroots `id`, `-id`, the morphisms `E_0 E_1 1_lam` and
`E_1 E_0 1_lam` are endomorphisms of `lam`, and `E_0 E_1 1_lam` followed by `E_1 E_0 1_lam` is
`E_1 E_0 E_0 E_1 1_lam`. -/
theorem integral_affineA1_comp_eq (lam : ℤ) :
    @CategoryStruct.comp (LusztigCategory.linear CartanDatum.affineA1 affineRoots affineCoroots 1) _
        lam lam lam
        (AUdot.divWord CartanDatum.affineA1 affineRoots affineCoroots
          [(1, 0, 1), (1, 1, 1)] lam lam (by simp [Udot.wtDiv, affineRoots]))
        (AUdot.divWord CartanDatum.affineA1 affineRoots affineCoroots
          [(1, 1, 1), (1, 0, 1)] lam lam (by simp [Udot.wtDiv, affineRoots])) =
      AUdot.divWord CartanDatum.affineA1 affineRoots affineCoroots
        [(1, 1, 1), (1, 0, 1), (1, 0, 1), (1, 1, 1)] lam lam
        (by simp [Udot.wtDiv, affineRoots]) :=
  AUdotOver.comp_divWord' CartanDatum.affineA1 affineRoots affineCoroots (RatFunc ℚ)
    Udot.indeterminate lam lam lam [(1, 1, 1), (1, 0, 1)] [(1, 0, 1), (1, 1, 1)] _ _ _

/-- The composite of `E_0 E_1 1_lam` followed by `E_1 E_0 1_lam` is not `E_0 E_1 E_1 E_0 1_lam`,
the product of the two in the order of composition. -/
theorem integral_affineA1_comp_ne (lam : ℤ) :
    @CategoryStruct.comp (LusztigCategory.linear CartanDatum.affineA1 affineRoots affineCoroots 1) _
        lam lam lam
        (AUdot.divWord CartanDatum.affineA1 affineRoots affineCoroots
          [(1, 0, 1), (1, 1, 1)] lam lam (by simp [Udot.wtDiv, affineRoots]))
        (AUdot.divWord CartanDatum.affineA1 affineRoots affineCoroots
          [(1, 1, 1), (1, 0, 1)] lam lam (by simp [Udot.wtDiv, affineRoots])) ≠
      AUdot.divWord CartanDatum.affineA1 affineRoots affineCoroots
        [(1, 0, 1), (1, 1, 1), (1, 1, 1), (1, 0, 1)] lam lam
        (by simp [Udot.wtDiv, affineRoots]) := by
  rw [integral_affineA1_comp_eq]
  intro heq
  have hw : lam + Udot.wtDiv affineRoots
      [((1 : ℤˣ), (0 : Fin 2), 1), (1, 1, 1), (1, 1, 1), (1, 0, 1)] = lam := by
    simp [Udot.wtDiv, affineRoots]
  have hw' : lam + Udot.wtDiv affineRoots
      [((1 : ℤˣ), (1 : Fin 2), 1), (1, 0, 1), (1, 0, 1), (1, 1, 1)] = lam := by
    simp [Udot.wtDiv, affineRoots]
  exact Udot.divWord_pos_four_ne CartanDatum.affineA1 affineRoots
    affineCoroots affineCoroots_affineRoots (i := 0) (j := 1)
    (by decide) rfl rfl rfl rfl lam lam hw hw' (congrArg Subtype.val heq).symm

end IntegralOrder

section Classical

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The specialization at `q = 1` of a morphism of the version over `ℤ[q, q⁻¹]`: the morphism
`1 ⊗ x` of the version at `q = 1`. -/
noncomputable def specialize (lam mu : X) (x : of 1 C α h lam ⟶ of 1 C α h mu) :
    of 2 C α h lam ⟶ of 2 C α h mu :=
  ((1 : AUdot.ClassicalRing) ⊗ₜ[LaurentPolynomial ℤ] (x : AUdot.Hom C α h lam mu) :
    AUdot.ClassicalHom C α h lam mu)

/-- Specialization at `q = 1` preserves the identities. -/
theorem specialize_id (lam : X) :
    specialize C α h lam lam (𝟙 (of 1 C α h lam)) = 𝟙 (of 2 C α h lam) :=
  rfl

/-- Specialization at `q = 1` preserves composites. -/
theorem specialize_comp (lam mu nu : X) (f : of 1 C α h lam ⟶ of 1 C α h mu)
    (g : of 1 C α h mu ⟶ of 1 C α h nu) :
    specialize C α h lam nu (f ≫ g) = specialize C α h lam mu f ≫ specialize C α h mu nu g := by
  refine ((AUdot.classicalComp_tmul C α h lam mu nu 1 1 g f).trans ?_).symm
  rw [mul_one]
  rfl

/-- Specialization at `q = 1` is additive. -/
theorem specialize_add (lam mu : X) (f g : of 1 C α h lam ⟶ of 1 C α h mu) :
    specialize C α h lam mu (f + g) = specialize C α h lam mu f + specialize C α h lam mu g :=
  TensorProduct.tmul_add (R := LaurentPolynomial ℤ) (1 : AUdot.ClassicalRing)
    (f : AUdot.Hom C α h lam mu) (g : AUdot.Hom C α h lam mu)

/-- Specialization at `q = 1` preserves differences. -/
theorem specialize_sub (lam mu : X) (f g : of 1 C α h lam ⟶ of 1 C α h mu) :
    specialize C α h lam mu (f - g) = specialize C α h lam mu f - specialize C α h lam mu g :=
  TensorProduct.tmul_sub (R := LaurentPolynomial ℤ) (1 : AUdot.ClassicalRing)
    (f : AUdot.Hom C α h lam mu) (g : AUdot.Hom C α h lam mu)

/-- A Laurent polynomial acts on specializations through its class modulo `T - 1`, its image
under the quotient map `ℤ[q, q⁻¹] → ℤ[q, q⁻¹] / (q - 1)`. -/
theorem specialize_smul (lam mu : X) (r : LaurentPolynomial ℤ)
    (f : of 1 C α h lam ⟶ of 1 C α h mu) :
    specialize C α h lam mu (r • f) =
      algebraMap (LaurentPolynomial ℤ) AUdot.ClassicalRing r • specialize C α h lam mu f := by
  change (1 : AUdot.ClassicalRing) ⊗ₜ[LaurentPolynomial ℤ]
      (r • (f : AUdot.Hom C α h lam mu)) =
    algebraMap (LaurentPolynomial ℤ) AUdot.ClassicalRing r •
      ((1 : AUdot.ClassicalRing) ⊗ₜ[LaurentPolynomial ℤ] (f : AUdot.Hom C α h lam mu))
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul,
    mul_one, ← Algebra.algebraMap_eq_smul_one]

/-- At `q = 1` the variable `T` acts trivially: the specializations of `T x` and of `x`
agree. -/
theorem specialize_T_smul (lam mu : X) (f : of 1 C α h lam ⟶ of 1 C α h mu) :
    specialize C α h lam mu
        ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • f) =
      specialize C α h lam mu f := by
  have e : algebraMap (LaurentPolynomial ℤ) AUdot.ClassicalRing (LaurentPolynomial.T 1) = 1 :=
    mk_T_sub_one_T
  rw [specialize_smul, e, one_smul]

/-- Every morphism of the version at `q = 1` is the specialization of a morphism of the version
over `ℤ[q, q⁻¹]`. -/
theorem specialize_surjective (lam mu : X) : Function.Surjective (specialize C α h lam mu) := by
  have key : ∀ t : AUdot.ClassicalHom C α h lam mu, ∃ x : AUdot.Hom C α h lam mu,
      (1 : AUdot.ClassicalRing) ⊗ₜ[LaurentPolynomial ℤ] x = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, TensorProduct.tmul_zero _ _⟩
    | tmul b x =>
      obtain ⟨r, hr⟩ : ∃ r, algebraMap (LaurentPolynomial ℤ) AUdot.ClassicalRing r = b :=
        Ideal.Quotient.mk_surjective b
      refine ⟨r • x, ?_⟩
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← Algebra.algebraMap_eq_smul_one,
        hr]
    | add s t hs ht =>
      obtain ⟨x, rfl⟩ := hs
      obtain ⟨y, rfl⟩ := ht
      exact ⟨x + y, TensorProduct.tmul_add _ _ _⟩
  exact fun t => key t

/-- The kernel of the specialization at `q = 1`: the specialization of a morphism `f` of the
version over `ℤ[q, q⁻¹]` is zero exactly when `f` is a multiple of `T - 1`.  So the morphism
modules of the version at `q = 1` are the quotients of those over `ℤ[q, q⁻¹]` by `T - 1`. -/
theorem specialize_eq_zero_iff (lam mu : X) (f : of 1 C α h lam ⟶ of 1 C α h mu) :
    specialize C α h lam mu f = 0 ↔
      ∃ g : of 1 C α h lam ⟶ of 1 C α h mu,
        f = (LaurentPolynomial.T 1 - 1 : LaurentPolynomial ℤ) • g :=
  one_tmul_eq_zero_iff_of_span_singleton (LaurentPolynomial.T 1 - 1 : LaurentPolynomial ℤ)
    (f : AUdot.Hom C α h lam mu)

/-- The specialization functor from Lusztig's category over `ℤ[q, q⁻¹]` to its version at
`q = 1`: the identity on the weights, and `x ↦ 1 ⊗ x` on morphisms. -/
noncomputable def specialization : LusztigCategory.linear C α h 1 ⥤ LusztigCategory.linear C α h 2 where
  obj lam := lam
  map f := specialize C α h _ _ f
  map_id lam := specialize_id C α h lam
  map_comp f g := specialize_comp C α h _ _ _ f g

/-- The specialization functor is the identity on objects. -/
theorem specialization_obj (lam : X) :
    (specialization C α h).obj (of 1 C α h lam) = of 2 C α h lam :=
  rfl

/-- The specialization functor is full: the version at `q = 1` is a quotient of the version
over `ℤ[q, q⁻¹]`. -/
theorem specialization_full : (specialization C α h).Full :=
  ⟨fun {lam mu} f => specialize_surjective C α h lam mu f⟩

/-- The relation `(E_i F_i - F_i E_i) 1_lam = ⟨h_i, lam⟩ 1_lam` at `q = 1`, with the integer
`⟨h_i, lam⟩` in the place of the quantum integer. -/
theorem classical_commutator (i : I) (lam mu nu : X)
    (hF : lam + Udot.wtDiv α [((-1 : ℤˣ), i, 1)] = mu)
    (hE : mu + Udot.wtDiv α [((1 : ℤˣ), i, 1)] = lam)
    (hE' : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1)] = nu)
    (hF' : nu + Udot.wtDiv α [((-1 : ℤˣ), i, 1)] = lam) :
    specialize C α h lam mu (integralWord C α h [(-1, i, 1)] lam mu hF) ≫
          specialize C α h mu lam (integralWord C α h [(1, i, 1)] mu lam hE) -
        specialize C α h lam nu (integralWord C α h [(1, i, 1)] lam nu hE') ≫
          specialize C α h nu lam (integralWord C α h [(-1, i, 1)] nu lam hF') =
      h i lam • 𝟙 (of 2 C α h lam) := by
  rw [← specialize_comp, ← specialize_comp, ← specialize_sub,
    integral_commutator C α h i lam mu nu hF hE hE' hF', specialize_smul, specialize_id,
    show algebraMap (LaurentPolynomial ℤ) AUdot.ClassicalRing
        (qInt ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i) (h i lam)) =
      ((h i lam : ℤ) : AUdot.ClassicalRing) from mk_T_sub_one_qInt (C.d i) (h i lam)]
  exact Int.cast_smul_eq_zsmul AUdot.ClassicalRing (h i lam)
    (𝟙 (of 2 C α h lam) : AUdot.ClassicalHom C α h lam lam)

/-- At `q = 1` the divided power is the power divided by the factorial: `n! E_i^(n) 1_lam` is the
product `E_i ⋯ E_i 1_lam` of `n` generating arrows, and likewise for `F_i`. -/
theorem classical_factorial_smul_word (e : ℤˣ) (i : I) (n : ℕ) (lam mu : X)
    (hw : lam + Udot.wtDiv α [(e, i, n)] = mu)
    (hw' : lam + Udot.wtDiv α (List.replicate n (e, i, 1)) = mu) :
    n.factorial • specialize C α h lam mu (integralWord C α h [(e, i, n)] lam mu hw) =
      specialize C α h lam mu (integralWord C α h (List.replicate n (e, i, 1)) lam mu hw') := by
  rw [← integral_qFactorial_smul_word C α h e i n lam mu hw hw', specialize_smul,
    show algebraMap (LaurentPolynomial ℤ) AUdot.ClassicalRing
        (qFactorial ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i) n) =
      ((n.factorial : ℤ) : AUdot.ClassicalRing) from mk_T_sub_one_qFactorial (C.d i) n,
    Int.cast_natCast]
  exact (Nat.cast_smul_eq_nsmul AUdot.ClassicalRing n.factorial
    (specialize C α h lam mu (integralWord C α h [(e, i, n)] lam mu hw) :
      AUdot.ClassicalHom C α h lam mu)).symm

/-- Outside root data, where `⟨h_i, α_j⟩ ≠ a_ij` for some `i`, `j`, all morphism modules of the
version at `q = 1` are zero: the stated default. -/
theorem classical_subsingleton_hom_of_not_rootDatum (hα : ¬ ∀ i j, h i (α j) = C.cartan i j)
    (lam mu : X) : Subsingleton (of 2 C α h lam ⟶ of 2 C α h mu) := by
  have hsub := integral_subsingleton_hom_of_not_rootDatum C α h hα lam mu
  refine ⟨fun s t => ?_⟩
  obtain ⟨x, rfl⟩ := specialize_surjective C α h lam mu s
  obtain ⟨y, rfl⟩ := specialize_surjective C α h lam mu t
  rw [hsub.elim x y]

end Classical

section ClassicalRankOne

variable (C : CartanDatum (Fin 1))

/-- The version at `q = 1` is not zero and has characteristic zero: in rank one, with the
weights `ℤ` and the simple root `2`, an integer multiple `n 1_1` of the identity of the weight
`1` is zero only for `n = 0`.  In particular the commutator `(E F - F E) 1_1 = 1_1` at `q = 1`
is not zero. -/
theorem classical_rankOne_zsmul_id_eq_zero_iff (n : ℤ) :
    n • 𝟙 (of 2 C (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1) = 0 ↔ n = 0 := by
  have h1 : n • 𝟙 (of 2 C (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1) =
      ((n : AUdot.ClassicalRing) ⊗ₜ[LaurentPolynomial ℤ]
        AUdot.one C (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1 :
          AUdot.ClassicalHom C (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1 1) := by
    change n • ((1 : AUdot.ClassicalRing) ⊗ₜ[LaurentPolynomial ℤ]
      AUdot.one C (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1) = _
    rw [TensorProduct.smul_tmul', zsmul_eq_mul, mul_one]
  rw [h1]
  refine (AUdotOver.rankOne_tmul_one_eq_zero_iff C (n : AUdot.ClassicalRing)).trans ?_
  exact ⟨fun h0 => intCast_quotient_T_sub_one_injective (h0.trans Int.cast_zero.symm),
    fun h0 => by rw [h0, Int.cast_zero]⟩

end ClassicalRankOne

end LusztigCategory

namespace AUdot

namespace Total

section General

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] [DecidableEq X]
  (α : I → X) (h : I → X →+ ℤ)

/-- The inclusion of the morphism module `Hom(lam, mu) = 1_mu (AU̇) 1_lam` into the ring
`AU̇`. -/
noncomputable def ofHom (lam mu : X) : Hom C α h lam mu →ₗ[LaurentPolynomial ℤ] Total C α h :=
  DirectSum.lof (LaurentPolynomial ℤ) (X × X) (fun p : X × X => Hom C α h p.1 p.2) (lam, mu)

/-- The idempotent `1_lam` of the ring `AU̇`: the identity of the weight `lam`. -/
noncomputable def idem (lam : X) : Total C α h :=
  ofHom C α h lam lam (one C α h lam)

/-- On homogeneous elements with matching middle weight the product of `AU̇` is the product of
weight spaces: for `x` in `Hom(mu, nu)` and `y` in `Hom(lam, mu)` it is `x y` in
`Hom(lam, nu)`. -/
theorem ofHom_mul_ofHom (lam mu nu : X) (x : Hom C α h mu nu) (y : Hom C α h lam mu) :
    ofHom C α h mu nu x * ofHom C α h lam mu y =
      ofHom C α h lam nu (comp C α h lam mu nu x y) :=
  HomSum.mul_of_of_same (LaurentPolynomial ℤ) (comp C α h) lam mu nu x y

/-- The product of two morphisms is their composite in Lusztig's category over `ℤ[q, q⁻¹]`:
`g f` is `f` followed by `g`. -/
theorem ofHom_mul_ofHom_eq_comp (lam mu nu : X)
    (f : LusztigCategory.of 1 C α h lam ⟶ LusztigCategory.of 1 C α h mu)
    (g : LusztigCategory.of 1 C α h mu ⟶ LusztigCategory.of 1 C α h nu) :
    ofHom C α h mu nu g * ofHom C α h lam mu f = ofHom C α h lam nu (f ≫ g) :=
  ofHom_mul_ofHom C α h lam mu nu g f

/-- The product of homogeneous elements whose middle weights differ is zero: `x y = 0` for `x`
in `Hom(mu, nu)` and `y` in `Hom(lam, mu')` with `mu' ≠ mu`. -/
theorem ofHom_mul_ofHom_of_ne (lam mu mu' nu : X) (hmu : mu' ≠ mu) (x : Hom C α h mu nu)
    (y : Hom C α h lam mu') : ofHom C α h mu nu x * ofHom C α h lam mu' y = 0 :=
  HomSum.mul_of_of_ne (LaurentPolynomial ℤ) (comp C α h) lam mu mu' nu hmu x y

/-- The idempotents are pairwise orthogonal: `1_lam 1_mu = δ 1_lam`. -/
theorem idem_mul_idem (lam mu : X) :
    idem C α h lam * idem C α h mu = if lam = mu then idem C α h lam else 0 := by
  by_cases hlm : lam = mu
  · subst hlm
    rw [if_pos rfl, idem, ofHom_mul_ofHom]
    exact congrArg _ (AUdotOver.one_comp C α h (RatFunc ℚ) Udot.indeterminate lam lam _)
  · rw [if_neg hlm]
    exact ofHom_mul_ofHom_of_ne C α h mu lam mu lam (fun e => hlm e.symm) _ _

/-- Targets: for `x` in `Hom(lam, mu)`, `1_nu x` is `x` when `nu = mu` and `0` otherwise. -/
theorem idem_mul_ofHom (lam mu nu : X) (x : Hom C α h lam mu) :
    idem C α h nu * ofHom C α h lam mu x = if mu = nu then ofHom C α h lam mu x else 0 := by
  by_cases hmn : mu = nu
  · subst hmn
    rw [if_pos rfl, idem, ofHom_mul_ofHom]
    exact congrArg _ (AUdotOver.one_comp C α h (RatFunc ℚ) Udot.indeterminate lam mu x)
  · rw [if_neg hmn]
    exact ofHom_mul_ofHom_of_ne C α h lam nu mu nu hmn _ _

/-- See more: for `x` in `Hom(lam, mu)`, `x 1_nu` is `x` when `nu = lam` and `0` otherwise. -/
theorem ofHom_mul_idem (lam mu nu : X) (x : Hom C α h lam mu) :
    ofHom C α h lam mu x * idem C α h nu = if lam = nu then ofHom C α h lam mu x else 0 := by
  by_cases hln : lam = nu
  · subst hln
    rw [if_pos rfl, idem, ofHom_mul_ofHom]
    exact congrArg _ (AUdotOver.comp_one C α h (RatFunc ℚ) Udot.indeterminate lam mu x)
  · rw [if_neg hln]
    exact ofHom_mul_ofHom_of_ne C α h nu lam nu mu (fun e => hln e.symm) _ _

/-- Laurent polynomials move out of the left factor of a product. -/
theorem smul_mul_eq (c : LaurentPolynomial ℤ) (x y : Total C α h) : (c • x) * y = c • (x * y) :=
  LinearMap.map_smul₂ (mulHom C α h) c x y

/-- Laurent polynomials move out of the right factor of a product. -/
theorem mul_smul_eq (c : LaurentPolynomial ℤ) (x y : Total C α h) : x * (c • y) = c • (x * y) :=
  map_smul (mulHom C α h x) c y

/-- The morphism modules embed into the ring. -/
theorem ofHom_injective (lam mu : X) : Function.Injective (ofHom C α h lam mu) :=
  DirectSum.of_injective (β := fun p : X × X => Hom C α h p.1 p.2) (lam, mu)

/-- For a root datum, `⟨h_i, α_j⟩ = a_ij`, the idempotents `1_lam` of the ring `AU̇` are not
zero. -/
theorem idem_ne_zero_of_rootDatum (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X) :
    idem C α h lam ≠ 0 := fun h0 =>
  LusztigCategory.integral_id_ne_zero_of_rootDatum C α h hα lam
    (ofHom_injective C α h lam lam (h0.trans (map_zero _).symm))

/-- Outside root data, where `⟨h_i, α_j⟩ ≠ a_ij` for some `i`, `j`, the ring `AU̇` is zero: the
stated default. -/
theorem eq_zero_of_not_rootDatum (hα : ¬ ∀ i j, h i (α j) = C.cartan i j) (x : Total C α h) :
    x = 0 := by
  induction x using DirectSum.induction_on with
  | zero => rfl
  | add x y hx hy => rw [hx, hy, add_zero]
  | of p z =>
    have hz : z = 0 :=
      (LusztigCategory.integral_subsingleton_hom_of_not_rootDatum C α h hα p.1 p.2).elim _ _
    rw [hz, map_zero]

/-- The ring `AU̇` has no unit: for a root datum with infinitely many weights no element `e`
satisfies `e x = x` for all `x`.  (A finite sum of homogeneous elements misses some idempotent
`1_lam`.) -/
theorem not_exists_left_unit [Infinite X] (hα : ∀ i j, h i (α j) = C.cartan i j) :
    ¬ ∃ e : Total C α h, ∀ x : Total C α h, e * x = x := by
  rintro ⟨e, he⟩
  classical
  obtain ⟨lam, hlam⟩ := Infinite.exists_notMem_finset ((DFinsupp.support e).image Prod.fst)
  have h0 : e (lam, lam) = 0 := by
    by_contra hne
    exact hlam (Finset.mem_image.2 ⟨(lam, lam), DFinsupp.mem_support_iff.2 hne, rfl⟩)
  have h1 := congrArg (fun x : Total C α h => x (lam, lam)) (he (idem C α h lam))
  have h2 : (e * idem C α h lam) (lam, lam) =
      comp C α h lam lam lam (e (lam, lam)) (one C α h lam) :=
    HomSum.mul_of_apply (LaurentPolynomial ℤ) (comp C α h) e lam lam (one C α h lam)
  have h3 : (idem C α h lam) (lam, lam) = one C α h lam :=
    DirectSum.of_eq_same (β := fun p : X × X => Hom C α h p.1 p.2) (lam, lam) _
  simp only at h1
  rw [h2, h0, map_zero, LinearMap.zero_apply, h3] at h1
  exact LusztigCategory.integral_id_ne_zero_of_rootDatum C α h hα lam h1.symm

end General

section RankOne

variable (C : CartanDatum (Fin 1))

/-- The generator `E 1_lam` in rank one, with the weights `ℤ` and the simple root `2`, as an
element of the ring `AU̇`. -/
noncomputable def rankOneE (lam mu : ℤ) (hw : lam + 2 = mu) :
    Total C (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) :=
  ofHom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam mu
    (divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0, 1)] lam mu
      (by rw [← hw]; simp [Udot.wtDiv]))

/-- In rank one `E 1_lam` is not zero in the ring `AU̇`. -/
theorem rankOneE_ne_zero (lam mu : ℤ) (hw : lam + 2 = mu) : rankOneE C lam mu hw ≠ 0 := fun h0 =>
  LusztigCategory.integral_rankOne_E_ne_zero C 1 lam mu _
    (ofHom_injective C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam mu
      (h0.trans (map_zero _).symm))

/-- In rank one `1_(lam + 2) E 1_lam = E 1_lam`, and this element is not zero. -/
theorem rankOne_idem_mul_E (lam mu : ℤ) (hw : lam + 2 = mu) :
    idem C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) mu * rankOneE C lam mu hw =
        rankOneE C lam mu hw ∧ rankOneE C lam mu hw ≠ 0 := by
  refine ⟨?_, rankOneE_ne_zero C lam mu hw⟩
  rw [rankOneE, idem_mul_ofHom, if_pos rfl]

/-- The ring `AU̇` is not commutative: in rank one `E 1_0 · 1_0 = E 1_0` is not zero, while
`1_0 · E 1_0 = 0`. -/
theorem rankOne_not_commutative :
    rankOneE C 0 2 rfl * idem C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 0 ≠
      idem C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 0 * rankOneE C 0 2 rfl := by
  rw [rankOneE, ofHom_mul_idem, if_pos rfl, idem_mul_ofHom, if_neg (by norm_num)]
  exact rankOneE_ne_zero C 0 2 rfl

end RankOne

section Order

/-- The order of the factors inside one summand.  For the affine Cartan datum `A₁⁽¹⁾` with the
weights `ℤ`, the simple roots `2`, `-2` and the simple coroots `id`, `-id`, the product of
`E_0 E_1 1_lam` and `E_1 E_0 1_lam` in the ring `AU̇` is `E_0 E_1 E_1 E_0 1_lam`. -/
theorem affineA1_mul_eq (lam : ℤ) :
    ofHom CartanDatum.affineA1 LusztigCategory.affineRoots LusztigCategory.affineCoroots lam lam
        (divWord CartanDatum.affineA1 LusztigCategory.affineRoots LusztigCategory.affineCoroots
          [(1, 0, 1), (1, 1, 1)] lam lam (by simp [Udot.wtDiv, LusztigCategory.affineRoots])) *
      ofHom CartanDatum.affineA1 LusztigCategory.affineRoots LusztigCategory.affineCoroots lam lam
        (divWord CartanDatum.affineA1 LusztigCategory.affineRoots LusztigCategory.affineCoroots
          [(1, 1, 1), (1, 0, 1)] lam lam (by simp [Udot.wtDiv, LusztigCategory.affineRoots])) =
      ofHom CartanDatum.affineA1 LusztigCategory.affineRoots LusztigCategory.affineCoroots lam lam
        (divWord CartanDatum.affineA1 LusztigCategory.affineRoots LusztigCategory.affineCoroots
          [(1, 0, 1), (1, 1, 1), (1, 1, 1), (1, 0, 1)] lam lam
          (by simp [Udot.wtDiv, LusztigCategory.affineRoots])) := by
  rw [ofHom_mul_ofHom]
  exact congrArg _ (AUdotOver.comp_divWord' CartanDatum.affineA1 LusztigCategory.affineRoots
    LusztigCategory.affineCoroots (RatFunc ℚ) Udot.indeterminate lam lam lam [(1, 0, 1), (1, 1, 1)]
    [(1, 1, 1), (1, 0, 1)] _ _ _)

/-- The product of `E_0 E_1 1_lam` and `E_1 E_0 1_lam` in the ring `AU̇` is not
`E_1 E_0 E_0 E_1 1_lam`, their product in the other order. -/
theorem affineA1_mul_ne (lam : ℤ) :
    ofHom CartanDatum.affineA1 LusztigCategory.affineRoots LusztigCategory.affineCoroots lam lam
        (divWord CartanDatum.affineA1 LusztigCategory.affineRoots LusztigCategory.affineCoroots
          [(1, 0, 1), (1, 1, 1)] lam lam (by simp [Udot.wtDiv, LusztigCategory.affineRoots])) *
      ofHom CartanDatum.affineA1 LusztigCategory.affineRoots LusztigCategory.affineCoroots lam lam
        (divWord CartanDatum.affineA1 LusztigCategory.affineRoots LusztigCategory.affineCoroots
          [(1, 1, 1), (1, 0, 1)] lam lam (by simp [Udot.wtDiv, LusztigCategory.affineRoots])) ≠
      ofHom CartanDatum.affineA1 LusztigCategory.affineRoots LusztigCategory.affineCoroots lam lam
        (divWord CartanDatum.affineA1 LusztigCategory.affineRoots LusztigCategory.affineCoroots
          [(1, 1, 1), (1, 0, 1), (1, 0, 1), (1, 1, 1)] lam lam
          (by simp [Udot.wtDiv, LusztigCategory.affineRoots])) := by
  rw [affineA1_mul_eq]
  intro heq
  have hw : lam + Udot.wtDiv LusztigCategory.affineRoots
      [((1 : ℤˣ), (0 : Fin 2), 1), (1, 1, 1), (1, 1, 1), (1, 0, 1)] = lam := by
    simp [Udot.wtDiv, LusztigCategory.affineRoots]
  have hw' : lam + Udot.wtDiv LusztigCategory.affineRoots
      [((1 : ℤˣ), (1 : Fin 2), 1), (1, 0, 1), (1, 0, 1), (1, 1, 1)] = lam := by
    simp [Udot.wtDiv, LusztigCategory.affineRoots]
  exact Udot.divWord_pos_four_ne CartanDatum.affineA1 LusztigCategory.affineRoots
    LusztigCategory.affineCoroots LusztigCategory.affineCoroots_affineRoots (i := 0) (j := 1)
    (by decide) rfl rfl rfl rfl lam lam hw hw'
    (congrArg Subtype.val (ofHom_injective _ _ _ lam lam heq))

end Order

end Total

end AUdot

namespace LusztigCategory

section RationalSlTwo

/-- The sum `q + q⁻¹` is not `2` in `ℚ(q)`. -/
theorem indeterminate_add_inv_ne_two :
    (Udot.indeterminate : RatFunc ℚ) + ((Udot.indeterminate⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ≠ 2 := by
  intro h2
  have h4 : (Udot.indeterminate : RatFunc ℚ) *
      ((Udot.indeterminate⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) = 1 := Udot.indeterminate.mul_inv
  have h5 : ((Udot.indeterminate⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      2 - (Udot.indeterminate : RatFunc ℚ) := by
    rw [← h2]
    ring
  rw [h5] at h4
  have h3 : ((Udot.indeterminate : RatFunc ℚ) - 1) ^ 2 = 0 := by
    linear_combination -h4
  have h6 : (Udot.indeterminate : RatFunc ℚ) = 1 :=
    sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h3)
  have h7 : Udot.indeterminate ^ (1 : ℤ) = 1 := by
    rw [zpow_one]
    exact Units.ext h6
  exact absurd (ratFuncX_zpow_eq_one 1 h7) one_ne_zero

/-- For `𝔰𝔩_2`, with the weights `ℤ`, the simple root `2` and the simple coroot the identity,
the generating arrows satisfy `(E F - F E) 1_2 = (q + q⁻¹) 1_2`: the coefficient is the quantum
integer `[2]`. -/
theorem rational_slTwo_commutator_two
    (hF : (2 : ℤ) + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((-1 : ℤˣ), (0 : Fin 1), 1)] = 0)
    (hE : (0 : ℤ) + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), (0 : Fin 1), 1)] = 2)
    (hE' : (2 : ℤ) + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), (0 : Fin 1), 1)] = 4)
    (hF' : (4 : ℤ) + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((-1 : ℤˣ), (0 : Fin 1), 1)] = 2) :
    rationalWord (CartanDatum.typeA 1) (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          [(-1, 0, 1)] 2 0 hF ≫
        rationalWord (CartanDatum.typeA 1) (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          [(1, 0, 1)] 0 2 hE -
      rationalWord (CartanDatum.typeA 1) (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          [(1, 0, 1)] 2 4 hE' ≫
        rationalWord (CartanDatum.typeA 1) (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          [(-1, 0, 1)] 4 2 hF' =
      ((Udot.indeterminate : RatFunc ℚ) + ((Udot.indeterminate⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)) •
        𝟙 (of 0 (CartanDatum.typeA 1) (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 2) := by
  have key := rational_commutator (CartanDatum.typeA 1) (fun _ : Fin 1 => (2 : ℤ))
    (fun _ => AddMonoidHom.id ℤ) 0 2 0 4 hF hE hE' hF'
  rw [show (CartanDatum.typeA 1).d 0 = 1 from rfl, pow_one,
    show (fun _ : Fin 1 => AddMonoidHom.id ℤ) 0 (2 : ℤ) = 2 from rfl, qInt_two] at key
  exact key

/-- For `𝔰𝔩_2` the commutator `(E F - F E) 1_2` is not `2 · 1_2`, its value in the enveloping
algebra of `𝔰𝔩_2`: the relation is the quantum one. -/
theorem rational_slTwo_commutator_two_ne
    (hF : (2 : ℤ) + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((-1 : ℤˣ), (0 : Fin 1), 1)] = 0)
    (hE : (0 : ℤ) + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), (0 : Fin 1), 1)] = 2)
    (hE' : (2 : ℤ) + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), (0 : Fin 1), 1)] = 4)
    (hF' : (4 : ℤ) + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((-1 : ℤˣ), (0 : Fin 1), 1)] = 2) :
    rationalWord (CartanDatum.typeA 1) (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          [(-1, 0, 1)] 2 0 hF ≫
        rationalWord (CartanDatum.typeA 1) (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          [(1, 0, 1)] 0 2 hE -
      rationalWord (CartanDatum.typeA 1) (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          [(1, 0, 1)] 2 4 hE' ≫
        rationalWord (CartanDatum.typeA 1) (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          [(-1, 0, 1)] 4 2 hF' ≠
      (2 : RatFunc ℚ) •
        𝟙 (of 0 (CartanDatum.typeA 1) (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 2) := by
  rw [rational_slTwo_commutator_two hF hE hE' hF']
  intro heq
  have h0 : ((Udot.indeterminate : RatFunc ℚ) +
      ((Udot.indeterminate⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) - 2) •
        UdotOver.one (CartanDatum.typeA 1) (fun _ : Fin 1 => (2 : ℤ))
          (fun _ => AddMonoidHom.id ℤ) (RatFunc ℚ) Udot.indeterminate 2 = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr heq
  rcases smul_eq_zero.1 h0 with h1 | h1
  · exact indeterminate_add_inv_ne_two (sub_eq_zero.mp h1)
  · exact UdotOver.rankOne_one_ne_zero Udot.indeterminate (CartanDatum.typeA 1) 2 h1

end RationalSlTwo

end LusztigCategory

end QuantumGroup

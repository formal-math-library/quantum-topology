import Canon.QuantumGroup.DefiningForm
import Canon.Lie.RootLength.Sanity
import Canon.RootSystem.Datum
import Canon.Lemmas.Lie.BasisRootBase
import Canon.Lemmas.Lie.ChevalleyDualForm
import Canon.Lemmas.Lie.Sl2TraceForm
import Canon.Lemmas.Lie.Sp4Chevalley
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.SmallModules

/-!
# Tests for the invariant form that defines the quantum group of a Lie algebra

* The root data: with a defining form the subalgebra of the Chevalley generators is a Cartan
  subalgebra and the `α_i` are a base of its roots; `d i = (α_i, α_i) / 2` and
  `a i j = 2 (α_i, α_j) / (α_i, α_i)` in the form induced on the dual of the Cartan subalgebra,
  `LieSubalgebra.dualForm`, where `(α_i, α_j)` is the pairing of the Cartan datum; the short
  simple roots, those with the least `d i`, are those with `d i = 1`, of square length `2`.
* Split: Chevalley generators generate `𝔤`, so it is the sum of the weight spaces of `H` for
  weights with values in the ground field, whether algebraically closed or not.
* The coroots: the element `d i • h i` of the Cartan subalgebra represents the simple root
  `α_i`, so that `h i` is the coroot `2 α_i / (α_i, α_i)`; `B (e i) (f i) = 1 / d i` and
  `B (h i) (h j) = a i j / d j`. For a Lie algebra of finite dimension the defining forms are
  the symmetric nondegenerate invariant forms with `B (h i) (h i) = 2 / d i` for a datum with
  the Cartan matrix of the generators and some `d i = 1`.
* The roots: the inner product of two roots is an integer.
* The scale: a Cartan datum has at most one defining form, so no other multiple of a defining
  form is one; a datum with the symmetrizers multiplied by `m ≠ 1` has no defining form; for an
  indecomposable
  Cartan matrix the symmetrizers, and the form on the Cartan subalgebra, are the same for all
  defining forms, and the datum is normalised, `CartanDatum.IsNormalized`.
* `sl₂`: the trace form, with the symmetrizer `1`, is the defining form and there is no other;
  in it the root has square length `2`; half the trace form with the symmetrizer `2`, which
  has the other properties, is not a defining form, nor is the trace form with the symmetrizer
  `2`; four times the trace form is a defining form for no datum; the form `tr (x yᵀ)`,
  symmetric with the root of the same square length but not invariant, is not a defining form.
* `sp₄`, of type `B₂ = C₂`, where the Cartan matrix is not symmetric: its Chevalley generators
  with `α_0` short and `α_1` long; half the trace form is the defining form of the Cartan datum
  of type `B₂` with symmetrizers `(1, 2)`; the trace form, in which the long roots have square
  length `2`, is not; the Cartan datum of a defining form has `a 0 1 = -2` and `a 1 0 = -1`,
  not the transpose, which these symmetrizers `(1, 2)` do not symmetrize; a defining form has the values `2` and `1`
  on the coroots; the simple roots have square lengths `2` and `4` and product `-2`; the trace
  form is the form normalised by the long roots, `LieSubalgebra.IsLongRootNormalized`, and the
  form induced by the defining form is `D = 2` times the one induced by the trace form.
-/

namespace QuantumGroup

namespace DefiningFormSanity

section General

variable {ι K g : Type*} [Fintype ι] [Field K] [CharZero K] [LieRing g] [LieAlgebra K g]
  [FiniteDimensional K g] [LieAlgebra.IsSimple K g] {H : LieSubalgebra K g}
  {b : LieAlgebra.Basis ι H}
  {C : CartanDatum ι} {B : LinearMap.BilinForm K g}

/-- The Cartan datum of a defining form has the Cartan matrix of the Lie algebra. -/
theorem cartan_eq (h : IsDefiningForm b C B) (i j : ι) : C.cartan i j = b.A j i :=
  h.1 i j

/-- With a defining form, the subalgebra of the Chevalley generators is a Cartan subalgebra. -/
theorem isCartanSubalgebra (h : IsDefiningForm b C B) : H.IsCartanSubalgebra :=
  h.2.1.1

/-- With a defining form, every root with respect to the subalgebra of the Chevalley generators
is a combination of the `α_i` with integer coefficients, all nonnegative or all nonpositive. -/
theorem exists_eq_sum_of_isRootOf (h : IsDefiningForm b C B) {β : Module.Dual K H}
    (hβ : H.IsRootOf ⊤ β) :
    ∃ c : ι → ℤ, ((∀ i, 0 ≤ c i) ∨ (∀ i, c i ≤ 0)) ∧ β = ∑ i, c i • b.baseSupp i :=
  h.2.1.2.2.2 β hβ

omit [FiniteDimensional K g] [LieAlgebra.IsSimple K g] in
/-- **The Cartan subalgebra of Chevalley generators is split.**  As the `e i` and `f i` generate
`𝔤`, the algebra is the sum of its weight spaces for the weights of `H` with values in `K`; so
over a field that is not algebraically closed every root is among those that `H.IsRootBase`
sees. -/
theorem iSup_genWeightSpace_eq_top (b : LieAlgebra.Basis ι H) :
    letI := b.isLieAbelian_cartan
    ⨆ χ : H → K, LieModule.genWeightSpace g χ = ⊤ := by
  let := b.isLieAbelian_cartan
  rw [eq_top_iff, ← b.iSup_cartan_borelLower_borelUpper_eq_top]
  refine iSup_le fun i => ?_
  fin_cases i
  · exact (LieAlgebra.toLieSubmodule_le_rootSpace_zero K g H).trans (le_iSup _ _)
  · exact b.borelLower_le_biSup.trans (iSup₂_le fun n _ => le_iSup _ _)
  · exact b.borelUpper_le_biSup.trans (iSup₂_le fun n _ => le_iSup _ _)

/-- A defining form is symmetric. -/
theorem isSymm (h : IsDefiningForm b C B) : B.IsSymm :=
  h.2.2.1

/-- A defining form is invariant. -/
theorem lieInvariant (h : IsDefiningForm b C B) : B.lieInvariant g :=
  h.2.2.2.1

/-- A defining form is nondegenerate. -/
theorem nondegenerate (h : IsDefiningForm b C B) : B.Nondegenerate :=
  h.2.2.2.2.1

/-- There is a simple root with `d i = 1`. -/
theorem exists_d_eq_one (h : IsDefiningForm b C B) : ∃ i, C.d i = 1 :=
  h.2.2.2.2.2.2

/-- In the form that a defining form induces on the dual of the Cartan subalgebra the simple
roots have the products `(α_i, α_j) = d i * a i j`, the pairing of the Cartan datum. -/
theorem dualForm_baseSupp (h : IsDefiningForm b C B) (i j : ι) :
    H.dualForm B (b.baseSupp i) (b.baseSupp j) = C.pairing i j := by
  obtain ⟨h1, h2⟩ := h.2.2.2.2.2.1 i j
  have hd : (C.d i : K) ≠ 0 := Nat.cast_ne_zero.mpr (C.d_pos i).ne'
  rw [h1, eq_div_iff (mul_ne_zero two_ne_zero hd)] at h2
  rw [CartanDatum.pairing]
  push_cast
  linear_combination -h2 / 2

/-- **The symmetrizers are the half square lengths of the simple roots**:
`(α_i, α_i) = 2 * d i`. -/
theorem dualForm_baseSupp_self (h : IsDefiningForm b C B) (i : ι) :
    H.dualForm B (b.baseSupp i) (b.baseSupp i) = 2 * C.d i :=
  (h.2.2.2.2.2.1 i i).1

/-- **The Cartan matrix of the datum is the matrix of the simple roots and their coroots**:
`a i j = 2 (α_i, α_j) / (α_i, α_i)`. -/
theorem cartan_mul_dualForm_baseSupp_self (h : IsDefiningForm b C B) (i j : ι) :
    C.cartan i j * H.dualForm B (b.baseSupp i) (b.baseSupp i) =
      2 * H.dualForm B (b.baseSupp i) (b.baseSupp j) := by
  rw [dualForm_baseSupp_self h, dualForm_baseSupp h, CartanDatum.pairing]
  push_cast
  ring

/-- The scale of a defining form: a simple root whose symmetrizer is least, a short simple
root, has `d i = 1`. -/
theorem d_eq_one_of_forall_le (h : IsDefiningForm b C B) (i : ι) (hi : ∀ j, C.d i ≤ C.d j) :
    C.d i = 1 := by
  obtain ⟨j, hj⟩ := exists_d_eq_one h
  exact le_antisymm (hj ▸ hi j) (C.d_pos i)

/-- The short simple roots of a defining form are those with `d i = 1`. -/
theorem d_eq_one_iff_forall_le (h : IsDefiningForm b C B) (i : ι) :
    C.d i = 1 ↔ ∀ j, C.d i ≤ C.d j :=
  ⟨fun hi j => hi ▸ C.d_pos j, d_eq_one_of_forall_le h i⟩

/-- **The short simple roots have square length `2`** in the form that a defining form induces
on the dual of the Cartan subalgebra. -/
theorem dualForm_baseSupp_self_of_forall_le (h : IsDefiningForm b C B) (i : ι)
    (hi : ∀ j, C.d i ≤ C.d j) : H.dualForm B (b.baseSupp i) (b.baseSupp i) = 2 := by
  rw [dualForm_baseSupp_self h, d_eq_one_of_forall_le h i hi, Nat.cast_one, mul_one]

/-- Every simple root has square length at least `2`, an even integer. -/
theorem two_le_of_dualForm_baseSupp_self (h : IsDefiningForm b C B) (i : ι) {n : ℕ}
    (hn : H.dualForm B (b.baseSupp i) (b.baseSupp i) = n) : 2 ≤ n ∧ Even n := by
  rw [dualForm_baseSupp_self h] at hn
  have h1 : 2 * C.d i = n := by exact_mod_cast hn
  have h2 := C.d_pos i
  exact ⟨by omega, ⟨C.d i, by omega⟩⟩

/-- A defining form identifies the Cartan subalgebra with its dual. -/
theorem bijective_compl₁₂_incl (h : IsDefiningForm b C B) :
    Function.Bijective (B.compl₁₂ (H.incl : H →ₗ[K] g) (H.incl : H →ₗ[K] g)) := by
  obtain ⟨i, hi⟩ := exists_d_eq_one h
  refine H.bijective_of_dualForm_ne_zero fun e => ?_
  have h1 := dualForm_baseSupp_self h i
  rw [e, hi] at h1
  norm_num at h1

/-- In a defining form, `B (f i) (e i) = 1 / d i`. -/
theorem apply_f_e (h : IsDefiningForm b C B) (i : ι) : B (b.f i) (b.e i) * C.d i = 1 := by
  have hc := b.apply_f_e_ne_zero_of_bijective (lieInvariant h) (bijective_compl₁₂_incl h)
  have h1 := b.dualForm_baseSupp_of_lieInvariant (lieInvariant h) hc i i
  have h2 : b.A i i = 2 := by
    rw [← cartan_eq h i i, C.cartan_diag]
  rw [dualForm_baseSupp_self h, h2] at h1
  have h3 := hc i
  push_cast at h1
  field_simp at h1
  linear_combination h1

/-- In a defining form, `B (e i) (f i) = 1 / d i`. -/
theorem apply_e_f (h : IsDefiningForm b C B) (i : ι) : B (b.e i) (b.f i) * C.d i = 1 := by
  rw [(isSymm h).eq]
  exact apply_f_e h i

omit [Fintype ι] [CharZero K] [FiniteDimensional K g] [LieAlgebra.IsSimple K g] in
/-- For an invariant form, `B (h i) (h j) = α_j (h i) * B (e j) (f j)`. -/
theorem apply_h_h_of_lieInvariant [Finite ι] {b : LieAlgebra.Basis ι H}
    (hB : B.lieInvariant g) (i j : ι) :
    B (b.h i) (b.h j) = (b.A j i : K) * B (b.e j) (b.f j) := by
  have h1 := hB (b.e j) (b.h i) (b.f j)
  rw [(b.sl2 j).lie_e_f, ← lie_skew, b.lie_h_e j i, map_neg, LinearMap.neg_apply, neg_inj,
    ← Int.cast_smul_eq_zsmul K, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
  exact h1.symm

/-- In a defining form, `B (h i) (h j) = a i j / d j`, with the Cartan matrix `a` of the
datum. -/
theorem apply_h_h (h : IsDefiningForm b C B) (i j : ι) :
    B (b.h i) (b.h j) * C.d j = C.cartan i j := by
  rw [apply_h_h_of_lieInvariant (b := b) (lieInvariant h) i j, mul_assoc, apply_e_f h j, mul_one,
    cartan_eq h i j]

/-- **The coroots have the square lengths `2 / d i`** in a defining form:
`B (h i) (h i) = 2 / d i`. -/
theorem apply_h_h_self (h : IsDefiningForm b C B) (i : ι) : B (b.h i) (b.h i) * C.d i = 2 := by
  rw [apply_h_h h i i, C.cartan_diag]
  norm_num

/-- On the coroot of a short simple root a defining form has the value `2`. -/
theorem apply_h_h_self_of_forall_le (h : IsDefiningForm b C B) (i : ι)
    (hi : ∀ j, C.d i ≤ C.d j) : B (b.h i) (b.h i) = 2 := by
  have h1 := apply_h_h_self h i
  rwa [d_eq_one_of_forall_le h i hi, Nat.cast_one, mul_one] at h1

/-- **The generators `h i` are the coroots.** In a defining form the element `d i • h i` of the
Cartan subalgebra represents the simple root `α_i`: `B (d i • h i) x = α_i x` for `x` in the
Cartan subalgebra, so that `h i` represents `α_i / d i = 2 α_i / (α_i, α_i)`. -/
theorem apply_smul_h (h : IsDefiningForm b C B) (i : ι) (x : H) :
    B ((C.d i : K) • b.h i) x = b.baseSupp i x := by
  rw [map_smul, LinearMap.smul_apply, b.apply_h_of_lieInvariant (lieInvariant h) i x,
    smul_eq_mul, mul_left_comm, mul_comm (C.d i : K), apply_f_e h i, mul_one]

/-- **The defining forms through the coroots.** `B` is a
defining form of the Cartan datum `C` exactly when `C` has the Cartan matrix of the Chevalley
generators, `B` is symmetric, invariant and nondegenerate, the coroots have the square lengths
`B (h i) (h i) = 2 / d i`, and some `d i` is `1`. -/
theorem isDefiningForm_iff_apply_h_h_self :
    IsDefiningForm b C B ↔
      (∀ i j, C.cartan i j = b.A j i) ∧ B.IsSymm ∧ B.lieInvariant g ∧ B.Nondegenerate ∧
        (∀ i, B (b.h i) (b.h i) * C.d i = 2) ∧ ∃ i, C.d i = 1 := by
  refine ⟨fun h => ⟨cartan_eq h, isSymm h, lieInvariant h, nondegenerate h, apply_h_h_self h,
    exists_d_eq_one h⟩, ?_⟩
  rintro ⟨hcart, hsymm, hinv, hnd, hnorm, hone⟩
  suffices hp : ∀ i j, H.dualForm B (b.baseSupp i) (b.baseSupp j) = C.d i * C.cartan i j by
    refine ⟨hcart, b.isRootBase, hsymm, hinv, hnd, fun i j => ?_, hone⟩
    have hd : (C.d i : K) ≠ 0 := Nat.cast_ne_zero.mpr (C.d_pos i).ne'
    rw [hp i i, hp i j, C.cartan_diag]
    push_cast
    exact ⟨by ring, by field_simp⟩
  intro i j
  have hdiag : ∀ j, (b.A j j : K) = 2 := fun j => by
    rw [← hcart j j, C.cartan_diag]
    norm_num
  have hfe : ∀ j, B (b.f j) (b.e j) * C.d j = 1 := fun j => by
    have h1 := hnorm j
    have h2 := b.apply_h_of_lieInvariant hinv j (b.h' j)
    rw [b.baseSupp_apply_h', hdiag] at h2
    change B (b.h j) (b.h j) = _ at h2
    rw [h2] at h1
    linear_combination h1 / 2
  have hc : ∀ j, B (b.f j) (b.e j) ≠ 0 := fun j e => by
    have h1 := hfe j
    rw [e, zero_mul] at h1
    exact zero_ne_one h1
  have hs : ((C.d i : ℤ) : K) * (C.cartan i j : K) = ((C.d j : ℤ) : K) * (C.cartan j i : K) := by
    exact_mod_cast congrArg (Int.cast : ℤ → K) (C.symm i j)
  rw [b.dualForm_baseSupp_of_lieInvariant hinv hc i j, div_eq_iff (hc j)]
  rw [hcart j i] at hs
  push_cast at hs
  linear_combination (-(B (b.f j) (b.e j))) * hs - (b.A i j : K) * hfe j

/-- A multiple `c • B` of a defining form `B` is a defining form of the same datum only for
`c = 1`. -/
theorem isDefiningForm_smul_iff (h : IsDefiningForm b C B) (c : K) :
    IsDefiningForm b C (c • B) ↔ c = 1 := by
  constructor
  · intro hc
    obtain ⟨i, -⟩ := exists_d_eq_one h
    have h1 := apply_h_h_self h i
    have h2 := apply_h_h_self hc i
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, mul_assoc, h1] at h2
    linear_combination h2 / 2
  · rintro rfl
    rwa [one_smul]

/-- **The scale is fixed.** If the symmetrizers of a Cartan datum `C'` are `m` times those of
the datum `C` of a defining form, then `C'` has a defining form only for `m = 1`: with the
doubled symmetrizers no form is a defining form, not even half the defining form of `C`, which
has the other properties. -/
theorem eq_one_of_isDefiningForm_of_d_eq_mul {C' : CartanDatum ι}
    {B' : LinearMap.BilinForm K g} (h' : IsDefiningForm b C' B')
    (m : ℕ) (hm : ∀ i, C'.d i = m * C.d i) : m = 1 := by
  obtain ⟨i, hi⟩ := exists_d_eq_one h'
  rw [hm i] at hi
  exact Nat.eq_one_of_mul_eq_one_right hi

/-- **The Cartan datum of a defining form is unique** when the Cartan matrix is indecomposable,
as the Cartan matrix of a simple Lie algebra is: if any two indices are joined by a chain along
which the entries `a i j` are not zero, two defining forms for the same Chevalley generators
have the same symmetrizers. -/
theorem d_eq_of_isDefiningForm {C' : CartanDatum ι} {B' : LinearMap.BilinForm K g}
    (h : IsDefiningForm b C B) (h' : IsDefiningForm b C' B')
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => C.cartan i j ≠ 0) i j) (i : ι) :
    C'.d i = C.d i := by
  have hcart : ∀ i j, C'.cartan i j = C.cartan i j := fun i j => by
    rw [cartan_eq h, cartan_eq h']
  have hedge : ∀ i j, C.cartan i j ≠ 0 → (C'.d i : ℤ) * C.d j = C'.d j * C.d i := by
    intro i j hij
    have h1 := C.symm i j
    have h2 := C'.symm i j
    rw [hcart i j, hcart j i] at h2
    refine mul_right_cancel₀ hij ?_
    linear_combination (C.d j : ℤ) * h2 - (C'.d j : ℤ) * h1
  have hall : ∀ i j, (C'.d i : ℤ) * C.d j = C'.d j * C.d i := by
    intro i j
    induction hconn i j with
    | refl => rfl
    | @tail k l _ hkl ih =>
      have h1 := hedge k l hkl
      have h2 : (C'.d k : ℤ) * C.d k ≠ 0 :=
        mul_ne_zero (Int.natCast_ne_zero.mpr (C'.d_pos k).ne')
          (Int.natCast_ne_zero.mpr (C.d_pos k).ne')
      refine mul_right_cancel₀ h2 ?_
      linear_combination (C'.d k : ℤ) * C.d l * ih + (C'.d k : ℤ) * C.d i * h1
  obtain ⟨i₀, hi₀⟩ := exists_d_eq_one h
  obtain ⟨j₀, hj₀⟩ := exists_d_eq_one h'
  have h1 : C'.d i₀ * C.d j₀ = 1 := by
    have := hall i₀ j₀
    rw [hi₀, hj₀] at this
    exact_mod_cast this
  have h2 : C'.d i₀ = 1 := Nat.eq_one_of_mul_eq_one_right h1
  have h3 := hall i₀ i
  rw [hi₀, h2] at h3
  have h4 : (C.d i : ℤ) = C'.d i := by linear_combination h3
  exact_mod_cast h4.symm

/-- **The inner product on the Cartan subalgebra is unique** when the Cartan matrix is
indecomposable: two defining forms for the same Chevalley generators have the same values
`B (h i) (h j)`. -/
theorem apply_h_h_eq_of_isDefiningForm {C' : CartanDatum ι}
    {B' : LinearMap.BilinForm K g} (h : IsDefiningForm b C B) (h' : IsDefiningForm b C' B')
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => C.cartan i j ≠ 0) i j) (i j : ι) :
    B' (b.h i) (b.h j) = B (b.h i) (b.h j) := by
  have h1 := apply_h_h h i j
  have h2 := apply_h_h h' i j
  rw [d_eq_of_isDefiningForm h h' hconn j, cartan_eq h' i j, ← cartan_eq h i j, ← h1] at h2
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (C.d_pos j).ne') h2

/-- **The Cartan datum of a defining form is normalised**, `CartanDatum.IsNormalized`, when the
Cartan matrix is indecomposable: every connected component of the Dynkin diagram, here the
whole diagram, has a simple root of square length `2`. -/
theorem isNormalized (h : IsDefiningForm b C B)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => C.cartan i j ≠ 0) i j) :
    C.IsNormalized := by
  intro S hS hcomp
  obtain ⟨j, hj⟩ := exists_d_eq_one h
  obtain ⟨i, hi⟩ := hS
  have hall : ∀ l, l ∈ S := fun l => by
    induction hconn i l with
    | refl => exact hi
    | @tail k l _ hkl ih =>
      by_contra hl
      have hne : k ≠ l := fun e => hl (e ▸ ih)
      exact hcomp k ih l hl (lt_of_le_of_ne (C.cartan_nonpos k l hne) hkl)
  exact ⟨j, hall j, hj⟩

/-- **The inner product of two roots is an integer** in a defining form, and the square length
of every root is an even integer. -/
theorem exists_int_dualForm (h : IsDefiningForm b C B) {β γ : Module.Dual K H}
    (hβ : H.IsRootOf ⊤ β) (hγ : H.IsRootOf ⊤ γ) :
    ∃ n : ℤ, H.dualForm B β γ = n := by
  obtain ⟨c, -, rfl⟩ := exists_eq_sum_of_isRootOf h hβ
  obtain ⟨c', -, rfl⟩ := exists_eq_sum_of_isRootOf h hγ
  refine ⟨∑ i, ∑ j, c i * (c' j * C.pairing i j), ?_⟩
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
    dualForm_baseSupp h, zsmul_eq_mul]
  push_cast
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [CharZero K] [FiniteDimensional K g] [LieAlgebra.IsSimple K g] in
/-- An element in the span of the brackets of the `e i` is a combination of eigenvectors with
positive integral eigenvalues of an element `z` of the Cartan subalgebra with `α_i z = 1`. -/
theorem mem_span_eigenvector_of_mem_lieSpan {b : LieAlgebra.Basis ι H} {z : H}
    (hz : ∀ i, b.baseSupp i z = 1) {y : g}
    (hy : y ∈ LieSubalgebra.lieSpan K g (Set.range b.e)) :
    y ∈ Submodule.span K {y : g | ∃ n : ℕ, n ≠ 0 ∧ ⁅(z : g), y⁆ = (n : K) • y} := by
  induction hy using LieSubalgebra.lieSpan_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    refine Submodule.subset_span ⟨1, one_ne_zero, ?_⟩
    rw [← LieSubalgebra.coe_bracket_of_module, ← b.baseSupp_apply_smul_e i z, hz, Nat.cast_one]
  | zero => exact zero_mem _
  | add u v _ _ hu hv => exact add_mem hu hv
  | smul t u _ hu => exact Submodule.smul_mem _ t hu
  | lie u v hu₀ hv₀ hu hv =>
    clear hu₀ hv₀
    induction hu using Submodule.span_induction with
    | zero => simp
    | add a a' _ _ ha ha' => rw [add_lie]; exact add_mem ha ha'
    | smul t a _ ha => rw [smul_lie]; exact Submodule.smul_mem _ t ha
    | mem a ha =>
      obtain ⟨n, hn, hna⟩ := ha
      induction hv using Submodule.span_induction with
      | zero => simp
      | add c c' _ _ hc hc' => rw [lie_add]; exact add_mem hc hc'
      | smul t c _ hc => rw [lie_smul]; exact Submodule.smul_mem _ t hc
      | mem c hc =>
        obtain ⟨m, -, hmc⟩ := hc
        refine Submodule.subset_span ⟨n + m, by omega, ?_⟩
        rw [leibniz_lie, hna, hmc, smul_lie, lie_smul, ← add_smul, Nat.cast_add]

/-- **The defining form of a Cartan datum is unique**, as the inner product in which the short
roots have square length `2` is. -/
theorem eq_of_isDefiningForm {B' : LinearMap.BilinForm K g} (h : IsDefiningForm b C B)
    (h' : IsDefiningForm b C B') : B' = B := by
  set D := B' - B with hD
  have hinv : ∀ x y w : g, D ⁅x, y⁆ w = -D y ⁅x, w⁆ := fun x y w => by
    rw [hD, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply,
      lieInvariant h x y w, lieInvariant h' x y w]
    ring
  have hhh : ∀ i j, D (b.h i) (b.h j) = 0 := fun i j => by
    have hd : (C.d j : K) ≠ 0 := Nat.cast_ne_zero.mpr (C.d_pos j).ne'
    refine (mul_eq_zero.1 ?_).resolve_right hd
    simp only [hD, LinearMap.sub_apply, sub_mul, apply_h_h h, apply_h_h h', sub_self]
  -- an element of the Cartan subalgebra on which every simple root has the value `1`
  obtain ⟨z, hz⟩ : ∃ z : H, ∀ i, b.baseSupp i z = 1 := by
    obtain ⟨l, hl⟩ : ∃ l : Module.Dual K (Module.Dual K H), ∀ i, l (b.baseSupp i) = 1 := by
      obtain ⟨l, hl⟩ := (Module.Basis.span b.linearIndependent_baseSupp).constr K
        (fun _ => (1 : K)) |>.exists_extend
      refine ⟨l, fun i => ?_⟩
      have h1 := LinearMap.congr_fun hl (Module.Basis.span b.linearIndependent_baseSupp i)
      simpa [Module.Basis.span_apply] using h1
    obtain ⟨z, hz⟩ := (Module.evalEquiv K H).surjective l
    exact ⟨z, fun i => by rw [← hl i, ← hz]; rfl⟩
  have hgrade : ∀ (i : ι) (c : K), c ≠ 0 → ∀ y : g, ⁅(z : g), y⁆ = c • y →
      D (b.h i) y = 0 := fun i c hc y hy => by
    have h1 := hinv (z : g) (b.h i) y
    have h2 : ⁅(z : g), b.h i⁆ = 0 := by
      have := b.isLieAbelian_cartan
      exact congrArg Subtype.val (trivial_lie_zero H H z (b.h' i))
    rw [h2, map_zero, LinearMap.zero_apply, hy, map_smul, smul_eq_mul, eq_comm,
      neg_eq_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left hc
  have hh0 : ∀ i y, D (b.h i) y = 0 := fun i y => by
    have hy : y ∈ H.toLieSubmodule ⊔ b.borelLower ⊔ b.borelUpper := by
      have h1 := b.iSup_cartan_borelLower_borelUpper_eq_top
      have h2 : H.toLieSubmodule ⊔ b.borelLower ⊔ b.borelUpper = ⊤ := by simpa using h1
      rw [h2]
      trivial
    simp only [LieSubmodule.mem_sup] at hy
    obtain ⟨_, ⟨t, ht, l, hl, rfl⟩, u, hu, rfl⟩ := hy
    have ht0 : D (b.h i) t = 0 := by
      have ht' : t ∈ Submodule.span K (Set.range b.h) := by
        rw [← b.coe_cartan_eq_span]
        exact ht
      clear ht
      induction ht' using Submodule.span_induction with
      | mem v hv => obtain ⟨j, rfl⟩ := hv; exact hhh i j
      | zero => rw [map_zero]
      | add v w _ _ hv hw => rw [map_add, hv, hw, add_zero]
      | smul c v _ hv => rw [map_smul, hv, smul_zero]
    have hzero : ∀ (b' : LieAlgebra.Basis ι H) (z' : H), (∀ j, b'.baseSupp j z' = 1) →
        ((z' : g) = z ∨ (z' : g) = -(z : g)) →
        ∀ w ∈ LieSubalgebra.lieSpan K g (Set.range b'.e), D (b.h i) w = 0 := by
      intro b' z' hz' hsign w hw
      have h1 := mem_span_eigenvector_of_mem_lieSpan hz' hw
      clear hw
      induction h1 using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨n, hn, hv⟩ := hv
        rcases hsign with e | e
        · exact hgrade i n (Nat.cast_ne_zero.2 hn) v (e ▸ hv)
        · refine hgrade i (-n) (neg_ne_zero.2 (Nat.cast_ne_zero.2 hn)) v ?_
          rw [neg_smul, ← hv, e, neg_lie, neg_neg]
      | zero => rw [map_zero]
      | add v w' _ _ hv hw' => rw [map_add, hv, hw', add_zero]
      | smul c v _ hv => rw [map_smul, hv, smul_zero]
    have hl0 : D (b.h i) l = 0 := hzero b.symm (-z)
      (fun j => by rw [b.symm_baseSupp, Pi.neg_apply, LinearMap.neg_apply, map_neg, neg_neg, hz])
      (Or.inr rfl) l hl
    have hu0 : D (b.h i) u = 0 := hzero b z hz (Or.inl rfl) u hu
    rw [map_add, map_add, ht0, hl0, hu0, add_zero, add_zero]
  -- the radical of the difference is an ideal that contains the coroots
  let I : LieIdeal K g :=
    { LinearMap.ker D with
      lie_mem := fun {x m} hm => LinearMap.mem_ker.2 (LinearMap.ext fun y => by
        have hm' : D m = 0 := hm
        rw [hinv x m y, hm', LinearMap.zero_apply, neg_zero]
        rfl) }
  obtain ⟨i, -⟩ := exists_d_eq_one h
  have hI : b.h i ∈ I := LinearMap.mem_ker.2 (LinearMap.ext fun y => hh0 i y)
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top I with e | e
  · exact absurd ((LieSubmodule.mem_bot _).1 (e ▸ hI)) (b.sl2 i).h_ne_zero
  · refine sub_eq_zero.1 (LinearMap.ext fun x => ?_)
    have hx : x ∈ I := e ▸ LieSubmodule.mem_top x
    exact hx

end General

section Sl2

open LieAlgebra SpecialLinear Sl2Chevalley

attribute [local instance] LieRing.ofAssociativeRing

variable (K : Type*) [Field K]

variable [CharZero K]

/-- **The defining form of `sl₂` is unique.** The Chevalley generators of `sl₂` have a
defining form for the Cartan datum with symmetrizer `1` only, and it is the trace form, in
which the root has square length `2`. -/
theorem isDefiningForm_sl2_iff (C : CartanDatum Unit)
    (B : LinearMap.BilinForm K (sl (Fin 2) K)) :
    IsDefiningForm (basis K) C B ↔ C.d () = 1 ∧ B = Sl2Chevalley.traceForm K := by
  rw [isDefiningForm_iff_apply_h_h_self]
  constructor
  · rintro ⟨-, hsymm, hinv, -, hnorm, i, hd⟩
    refine ⟨hd, ?_⟩
    have hhh : B (h K) (h K) = 2 := by
      have := hnorm ()
      rw [hd, Nat.cast_one, mul_one] at this
      exact this
    have hhe : B (h K) (e K) = 0 := by
      have h1 := hinv (h K) (h K) (e K)
      rw [lie_self, map_zero, LinearMap.zero_apply, lie_h_e, map_smul, smul_eq_mul] at h1
      have h2 : (2 : K) ≠ 0 := two_ne_zero
      have h3 : 2 * B (h K) (e K) = 0 := by linear_combination h1
      exact (mul_eq_zero.mp h3).resolve_left h2
    have hhf : B (h K) (f K) = 0 := by
      have h1 := hinv (h K) (h K) (f K)
      rw [lie_self, map_zero, LinearMap.zero_apply, lie_h_f, map_neg, map_smul, smul_eq_mul] at h1
      have h2 : (2 : K) ≠ 0 := two_ne_zero
      have h3 : 2 * B (h K) (f K) = 0 := by linear_combination -h1
      exact (mul_eq_zero.mp h3).resolve_left h2
    have hee : B (e K) (e K) = 0 := by
      have h1 := hinv (h K) (e K) (e K)
      rw [lie_h_e, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
      have h2 : (4 : K) ≠ 0 := by norm_num
      have h3 : 4 * B (e K) (e K) = 0 := by linear_combination h1
      exact (mul_eq_zero.mp h3).resolve_left h2
    have hff : B (f K) (f K) = 0 := by
      have h1 := hinv (h K) (f K) (f K)
      rw [lie_h_f, map_neg, map_neg, LinearMap.neg_apply, map_smul, map_smul,
        LinearMap.smul_apply, smul_eq_mul] at h1
      have h2 : (4 : K) ≠ 0 := by norm_num
      have h3 : 4 * B (f K) (f K) = 0 := by linear_combination -h1
      exact (mul_eq_zero.mp h3).resolve_left h2
    have hef : B (e K) (f K) = 1 := by
      have h1 := hinv (e K) (h K) (f K)
      rw [lie_e_f, ← lie_skew, lie_h_e, map_neg, map_smul, LinearMap.neg_apply,
        LinearMap.smul_apply, smul_eq_mul, hhh] at h1
      linear_combination -h1 / 2
    have hfe : B (f K) (e K) = 1 := by rw [hsymm.eq, hef]
    have heh : B (e K) (h K) = 0 := by rw [hsymm.eq, hhe]
    have hfh : B (f K) (h K) = 0 := by rw [hsymm.eq, hhf]
    refine LinearMap.ext₂ fun z w => ?_
    have hz := decomp K z
    have hw := decomp K w
    have key : B (z.val 1 0 • f K + z.val 0 1 • e K + z.val 0 0 • h K)
        (w.val 1 0 • f K + w.val 0 1 • e K + w.val 0 0 • h K) =
        2 * z.val 0 0 * w.val 0 0 + z.val 0 1 * w.val 1 0 + z.val 1 0 * w.val 0 1 := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hee,
        hff, hhe, hhf, heh, hfh, hef, hfe, hhh]
      ring
    rw [← hz, ← hw] at key
    rw [key, Sl2Chevalley.traceForm_apply]
  · rintro ⟨hd, rfl⟩
    refine ⟨fun _ _ => C.cartan_diag (), Sl2Chevalley.isSymm_traceForm K,
      Sl2Chevalley.lieInvariant_traceForm K, Sl2Chevalley.nondegenerate_traceForm K,
      fun _ => ?_, (), hd⟩
    change Sl2Chevalley.traceForm K (h K) (h K) * (C.d () : K) = 2
    rw [Sl2Chevalley.traceForm_h_h, hd, Nat.cast_one, mul_one]

/-- For the Cartan datum of rank one with symmetrizer `d`, whose quantum group is quantum `sl₂`
at `q ^ d`: `sl₂` has a defining form only for `d = 1`, the trace form. -/
theorem isDefiningForm_sl2_rankOne_iff (d : ℕ) (hd : 0 < d)
    (B : LinearMap.BilinForm K (sl (Fin 2) K)) :
    IsDefiningForm (basis K) (CartanDatum.rankOne d hd) B ↔
      d = 1 ∧ B = Sl2Chevalley.traceForm K :=
  isDefiningForm_sl2_iff K _ B

/-- The trace form is the defining form of `sl₂` for the Cartan datum with symmetrizer `1`. -/
theorem isDefiningForm_sl2 :
    IsDefiningForm (basis K) (CartanDatum.rankOne 1 Nat.one_pos) (Sl2Chevalley.traceForm K) :=
  (isDefiningForm_sl2_rankOne_iff K 1 Nat.one_pos _).2 ⟨rfl, rfl⟩

/-- In a defining form of `sl₂`, whatever the Cartan datum, the root has square length `2`. -/
theorem dualForm_baseSupp_sl2 {C : CartanDatum Unit} {B : LinearMap.BilinForm K (sl (Fin 2) K)}
    (hB : IsDefiningForm (basis K) C B) :
    (cartan K).dualForm B ((basis K).baseSupp ()) ((basis K).baseSupp ()) = 2 := by
  rw [dualForm_baseSupp_self hB, ((isDefiningForm_sl2_iff K C B).1 hB).1]
  norm_num

/-- Four times the trace form, in which the root of `sl₂` has square length `1 / 2`, is not
the defining form of a Cartan datum of `sl₂`, whatever the symmetrizer. -/
theorem not_isDefiningForm_sl2_four_smul (C : CartanDatum Unit) :
    (cartan K).dualForm ((4 : K) • Sl2Chevalley.traceForm K) ((basis K).baseSupp ())
        ((basis K).baseSupp ()) = 1 / 2 ∧
      ¬ IsDefiningForm (basis K) C ((4 : K) • Sl2Chevalley.traceForm K) := by
  refine ⟨?_, fun hB => ?_⟩
  · rw [dualForm_smul_traceForm K (by norm_num)]
    norm_num
  · have h1 := ((isDefiningForm_sl2_iff K C _).1 hB).2
    have h2 := LinearMap.congr_fun₂ h1 (h K) (h K)
    rw [LinearMap.smul_apply, LinearMap.smul_apply, Sl2Chevalley.traceForm_h_h, smul_eq_mul] at h2
    norm_num at h2

/-- **The scale is fixed on `sl₂`.** Half the trace form with the doubled symmetrizer `2`, the
datum of quantum `sl₂` at `q ^ 2`, is not a defining form, though it has the Cartan matrix of
`sl₂`, is symmetric, invariant and nondegenerate and the root has the square length
`4 = 2 * d` in it. -/
theorem not_isDefiningForm_sl2_two_half :
    (cartan K).dualForm ((2 : K)⁻¹ • Sl2Chevalley.traceForm K) ((basis K).baseSupp ())
        ((basis K).baseSupp ()) = 2 * ((2 : ℕ) : K) ∧
      ¬ IsDefiningForm (basis K) (CartanDatum.rankOne 2 Nat.two_pos)
        ((2 : K)⁻¹ • Sl2Chevalley.traceForm K) := by
  refine ⟨?_, fun hB => ?_⟩
  · rw [dualForm_smul_traceForm K (by norm_num)]
    norm_num
  · exact absurd ((isDefiningForm_sl2_rankOne_iff K 2 Nat.two_pos _).1 hB).1 (by norm_num)

/-- For that datum the trace form is not a defining form either. -/
theorem not_isDefiningForm_sl2_two :
    ¬ IsDefiningForm (basis K) (CartanDatum.rankOne 2 Nat.two_pos) (Sl2Chevalley.traceForm K) :=
  fun hB => absurd ((isDefiningForm_sl2_rankOne_iff K 2 Nat.two_pos _).1 hB).1 (by norm_num)

/-- A symmetric nondegenerate form in which the root has the right square length but which is
not invariant is not a defining form: the form `tr (x yᵀ)` of `sl₂` is symmetric and
nondegenerate, and the root has square length `2` in it, as in the trace form, but it vanishes
on `e`, `f` and is a defining form for no Cartan datum. -/
theorem not_isDefiningForm_sl2_entryForm (C : CartanDatum Unit) :
    (Sl2Chevalley.entryForm K).IsSymm ∧ (Sl2Chevalley.entryForm K).Nondegenerate ∧
      (cartan K).dualForm (Sl2Chevalley.entryForm K) ((basis K).baseSupp ())
        ((basis K).baseSupp ()) = 2 ∧
      ¬ IsDefiningForm (basis K) C (Sl2Chevalley.entryForm K) := by
  refine ⟨Sl2Chevalley.isSymm_entryForm K, Sl2Chevalley.nondegenerate_entryForm K,
    Sl2Chevalley.dualForm_entryForm K, fun hB => ?_⟩
  have h1 := apply_e_f hB ()
  change Sl2Chevalley.entryForm K (e K) (f K) * (C.d () : K) = 1 at h1
  rw [Sl2Chevalley.entryForm_e_f, zero_mul] at h1
  exact zero_ne_one h1

/-- Over the rational numbers: the trace form is the defining form of `sl₂` for the symmetrizer
`1`. -/
theorem isDefiningForm_sl2_rat :
    IsDefiningForm (basis ℚ) (CartanDatum.rankOne 1 Nat.one_pos) (Sl2Chevalley.traceForm ℚ) :=
  isDefiningForm_sl2 ℚ

/-- Over the rational numbers: half the trace form is not a defining form of `sl₂` for the
symmetrizer `2`. -/
theorem not_isDefiningForm_sl2_two_half_rat :
    ¬ IsDefiningForm (basis ℚ) (CartanDatum.rankOne 2 Nat.two_pos)
      ((2 : ℚ)⁻¹ • Sl2Chevalley.traceForm ℚ) :=
  (not_isDefiningForm_sl2_two_half ℚ).2

/-- Over the rational numbers: the form `tr (x yᵀ)` of `sl₂` is not a defining form for the
symmetrizer `1`. -/
theorem not_isDefiningForm_sl2_entryForm_rat :
    ¬ IsDefiningForm (basis ℚ) (CartanDatum.rankOne 1 Nat.one_pos) (Sl2Chevalley.entryForm ℚ) :=
  (not_isDefiningForm_sl2_entryForm ℚ _).2.2.2

end Sl2

section SpFour

open LieAlgebra LieSubalgebra

attribute [local instance] LieRing.ofAssociativeRing

/-- The Cartan subalgebra of the Chevalley generators of `sp₄` is the subalgebra of the diagonal
matrices, with respect to which the roots of `sp₄` and their square lengths in the trace form
are computed in the tests of `LieSubalgebra.IsLongRootNormalized`. -/
theorem cartan_eq_diagSp4 : Sp4Chevalley.cartan = diagSp4 := by
  refine le_antisymm (LieSubalgebra.lieSpan_le.2 ?_) fun t ht => ?_
  · rintro _ ⟨i, rfl⟩
    fin_cases i <;> exact spFour_apply_of_ne _ _
  · have h0 : Sp4Chevalley.h 0 ∈ Sp4Chevalley.cartan := LieSubalgebra.subset_lieSpan ⟨0, rfl⟩
    have h1 : Sp4Chevalley.h 1 ∈ Sp4Chevalley.cartan := LieSubalgebra.subset_lieSpan ⟨1, rfl⟩
    have e : t = t.1 (Sum.inl 0) (Sum.inl 0) • Sp4Chevalley.h 0 +
        (t.1 (Sum.inl 0) (Sum.inl 0) + t.1 (Sum.inl 1) (Sum.inl 1)) • Sp4Chevalley.h 1 := by
      conv_lhs => rw [eq_spFour_of_diag ht]
      simp [Sp4Chevalley.h, smul_spFour, spFour_add]
    rw [e]
    exact add_mem (LieSubalgebra.smul_mem _ _ h0) (LieSubalgebra.smul_mem _ _ h1)

/-- The trace form of `sp₄` of the Chevalley generators is the one of those tests. -/
theorem traceForm_eq_traceFormSp4 : Sp4Chevalley.traceForm = traceFormSp4 :=
  rfl

/-- **A defining form off `sl₂`.** For `sp₄`, of type `B₂ = C₂`, with its Chevalley generators,
half the trace form is the defining form of the Cartan datum of type `B₂` with the relatively
prime symmetrizers `(1, 2)`. -/
theorem isDefiningForm_sp4 :
    IsDefiningForm Sp4Chevalley.basis CartanDatum.typeB2
      ((1 / 2 : ℚ) • Sp4Chevalley.traceForm) := by
  rw [isDefiningForm_iff_apply_h_h_self]
  refine ⟨fun i j => ?_, ⟨fun x y => ?_⟩, fun x y z => ?_, ?_, fun i => ?_, 0, rfl⟩
  · fin_cases i <;> fin_cases j <;> rfl
  · simp only [LinearMap.smul_apply, Sp4Chevalley.isSymm_traceForm.eq x y]
  · simp only [LinearMap.smul_apply, Sp4Chevalley.lieInvariant_traceForm x y z, smul_neg]
  · exact ⟨fun x hx => Sp4Chevalley.nondegenerate_traceForm.1 x fun y =>
        (mul_eq_zero.mp (hx y)).resolve_left (by norm_num),
      fun y hy => Sp4Chevalley.nondegenerate_traceForm.2 y fun x =>
        (mul_eq_zero.mp (hy x)).resolve_left (by norm_num)⟩
  · fin_cases i <;>
      norm_num [Sp4Chevalley.basis, Sp4Chevalley.h, Sp4Chevalley.traceForm_spFour,
        CartanDatum.typeB2]

/-- The trace form of `sp₄`, in which the long roots have square length `2`, is not the
defining form of the Cartan datum of type `B₂`: the short simple root would have `d = 1 / 2`. -/
theorem not_isDefiningForm_sp4_traceForm :
    ¬ IsDefiningForm Sp4Chevalley.basis CartanDatum.typeB2 Sp4Chevalley.traceForm := by
  intro h
  have h1 := (isDefiningForm_smul_iff h (1 / 2 : ℚ)).1 isDefiningForm_sp4
  norm_num at h1

/-- **The Cartan datum of a defining form of `sp₄` is unique**, the datum of type `B₂`: it
has the Cartan matrix with rows `(2, -2)` and `(-1, 2)`, for which `a 0 1 = α_1 (h_0) = -2`,
and not its transpose, and the symmetrizers `d 0 = 1` of the short simple root and `d 1 = 2`
of the long one, and no multiple of them. -/
theorem cartan_of_isDefiningForm_sp4 {C : CartanDatum (Fin 2)}
    {B : LinearMap.BilinForm ℚ (LieAlgebra.Symplectic.sp (Fin 2) ℚ)}
    (h : IsDefiningForm Sp4Chevalley.basis C B) :
    C.cartan 0 1 = -2 ∧ C.cartan 1 0 = -1 ∧ C.d 0 = 1 ∧ C.d 1 = 2 := by
  have h01 : C.cartan 0 1 = -2 := cartan_eq h 0 1
  have h10 : C.cartan 1 0 = -1 := cartan_eq h 1 0
  have h2 := C.symm 0 1
  rw [h01, h10] at h2
  have h3 : C.d 1 = 2 * C.d 0 := by omega
  have h4 : C.d 0 = 1 := by
    refine d_eq_one_of_forall_le h 0 fun j => ?_
    fin_cases j
    · exact le_rfl
    · change C.d 0 ≤ C.d 1
      omega
  exact ⟨h01, h10, h4, by omega⟩

/-- **The index order is forced.**  With the symmetrizers of a defining form of `sp₄`, which are
the half square lengths of the simple roots, it is `α_j (h i)` that is symmetrized,
`d 0 * a 0 1 = d 1 * a 1 0`; the transposed matrix `α_i (h j)`, the `A i j` of Mathlib's basis, is
not, so it is the Cartan matrix of no datum with these symmetrizers. -/
theorem mul_cartan_eq_and_mul_transpose_ne {C : CartanDatum (Fin 2)}
    {B : LinearMap.BilinForm ℚ (LieAlgebra.Symplectic.sp (Fin 2) ℚ)}
    (h : IsDefiningForm Sp4Chevalley.basis C B) :
    (C.d 0 : ℤ) * C.cartan 0 1 = C.d 1 * C.cartan 1 0 ∧
      (C.d 0 : ℤ) * Sp4Chevalley.basis.A 0 1 ≠ C.d 1 * Sp4Chevalley.basis.A 1 0 := by
  obtain ⟨h01, h10, h0, h1⟩ := cartan_of_isDefiningForm_sp4 h
  refine ⟨C.symm 0 1, ?_⟩
  rw [← cartan_eq h 1 0, ← cartan_eq h 0 1, h01, h10, h0, h1]
  decide

/-- A defining form of `sp₄`, whatever the Cartan datum, has the value `2` on the coroot of the
short simple root and the value `1` on the coroot of the long one. -/
theorem apply_h_h_sp4 {C : CartanDatum (Fin 2)}
    {B : LinearMap.BilinForm ℚ (LieAlgebra.Symplectic.sp (Fin 2) ℚ)}
    (hB : IsDefiningForm Sp4Chevalley.basis C B) :
    B (Sp4Chevalley.basis.h 0) (Sp4Chevalley.basis.h 0) = 2 ∧
      B (Sp4Chevalley.basis.h 1) (Sp4Chevalley.basis.h 1) = 1 := by
  obtain ⟨-, -, h0, h1⟩ := cartan_of_isDefiningForm_sp4 hB
  have e0 := apply_h_h_self hB 0
  have e1 := apply_h_h_self hB 1
  rw [h0, Nat.cast_one, mul_one] at e0
  rw [h1] at e1
  exact ⟨e0, by push_cast at e1; linarith⟩

/-- In a defining form of `sp₄`, whatever the Cartan datum, such as half the trace form, the
short simple root `α_0` has square length `2`, the long simple root `α_1` has square length
`4`, and `(α_0, α_1) = -2`. -/
theorem dualForm_baseSupp_sp4 {C : CartanDatum (Fin 2)}
    {B : LinearMap.BilinForm ℚ (LieAlgebra.Symplectic.sp (Fin 2) ℚ)}
    (hB : IsDefiningForm Sp4Chevalley.basis C B) :
    Sp4Chevalley.cartan.dualForm B
        (Sp4Chevalley.basis.baseSupp 0) (Sp4Chevalley.basis.baseSupp 0) = 2 ∧
      Sp4Chevalley.cartan.dualForm B
        (Sp4Chevalley.basis.baseSupp 1) (Sp4Chevalley.basis.baseSupp 1) = 4 ∧
      Sp4Chevalley.cartan.dualForm B
        (Sp4Chevalley.basis.baseSupp 0) (Sp4Chevalley.basis.baseSupp 1) = -2 := by
  obtain ⟨h01, -, h0, h1⟩ := cartan_of_isDefiningForm_sp4 hB
  refine ⟨?_, ?_, ?_⟩
  · rw [dualForm_baseSupp_self hB, h0]
    norm_num
  · rw [dualForm_baseSupp_self hB, h1]
    norm_num
  · rw [dualForm_baseSupp hB, CartanDatum.pairing, h0, h01]
    norm_num

/-- The two normalisations on `sp₄`, where the ratio of the square lengths of long and short
roots is `D = 2`: the trace form is the invariant form in which the long roots have square
length `2` (`LieSubalgebra.IsLongRootNormalized`); the defining form of the Cartan datum with
relatively prime symmetrizers is half of it, and the form that it induces on the dual of the
Cartan subalgebra is `D` times as large, with the short roots of square length `2`. -/
theorem isDefiningForm_sp4_isLongRootNormalized :
    IsDefiningForm Sp4Chevalley.basis CartanDatum.typeB2
        ((1 / 2 : ℚ) • Sp4Chevalley.traceForm) ∧
      Sp4Chevalley.cartan.IsLongRootNormalized Sp4Chevalley.traceForm ∧
      Sp4Chevalley.cartan.dualForm ((1 / 2 : ℚ) • Sp4Chevalley.traceForm) =
        (2 : ℚ) • Sp4Chevalley.cartan.dualForm Sp4Chevalley.traceForm := by
  refine ⟨isDefiningForm_sp4, ?_, ?_⟩
  · rw [cartan_eq_diagSp4, traceForm_eq_traceFormSp4]
    exact isLongRootNormalized_traceFormSp4
  · rw [LieSubalgebra.dualForm_smul _ _ _ (by norm_num)]
    norm_num

/-- The Cartan datum of type `B₂`, of the defining form of `sp₄`, is normalised. -/
theorem isNormalized_typeB2 : CartanDatum.typeB2.IsNormalized :=
  isNormalized isDefiningForm_sp4 fun i j => by
    fin_cases i <;> fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by decide)
    · exact Relation.ReflTransGen.single (by decide)
    · exact Relation.ReflTransGen.refl

end SpFour

end DefiningFormSanity

end QuantumGroup

import Canon.Soergel.Tensor
import Canon.Lemmas.Soergel.Basic
import Canon.Lemmas.Soergel.Invariance
import Canon.Lemmas.Soergel.KoszulTwist
import Canon.Lemmas.Soergel.Monoidal
import Canon.Lemmas.Soergel.TensorOverRing

/-!
# Tests for the tensor product of complexes of graded bimodules

The relation that makes the tensor product one over the polynomial ring, the two actions, the
grading, the differential with its sign, the other sign convention as an isomorphic complex, and
the tensor square of the regular bimodule, in which
`x ⊗ 1 = 1 ⊗ x` although these tensors differ over the ground ring; the balance over the whole
polynomial ring, and the comparison with Mathlib's tensor product over this ring; the regular
bimodule as a unit on both sides, and associativity; functoriality
and the compatibility with homotopy equivalences; the complexes of a crossing and of its inverse
cancel.
-/

namespace Soergel

open TensorProduct BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The tensor product is spanned by the classes of the pure tensors. -/
theorem span_mkQ_tmul_eq_top (M N : BimoduleComplex k n) :
    Submodule.span k (Set.range fun p : M.carrier × N.carrier =>
      ((tensorKer M N).mkQ (p.1 ⊗ₜ[k] p.2) : (M.tensor N).carrier)) = ⊤ := by
  refine eq_top_iff.mpr fun t ht => ?_
  clear ht
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (tensorKer M N) t
  induction u using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul m m' => exact Submodule.subset_span ⟨(m, m'), rfl⟩
  | add x y hx hy => exact add_mem hx hy

/-- The tensor product is taken over the polynomial ring: a variable acting on the right of the
first factor may be moved to the left of the second factor. -/
theorem mkQ_xr_tmul (M N : BimoduleComplex k n) (i : Fin n) (m : M.carrier) (m' : N.carrier) :
    (tensorKer M N).mkQ (M.xr i m ⊗ₜ[k] m') = (tensorKer M N).mkQ (m ⊗ₜ[k] N.xl i m') := by
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨i, m, m', rfl⟩

/-- The universal property of the tensor product over the polynomial ring: a linear map on the
tensor product over the ground ring that does not see whether a variable acts on the right of
the first factor or on the left of the second one factors uniquely through it. -/
theorem existsUnique_lift (M N : BimoduleComplex k n) {V : Type} [AddCommGroup V] [Module k V]
    (φ : M.carrier ⊗[k] N.carrier →ₗ[k] V)
    (hφ : ∀ i m m', φ (M.xr i m ⊗ₜ[k] m') = φ (m ⊗ₜ[k] N.xl i m')) :
    ∃! ψ : (M.tensor N).carrier →ₗ[k] V,
      ∀ m m', ψ ((tensorKer M N).mkQ (m ⊗ₜ[k] m')) = φ (m ⊗ₜ[k] m') := by
  have hker : tensorKer M N ≤ LinearMap.ker φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, m, m', rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hφ, sub_self]
  refine ⟨(tensorKer M N).liftQ φ hker, fun m m' => rfl, fun ψ hψ => ?_⟩
  refine Submodule.linearMap_qext _ (TensorProduct.ext' fun m m' => ?_)
  exact hψ m m'

/-- The module of the tensor product is Mathlib's tensor product over the polynomial ring, which acts
on the first factor from the right and on the second from the left. -/
theorem exists_equiv_tensorProduct (M N : BimoduleComplex k n)
    [Module (MvPolynomial (Fin n) k) M.carrier] [Module (MvPolynomial (Fin n) k) N.carrier]
    [IsScalarTower k (MvPolynomial (Fin n) k) M.carrier]
    [IsScalarTower k (MvPolynomial (Fin n) k) N.carrier]
    (hM : ∀ i m, (MvPolynomial.X i : MvPolynomial (Fin n) k) • m = M.xr i m)
    (hN : ∀ i m', (MvPolynomial.X i : MvPolynomial (Fin n) k) • m' = N.xl i m') :
    ∃ e : (M.tensor N).carrier ≃ₗ[k] M.carrier ⊗[MvPolynomial (Fin n) k] N.carrier,
      ∀ m m', e ((tensorKer M N).mkQ (m ⊗ₜ[k] m')) = m ⊗ₜ[MvPolynomial (Fin n) k] m' :=
  exists_tensor_equiv_tensorProduct M N hM hN

/-- The left action of a variable on the tensor product is its left action on the first factor,
and the right action is its right action on the second factor. -/
theorem tensor_xl_xr_mkQ (M N : BimoduleComplex k n) (i : Fin n) (m : M.carrier)
    (m' : N.carrier) :
    (M.tensor N).xl i ((tensorKer M N).mkQ (m ⊗ₜ[k] m')) =
        (tensorKer M N).mkQ (M.xl i m ⊗ₜ[k] m') ∧
      (M.tensor N).xr i ((tensorKer M N).mkQ (m ⊗ₜ[k] m')) =
        (tensorKer M N).mkQ (m ⊗ₜ[k] N.xr i m') :=
  ⟨rfl, rfl⟩

/-- The bidegrees of the factors add up. -/
theorem mkQ_tmul_mem_tensor_piece (M N : BimoduleComplex k n) {a b a' b' : ℤ} {m : M.carrier}
    {m' : N.carrier} (hm : m ∈ M.piece a b) (hm' : m' ∈ N.piece a' b') :
    (tensorKer M N).mkQ (m ⊗ₜ[k] m') ∈ (M.tensor N).piece (a + a') (b + b') := by
  change (tensorKer M N).mkQ (m ⊗ₜ[k] m') ∈ tensorPiece M N (a + a') (b + b')
  refine Submodule.subset_span ⟨a, b, m, m', hm, ?_, rfl⟩
  rwa [add_sub_cancel_left, add_sub_cancel_left]

/-- The differential of the tensor product satisfies the Leibniz rule with the Koszul sign: for
`m` of homological degree `b`, `d (m ⊗ m') = d m ⊗ m' + (-1)^b m ⊗ d m'`. -/
theorem tensor_d_mkQ (M N : BimoduleComplex k n) {a b : ℤ} {m : M.carrier}
    (hm : m ∈ M.piece a b) (m' : N.carrier) :
    (M.tensor N).d ((tensorKer M N).mkQ (m ⊗ₜ[k] m')) =
      (tensorKer M N).mkQ (M.d m ⊗ₜ[k] m') +
        ((b.negOnePow : ℤ) : k) • (tensorKer M N).mkQ (m ⊗ₜ[k] N.d m') := by
  change (tensorKer M N).mkQ (M.d m ⊗ₜ[k] m' + M.sign m ⊗ₜ[k] N.d m') =
    (tensorKer M N).mkQ (M.d m ⊗ₜ[k] m') +
      ((b.negOnePow : ℤ) : k) • (tensorKer M N).mkQ (m ⊗ₜ[k] N.d m')
  rw [map_add, M.sign_of_mem hm, ← TensorProduct.smul_tmul', map_smul]

/-- For a first factor of even homological degree there is no sign, and for a first factor of odd
homological degree the second summand is subtracted. -/
theorem tensor_d_mkQ_even_odd (M N : BimoduleComplex k n) {a b : ℤ} {m : M.carrier}
    (hm : m ∈ M.piece a b) (m' : N.carrier) :
    (Even b → (M.tensor N).d ((tensorKer M N).mkQ (m ⊗ₜ[k] m')) =
        (tensorKer M N).mkQ (M.d m ⊗ₜ[k] m') + (tensorKer M N).mkQ (m ⊗ₜ[k] N.d m')) ∧
      (Odd b → (M.tensor N).d ((tensorKer M N).mkQ (m ⊗ₜ[k] m')) =
        (tensorKer M N).mkQ (M.d m ⊗ₜ[k] m') - (tensorKer M N).mkQ (m ⊗ₜ[k] N.d m')) := by
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · rw [tensor_d_mkQ M N hm m', Int.negOnePow_even b hb, Units.val_one, Int.cast_one, one_smul]
  · rw [tensor_d_mkQ M N hm m', Int.negOnePow_odd b hb, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, neg_one_smul, sub_eq_add_neg]

/-- The sign operator of the tensor product, which is `(-1)^b` in homological degree `b`, is the
tensor product of the sign operators of the factors: the homological degrees add up. -/
theorem tensor_sign_mkQ (M N : BimoduleComplex k n) (m : M.carrier) (m' : N.carrier) :
    (M.tensor N).sign ((tensorKer M N).mkQ (m ⊗ₜ[k] m')) =
      (tensorKer M N).mkQ (M.sign m ⊗ₜ[k] N.sign m') :=
  tensor_sign_tmul M N m m'

/-- In the tensor square of the complex `R → R` given by the identity, whose source `(1, 0)` has
homological degree `-1`: `d ((1, 0) ⊗ (1, 0)) = (0, 1) ⊗ (1, 0) - (1, 0) ⊗ (0, 1)`. -/
theorem tensor_identityCone_d (k : Type) [CommRing k] (n : ℕ) :
    ((identityCone k n).tensor (identityCone k n)).d
        ((tensorKer (identityCone k n) (identityCone k n)).mkQ
          (((1, 0) : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) ⊗ₜ[k]
            ((1, 0) : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k))) =
      (tensorKer (identityCone k n) (identityCone k n)).mkQ
          (((0, 1) : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) ⊗ₜ[k]
            ((1, 0) : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k)) -
        (tensorKer (identityCone k n) (identityCone k n)).mkQ
          (((1, 0) : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) ⊗ₜ[k]
            ((0, 1) : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k)) := by
  have hm : ((1, 0) : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) ∈
      (identityCone k n).piece 0 (-1) := by
    refine (mem_identityCone_piece k n 0 (-1) (1, 0)).mpr ⟨?_, zero_mem _⟩
    rw [if_pos rfl]
    exact one_mem_polyPiece k n
  exact (tensor_d_mkQ_even_odd (identityCone k n) (identityCone k n) hm _).2 (by decide)

/-- The choice of the Koszul sign convention does no harm. The other convention puts the sign on
the first summand, `d' (m ⊗ m') = (-1)^b' d m ⊗ m' + m ⊗ d m'` for `m'` of homological degree
`b'`. The automorphism `m ⊗ m' ↦ (-1)^(b b') m ⊗ m'` of the graded bimodule `M ⊗ N`, for `m` and
`m'` of homological degrees `b` and `b'`, carries `d'` to the differential of the tensor
product, so that the two conventions give isomorphic complexes. -/
theorem exists_koszulTwist (M N : BimoduleComplex k n) :
    ∃ τ : (M.tensor N).carrier ≃ₗ[k] (M.tensor N).carrier,
      (M.tensor N).IsHom (M.tensor N) 0 τ.toLinearMap ∧
        (∀ (a b a' b' : ℤ) (m : M.carrier) (m' : N.carrier), m ∈ M.piece a b →
          m' ∈ N.piece a' b' → τ ((tensorKer M N).mkQ (m ⊗ₜ[k] m')) =
            (((b * b').negOnePow : ℤ) : k) • (tensorKer M N).mkQ (m ⊗ₜ[k] m')) ∧
        ∀ (m : M.carrier) (m' : N.carrier),
          (M.tensor N).d (τ ((tensorKer M N).mkQ (m ⊗ₜ[k] m'))) =
            τ ((tensorKer M N).mkQ (M.d m ⊗ₜ[k] N.sign m' + m ⊗ₜ[k] N.d m')) :=
  ⟨tensorKoszulTwistEquiv M N,
    (isBimodHom_zero_iff_isHom 0 _).1 (isBimodHom_tensorKoszulTwist M N),
    fun _ _ _ _ _ _ hm hm' => tensorKoszulTwist_tmul_of_mem M N hm hm',
    fun m m' => by
      rw [map_add]
      exact tensor_d_tensorKoszulTwist_tmul M N m m'⟩

/-! ### The tensor square of the regular bimodule -/

/-- In the tensor square of the regular bimodule, `x ⊗ 1 = 1 ⊗ x` for each variable `x`. -/
theorem mkQ_X_tmul_one (k : Type) [CommRing k] (n : ℕ) (i : Fin n) :
    (tensorKer (regular k n) (regular k n)).mkQ
        ((MvPolynomial.X i : MvPolynomial (Fin n) k) ⊗ₜ[k] (1 : MvPolynomial (Fin n) k)) =
      (tensorKer (regular k n) (regular k n)).mkQ
        ((1 : MvPolynomial (Fin n) k) ⊗ₜ[k] (MvPolynomial.X i : MvPolynomial (Fin n) k)) := by
  have h := mkQ_xr_tmul (regular k n) (regular k n) i (1 : MvPolynomial (Fin n) k)
    (1 : MvPolynomial (Fin n) k)
  have h1 : (regular k n).xr i (1 : MvPolynomial (Fin n) k) = MvPolynomial.X i :=
    show (MvPolynomial.X i : MvPolynomial (Fin n) k) * 1 = MvPolynomial.X i from mul_one _
  have h2 : (regular k n).xl i (1 : MvPolynomial (Fin n) k) = MvPolynomial.X i :=
    show (MvPolynomial.X i : MvPolynomial (Fin n) k) * 1 = MvPolynomial.X i from mul_one _
  rwa [h1, h2] at h

/-- In the tensor square of the regular bimodule the left and the right multiplication by each
variable agree on the class of `1 ⊗ 1`, both giving the class of `x ⊗ 1 = 1 ⊗ x`: the tensor
product is taken over the polynomial ring and not over the ground ring. -/
theorem tensor_regular_xl_eq_xr_mkQ_one (k : Type) [CommRing k] (n : ℕ) (i : Fin n) :
    ((regular k n).tensor (regular k n)).xl i ((tensorKer (regular k n) (regular k n)).mkQ
        ((1 : MvPolynomial (Fin n) k) ⊗ₜ[k] (1 : MvPolynomial (Fin n) k))) =
      ((regular k n).tensor (regular k n)).xr i ((tensorKer (regular k n) (regular k n)).mkQ
        ((1 : MvPolynomial (Fin n) k) ⊗ₜ[k] (1 : MvPolynomial (Fin n) k))) := by
  have h := tensor_xl_xr_mkQ (regular k n) (regular k n) i (1 : MvPolynomial (Fin n) k)
    (1 : MvPolynomial (Fin n) k)
  have h1 : (regular k n).xr i (1 : MvPolynomial (Fin n) k) = MvPolynomial.X i :=
    show (MvPolynomial.X i : MvPolynomial (Fin n) k) * 1 = MvPolynomial.X i from mul_one _
  have h2 : (regular k n).xl i (1 : MvPolynomial (Fin n) k) = MvPolynomial.X i :=
    show (MvPolynomial.X i : MvPolynomial (Fin n) k) * 1 = MvPolynomial.X i from mul_one _
  rw [h.1, h.2, h1, h2]
  exact mkQ_X_tmul_one k n i

/-- Over the ground ring these two tensors differ, so the relations of the tensor product over
the polynomial ring are not vacuous. -/
theorem X_tmul_one_ne_one_tmul_X :
    (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ⊗ₜ[ℚ] (1 : MvPolynomial (Fin 1) ℚ) ≠
      (1 : MvPolynomial (Fin 1) ℚ) ⊗ₜ[ℚ] (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) := by
  intro h
  have h1 := congrArg (TensorProduct.lift
    ((LinearMap.mul ℚ ℚ).compl₁₂ (MvPolynomial.aeval (fun _ : Fin 1 => (1 : ℚ))).toLinearMap
      (MvPolynomial.aeval (fun _ : Fin 1 => (0 : ℚ))).toLinearMap)) h
  simp at h1

/-- The class of `1 ⊗ 1` in the tensor square of the regular bimodule has bidegree `(0, 0)` and
is not zero: the multiplication of polynomials factors through the tensor square and sends it
to `1`. -/
theorem mkQ_one_tmul_one (k : Type) [CommRing k] [Nontrivial k] (n : ℕ) :
    (tensorKer (regular k n) (regular k n)).mkQ
        ((1 : MvPolynomial (Fin n) k) ⊗ₜ[k] (1 : MvPolynomial (Fin n) k)) ∈
        ((regular k n).tensor (regular k n)).piece 0 0 ∧
      (tensorKer (regular k n) (regular k n)).mkQ
        ((1 : MvPolynomial (Fin n) k) ⊗ₜ[k] (1 : MvPolynomial (Fin n) k)) ≠ 0 := by
  constructor
  · have h1 : (1 : MvPolynomial (Fin n) k) ∈ (regular k n).piece 0 0 := by
      rw [regular_piece_zero]
      exact one_mem_polyPiece k n
    have h := mkQ_tmul_mem_tensor_piece (regular k n) (regular k n) h1 h1
    rwa [add_zero] at h
  · intro h
    obtain ⟨ψ, hψ, -⟩ := existsUnique_lift (regular k n) (regular k n)
      (LinearMap.mul' k (MvPolynomial (Fin n) k)) (fun i (f g : MvPolynomial (Fin n) k) => by
        change (MvPolynomial.X i * f) * g = f * (MvPolynomial.X i * g)
        ring)
    have h1 := hψ (1 : MvPolynomial (Fin n) k) (1 : MvPolynomial (Fin n) k)
    have h0 : ψ ((tensorKer (regular k n) (regular k n)).mkQ
        ((1 : MvPolynomial (Fin n) k) ⊗ₜ[k] (1 : MvPolynomial (Fin n) k))) = 0 :=
      (congrArg ψ h).trans (map_zero ψ)
    have h2 : LinearMap.mul' k (MvPolynomial (Fin n) k)
        ((1 : MvPolynomial (Fin n) k) ⊗ₜ[k] (1 : MvPolynomial (Fin n) k)) = 1 := by
      rw [LinearMap.mul'_apply, mul_one]
    exact zero_ne_one ((h0.symm.trans h1).trans h2)

/-- The tensor square of the regular bimodule is concentrated in homological degree zero: its
part of bidegree `(a, b)` vanishes for `b ≠ 0`, the homological degrees of the factors adding
up. -/
theorem tensor_regular_piece_of_ne (k : Type) [CommRing k] (n : ℕ) (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    ((regular k n).tensor (regular k n)).piece a b = ⊥ := by
  change tensorPiece (regular k n) (regular k n) a b = ⊥
  rw [tensorPiece, Submodule.span_eq_bot]
  rintro _ ⟨p, q, m, m', hm, hm', rfl⟩
  by_cases hq : q = 0
  · have hbq : b - q ≠ 0 := by rwa [hq, sub_zero]
    rw [regular_piece_of_ne k n _ hbq, Submodule.mem_bot] at hm'
    rw [hm', TensorProduct.tmul_zero, map_zero]
  · rw [regular_piece_of_ne k n _ hq, Submodule.mem_bot] at hm
    rw [hm, TensorProduct.zero_tmul, map_zero]

/-! ### The polynomial ring, units and associativity -/

/-- The tensor product is balanced over the whole polynomial ring: the right action of a
polynomial on the first factor is identified with its left action on the second factor. -/
theorem mkQ_algHom_tmul (M N : BimoduleComplex k n)
    (ψ : MvPolynomial (Fin n) k →ₐ[k] Module.End k M.carrier)
    (φ : MvPolynomial (Fin n) k →ₐ[k] Module.End k N.carrier)
    (hψ : ∀ i, ψ (MvPolynomial.X i) = M.xr i) (hφ : ∀ i, φ (MvPolynomial.X i) = N.xl i)
    (f : MvPolynomial (Fin n) k) (m : M.carrier) (m' : N.carrier) :
    (tensorKer M N).mkQ (ψ f m ⊗ₜ[k] m') = (tensorKer M N).mkQ (m ⊗ₜ[k] φ f m') := by
  induction f using MvPolynomial.induction_on generalizing m m' with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp [TensorProduct.smul_tmul]
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, TensorProduct.add_tmul,
      TensorProduct.tmul_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hp, hψ, hφ,
      mkQ_xr_tmul M N i m (φ p m')]
    congr 2
    have hc := commute_algHom_of_commute_X φ (N.xl i) (fun j => by rw [hφ]; exact N.xl_comm i j) p
    exact LinearMap.congr_fun hc.eq m'

/-- The regular bimodule is a left unit for the tensor product: `m ↦ 1 ⊗ m` is an isomorphism of
complexes of graded bimodules from `M` to `R ⊗ M`. -/
theorem regular_tensor (M : BimoduleComplex k n) :
    ∃ e : M.carrier ≃ₗ[k] ((regular k n).tensor M).carrier,
      (∀ m, e m = (tensorKer (regular k n) M).mkQ ((1 : MvPolynomial (Fin n) k) ⊗ₜ[k] m)) ∧
        M.IsHom ((regular k n).tensor M) 0 e.toLinearMap ∧
        e.toLinearMap ∘ₗ M.d = ((regular k n).tensor M).d ∘ₗ e.toLinearMap :=
  ⟨leftUnitEquiv M, fun _ => rfl, (isBimodHom_zero_iff_isHom 0 _).1 (leftUnitEquiv_isBimodHom M),
    LinearMap.ext (leftUnitEquiv_d M)⟩

/-- The regular bimodule is a right unit for the tensor product: `m ↦ m ⊗ 1` is an isomorphism of
complexes of graded bimodules from `M` to `M ⊗ R`. -/
theorem tensor_regular (M : BimoduleComplex k n) :
    ∃ e : M.carrier ≃ₗ[k] (M.tensor (regular k n)).carrier,
      (∀ m, e m = (tensorKer M (regular k n)).mkQ (m ⊗ₜ[k] (1 : MvPolynomial (Fin n) k))) ∧
        M.IsHom (M.tensor (regular k n)) 0 e.toLinearMap ∧
        e.toLinearMap ∘ₗ M.d = (M.tensor (regular k n)).d ∘ₗ e.toLinearMap :=
  ⟨rightUnitEquiv M, fun _ => rfl,
    (isBimodHom_zero_iff_isHom 0 _).1 (rightUnitEquiv_isBimodHom M),
    LinearMap.ext (rightUnitEquiv_d M)⟩

/-- The tensor product is associative: `(m ⊗ m') ⊗ p ↦ m ⊗ (m' ⊗ p)` is an isomorphism of
complexes of graded bimodules from `(M ⊗ N) ⊗ P` to `M ⊗ (N ⊗ P)`. -/
theorem tensor_tensor (M N P : BimoduleComplex k n) :
    ∃ e : ((M.tensor N).tensor P).carrier ≃ₗ[k] (M.tensor (N.tensor P)).carrier,
      (∀ m m' p, e ((tensorKer (M.tensor N) P).mkQ ((tensorKer M N).mkQ (m ⊗ₜ[k] m') ⊗ₜ[k] p)) =
        (tensorKer M (N.tensor P)).mkQ (m ⊗ₜ[k] (tensorKer N P).mkQ (m' ⊗ₜ[k] p))) ∧
        ((M.tensor N).tensor P).IsHom (M.tensor (N.tensor P)) 0 e.toLinearMap ∧
        e.toLinearMap ∘ₗ ((M.tensor N).tensor P).d =
          (M.tensor (N.tensor P)).d ∘ₗ e.toLinearMap :=
  ⟨assocEquiv M N P, fun _ _ _ => rfl,
    (isBimodHom_zero_iff_isHom 0 _).1 (assocEquiv_isBimodHom M N P),
    LinearMap.ext (assocEquiv_d M N P)⟩

/-! ### Functoriality and homotopy equivalences -/

/-- The tensor product is functorial: homomorphisms of bimodules `f : M → M'` and `g : N → N'`
of homological degree zero induce a homomorphism `M ⊗ N → M' ⊗ N'` of homological degree zero
that sends the class of `m ⊗ m'` to the class of `f m ⊗ g m'`, and this is a chain map if `f`
and `g` are chain maps. -/
theorem exists_tensor_map {M M' N N' : BimoduleComplex k n} {f : M.carrier →ₗ[k] M'.carrier}
    {g : N.carrier →ₗ[k] N'.carrier} (hf : M.IsHom M' 0 f) (hg : N.IsHom N' 0 g) :
    ∃ F : (M.tensor N).carrier →ₗ[k] (M'.tensor N').carrier,
      (∀ m m', F ((tensorKer M N).mkQ (m ⊗ₜ[k] m')) = (tensorKer M' N').mkQ (f m ⊗ₜ[k] g m')) ∧
        (M.tensor N).IsHom (M'.tensor N') 0 F ∧
        (f ∘ₗ M.d = M'.d ∘ₗ f → g ∘ₗ N.d = N'.d ∘ₗ g →
          F ∘ₗ (M.tensor N).d = (M'.tensor N').d ∘ₗ F) := by
  have hf' := (isBimodHom_zero_iff_isHom 0 f).2 hf
  have hg' := (isBimodHom_zero_iff_isHom 0 g).2 hg
  refine ⟨tensorMap f g hf'.xr hg'.xl, fun m m' => rfl, ?_, fun hfd hgd => ?_⟩
  · exact (isBimodHom_zero_iff_isHom 0 _).1 ((hf'.tensorMap hg').congr_deg (by simp) (by simp))
  · refine tensor_ext M N fun m m' => ?_
    have h1 : f (M.d m) = M'.d (f m) := LinearMap.congr_fun hfd m
    have h2 : g (N.d m') = N'.d (g m') := LinearMap.congr_fun hgd m'
    simp only [LinearMap.coe_comp, Function.comp_apply, tensor_d_tmul, map_add, tensorMap_tmul,
      h1, h2, hf'.sign_apply_zero]

/-- The tensor product respects homotopy equivalence in both factors. -/
theorem homotopyEquivalent_tensor {M M' N N' : BimoduleComplex k n}
    (h : M.HomotopyEquivalent M') (h' : N.HomotopyEquivalent N') :
    (M.tensor N).HomotopyEquivalent (M'.tensor N') :=
  htpyEquiv_iff_homotopyEquivalent.1
    ((htpyEquiv_iff_homotopyEquivalent.2 h).tensor (htpyEquiv_iff_homotopyEquivalent.2 h'))

/-- **Rouquier's relations** `F_i ⊗ F_i⁻¹ ≃ R` and `F_i⁻¹ ⊗ F_i ≃ R`: the complexes of a crossing
and of its inverse cancel. -/
theorem homotopyEquivalent_crossing_tensor_inverse (k : Type) [CommRing k] (n : ℕ)
    (i : Fin (n - 1)) :
    ((positiveEH k n i).tensor (negativeEH k n i)).HomotopyEquivalent (regular k n) ∧
      ((negativeEH k n i).tensor (positiveEH k n i)).HomotopyEquivalent (regular k n) :=
  ⟨htpyEquiv_iff_homotopyEquivalent.1 (htpyEquiv_positiveEH_tensor_negativeEH k n i),
    htpyEquiv_iff_homotopyEquivalent.1 (htpyEquiv_negativeEH_tensor_positiveEH k n i)⟩

end Soergel

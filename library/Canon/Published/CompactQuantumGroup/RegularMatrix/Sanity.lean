import Canon.Published.CompactQuantumGroup.CorepMatrix.Sanity
import Canon.Published.CompactQuantumGroup.RegularCorepresentation.Sanity
import Canon.Published.CompactQuantumGroup.RegularMatrix

/-!
# Tests of the matrix of the right regular corepresentation

* If `Δ (a j) = ∑ k, a k ⊗ u k j` for elements `a j` whose images are an orthonormal basis of a
  subspace, the matrix on this subspace is `u`.  The line of the unit gives the matrix `1`.
* On a subspace that the corepresentation does not connect with its complement the matrix is a
  unitary corepresentation.
* Another orthonormal basis gives the conjugate by a unitary matrix of complex numbers.
* For a finite group the matrix belongs to the right translations of functions; on the line of a
  point, which is not invariant, it is no corepresentation.
-/

noncomputable section

open scoped InnerProductSpace
open CStarMinTensor StandardForms.CompactQuantumGroup CompactMatrixQuantumGroup

universe u

namespace Published.CompactQuantumGroup.RegularMatrixSanity

section General

variable {A : Type u} [CStarAlgebra A] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {h : A →ₗ[ℂ] ℂ} {Λ : A →L[ℂ] H}
  (hΔ : IsCompactQuantumGroup Δ) (hΛ : IsHaarGNSMap Δ h Λ) {K : Submodule ℂ H} {ι : Type*}
  [Fintype ι] (e : OrthonormalBasis ι ℂ K)

/-- On the span of elements `a j` with `Δ (a j) = ∑ k, a k ⊗ u k j` and orthonormal images the
matrix is `u`. -/
theorem regularMatrix_eq_of_comul {a : ι → A} {u : Matrix ι ι A}
    (ha : ∀ i, Λ (a i) = e i) (hu : ∀ j, Δ (a j) = ∑ k, tmul (a k) (u k j)) :
    regularMatrix hΔ hΛ e = u := by
  classical
  ext i j
  change regularCoeff hΔ hΛ (e i) (e j) = _
  rw [← ha j, IsHaarGNSMap.regularCoeff_map]
  change sliceLeft _ (Δ (a j)) = _
  rw [hu, map_sum, Finset.sum_eq_single i]
  · rw [sliceLeft_tmul]
    change ⟪(e i : H), Λ (a i)⟫_ℂ • _ = _
    rw [ha, ← Submodule.coe_inner, orthonormal_iff_ite.1 e.orthonormal, if_pos rfl, one_smul]
  · intro k _ hk
    rw [sliceLeft_tmul]
    change ⟪(e i : H), Λ (a k)⟫_ℂ • _ = _
    rw [ha, ← Submodule.coe_inner, orthonormal_iff_ite.1 e.orthonormal, if_neg hk.symm, zero_smul]
  · simp

/-- On the line of the unit the matrix is the trivial corepresentation. -/
theorem regularMatrix_unit [Unique ι] (he : (e default : H) = Λ 1) :
    regularMatrix hΔ hΛ e = fun _ _ => 1 := by
  refine regularMatrix_eq_of_comul hΔ hΛ e (a := fun _ => 1) (fun i => ?_) fun j => ?_
  · rw [Unique.eq_default i, he]
  · rw [map_one, Fintype.sum_unique, tmul_one_one]

/-- On a subspace that the corepresentation does not connect with its complement the matrix is a
unitary corepresentation. -/
theorem isUnitaryCorepMatrix_regularMatrix {m : ℕ} (b : OrthonormalBasis (Fin m) ℂ K)
    (hK : ∀ x ∈ Kᗮ, ∀ y ∈ K, regularCoeff hΔ hΛ x y = 0 ∧ regularCoeff hΔ hΛ y x = 0) :
    IsUnitaryCorepMatrix Δ (regularMatrix hΔ hΛ b) := by
  have hb : Orthonormal ℂ fun i => (b i : H) := b.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  have hx : ∀ x : H, (∀ k, ⟪(b k : H), x⟫_ℂ = 0) → x ∈ Kᗮ := fun x hx y hy => by
    have h := congrArg Subtype.val (b.sum_repr' ⟨y, hy⟩)
    rw [AddSubmonoidClass.coe_finsetSum] at h
    rw [← show _ = y from h, sum_inner]
    exact Finset.sum_eq_zero fun k _ => by
      rw [Submodule.coe_smul, inner_smul_left, hx, mul_zero]
  have hV := IsHaarGNSMap.isUnitaryCorepresentation hΔ hΛ
  exact ⟨QuantumCorep.coeffMatrix_mem_unitary hΛ.norm_map_one hb
      (fun x h k => (hK x (hx x h) _ (b k).2).1) (fun x h k => (hK x (hx x h) _ (b k).2).2) hV.1,
    fun i j => QuantumCorep.comul_coeff hΛ.norm_map_one hb
      (fun x h k => (hK x (hx x h) _ (b k).2).1) hV i j⟩

/-- The matrix in another orthonormal basis `f` is the conjugate by the unitary matrix of the inner
products `⟪e k, f j⟫`. -/
theorem regularMatrix_apply_of_basis {κ : Type*} [Fintype κ] (f : OrthonormalBasis κ ℂ K)
    (i j : κ) : regularMatrix hΔ hΛ f i j =
      ∑ k, ∑ l, (⟪f i, e k⟫_ℂ * ⟪e l, f j⟫_ℂ) • regularMatrix hΔ hΛ e k l := by
  have hf : ∀ i, (f i : H) = ∑ k, ⟪e k, f i⟫_ℂ • (e k : H) := fun i => by
    conv_lhs => rw [← e.sum_repr' (f i)]
    simp
  change regularCoeff hΔ hΛ (f i) (f j) = _
  rw [hf i, hf j]
  simp only [map_sum, map_smulₛₗ, sum_apply, smul_apply, inner_conj_symm, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
    rw [RingHom.id_apply, mul_comm]
    rfl

end General

/-! ### Finite groups -/

section Group

open FinitePoints Published.Links.GNSMap

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- For a finite group the matrix is that of the right translations of functions. -/
theorem regularMatrix_group (hΔ : IsCompactQuantumGroup (comul fun x y : G => x * y))
    (hΛ : IsHaarGNSMap (comul fun x y : G => x * y) (average G).toLinearMap (toL2 G))
    {K : Submodule ℂ (EuclideanSpace ℂ G)} {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (i j : ι) (g : G) : regularMatrix hΔ hΛ e i j g =
      ∑ x, (starRingEnd ℂ) ((e i : EuclideanSpace ℂ G) x) * (e j : EuclideanSpace ℂ G) (x * g) :=
  RegularCorepresentationSanity.regularCoeff_group hΔ hΛ _ _ g

/-- **A subspace that is not invariant.**  On the line of the indicator function of the unit of a
group with two elements the matrix is no corepresentation. -/
theorem exists_not_isCorepMatrix :
    ∃ (K : Submodule ℂ (EuclideanSpace ℂ (Multiplicative (ZMod 2)))) (ι : Type) (_ : Fintype ι)
      (e : OrthonormalBasis ι ℂ K),
      ¬IsCorepMatrix (comul fun x y : Multiplicative (ZMod 2) => x * y)
        (regularMatrix Links.FiniteGroup.isCompactQuantumGroup isHaarGNSMap_toL2 e) := by
  let b := EuclideanSpace.basisFun (Multiplicative (ZMod 2)) ℂ
  let e := OrthonormalBasis.span b.orthonormal {1}
  let i : ({1} : Finset (Multiplicative (ZMod 2))) := ⟨1, by simp⟩
  refine ⟨_, _, inferInstance, e, fun h => ?_⟩
  have h1 := congrFun (congrFun ((CorepMatrixSanity.isCorepMatrix_comul_iff _ _).1 h
    (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)) i) i
  have he : (e i : EuclideanSpace ℂ (Multiplicative (ZMod 2))) = b 1 :=
    OrthonormalBasis.span_apply b.orthonormal {1} i
  have hv : ∀ k l g, regularMatrix Links.FiniteGroup.isCompactQuantumGroup isHaarGNSMap_toL2 e
      k l g = if g = 1 then 1 else 0 := fun k l g => by
    obtain rfl : k = i := Subtype.ext (Finset.mem_singleton.1 k.2)
    obtain rfl : l = i := Subtype.ext (Finset.mem_singleton.1 l.2)
    rw [regularMatrix_group, he, Finset.sum_eq_single 1]
    · simp [b]
    · intro x _ hx
      simp [b, hx]
    · simp
  have h2 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
  have h3 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  simp only [Matrix.map_apply, Matrix.mul_apply, hv, h2, h3, if_true, if_false, mul_zero,
    Finset.sum_const_zero] at h1
  exact one_ne_zero h1

end Group

end Published.CompactQuantumGroup.RegularMatrixSanity

end

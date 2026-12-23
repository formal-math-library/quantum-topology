import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertLatticeSum.SineDenominator
import Canon.Other.Proofs.Lemmas.RepresentationTheory.UnitaryGroup.Torus
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Alternants and unitary groups of the blocks of a labelling

For a labelling `b` of `n` coordinates: the alternant of the blocks, as a product over blocks and
as the average of which the full alternant is made, and the homomorphism of the product of the
unitary groups of the blocks into `U(n)`.

## Main definitions

* `Canon.blockEnum`, `Canon.blockAlternant`, `Canon.blockEmbedding`

## Main results

* `Canon.sum_sign_mul_blockAlternant`, `Canon.blockAlternant_eq_prod`
* `Canon.blockDifference_eq_prod`
* `Canon.exists_conj_torus_comp_perm`
-/

noncomputable section

open Matrix

namespace Canon

variable {n : ℕ} (b : Fin n → Fin n)

/-- The number of coordinates with label `j`. -/
abbrev blockSize (j : Fin n) : ℕ := (Finset.univ.filter fun i => b i = j).card

/-- The coordinates with label `j`, in increasing order. -/
def blockEnum (j : Fin n) : Fin (blockSize b j) ↪o Fin n :=
  (Finset.univ.filter fun i => b i = j).orderEmbOfFin rfl

theorem apply_blockEnum (j : Fin n) (i : Fin (blockSize b j)) : b (blockEnum b j i) = j :=
  (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem _ rfl i)).2

theorem exists_blockEnum_eq {j p : Fin n} (h : b p = j) : ∃ i, blockEnum b j i = p := by
  have : p ∈ Set.range (blockEnum b j) := by
    rw [blockEnum, Finset.range_orderEmbOfFin]
    simp [h]
  exact this

/-- The coordinates as pairs of a label and a place in its block. -/
def labelEquiv : (Σ j, Fin (blockSize b j)) ≃ Fin n :=
  Equiv.ofBijective (fun p => blockEnum b p.1 p.2) ⟨fun p q h => by
    obtain ⟨j, i⟩ := p
    obtain ⟨k, l⟩ := q
    obtain rfl : j = k := (apply_blockEnum b j i).symm.trans ((congrArg b h).trans
        (apply_blockEnum b k l))
    obtain rfl := (blockEnum b j).injective h
    rfl, fun p => by
    obtain ⟨i, hi⟩ := exists_blockEnum_eq b (rfl : b p = b p)
    exact ⟨⟨b p, i⟩, hi⟩⟩

theorem labelEquiv_apply (p : Σ j, Fin (blockSize b j)) : labelEquiv b p = blockEnum b p.1 p.2 :=
  rfl

/-- The alternant of the blocks. -/
def blockAlternant (l : Fin n → ℤ) (x : Fin n → Circle) : ℂ :=
  (Matrix.of fun p q => if b p = b q then (x q : ℂ) ^ l p else 0).det

/-- The full alternant as an average of alternants of the blocks. -/
theorem sum_sign_mul_blockAlternant (l : Fin n → ℤ) (x : Fin n → Circle) :
    ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℂ) * blockAlternant b l (x ∘ σ) =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ q, b (π q) = b q).card *
        alternant l x := by
  have hexp : ∀ y : Fin n → Circle, blockAlternant b l y =
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ q, b (π q) = b q),
        (π.sign : ℂ) * ∏ q, (y q : ℂ) ^ l (π q) := fun y => by
    rw [blockAlternant, det_apply', Finset.sum_filter]
    refine Finset.sum_congr rfl fun π _ => ?_
    split_ifs with h
    · exact congrArg _ (Finset.prod_congr rfl fun q _ => by simp [h q])
    · obtain ⟨q, hq⟩ := not_forall.1 h
      rw [Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq]), mul_zero]
  simp only [hexp, Finset.mul_sum]
  rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun π _ => ?_
  conv_rhs => rw [alternant_eq_sum,
    ← ((Equiv.inv (Equiv.Perm (Fin n))).trans (Equiv.mulLeft π)).sum_comp]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_inv,
    Units.val_mul, Int.cast_mul, Function.comp_apply, Equiv.Perm.coe_mul]
  rw [← mul_assoc, mul_comm (σ.sign : ℂ)]
  congr 1
  conv_rhs => rw [← Equiv.prod_comp σ]
  simp

/-- The alternant of the blocks is the product of their alternants. -/
theorem blockAlternant_eq_prod (l : Fin n → ℤ) (x : Fin n → Circle) :
    blockAlternant b l x = ∏ j, alternant (l ∘ blockEnum b j) (x ∘ blockEnum b j) := by
  have hM : (Matrix.of fun p q => if b p = b q then (x q : ℂ) ^ l p else 0).BlockTriangular b :=
    fun p q h => if_neg (ne_of_gt h)
  rw [blockAlternant, hM.det, ← Finset.prod_subset (Finset.subset_univ (Finset.univ.image b))
    fun j _ hj => ?_]
  · refine Finset.prod_congr rfl fun j _ => ?_
    let e : Fin (blockSize b j) ≃ {p // b p = j} :=
      Equiv.ofBijective (fun i => ⟨blockEnum b j i, apply_blockEnum b j i⟩)
        ⟨fun i k h => (blockEnum b j).injective (Subtype.ext_iff.1 h :), fun p => by
          obtain ⟨i, hi⟩ := exists_blockEnum_eq b p.2
          exact ⟨i, Subtype.ext hi⟩⟩
    rw [← det_submatrix_equiv_self e, alternant]
    congr 1
    ext i k
    show (if b (blockEnum b j i) = b (blockEnum b j k) then
      (x (blockEnum b j k) : ℂ) ^ l (blockEnum b j i) else 0) = _
    rw [if_pos ((apply_blockEnum b j i).trans (apply_blockEnum b j k).symm)]
    rfl
  · have : IsEmpty (Fin (blockSize b j)) :=
      ⟨fun i => hj (Finset.mem_image.2 ⟨_, Finset.mem_univ _, apply_blockEnum b j i⟩)⟩
    exact Matrix.det_isEmpty

/-- The difference of the blocks is a multiple of the product of their Weyl dimensions. -/
theorem blockDifference_eq_prod : ∃ C : ℂ, C ≠ 0 ∧ ∀ l : Fin n → ℤ,
    blockDifference b (fun j => (l j : ℝ)) = C * ∏ j, weylDimension (l ∘ blockEnum b j) := by
  refine ⟨∏ j, ∏ p ∈ orderedPairs (blockSize b j),
    ((staircaseWeight (blockSize b j) p.1 - staircaseWeight (blockSize b j) p.2 : ℤ) : ℂ), ?_,
      fun l => ?_⟩
  · refine Finset.prod_ne_zero_iff.2 fun j _ => Finset.prod_ne_zero_iff.2 fun p hp => ?_
    have hlt : (p.1 : ℕ) < p.2 := (Finset.mem_filter.1 hp).2
    rw [Int.cast_ne_zero]
    simp only [staircaseWeight]
    omega
  rw [← Finset.prod_mul_distrib, blockDifference,
    ← Finset.prod_fiberwise_of_maps_to (g := fun p => b p.1) (t := Finset.univ)
      fun p _ => Finset.mem_univ _]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [weylDimension, ← orderedPairs, ← Finset.prod_mul_distrib]
  refine (Finset.prod_nbij (fun p => (blockEnum b j p.1, blockEnum b j p.2)) (fun p hp => ?_)
    (fun p _ q _ h => ?_) (fun p hp => ?_) fun p hp => ?_).symm
  · simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨⟨(blockEnum b j).strictMono hp, by rw [apply_blockEnum b j, apply_blockEnum b j]⟩,
      apply_blockEnum b j _⟩
  · rw [Prod.ext_iff] at h
    exact Prod.ext ((blockEnum b j).injective h.1) ((blockEnum b j).injective h.2)
  · simp only [orderedPairs, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hp
    obtain ⟨i, hi⟩ := exists_blockEnum_eq b hp.2
    obtain ⟨k, hk⟩ := exists_blockEnum_eq b (hp.1.2.symm.trans hp.2)
    refine ⟨(i, k), ?_, Prod.ext hi hk⟩
    simp only [orderedPairs, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact (blockEnum b j).lt_iff_lt.1 (by rw [hi, hk]; exact hp.1.1)
  · have hlt : (p.1 : ℕ) < p.2 := (Finset.mem_filter.1 hp).2
    have hne : ((staircaseWeight (blockSize b j) p.1 - staircaseWeight (blockSize b j) p.2 : ℤ) :
        ℂ) ≠ 0 := by
      rw [Int.cast_ne_zero]
      simp only [staircaseWeight]
      omega
    rw [mul_div_cancel₀ _ hne]
    simp

/-- The product of the unitary groups of the blocks as block matrices. -/
def blockEmbedding :
    (∀ j, unitaryGroup (Fin (blockSize b j)) ℂ) →* unitaryGroup (Fin n) ℂ where
  toFun g := ⟨reindexAlgEquiv ℂ ℂ (labelEquiv b)
      (blockDiagonal' fun j => (g j : Matrix _ _ ℂ)), mem_unitaryGroup_iff'.2 (by
    rw [star_eq_conjTranspose, coe_reindexAlgEquiv, conjTranspose_reindex,
      blockDiagonal'_conjTranspose, ← coe_reindexAlgEquiv ℂ ℂ, ← map_mul, ← blockDiagonal'_mul]
    simp only [← star_eq_conjTranspose, fun j => mem_unitaryGroup_iff'.1 (g j).2]
    rw [← Pi.one_def, blockDiagonal'_one, map_one])⟩
  map_one' := Subtype.ext (by
    simp only [Pi.one_apply, Submonoid.coe_one, ← Pi.one_def]
    rw [blockDiagonal'_one, map_one])
  map_mul' g h := Subtype.ext (by
    simp only [Pi.mul_apply, Submonoid.coe_mul]
    rw [← map_mul, ← blockDiagonal'_mul])

theorem blockEmbedding_torus (x : Fin n → Circle) :
    blockEmbedding b (fun j => UnitaryGroup.torus (x ∘ blockEnum b j)) =
      UnitaryGroup.torus x := by
  refine Subtype.ext ?_
  simp only [blockEmbedding, MonoidHom.coe_mk, OneHom.coe_mk, UnitaryGroup.coe_torus,
    blockDiagonal'_diagonal, coe_reindexAlgEquiv, reindex_apply, submatrix_diagonal_equiv]
  congr 1
  funext p
  simp only [Function.comp_apply]
  rw [← labelEquiv_apply, Equiv.apply_symm_apply]

/-- A permutation of a point of the torus is a conjugation. -/
theorem exists_conj_torus_comp_perm (x : Fin n → Circle) (σ : Equiv.Perm (Fin n)) :
    ∃ u : unitaryGroup (Fin n) ℂ, UnitaryGroup.torus (x ∘ σ) = u * UnitaryGroup.torus x * u⁻¹ := by
  have hu : (σ.permMatrix ℂ) ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul,
      inv_mul_cancel, permMatrix_one]
  refine ⟨⟨_, hu⟩, Subtype.ext ?_⟩
  show diagonal (fun i => ((x ∘ σ) i : ℂ)) =
    σ.permMatrix ℂ * diagonal (fun i => (x i : ℂ)) * star (σ.permMatrix ℂ)
  rw [star_eq_conjTranspose, conjTranspose_permMatrix]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simp [diagonal_apply, Equiv.Perm.inv_def]

end Canon

end

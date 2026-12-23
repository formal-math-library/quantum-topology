/-
Tests for the tensor of an n-valent vertex.
-/
import Canon.Lemmas.Links3.SLnSkein.VertexTensor
import Canon.Published3.SLnSkein.VertexTensor
import Canon.Skein.SLn.Relations

/-!
# Tests for the tensor of an `n`-valent vertex

* `antisymmetric`, `unique`: exchanging two neighbouring legs multiplies the tensor by `-q⁻¹`, and
  up to a scalar it is the only tensor with this property.
* `one_valent`, `two_valent`, `three_valent`: the tensors of small vertices; a vertex of valency two
  is, up to the sign, the official arc that turns back in front of a wall.
* `sikora`: the tensor in Sikora's order.
* `scale`: the constant `a`, from the relation that joins a sink and a source.
-/

namespace Published3.SLnVector.VertexTensorSanity

open WordCoordinates
open scoped TensorProduct

variable {R : Type*} [CommRing R]

/-- The tensor is `q`-antisymmetric: exchanging two neighbouring legs by the braiding of the vector
representation multiplies it by `-q⁻¹`. -/
theorem antisymmetric (v : Rˣ) (n : ℕ) :
    vertexTensor v n ∈ qAntisymmetricTensors (v ^ (2 * n)) n n := by
  rw [vertexTensor_eq]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (QAntisymmetric.wedge_mem _ (OrderIso.refl (Fin n)).toOrderEmbedding))

/-- It is the only such tensor, up to a scalar. -/
theorem unique (v : Rˣ) (n : ℕ)
    (hq : IsLeftRegular (((v ^ (2 * n) : Rˣ) : R) + (((v ^ (2 * n))⁻¹ : Rˣ) : R)))
    (t : ⨂[R]^n (Fin n → R)) (ht : t ∈ qAntisymmetricTensors (v ^ (2 * n)) n n) :
    ∃ c : R, t = c • vertexTensor v n := by
  classical
  let u : Rˣ := (v ^ (n.choose 2 * (2 * n + 1)))⁻¹ * (-(v ^ (2 * n))) ^ n.choose 2
  let s : Fin n ↪o Fin n := (OrderIso.refl (Fin n)).toOrderEmbedding
  have hu : vertexTensor v n = (u : R) • QAntisymmetric.wedge (v ^ (2 * n)) s := by
    rw [vertexTensor_eq, smul_smul]
    simp [u, s]
  refine ⟨(wordBasis R n n).repr t s * ((u⁻¹ : Rˣ) : R), ?_⟩
  rw [hu, smul_smul, mul_assoc, Units.inv_mul, mul_one, ← sub_eq_zero]
  refine QAntisymmetric.eq_zero hq (Submodule.sub_mem _ ht
    (Submodule.smul_mem _ _ (QAntisymmetric.wedge_mem _ s))) fun s' => ?_
  have hs : s' = s := by
    have : (s'.strictMono.orderIsoOfSurjective s' (Finite.surjective_of_injective s'.injective)) =
        OrderIso.refl _ := Subsingleton.elim _ _
    ext a
    exact congrArg Fin.val (DFunLike.congr_fun this a)
  subst hs
  simp [QAntisymmetric.repr_wedge_orderEmbedding]

/-- The tensor of a word. -/
noncomputable def word {N n : ℕ} (w : Fin n → Fin N) : ⨂[R]^n (Fin N → R) :=
  PiTensorProduct.tprod R fun j => Pi.single (w j) 1

/-- The tensor of a vertex as a combination of words. -/
theorem eq_sum_word (v : Rˣ) (n : ℕ) :
    vertexTensor v n = (((v ^ (n.choose 2 * (2 * n + 1)))⁻¹ : Rˣ) : R) •
      ∑ σ : Equiv.Perm (Fin n), (-((v ^ (2 * n) : Rˣ) : R)) ^ Garside.Perm.invCount σ •
        word fun k => σ k.rev := rfl

/-- A vertex of valency one. -/
theorem one_valent (v : Rˣ) : vertexTensor v 1 = word ![0] := by
  have h : (fun k : Fin 1 => (1 : Equiv.Perm (Fin 1)) k.rev) = ![0] := by decide
  rw [eq_sum_word, Fintype.sum_unique, Subsingleton.elim default (1 : Equiv.Perm (Fin 1)), h]
  simp

/-- A vertex of valency two is, up to the sign, an arc that turns back in front of the wall. -/
theorem two_valent (v : Rˣ) : vertexTensor v 2 =
    -∑ i, (((Skein.FramedWeb.arcConstant 2 v (Fin.rev i))⁻¹ : Rˣ) : R) • word ![i, i.rev] := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have h1 : (fun k : Fin 2 => (1 : Equiv.Perm (Fin 2)) k.rev) = ![1, 0] := by decide
  have h2 : (fun k : Fin 2 => (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) k.rev) = ![0, 1] := by decide
  have h3 : Garside.Perm.invCount (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) = 1 := by decide
  rw [eq_sum_word, huniv, Finset.sum_pair (by decide), h1, h2, h3, Garside.Perm.invCount_one,
    Fin.sum_univ_two]
  simp only [Skein.FramedWeb.arcConstant]
  have hv := v.inv_mul
  simp
  match_scalars
  · ring
  · linear_combination (-((v⁻¹ : Rˣ) : R) * ((((v⁻¹ : Rˣ) : R) * v) ^ 3 +
      (((v⁻¹ : Rˣ) : R) * v) ^ 2 + ((v⁻¹ : Rˣ) : R) * v + 1)) * hv

/-- A vertex of valency three. -/
theorem three_valent (v : Rˣ) : (v : R) ^ 21 • vertexTensor v 3 =
    word ![2, 1, 0] + (-(v : R) ^ 6) • (word ![2, 0, 1] + word ![1, 2, 0]) +
      (v : R) ^ 12 • (word ![1, 0, 2] + word ![0, 2, 1]) + (-(v : R) ^ 18) • word ![0, 1, 2] := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2,
        Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.swap 0 2} := by decide
  rw [eq_sum_word, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have h0 : (fun k : Fin 3 => (1 : Equiv.Perm (Fin 3)) k.rev) = ![2, 1, 0] := by decide
  have h1 : (fun k : Fin 3 => Equiv.swap (0 : Fin 3) 1 k.rev) = ![2, 0, 1] := by decide
  have h2 : (fun k : Fin 3 => Equiv.swap (1 : Fin 3) 2 k.rev) = ![1, 2, 0] := by decide
  have h3 : (fun k : Fin 3 => (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) k.rev) =
      ![0, 2, 1] := by decide
  have h4 : (fun k : Fin 3 => (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) k.rev) =
      ![1, 0, 2] := by decide
  have h5 : (fun k : Fin 3 => Equiv.swap (0 : Fin 3) 2 k.rev) = ![0, 1, 2] := by decide
  have hl : Garside.Perm.invCount (Equiv.swap (0 : Fin 3) 1) = 1 ∧
      Garside.Perm.invCount (Equiv.swap (1 : Fin 3) 2) = 1 ∧
      Garside.Perm.invCount (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 2 ∧
      Garside.Perm.invCount (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) = 2 ∧
      Garside.Perm.invCount (Equiv.swap (0 : Fin 3) 2) = 3 := by decide
  have hv : ((v ^ 21 : Rˣ) : R) * (((v ^ 21)⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
  rw [show Nat.choose 3 2 * (2 * 3 + 1) = 21 by decide, ← Units.val_pow_eq_pow_val, smul_smul, hv,
    one_smul]
  simp only [h0, h1, h2, h3, h4, h5, hl, Garside.Perm.invCount_one, Units.val_pow_eq_pow_val]
  match_scalars <;> ring

/-- Sikora's tensor, with the basis numbered backwards. -/
theorem sikora (v : Rˣ) (n : ℕ) :
    vertexTensor v n = (((v ^ (n.choose 2 * (2 * n + 1)))⁻¹ : Rˣ) : R) •
      ∑ σ : Equiv.Perm (Fin n), (-((v ^ (2 * n) : Rˣ) : R)) ^ Garside.Perm.invCount σ •
        word fun k => (σ k).rev := by
  rw [eq_sum_word, ← Equiv.sum_comp
    ((Equiv.mulLeft Fin.revPerm).trans (Equiv.mulRight Fin.revPerm))]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h : Garside.Perm.invCount (Fin.revPerm * σ * Fin.revPerm) = Garside.Perm.invCount σ := by
    refine Finset.card_equiv ((Equiv.prodComm _ _).trans
      (Equiv.prodCongr Fin.revPerm Fin.revPerm)) fun p => ?_
    simp [Garside.Perm.mem_inversions]
  simp [h]

/-- The scale: the square of the coefficient of the word `0, …, n - 1`, times the constants of `n`
arcs at the wall, is the coefficient `(-q)^(n choose 2)` of the identity braid in the relation that
joins a sink and a source. -/
theorem scale (v : Rˣ) (n : ℕ) :
    (wordBasis R n n).repr (vertexTensor v n) id ^ 2 *
        ∏ k : Fin n, (Skein.FramedWeb.arcConstant n v k : R) =
      (-((v ^ (2 * n) : Rˣ) : R)) ^ n.choose 2 := by
  have h1 : (wordBasis R n n).repr (QAntisymmetric.wedge (v ^ (2 * n)) id) id = 1 :=
    (QAntisymmetric.repr_wedge_orderEmbedding _ (OrderIso.refl (Fin n)).toOrderEmbedding
      (OrderIso.refl (Fin n)).toOrderEmbedding).trans (if_pos rfl)
  have h2 : ∏ k : Fin n, Skein.FramedWeb.arcConstant n v k =
      v ^ (2 * n.choose 2) * (-(v ^ (2 * n))) ^ n.choose 2 := by
    have hsum : ∑ k : Fin n, (n - 1 - (k : ℕ)) = n.choose 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n, Finset.sum_range_reflect (fun i => i) n,
        Finset.sum_range_id, Nat.choose_two_right]
    simp only [Skein.FramedWeb.arcConstant]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, hsum,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.choose_two_right,
      Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one n), mul_comm n]
  rw [← Units.coe_prod, h2, vertexTensor_eq, map_smul, map_smul, Finsupp.smul_apply,
    Finsupp.smul_apply, h1]
  have h3 : ((v ^ (n.choose 2 * (2 * n + 1)))⁻¹ * (-(v ^ (2 * n))) ^ n.choose 2) ^ 2 *
      (v ^ (2 * n.choose 2) * (-(v ^ (2 * n))) ^ n.choose 2) = (-(v ^ (2 * n))) ^ n.choose 2 := by
    have h4 : ((-(v ^ (2 * n))) ^ n.choose 2) ^ 2 = v ^ (4 * n * n.choose 2) := by
      rw [← pow_mul, mul_comm (n.choose 2), pow_mul, neg_sq, ← pow_mul, ← pow_mul]
      congr 1
      ring
    have h5 : n.choose 2 * (2 * n + 1) * 2 = 4 * n * n.choose 2 + 2 * n.choose 2 := by ring
    rw [mul_pow, h4, inv_pow, ← pow_mul, h5, ← mul_assoc, mul_assoc (v ^ _)⁻¹, ← pow_add,
      inv_mul_cancel, one_mul]
  simpa using congrArg (Units.val : Rˣ → R) h3

end Published3.SLnVector.VertexTensorSanity

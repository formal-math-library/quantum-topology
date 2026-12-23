/-
Tests for the rescaled Schrader–Shapiro embeddings.
-/
import Canon.Lemmas.QuantumGroup.ClusterRealisation.EmbeddingValues
import Canon.Lemmas.QuantumGroup.ClusterRealisation.RescaledEmbedding
import Canon.Lemmas.QuantumGroup.ClusterRealisation.RelationsCheck
import Canon.QuantumGroup.ClusterRealisation.Embedding.Rescaled
import Canon.QuantumGroup.ClusterRealisation.Embedding.Sanity
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basis

/-!
# Tests: rescaled Schrader–Shapiro embeddings

The embedding of p.13 is the rescaling by `√(-1)` and the map with signs, through which the quasi
R-matrix is formed, that by `1`.  One exists for every unit where `v` is no root of unity, the
values determine it, and at `q = 1`, `n = 2` there is none.  The four formulas of p.13 hold with
ordered products for every `n`, and for `n = 1` and `n = 2` all images are written out in the
numbering of the figures, the vertices being given by coordinates.
-/

namespace QuantumGroup.ClusterRealisation.RescaledSanity

open Cluster Skein

variable {k : Type*} [Field k] (v : kˣ) {n : ℕ}

/-- Two maps on `D_q(𝔟)` that agree on the generators are equal. -/
theorem hom_ext {A : Type*} [Ring A] [Algebra k A] {f g : BorelDouble k (v ^ 2) n →ₐ[k] A}
    (h : ∀ x, f (BorelDouble.mk k (v ^ 2) n (FreeAlgebra.ι k x)) =
      g (BorelDouble.mk k (v ^ 2) n (FreeAlgebra.ι k x))) : f = g :=
  RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext h))

/-- A square root of `-1` as a unit. -/
def sqrtUnit (I : {I : k // I * I = -1}) : kˣ :=
  ⟨I, -I, by rw [mul_neg, I.2, neg_neg], by rw [neg_mul, I.2, neg_neg]⟩

/-- The embedding of p.13 is the rescaling by `√(-1)`. -/
theorem isRescaledEmbedding_embedding (I : {I : k // I * I = -1})
    (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) :
    IsRescaledEmbedding v (sqrtUnit I) (embedding (n := n) v I).1 := by
  refine ⟨embedding_injective_of_generic v I hv, fun i => ?_⟩
  obtain ⟨hE, -, hK⟩ := embedding_values v I i
  refine ⟨hE, ?_, hK⟩
  rw [(embedding_values v I i.rev).2.1, imageF, Fin.rev_rev]
  exact congrArg (fun a => a • pathImage v true i) (neg_neg (I : k)).symm

/-- The map with the signs `1` and `-1`, through which `R̄` is formed, is the rescaling by `1`. -/
theorem isRescaledEmbedding_signedHom [NeZero n] (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) :
    IsRescaledEmbedding v 1 (signedHom (n := n) v) :=
  isRescaledEmbedding_one_of_values hv _ fun i =>
    ⟨(signedHom_values v i).1.trans (one_smul k _),
      (signedHom_values v i).2.1.trans (neg_one_smul k _), (signedHom_values v i).2.2⟩

/-- Where `v` is no root of unity every unit has such an embedding. -/
theorem exists_isRescaledEmbedding [NeZero n] (c : kˣ) (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) :
    ∃ ι, IsRescaledEmbedding (n := n) v c ι := by
  let g : BorelDouble.Gen n → DiscTorus k v n := fun x => match x with
    | .E i => (c : k) • pathImage v false i
    | .F i => (-((c⁻¹ : kˣ) : k)) • pathImage v true i.rev
    | .K i => imageK v i
    | .Kinv i => QuantumTorus.e v _ (-exponentK i)
    | .K' i => imageK' v i
    | .K'inv i => QuantumTorus.e v _ (-exponentK' i)
  have hc : (c : k) * -((c⁻¹ : kˣ) : k) = -1 := by simp
  have hrel := lift_rel_of_values v hc g (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  let ι := RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k g, hrel⟩
  have h : ∀ x, ι (BorelDouble.mk k (v ^ 2) n (FreeAlgebra.ι k x)) = g x := fun x =>
    (RingQuot.liftAlgHom_mkAlgHom_apply k _ hrel _).trans (FreeAlgebra.lift_ι_apply g _)
  have hq : ∀ j : ℕ, 0 < j → ((v ^ 2 : kˣ) : k) ^ j ≠ 1 := fun j hj => by
    rw [Units.val_pow_eq_pow_val, ← pow_mul]; exact hv _ (by omega)
  have hq2 : ((v ^ 2 : kˣ) : k) + ((v ^ 2 : kˣ) : k)⁻¹ ≠ 0 := fun e => hq 4 (by norm_num) (by
    have hne : ((v ^ 2 : kˣ) : k) ≠ 0 := Units.ne_zero _
    field_simp at e
    linear_combination (((v ^ 2 : kˣ) : k) ^ 2 - 1) * e)
  refine ⟨ι, injective_of_values (hasPathFormValues n) (hq 2 two_pos) hq2 c.ne_zero
    (neg_ne_zero.2 (Units.ne_zero _)) ι fun i => ⟨h (.E i), h (.F i), h (.K i), h (.K' i)⟩,
    fun i => ⟨h (.E i), (h (.F i.rev)).trans ?_, h (.K i), h (.K' i)⟩⟩
  show _ • pathImage v true i.rev.rev = _
  rw [Fin.rev_rev]

/-- The values determine the embedding. -/
theorem isRescaledEmbedding_unique (c : kˣ) {ι ι' : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n}
    (h : IsRescaledEmbedding v c ι) (h' : IsRescaledEmbedding v c ι') : ι = ι' := by
  have hinv : ∀ {a b d : BorelDouble k (v ^ 2) n}, b * a = 1 → a * d = 1 →
      ι a = ι' a → ι b = ι' d := by
    intro a b d h₁ h₂ h₃
    refine left_inv_eq_right_inv (a := ι a) ?_ ?_
    · rw [← map_mul, h₁, map_one]
    · rw [h₃, ← map_mul, h₂, map_one]
  have hrel : ∀ {a b : FreeAlgebra k (BorelDouble.Gen n)}, BorelDouble.Rel k (v ^ 2) n a b →
      BorelDouble.mk k (v ^ 2) n a = BorelDouble.mk k (v ^ 2) n b :=
    fun r => RingQuot.mkAlgHom_rel k r
  refine hom_ext v fun g => ?_
  cases g with
  | E i => exact (h.2 i).1.trans (h'.2 i).1.symm
  | F i =>
    have e := (h.2 i.rev).2.1.trans (h'.2 i.rev).2.1.symm
    rwa [Fin.rev_rev] at e
  | K i => exact (h.2 i).2.2.1.trans (h'.2 i).2.2.1.symm
  | K' i => exact (h.2 i).2.2.2.trans (h'.2 i).2.2.2.symm
  | Kinv i =>
    exact hinv (a := BorelDouble.K k _ n i)
      ((map_mul _ _ _).symm.trans ((hrel (BorelDouble.Rel.Kinv_K i)).trans (map_one _)))
      ((map_mul _ _ _).symm.trans ((hrel (BorelDouble.Rel.K_Kinv i)).trans (map_one _)))
      ((h.2 i).2.2.1.trans (h'.2 i).2.2.1.symm)
  | K'inv i =>
    exact hinv (a := BorelDouble.K' k _ n i)
      ((map_mul _ _ _).symm.trans ((hrel (BorelDouble.Rel.K'inv_K' i)).trans (map_one _)))
      ((map_mul _ _ _).symm.trans ((hrel (BorelDouble.Rel.K'_K'inv i)).trans (map_one _)))
      ((h.2 i).2.2.2.trans (h'.2 i).2.2.2.symm)

/-- The vertices `1`, `2`, `3`, `4` of the figure of `D_1`. -/
def oneVertex : Fin 4 → DiscVertex 1 :=
  ![⟨false, .of 0 1 1 (by decide), by decide⟩, ⟨false, .of 1 1 0 (by decide), by decide⟩,
    ⟨true, .of 0 1 1 (by decide), by decide⟩, ⟨true, .of 1 1 0 (by decide), by decide⟩]

/-- For `n = 1` `E` goes to `c` times the sum of the monomials of `X_1` and `X_1 X_2`, `F` to
`-c⁻¹` times that of those of `X_3` and `X_3 X_4`, and `K` to that of `X_1 X_2 X_3`. -/
theorem isRescaledEmbedding_one_figure (c : kˣ)
    {ι : BorelDouble k (v ^ 2) 1 →ₐ[k] DiscTorus k v 1} (h : IsRescaledEmbedding v c ι) :
    ι (BorelDouble.E k (v ^ 2) 1 0) =
        (c : k) • (DiscTorus.monomial v (Pi.single (oneVertex 0) 1) +
          DiscTorus.monomial v (Pi.single (oneVertex 0) 1 + Pi.single (oneVertex 1) 1)) ∧
      ι (BorelDouble.F k (v ^ 2) 1 0) =
        -((c : k)⁻¹ • (DiscTorus.monomial v (Pi.single (oneVertex 2) 1) +
          DiscTorus.monomial v (Pi.single (oneVertex 2) 1 + Pi.single (oneVertex 3) 1))) ∧
      ι (BorelDouble.K k (v ^ 2) 1 0) = DiscTorus.monomial v
        (Pi.single (oneVertex 0) 1 + Pi.single (oneVertex 1) 1 + Pi.single (oneVertex 2) 1) := by
  refine ⟨?_, ?_, (h.2 0).2.2.1.trans (congrArg (DiscTorus.monomial v) (by decide +kernel))⟩
  · rw [(h.2 0).1, pathImage, show Finset.Icc 1 (2 * ((0 : Fin 1) : ℕ) + 2) = {1, 2} by decide,
      Finset.sum_pair (by decide),
      show pathExponent false (0 : Fin 1) 1 = Pi.single (oneVertex 0) 1 by decide +kernel,
      show pathExponent false (0 : Fin 1) 2 =
        Pi.single (oneVertex 0) 1 + Pi.single (oneVertex 1) 1 by decide +kernel]
    rfl
  · rw [show (0 : Fin 1) = (0 : Fin 1).rev by decide, (h.2 0).2.1, pathImage,
      show Finset.Icc 1 (2 * ((0 : Fin 1) : ℕ) + 2) = {1, 2} by decide,
      Finset.sum_pair (by decide),
      show pathExponent true (0 : Fin 1) 1 = Pi.single (oneVertex 2) 1 by decide +kernel,
      show pathExponent true (0 : Fin 1) 2 =
        Pi.single (oneVertex 2) 1 + Pi.single (oneVertex 3) 1 by decide +kernel, neg_smul,
      Units.val_inv_eq_inv_val]
    rfl

/-- A map is the rescaling by one unit only. -/
theorem isRescaledEmbedding_parameter {c d : kˣ}
    {ι : BorelDouble k (v ^ 2) 1 →ₐ[k] DiscTorus k v 1} (h : IsRescaledEmbedding v c ι)
    (h' : IsRescaledEmbedding v d ι) : c = d := by
  have e := (isRescaledEmbedding_one_figure v c h).1.symm.trans
    (isRescaledEmbedding_one_figure v d h').1
  have e' := congrArg (fun x => (QuantumTorus.basis v (quiverForm (discMatrix 1))).repr x
    (Pi.single (oneVertex 0) 1)) e
  have hne : (Pi.single (oneVertex 0) 1 + Pi.single (oneVertex 1) 1 : DiscVertex 1 → ℤ) ≠
      Pi.single (oneVertex 0) 1 := by decide +kernel
  refine Units.ext ?_
  simpa [DiscTorus.monomial, ← QuantumTorus.basis_apply, hne] using e'

/-- The matrix units `e₁₂`, `e₂₃` on the two `E`s, `0` on the `F`s, `1` on every `K`, `K'`. -/
def matrixValue : BorelDouble.Gen 2 → Matrix (Fin 3) (Fin 3) ℂ
  | .E i => if i = 0 then Matrix.single 0 1 1 else Matrix.single 1 2 1
  | .F _ => 0
  | _ => 1

/-- At `q = 1` and `n = 2` there is none: the two `E`s do not commute, their images would. -/
theorem not_isRescaledEmbedding_one_two
    (ι : BorelDouble ℂ ((1 : ℂˣ) ^ 2) 2 →ₐ[ℂ] DiscTorus ℂ 1 2) :
    ¬ IsRescaledEmbedding 1 1 ι := by
  have hrel : ∀ ⦃a b⦄, BorelDouble.Rel ℂ ((1 : ℂˣ) ^ 2) 2 a b →
      FreeAlgebra.lift ℂ matrixValue a = FreeAlgebra.lift ℂ matrixValue b := by
    intro a b h
    cases h <;> simp only [map_mul, map_add, map_sub, map_smul, map_pow, map_one,
      FreeAlgebra.lift_ι_apply, matrixValue] <;>
      first
      | (simp; done)
      | (rename_i i j h; fin_cases i <;> fin_cases j <;>
          simp [CartanMatrix.A, sq] at h ⊢)
  let φ : BorelDouble ℂ ((1 : ℂˣ) ^ 2) 2 →ₐ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
    RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ matrixValue, hrel⟩
  have hφ : ∀ i, φ (BorelDouble.E ℂ _ 2 i) = matrixValue (.E i) := fun i =>
    (RingQuot.liftAlgHom_mkAlgHom_apply (S := ℂ) (FreeAlgebra.lift ℂ matrixValue) hrel _).trans
      (FreeAlgebra.lift_ι_apply _ _)
  intro hι
  have h : BorelDouble.E ℂ ((1 : ℂˣ) ^ 2) 2 0 * BorelDouble.E ℂ _ 2 1 =
      BorelDouble.E ℂ _ 2 1 * BorelDouble.E ℂ _ 2 0 := hι.1 (by
    rw [map_mul, map_mul, (hι.2 _).1, (hι.2 _).1, smul_mul_smul_comm, smul_mul_smul_comm]
    congr 1
    simp only [pathImage, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp [QuantumTorus.e_mul_e, add_comm])
  have := congrArg φ h
  rw [map_mul, map_mul, hφ, hφ] at this
  simp only [matrixValue] at this
  have h02 := congrFun (congrFun this 0) 2
  simp at h02

open FurtherTheory.ClusterRealisation (rescaledEmbedding)

/-- The constructed map has the four displayed values of p.13, with `c` and `-c⁻¹` in front. -/
theorem rescaledEmbedding_values (c : kˣ) (i : Fin n) :
    (rescaledEmbedding v c).1 (BorelDouble.E k (v ^ 2) n i) = (c : k) • pathImage v false i ∧
      (rescaledEmbedding v c).1 (BorelDouble.F k (v ^ 2) n i.rev) =
        (-((c⁻¹ : kˣ) : k)) • pathImage v true i ∧
      (rescaledEmbedding v c).1 (BorelDouble.K k (v ^ 2) n i) = imageK v i ∧
      (rescaledEmbedding v c).1 (BorelDouble.K' k (v ^ 2) n i) = imageK' v i := by
  have h : ∀ x, (rescaledEmbedding v c).1 (BorelDouble.mk k (v ^ 2) n (FreeAlgebra.ι k x)) =
      FurtherTheory.ClusterRealisation.rescaledGen v c x := fun x =>
    (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ x)
  refine ⟨h (.E i), (h (.F i.rev)).trans ?_, h (.K i), h (.K' i)⟩
  show _ • pathImage v true i.rev.rev = _
  rw [Fin.rev_rev]

/-- Where `q ^ 4 ≠ 1` it is injective and is the only map that is such an embedding. -/
theorem isRescaledEmbedding_iff (c : kˣ) (hv : ((v ^ 2 : kˣ) : k) ^ 4 ≠ 1)
    (ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n) :
    IsRescaledEmbedding v c ι ↔ ι = (rescaledEmbedding v c).1 := by
  have h : IsRescaledEmbedding v c (rescaledEmbedding (n := n) v c).1 :=
    ⟨(rescaledEmbedding v c).2 hv, rescaledEmbedding_values v c⟩
  exact ⟨fun h' => isRescaledEmbedding_unique v c h' h, fun e => e ▸ h⟩

/-- Two maps with the same values on the `E i`, `F i`, `K i`, `K' i` are equal. -/
theorem eq_of_values {ι ι' : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n}
    (hE : ∀ i, ι (BorelDouble.E k _ n i) = ι' (BorelDouble.E k _ n i))
    (hF : ∀ i, ι (BorelDouble.F k _ n i) = ι' (BorelDouble.F k _ n i))
    (hK : ∀ i, ι (BorelDouble.K k _ n i) = ι' (BorelDouble.K k _ n i))
    (hK' : ∀ i, ι (BorelDouble.K' k _ n i) = ι' (BorelDouble.K' k _ n i)) : ι = ι' := by
  have hinv : ∀ {a b d : BorelDouble k (v ^ 2) n}, b * a = 1 → a * d = 1 →
      ι a = ι' a → ι b = ι' d := by
    intro a b d h₁ h₂ h₃
    refine left_inv_eq_right_inv (a := ι a) ?_ ?_
    · rw [← map_mul, h₁, map_one]
    · rw [h₃, ← map_mul, h₂, map_one]
  have hrel : ∀ {a b : FreeAlgebra k (BorelDouble.Gen n)}, BorelDouble.Rel k (v ^ 2) n a b →
      BorelDouble.mk k (v ^ 2) n a = BorelDouble.mk k (v ^ 2) n b :=
    fun r => RingQuot.mkAlgHom_rel k r
  refine hom_ext v fun g => ?_
  cases g with
  | E i => exact hE i
  | F i => exact hF i
  | K i => exact hK i
  | K' i => exact hK' i
  | Kinv i =>
    exact hinv (a := BorelDouble.K k _ n i)
      ((map_mul _ _ _).symm.trans ((hrel (BorelDouble.Rel.Kinv_K i)).trans (map_one _)))
      ((map_mul _ _ _).symm.trans ((hrel (BorelDouble.Rel.K_Kinv i)).trans (map_one _))) (hK i)
  | K'inv i =>
    exact hinv (a := BorelDouble.K' k _ n i)
      ((map_mul _ _ _).symm.trans ((hrel (BorelDouble.Rel.K'inv_K' i)).trans (map_one _)))
      ((map_mul _ _ _).symm.trans ((hrel (BorelDouble.Rel.K'_K'inv i)).trans (map_one _))) (hK' i)

/-- The factor `√(-1)` gives back the map of p.13. -/
theorem rescaledEmbedding_sqrt (I : {I : k // I * I = -1}) :
    (rescaledEmbedding (n := n) v (sqrtUnit I)).1 = (embedding v I).1 := by
  refine eq_of_values v (fun i => ?_) (fun i => ?_) (fun i => ?_) fun i => ?_
  · rw [(rescaledEmbedding_values v _ i).1, (embedding_values v I i).1, imageE]
    rfl
  · have e := (rescaledEmbedding_values v (sqrtUnit I) i.rev).2.1
    rw [Fin.rev_rev] at e
    rw [e, (embedding_values v I i).2.1, imageF]
    exact congrArg (· • pathImage v true i.rev) (neg_neg (I : k))
  · rw [(rescaledEmbedding_values v _ i).2.2.1, (embedding_values v I i).2.2.1]
  · rw [(rescaledEmbedding_values v _ i).2.2.2, (embedding_values v I i).2.2.2]

/-- The factor `1` gives the map with signs, through which the quasi R-matrix is formed. -/
theorem rescaledEmbedding_one : (rescaledEmbedding (n := n) v 1).1 = signedHom v := by
  refine eq_of_values v (fun i => ?_) (fun i => ?_) (fun i => ?_) fun i => ?_
  · rw [(rescaledEmbedding_values v _ i).1, (signedHom_values v i).1]
    rfl
  · have e := (rescaledEmbedding_values v 1 i.rev).2.1
    rw [Fin.rev_rev] at e
    rw [e, (signedHom_values v i).2.1, inv_one]
    rfl
  · rw [(rescaledEmbedding_values v _ i).2.2.1, (signedHom_values v i).2.2.1]
  · rw [(rescaledEmbedding_values v _ i).2.2.2, (signedHom_values v i).2.2.2]

/-- Changing `c` to `a c` multiplies the images of the `E i` by `a` and of the `F i` by `a⁻¹` and
fixes those of the `K i`, `K' i`. -/
theorem rescaledEmbedding_mul (a c : kˣ) (i : Fin n) :
    (rescaledEmbedding v (a * c)).1 (BorelDouble.E k (v ^ 2) n i) =
        (a : k) • (rescaledEmbedding v c).1 (BorelDouble.E k (v ^ 2) n i) ∧
      (rescaledEmbedding v (a * c)).1 (BorelDouble.F k (v ^ 2) n i.rev) =
        ((a⁻¹ : kˣ) : k) • (rescaledEmbedding v c).1 (BorelDouble.F k (v ^ 2) n i.rev) ∧
      (rescaledEmbedding v (a * c)).1 (BorelDouble.K k (v ^ 2) n i) =
        (rescaledEmbedding v c).1 (BorelDouble.K k (v ^ 2) n i) := by
  obtain ⟨e₁, e₂, e₃, -⟩ := rescaledEmbedding_values v (a * c) i
  obtain ⟨f₁, f₂, f₃, -⟩ := rescaledEmbedding_values v c i
  refine ⟨?_, ?_, e₃.trans f₃.symm⟩
  · rw [e₁, f₁, smul_smul, Units.val_mul]
  · rw [e₂, f₂, smul_smul, mul_neg, ← Units.val_mul, ← mul_inv]

/-- For `n = 1` the values are the ordered products of p.13 in the numbering of the figure:
`E ↦ c (X₁ + q X₁ X₂)`, `F ↦ -c⁻¹ (X₃ + q X₃ X₄)`, `K ↦ q² X₁ X₂ X₃`, `K' ↦ q² X₃ X₄ X₁`. -/
theorem rescaledEmbedding_one_ordered (c : kˣ) :
    let X := fun a => DiscTorus.monomial v (Pi.single (oneVertex a) 1)
    let q := ((v ^ 2 : kˣ) : k)
    (rescaledEmbedding v c).1 (BorelDouble.E k (v ^ 2) 1 0) = (c : k) • (X 0 + q • (X 0 * X 1)) ∧
      (rescaledEmbedding v c).1 (BorelDouble.F k (v ^ 2) 1 0) =
        -((c : k)⁻¹ • (X 2 + q • (X 2 * X 3))) ∧
      (rescaledEmbedding v c).1 (BorelDouble.K k (v ^ 2) 1 0) = q ^ 2 • (X 0 * X 1 * X 2) ∧
      (rescaledEmbedding v c).1 (BorelDouble.K' k (v ^ 2) 1 0) = q ^ 2 • (X 2 * X 3 * X 0) := by
  intro X q
  let s := fun a => (Pi.single (oneVertex a) 1 : DiscVertex 1 → ℤ)
  have hq : q = ((v ^ (2 : ℤ) : kˣ) : k) := rfl
  have mul : ∀ a b m, quiverForm (discMatrix 1) a b = m →
      DiscTorus.monomial v a * DiscTorus.monomial v b =
        ((v ^ m : kˣ) : k) • DiscTorus.monomial v (a + b) := by
    rintro a b m rfl
    exact QuantumTorus.e_mul_e a b
  have two : ∀ a b, quiverForm (discMatrix 1) (s a) (s b) = -2 →
      q • (X a * X b) = DiscTorus.monomial v (s a + s b) := by
    intro a b h
    rw [mul _ _ _ h, smul_smul, hq, ← Units.val_mul, ← zpow_add]
    simp [s]
  have three : ∀ a b d, quiverForm (discMatrix 1) (s a) (s b) = -2 →
      quiverForm (discMatrix 1) (s a + s b) (s d) = -2 →
      q ^ 2 • (X a * X b * X d) = DiscTorus.monomial v (s a + s b + s d) := by
    intro a b d h h'
    rw [sq, mul_smul, ← smul_mul_assoc, two a b h, mul _ _ _ h', smul_smul, hq, ← Units.val_mul,
      ← zpow_add]
    simp
  obtain ⟨hE, hF, hK, hK'⟩ := rescaledEmbedding_values (n := 1) v c 0
  refine ⟨hE.trans ?_, hF.trans ?_, hK.trans ?_, hK'.trans ?_⟩
  · rw [two 0 1 (by decide +kernel), pathImage,
      show Finset.Icc 1 (2 * ((0 : Fin 1) : ℕ) + 2) = {1, 2} by decide,
      Finset.sum_pair (by decide),
      show pathExponent false (0 : Fin 1) 1 = s 0 by decide +kernel,
      show pathExponent false (0 : Fin 1) 2 = s 0 + s 1 by decide +kernel]
    rfl
  · rw [two 2 3 (by decide +kernel), pathImage,
      show Finset.Icc 1 (2 * ((0 : Fin 1) : ℕ) + 2) = {1, 2} by decide,
      Finset.sum_pair (by decide),
      show pathExponent true (0 : Fin 1) 1 = s 2 by decide +kernel,
      show pathExponent true (0 : Fin 1) 2 = s 2 + s 3 by decide +kernel, neg_smul,
      Units.val_inv_eq_inv_val]
    rfl
  · rw [three 0 1 2 (by decide +kernel) (by decide +kernel)]
    exact congrArg (DiscTorus.monomial v) (by decide +kernel)
  · rw [three 2 3 0 (by decide +kernel) (by decide +kernel)]
    exact congrArg (DiscTorus.monomial v) (by decide +kernel)

/-- The vertices `1`, …, `10` of the figure of `D_2`, by the triangle and the coordinates of the
point: `false` is the left triangle, and the three coordinates add up to `3`. -/
def twoVertex : Fin 10 → DiscVertex 2 :=
  ![⟨false, .of 0 2 1 (by decide), by decide⟩, ⟨false, .of 1 2 0 (by decide), by decide⟩,
    ⟨true, .of 0 1 2 (by decide), by decide⟩, ⟨false, .of 0 1 2 (by decide), by decide⟩,
    ⟨false, .of 1 1 1 (by decide), by decide⟩, ⟨false, .of 2 1 0 (by decide), by decide⟩,
    ⟨true, .of 1 1 1 (by decide), by decide⟩, ⟨true, .of 0 2 1 (by decide), by decide⟩,
    ⟨true, .of 1 2 0 (by decide), by decide⟩, ⟨true, .of 2 1 0 (by decide), by decide⟩]

/-- The arrows of the figure of `D_2` of weight `1`; the dashed arrows `1 → 4` and `8 → 3` have
weight one half. -/
def twoArrows : List (Fin 10 × Fin 10) :=
  [(4, 5), (5, 6), (6, 9), (9, 4), (0, 1), (1, 2), (2, 6), (6, 7), (7, 8), (8, 3), (3, 4), (4, 0),
    (4, 8), (8, 6), (6, 1), (1, 4)]

/-- The ten vertices are all those of the `D_2`-quiver, and its variables commute as the figure
says: `X a X b = q⁻² X b X a` along an arrow `a → b`, and `q⁻¹` along a dashed one. -/
theorem twoVertex_figure :
    Function.Bijective twoVertex ∧ ∀ a b,
      quiverForm (discMatrix 2) (Pi.single (twoVertex a) 1) (Pi.single (twoVertex b) 1) =
        (if (b, a) ∈ twoArrows then 2 else if (b, a) ∈ [(0, 3), (7, 2)] then 1 else 0) -
          if (a, b) ∈ twoArrows then 2 else if (a, b) ∈ [(0, 3), (7, 2)] then 1 else 0 := by
  refine ⟨(Fintype.bijective_iff_injective_and_card _).2
    ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

/-- The sums along the four paths of the figure of `D_2`, nested as in the example of p.14. -/
theorem pathImage_two_nested :
    let X := fun a => DiscTorus.monomial v (Pi.single (twoVertex a) 1)
    let q := ((v ^ 2 : kˣ) : k)
    pathImage v false (0 : Fin 2) = X 0 * (1 + q • X 1) ∧
      pathImage v false (1 : Fin 2) = X 3 * (1 + q • (X 4 * (1 + q • (X 5 * (1 + q • X 6))))) ∧
      pathImage v true (1 : Fin 2) = X 2 * (1 + q • (X 6 * (1 + q • (X 9 * (1 + q • X 4))))) ∧
      pathImage v true (0 : Fin 2) = X 7 * (1 + q • X 8) := by
  intro X q
  let s := fun a => (Pi.single (twoVertex a) 1 : DiscVertex 2 → ℤ)
  have two : ∀ (t : Bool) (a b : Fin 10), pathExponent t (0 : Fin 2) 1 = s a →
      pathExponent t (0 : Fin 2) 2 = s a + s b → quiverForm (discMatrix 2) (s a) (s b) = -2 →
      pathImage v t (0 : Fin 2) = X a * (1 + q • X b) := by
    intro t a b h₁ h₂ h
    rw [pathImage, show Finset.Icc 1 (2 * ((0 : Fin 2) : ℕ) + 2) = {1, 2} by decide,
      Finset.sum_pair (by decide), h₁, h₂]
    exact (EmbeddingSanity.nested_two v _ _ h).symm
  have four : ∀ (t : Bool) (a b d e : Fin 10), pathExponent t (1 : Fin 2) 1 = s a →
      pathExponent t (1 : Fin 2) 2 = s a + s b → pathExponent t (1 : Fin 2) 3 = s a + s b + s d →
      pathExponent t (1 : Fin 2) 4 = s a + s b + s d + s e →
      quiverForm (discMatrix 2) (s a) (s b) = -2 →
      quiverForm (discMatrix 2) (s a + s b) (s d) = -2 →
      quiverForm (discMatrix 2) (s a + s b + s d) (s e) = -2 →
      pathImage v t (1 : Fin 2) =
        X a * (1 + q • (X b * (1 + q • (X d * (1 + q • X e))))) := by
    intro t a b d e h₁ h₂ h₃ h₄ w₁ w₂ w₃
    rw [pathImage, show Finset.Icc 1 (2 * ((1 : Fin 2) : ℕ) + 2) = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      h₁, h₂, h₃, h₄, ← add_assoc, ← add_assoc]
    exact (EmbeddingSanity.nested_four v _ _ _ _ w₁ w₂ w₃).symm
  exact ⟨two false 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    four false 3 4 5 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    four true 2 6 9 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    two true 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- For `n = 2` the images of `E₁`, `E₂`, `F₁`, `F₂` in the numbering of the figure, with `c` and
`-c⁻¹` in the place of `√(-1)`. -/
theorem rescaledEmbedding_two (c : kˣ) :
    let X := fun a => DiscTorus.monomial v (Pi.single (twoVertex a) 1)
    let q := ((v ^ 2 : kˣ) : k)
    let c' := -((c⁻¹ : kˣ) : k)
    (rescaledEmbedding v c).1 (BorelDouble.E k (v ^ 2) 2 0) = (c : k) • (X 0 * (1 + q • X 1)) ∧
      (rescaledEmbedding v c).1 (BorelDouble.E k (v ^ 2) 2 1) =
        (c : k) • (X 3 * (1 + q • (X 4 * (1 + q • (X 5 * (1 + q • X 6)))))) ∧
      (rescaledEmbedding v c).1 (BorelDouble.F k (v ^ 2) 2 0) =
        c' • (X 2 * (1 + q • (X 6 * (1 + q • (X 9 * (1 + q • X 4)))))) ∧
      (rescaledEmbedding v c).1 (BorelDouble.F k (v ^ 2) 2 1) = c' • (X 7 * (1 + q • X 8)) := by
  intro X q c'
  obtain ⟨h₁, h₂, h₃, h₄⟩ := pathImage_two_nested v
  exact ⟨(rescaledEmbedding_values v c 0).1.trans (congrArg ((c : k) • ·) h₁),
    (rescaledEmbedding_values v c 1).1.trans (congrArg ((c : k) • ·) h₂),
    (rescaledEmbedding_values v c (1 : Fin 2)).2.1.trans (congrArg (c' • ·) h₃),
    (rescaledEmbedding_values v c (0 : Fin 2)).2.1.trans (congrArg (c' • ·) h₄)⟩

/-- For `n = 2` the images of `K₁`, `K₂`, `K'₁`, `K'₂` in the numbering of the figure. -/
theorem rescaledEmbedding_K_two (c : kˣ) :
    let X := fun a => DiscTorus.monomial v (Pi.single (twoVertex a) 1)
    let q := ((v ^ 2 : kˣ) : k)
    (rescaledEmbedding v c).1 (BorelDouble.K k (v ^ 2) 2 0) = q ^ 2 • (X 0 * X 1 * X 2) ∧
      (rescaledEmbedding v c).1 (BorelDouble.K k (v ^ 2) 2 1) =
        q ^ 4 • (X 3 * X 4 * X 5 * X 6 * X 7) ∧
      (rescaledEmbedding v c).1 (BorelDouble.K' k (v ^ 2) 2 0) =
        q ^ 4 • (X 2 * X 6 * X 9 * X 4 * X 0) ∧
      (rescaledEmbedding v c).1 (BorelDouble.K' k (v ^ 2) 2 1) = q ^ 2 • (X 7 * X 8 * X 3) := by
  intro X q
  have h : ∀ (s : Bool) (i : Fin 2) (l : List (Fin 10)),
      List.ofFn (pathVertex s i) = l.map twoVertex →
      DiscTorus.monomial v (pathExponent s i (2 * (i : ℕ) + 3)) =
        q ^ (2 * (i : ℕ) + 2) • (l.map X).prod := by
    intro s i l h
    rw [← EmbeddingSanity.ordered_product v s i _ (Nat.lt_succ_self _)]
    congr 2
    exact (List.ofFn_comp' (pathVertex s i) (EmbeddingSanity.var v)).trans
      ((congrArg (List.map _) h).trans List.map_map)
  refine ⟨(rescaledEmbedding_values v c 0).2.2.1.trans ((h false 0 [0, 1, 2]
      (by decide +kernel)).trans ?_),
    (rescaledEmbedding_values v c 1).2.2.1.trans ((h false 1 [3, 4, 5, 6, 7]
      (by decide +kernel)).trans ?_),
    (rescaledEmbedding_values v c 0).2.2.2.trans ((h true 1 [2, 6, 9, 4, 0]
      (by decide +kernel)).trans ?_),
    (rescaledEmbedding_values v c 1).2.2.2.trans ((h true 0 [7, 8, 3]
      (by decide +kernel)).trans ?_)⟩ <;>
  simp [mul_assoc]

/-- We read two of these in the example of p.14 as likely misprints: the products of `X₃, …, X₇` for `K₂` and of `X₇`, `X₄`,
`X₁₀`, `X₅`, `X₁` for `K'₁` have different commutation factors with the two terms `X₁` and `X₁ X₂` of
`E₁`, so they satisfy no relation `K E₁ = q^a E₁ K`. -/
theorem figure_misprints :
    let s := fun l : List (Fin 10) =>
      (l.map fun a => (Pi.single (twoVertex a) 1 : DiscVertex 2 → ℤ)).sum
    ∀ l ∈ [[2, 3, 4, 5, 6], [6, 3, 9, 4, 0]], quiverForm (discMatrix 2) (s l) (s [0]) ≠
      quiverForm (discMatrix 2) (s l) (s [0, 1]) := by
  decide +kernel

/-- The four formulas of the theorem of p.13 for every `n`, with ordered products of the variables
of the `V`- and `Λ`-paths, and `c`, `-c⁻¹` in the place of `√(-1)`. -/
theorem rescaledEmbedding_ordered (c : kˣ) (i : Fin n) :
    let X := fun s l => DiscTorus.monomial v (Pi.single (pathVertex s i l) 1)
    let q := ((v ^ 2 : kˣ) : k)
    let S := fun s => ∑ j : Fin (2 * (i : ℕ) + 2), q ^ (j : ℕ) •
      (List.ofFn fun l : Fin (j + 1) => X s ⟨l, l.2.trans_le (j.2.trans (by omega))⟩).prod
    (rescaledEmbedding v c).1 (BorelDouble.E k (v ^ 2) n i) = (c : k) • S false ∧
      (rescaledEmbedding v c).1 (BorelDouble.K k (v ^ 2) n i) =
        q ^ (2 * (i : ℕ) + 2) • (List.ofFn (X false)).prod ∧
      (rescaledEmbedding v c).1 (BorelDouble.F k (v ^ 2) n i.rev) =
        (-((c⁻¹ : kˣ) : k)) • S true ∧
      (rescaledEmbedding v c).1 (BorelDouble.K' k (v ^ 2) n i.rev) =
        q ^ (2 * (i : ℕ) + 2) • (List.ofFn (X true)).prod := by
  intro X q S
  obtain ⟨hE, hF, hK, -⟩ := rescaledEmbedding_values v c i
  refine ⟨hE.trans (congrArg ((c : k) • ·) (EmbeddingSanity.pathImage_ordered v false i)),
    hK.trans (EmbeddingSanity.ordered_product v false i _ (Nat.lt_succ_self _)).symm,
    hF.trans (congrArg (_ • ·) (EmbeddingSanity.pathImage_ordered v true i)),
    (rescaledEmbedding_values v c i.rev).2.2.2.trans ?_⟩
  rw [imageK', exponentK', Fin.rev_rev]
  exact (EmbeddingSanity.ordered_product v true i _ (Nat.lt_succ_self _)).symm

/-- Distinct units give distinct maps. -/
theorem rescaledEmbedding_parameter {c d : kˣ}
    (h : (rescaledEmbedding (n := 1) v c).1 = (rescaledEmbedding (n := 1) v d).1) : c = d := by
  have e := (rescaledEmbedding_values (n := 1) v c 0).1.symm.trans
    ((DFunLike.congr_fun h _).trans (rescaledEmbedding_values (n := 1) v d 0).1)
  rw [pathImage, show Finset.Icc 1 (2 * ((0 : Fin 1) : ℕ) + 2) = {1, 2} by decide,
    Finset.sum_pair (by decide)] at e
  have hne : pathExponent false (0 : Fin 1) 2 ≠ pathExponent false (0 : Fin 1) 1 := by
    decide +kernel
  have e' := congrArg (fun x => (QuantumTorus.basis v (quiverForm (discMatrix 1))).repr x
    (pathExponent false (0 : Fin 1) 1)) e
  exact Units.ext (by simpa [← QuantumTorus.basis_apply, hne] using e')

/-- The products `K i K' i` go to central monomials. -/
theorem rescaledEmbedding_central (c : kˣ) (i : Fin n) :
    (rescaledEmbedding v c).1 (BorelDouble.K k (v ^ 2) n i * BorelDouble.K' k (v ^ 2) n i) ∈
      Subalgebra.center k (DiscTorus k v n) := by
  rw [map_mul, (rescaledEmbedding_values v c i).2.2.1, (rescaledEmbedding_values v c i).2.2.2]
  exact (imageK_mul_imageK' v i).2

/-- `ℚ` has no `√(-1)`, and with `v = 2` the rescaling by `1` embeds `D_q(𝔟)` in `D_n` there. -/
theorem rescaledEmbedding_rat :
    (¬ ∃ I : ℚ, I * I = -1) ∧
      Function.Injective (rescaledEmbedding (n := n) (Units.mk0 (2 : ℚ) two_ne_zero) 1).1 := by
  refine ⟨fun ⟨I, hI⟩ => by nlinarith [mul_self_nonneg I], (rescaledEmbedding _ 1).2 ?_⟩
  rw [Units.val_pow_eq_pow_val, Units.val_mk0]
  norm_num

/-- The source's formal `q`, with rational coefficients: over `ℚ(v)` the rescaling by `1` is an
embedding. -/
theorem rescaledEmbedding_formal (v : (RatFunc ℚ)ˣ) (hv : (v : RatFunc ℚ) = RatFunc.X) :
    Function.Injective (rescaledEmbedding (n := n) v 1).1 := by
  obtain ⟨h₁, h₂⟩ := ratFunc_X_fourth_ne hv
  refine (rescaledEmbedding v 1).2 fun h => ?_
  rcases mul_eq_zero.1 (show (((v ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2 - 1) *
      (((v ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2 + 1) = 0 by linear_combination h) with e | e
  · exact h₁ (sub_eq_zero.1 e)
  · exact h₂ (eq_neg_of_add_eq_zero_left e)

/-- At `q = 1`, `n = 2` it is not injective. -/
theorem rescaledEmbedding_not_injective_one_two :
    ¬ Function.Injective (rescaledEmbedding (k := ℂ) (n := 2) 1 1).1 :=
  fun h => not_isRescaledEmbedding_one_two _ ⟨h, rescaledEmbedding_values 1 1⟩

end QuantumGroup.ClusterRealisation.RescaledSanity

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.

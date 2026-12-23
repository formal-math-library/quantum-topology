/-
Tests for the tensor square of an embedding and the image of the universal R-matrix.
-/
import Canon.Lemmas.FurtherTheory.ClusterRealisation.CartanConjugation
import Canon.Lemmas.QuantumGroup.ClusterRealisation.CartanExtensionInjective
import Canon.Lemmas.QuantumGroup.ClusterRealisation.CoproductImage
import Canon.Lemmas.QuantumGroup.ClusterRealisation.EmbeddingAssembly
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistArgs
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistMonomial
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistRMatrix
import Canon.Lemmas.QuantumGroup.ClusterRealisation.QuasiRProduct
import Canon.Lemmas.QuantumGroup.ClusterRealisation.RelationsCheck
import Mathlib.RingTheory.Flat.Basic
import Canon.QuantumGroup.ClusterRealisation.HalfTwist.Inclusion
import Canon.QuantumGroup.ClusterRealisation.PathTerm.Sanity
import Canon.QuantumGroup.ClusterRealisation.RMatrix.Sanity
import Canon.QuantumGroup.ClusterRealisation.UniversalRMatrix
import Canon.StatementNotions.ClusterRealisation.UniversalRMatrix

/-!
# Tests: the image of the universal R-matrix

The tensor square of a map puts the left factor first; the extension contains the completion and
has the universal property of its presentation.  Over `D_n ⊗ D_n` the Cartan factor becomes the
function `q ^ (∑ c i j H i ⊗ H' j)` of the logarithms, in exactly one way.  For `n = 1` it carries
`X_A ⊗ 1` to `X_A ⊗ K'`, so it is not `1`; for every `n` it has the values of p.23 with their powers
of `q`, with the flip it is the monomial part of the half twist, also as a conjugation in the
extension, where it moves `E i ⊗ 1` to `E i ⊗ K' i`; conjugation by the R-matrix in the extension is
the half twist on `Z_n`; it lies outside the completion; the tensor square of `D_q(𝔟)` embeds in its
extension, the quasi R-matrix is for `n = 1` the product of four dilogarithms and for `n = 2` that
of the three roots and the sixteen factors of the example of p.27, and the quantum dilogarithms
stand left of the Cartan factor, in the order of p.21.
-/

namespace QuantumGroup.ClusterRealisation.UniversalRMatrixSanity

open Cluster Matrix Skein HahnSeries TensorProduct RMatrixSanity
open FurtherTheory.ClusterRealisation (cartanFactor_eq_adjoinedUnit cartanFactor_mul_ofCompletion
  cartanFunction_mul_of existsUnique_realisation firstFactor_imageK of_injective_and_ofFun_injective
  secondFactor_imageK')
open StatementNotions.ClusterRealisation (LogExtension cartanR sum_inverseCartan)

variable {k : Type*} [Field k] (v : kˣ) {n : ℕ}

/-- `ι ⊗ ι` sends `x ⊗ y` to `(ι x ⊗ 1) (1 ⊗ ι y)`. -/
theorem tensorEmbedding_tmul {A : Type*} [Ring A] [Algebra k A]
    (ι : A →ₐ[k] DiscTorus k v n) (x y : A) :
    tensorEmbedding v ι (x ⊗ₜ y) = firstFactor v (ι x) * secondFactor v (ι y) :=
  Algebra.TensorProduct.lift_tmul _ _ _ x y

/-- The square of the identity sends a pair of monomials to the monomial of the pair. -/
theorem tensorEmbedding_monomial (a b : DiscVertex n → ℤ) :
    tensorEmbedding v (AlgHom.id k (DiscTorus k v n))
      (QuantumTorus.e v _ a ⊗ₜ QuantumTorus.e v _ b) = mono v a b :=
  (tensorEmbedding_tmul v _ _ _).trans (firstFactor_mul_secondFactor v a b).1

/-- The square of the embedding of `D_q(𝔟)` composed with the coproduct, on the generators: `K i`
goes to the monomial of the `VV`-path of `i`, the two `V`-paths one after the other, `K' i` to
that of the two `Λ`-paths, and `E i` to the sum of the monomials of the proper pieces of the
`VV`-path. -/
theorem tensorEmbedding_comul (I : {I : k // I * I = -1})
    (ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n)
    (hι : ∀ i, ι (BorelDouble.E k _ n i) = imageE v I i ∧ ι (BorelDouble.F k _ n i) = imageF v I i ∧
      ι (BorelDouble.K k _ n i) = imageK v i ∧ ι (BorelDouble.K' k _ n i) = imageK' v i)
    (i : Fin n) :
    tensorEmbedding v ι (BorelDouble.comul k _ n (BorelDouble.K k _ n i)) =
        mono v (exponentK i) (exponentK i) ∧
      tensorEmbedding v ι (BorelDouble.comul k _ n (BorelDouble.K' k _ n i)) =
        mono v (exponentK' i) (exponentK' i) ∧
      tensorEmbedding v ι (BorelDouble.comul k _ n (BorelDouble.E k _ n i)) =
        (I : k) • (∑ j ∈ Finset.Icc 1 (2 * (i : ℕ) + 2), mono v (pathExponent false i j) 0 +
          ∑ j ∈ Finset.Icc 1 (2 * (i : ℕ) + 2),
            mono v (exponentK i) (pathExponent false i j)) := by
  have hmk : ∀ a, BorelDouble.comul k (v ^ 2) n (BorelDouble.mk k (v ^ 2) n a) =
      FreeAlgebra.lift k (BorelDouble.comulGen k (v ^ 2) n) a :=
    fun a => RingQuot.liftAlgHom_mkAlgHom_apply k _ _ a
  have hc : ∀ x, BorelDouble.comul k (v ^ 2) n (BorelDouble.mk k (v ^ 2) n (FreeAlgebra.ι k x)) =
      BorelDouble.comulGen k (v ^ 2) n x := fun x => by rw [hmk, FreeAlgebra.lift_ι_apply]
  have h1 : ∀ a, firstFactor v (QuantumTorus.e v _ a) = mono v a (0 : DiscVertex n → ℤ) :=
    fun a => by simpa [QuantumTorus.e_zero] using (firstFactor_mul_secondFactor v a 0).1
  refine ⟨?_, ?_, ?_⟩
  · rw [show BorelDouble.comul k _ n (BorelDouble.K k _ n i) = _ from hc (.K i)]
    simp only [BorelDouble.comulGen, tensorEmbedding_tmul, (hι i).2.2.1, imageK]
    exact (firstFactor_mul_secondFactor v _ _).1
  · rw [show BorelDouble.comul k _ n (BorelDouble.K' k _ n i) = _ from hc (.K' i)]
    simp only [BorelDouble.comulGen, tensorEmbedding_tmul, (hι i).2.2.2, imageK']
    exact (firstFactor_mul_secondFactor v _ _).1
  · rw [show BorelDouble.comul k _ n (BorelDouble.E k _ n i) = _ from hc (.E i)]
    simp only [BorelDouble.comulGen, map_add, tensorEmbedding_tmul, map_one, mul_one, (hι i).1,
      (hι i).2.2.1, imageE, pathImage, imageK, map_smul, map_sum, mul_smul_comm, Finset.mul_sum,
      h1, ← smul_add]
    congr 2
    exact Finset.sum_congr rfl fun j _ => by rw [← h1, (firstFactor_mul_secondFactor v _ _).1]

/-- The square of the embedding composed with the coproduct lands in `Z_n`. -/
theorem tensorEmbedding_comul_mem_inclusion [NeZero n] (I : {I : k // I * I = -1})
    (x : BorelDouble k (v ^ 2) n) :
    tensorEmbedding v (embedding v I).1 (BorelDouble.comul k _ n x) ∈ (inclusion v n).range :=
  tensorEmbedding_comul_mem v _ (embedding_values v I) x

/-- The square of an injective map is injective. -/
theorem tensorEmbedding_injective {A : Type*} [Ring A] [Algebra k A]
    (ι : A →ₐ[k] DiscTorus k v n) (hι : Function.Injective ι) :
    Function.Injective (tensorEmbedding v ι) := by
  let B := QuantumTorus.basis v (quiverForm (discMatrix n))
  let L : DoubleTorus k v n →ₗ[k] DiscTorus k v n ⊗[k] DiscTorus k v n :=
    (QuantumTorus.basis v (quiverForm (doubleMatrix n))).constr k fun c =>
      B (c ∘ Sum.inl) ⊗ₜ B (c ∘ Sum.inr)
  have hL : L.comp (tensorEmbedding v (AlgHom.id k (DiscTorus k v n))).toLinearMap =
      LinearMap.id := (B.tensorProduct B).ext fun ⟨a, b⟩ => by
    simp only [Module.Basis.tensorProduct_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.id_apply, B, QuantumTorus.basis_apply, tensorEmbedding_monomial, L, mono]
    rw [← QuantumTorus.basis_apply, Module.Basis.constr_basis]
    simp
  have hid : Function.Injective (tensorEmbedding v (AlgHom.id k (DiscTorus k v n))) :=
    Function.LeftInverse.injective (g := L) fun z => LinearMap.congr_fun hL z
  have h : tensorEmbedding v ι = (tensorEmbedding v (AlgHom.id k (DiscTorus k v n))).comp
      (Algebra.TensorProduct.map ι ι) := by
    refine Algebra.TensorProduct.ext' fun x y => ?_
    simp [tensorEmbedding_tmul]
  rw [h]
  exact hid.comp (TensorProduct.map_injective_of_flat_flat ι.toLinearMap ι.toLinearMap hι hι)

/-- The tensor square of `D_q(𝔟)` is contained in its extension, for `q` no root of unity. -/
theorem tensorSquareToCompletion_injective [NeZero n] (I : {I : k // I * I = -1})
    (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) :
    Function.Injective (tensorSquareToCompletion (n := n) v I) :=
  (toCompletion_injective v).comp
    (tensorEmbedding_injective v _ (embedding_injective_of_generic v I hv))

/-- `K ⊗ 1` lies in the extension as the monomial of the image of `K` in the first factor. -/
theorem tensorSquareToCompletion_K_one (I : {I : k // I * I = -1}) :
    tensorSquareToCompletion v I (BorelDouble.K k (v ^ 2) 1 0 ⊗ₜ[k] 1) =
      toCompletion v (mono v (exponentK 0) 0) := by
  rw [tensorSquareToCompletion, AlgHom.comp_apply, tensorEmbedding_tmul, map_one, map_one, mul_one,
    (embedding_values v I 0).2.2.1, imageK]
  congr 1
  simpa [QuantumTorus.e_zero] using (firstFactor_mul_secondFactor v (exponentK (n := 1) 0) 0).1

/-- Where `k` has a `√(-1)`, the quasi R-matrix is the product of p.21 carried by the embedding
of p.13: `tensorSquareToCompletion` gives it from the root vectors, for both choices of the root. -/
theorem quasiRMatrix_tensorSquareToCompletion (I : {I : k // I * I = -1})
    (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) :
    ((normalOrdering n).map fun r => dilogSeries v (v ^ 2) (tensorSquareToCompletion v I
      (-(intervalRootVectorE (v ^ 2) (BorelDouble.E k (v ^ 2) n) r.1 r.2 ⊗ₜ[k]
        intervalRootVectorF (v ^ 2) (BorelDouble.F k (v ^ 2) n) r.1 r.2)))).prod =
      quasiRMatrix v :=
  rootVectorProduct_image_eq_quasiRMatrix I.2
    (fun i => ⟨(embedding_values v I i).1, (embedding_values v I i).2.1⟩)
    ⟨pow_ne_zero _ v.ne_zero, fun m hm => by rw [← pow_mul]; exact hv _ (by omega)⟩

/-- For `n = 1` the root is one and the root vectors are the generators: the quasi R-matrix is
`Ψ^q` of `(X_A + X_(A+B)) ⊗ (X_C + X_(C+D))`, the values of p.14 with the two minus signs
cancelling, for every field and every `v`. -/
theorem quasiRMatrix_one :
    quasiRMatrix v = dilogSeries v (v ^ 2) (toCompletion v
      (mono v (var vA) (var vC) + mono v (var vA + var vB) (var vC) +
        mono v (var vA) (var vC + var vD) + mono v (var vA + var vB) (var vC + var vD))) := by
  have h : normalOrdering 1 = [(0, 0)] := by decide
  simp only [quasiRMatrix, toCompletion_tensorEmbedding_neg_tmul,
    map_intervalRootVector (v ^ 2) (signedHom v), signedHom_values,
    firstFactor_mul_secondFactor_rootVector (one_mul (-1 : k)), h, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  congr 2
  rw [show intervalRootVectorE (v ^ 2) (pathImage (n := 1) v false) 0 0 = pathImage v false 0
      from rfl,
    show intervalRootVectorF (v ^ 2) (fun l => -pathImage (n := 1) v true l.rev) 0 0 =
      -pathImage v true (0 : Fin 1).rev from rfl,
    pathImage, pathImage,
    show Finset.Icc 1 (2 * ((0 : Fin 1) : ℕ) + 2) = {1, 2} by decide,
    show Finset.Icc 1 (2 * ((0 : Fin 1).rev : ℕ) + 2) = {1, 2} by decide,
    Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    show pathExponent false (0 : Fin 1) 1 = var vA by decide +kernel,
    show pathExponent false (0 : Fin 1) 2 = var vA + var vB by decide +kernel,
    show pathExponent true (0 : Fin 1).rev 1 = var vC by decide +kernel,
    show pathExponent true (0 : Fin 1).rev 2 = var vC + var vD by decide +kernel]
  simp only [map_neg, mul_neg, neg_neg, map_add, mul_add, add_mul,
    (firstFactor_mul_secondFactor v _ _).1]
  abel

/-- The image of the quasi R-matrix of `U_q(sl₂)` is the product of the quantum dilogarithms of
the four products of a monomial of the image of `E` with one of that of `F`. -/
theorem quasiRMatrix_image_one (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1)
    :
    quasiRMatrix v =
      dilogSeries v (v ^ 2) (toCompletion v (mono v (var vA) (var vC))) *
      dilogSeries v (v ^ 2) (toCompletion v (mono v (var vA + var vB) (var vC))) *
      dilogSeries v (v ^ 2) (toCompletion v (mono v (var vA) (var vC + var vD))) *
      dilogSeries v (v ^ 2) (toCompletion v (mono v (var vA + var vB) (var vC + var vD))) := by
  rw [quasiRMatrix_image_eq_prod
    ⟨pow_ne_zero _ v.ne_zero, fun m hm => by rw [← pow_mul]; exact hv _ (by omega)⟩]
  have e : pairExponents 1 = [Sum.elim (var vA) (var vC), Sum.elim (var vA + var vB) (var vC),
      Sum.elim (var vA) (var vC + var vD), Sum.elim (var vA + var vB) (var vC + var vD)] := by
    decide
  simp [e, mono, mul_assoc]

/-- The order of the tensor factors matters: for `n = 1` the image of the quasi R-matrix is not
fixed by the flip.  Its term of least positive degree is a multiple of the product of the outer
variables `vA ⊗ vC`, that of its flip one of `vC ⊗ vA`, the two variables that are glued; so a
product that is the flip of the image is not the image itself. -/
theorem quasiRMatrix_image_one_flip_ne (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) :
    flipCompletion v (quasiRMatrix (n := 1) v) ≠
      quasiRMatrix v := by
  have hser : ∀ (m : ℤ) (x : DoubleTorus k v 1) (d : ℤ),
      (dilogSeries v (v ^ 2) (single m x)).coeff d =
        if 0 ≤ d then ∑ j ∈ Finset.range (d.toNat + 1),
          dilogCoeff ((v ^ 2 : kˣ) : k) j • (single m x ^ j).coeff d else 0 :=
    fun _ _ _ => rfl
  have low : ∀ (m : ℤ) (x : DoubleTorus k v 1), 3 ≤ m → ∀ d ≤ 2,
      (dilogSeries v (v ^ 2) (single m x)).coeff d = (1 : Completion k v 1).coeff d := by
    intro m x hm d hd
    rw [hser, coeff_one]
    split_ifs with h0 h h
    · subst h
      simp [dilogCoeff]
    · refine Finset.sum_eq_zero fun j _ => ?_
      rcases j with - | j
      · simp [h]
      · rw [single_pow, coeff_single_of_ne, smul_zero]
        rw [nsmul_eq_mul]
        push_cast
        nlinarith
    · omega
    · rfl
  have absorb : ∀ z y : Completion k v 1, (∀ d < 0, z.coeff d = 0) →
      (∀ d ≤ 2, y.coeff d = (1 : Completion k v 1).coeff d) →
      ∀ d ≤ 2, (z * y).coeff d = z.coeff d := by
    intro z y hz hy d hd
    have h : (z * (y - 1)).coeff d = 0 := by
      rw [HahnSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_antidiagonal, HahnSeries.mem_support, HahnSeries.mem_support] at hp
      obtain ⟨h1, h2, h3⟩ := hp
      have a1 : 0 ≤ p.1 := le_of_not_gt fun h => h1 (hz _ h)
      have a2 : 2 < p.2 := lt_of_not_ge fun h => h2 (by simp [hy _ h])
      omega
    rwa [mul_sub, mul_one, HahnSeries.coeff_sub, sub_eq_zero] at h
  have hdeg : ∀ (a b : DiscVertex 1 → ℤ) (m : ℤ), ∑ i, a i + ∑ i, b i = m →
      toCompletion v (mono v a b) = single m (mono v a b) :=
    fun a b m h => by rw [toCompletion_mono, h]
  have hc : (quasiRMatrix v).coeff 2 =
      dilogCoeff ((v ^ 2 : kˣ) : k) 1 • mono v (var vA) (var vC) := by
    rw [quasiRMatrix_image_one v hv, hdeg (var vA) (var vC) 2 (by decide),
      hdeg (var vA + var vB) (var vC) 3 (by decide), hdeg (var vA) (var vC + var vD) 3 (by decide),
      hdeg (var vA + var vB) (var vC + var vD) 4 (by decide)]
    have n0 : ∀ (m : ℤ) (x : DoubleTorus k v 1), ∀ d < 0,
        (dilogSeries v (v ^ 2) (single m x)).coeff d = 0 :=
      fun m x d hd => if_neg (not_le.2 hd)
    have a1 := absorb _ _ (n0 2 (mono v (var vA) (var vC)))
      (low 3 (mono v (var vA + var vB) (var vC)) le_rfl)
    have a2 := absorb _ _ (fun d hd => (a1 d (by omega)).trans (n0 _ _ d hd))
      (low 3 (mono v (var vA) (var vC + var vD)) le_rfl)
    have a3 := absorb _ _ (fun d hd => ((a2 d (by omega)).trans (a1 d (by omega))).trans
        (n0 _ _ d hd))
      (low 4 (mono v (var vA + var vB) (var vC + var vD)) (by norm_num))
    rw [a3 2 le_rfl, a2 2 le_rfl, a1 2 le_rfl, hser, if_pos (by norm_num)]
    simp [Finset.sum_range_succ, single_pow]
  intro h
  have h2 := congrArg (fun z : Completion k v 1 => z.coeff 2) h
  have e : flip v (mono v (var vA) (var vC)) = mono v (var vC) (var vA) := by
    rw [mono, flip, QuantumTorus.map_e]
    congr 1
    ext (i | i) <;> rfl
  simp only [flipCompletion, HahnSeries.map_coeff, hc, map_smul, e] at h2
  have hne : dilogCoeff ((v ^ 2 : kˣ) : k) 1 ≠ 0 := by
    have h1 : 1 - ((v : k) ^ 2) ^ 2 ≠ 0 := sub_ne_zero.2 (by
      rw [← pow_mul]
      exact (hv 4 (by norm_num)).symm)
    simp [dilogCoeff, h1]
  have h3 := (QuantumTorus.basis v (quiverForm (doubleMatrix 1))).injective
    (show (QuantumTorus.basis v (quiverForm (doubleMatrix 1))) _ =
        (QuantumTorus.basis v (quiverForm (doubleMatrix 1))) _ by
      simpa [mono, QuantumTorus.basis_apply] using smul_right_injective _ hne h2)
  have h4 := congrFun h3 (Sum.inl vA)
  revert h4
  decide

/-- For `n = 2` the factors are those of `α₁`, `α₁ + α₂`, `α₂`, from left to right, with the root
vectors `(E₁ E₂ - q E₂ E₁) / (q - q⁻¹)` and `(F₂ F₁ - q⁻¹ F₁ F₂) / (q - q⁻¹)` in the middle. -/
theorem quasiRMatrix_two :
    let c : k := (((v ^ 2 : kˣ) : k) - ((v ^ 2)⁻¹ : kˣ))⁻¹
    let Ψ := fun x y : DiscTorus k v 2 =>
      dilogSeries v (v ^ 2) (toCompletion v (-(firstFactor v x * secondFactor v y)))
    let e := fun i => signedHom v (BorelDouble.E k (v ^ 2) 2 i)
    let f := fun i => signedHom v (BorelDouble.F k (v ^ 2) 2 i)
    quasiRMatrix v = Ψ (e 0) (f 0) *
      Ψ (c • (e 0 * e 1 - ((v ^ 2 : kˣ) : k) • (e 1 * e 0)))
        (c • (f 1 * f 0 - (((v ^ 2)⁻¹ : kˣ) : k) • (f 0 * f 1))) *
      Ψ (e 1) (f 1) := by
  have h : normalOrdering 2 = [(0, 0), (0, 1), (1, 1)] := by decide
  simp only [quasiRMatrix, toCompletion_tensorEmbedding_neg_tmul]
  simp (decide := true) [h, intervalRootVectorE,
    intervalRootVectorF, List.finRange, mul_assoc]

/-- The example of p.27 for `U_q(sl₃)`: with the ten variables numbered as in the figure of the
`D_2`-quiver, the quasi R-matrix is the product of sixteen dilogarithms of monomials, in this
order, the pieces of the `V`-paths in the first factor and of the `Λ`-paths in the second. -/
theorem quasiRMatrix_sl3 (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) :
    let X : List (Fin 10) → DiscVertex 2 → ℤ :=
      fun l => (l.map fun x => Pi.single (Sanity.twoVertex x) 1).sum
    quasiRMatrix v =
      ([([0], [2]), ([0, 1], [2]), ([3], [7]), ([3, 4], [7]), ([3, 4, 5], [7]),
        ([3, 4, 5, 6], [7]), ([0], [2, 6]), ([0, 1], [2, 6]), ([0], [2, 6, 9]),
        ([0, 1], [2, 6, 9]), ([3], [7, 8]), ([3, 4], [7, 8]), ([3, 4, 5], [7, 8]),
        ([3, 4, 5, 6], [7, 8]), ([0], [2, 6, 9, 4]), ([0, 1], [2, 6, 9, 4])].map fun p =>
          dilogSeries v (v ^ 2) (toCompletion v (QuantumTorus.e v _
            (Sum.elim (X p.1) (X p.2))))).prod := by
  intro X
  rw [quasiRMatrix_image_eq_prod
    ⟨pow_ne_zero _ v.ne_zero, fun m hm => by rw [← pow_mul]; exact hv _ (by omega)⟩]
  have e : pairExponents 2 = ([([0], [2]), ([0, 1], [2]), ([3], [7]), ([3, 4], [7]),
      ([3, 4, 5], [7]), ([3, 4, 5, 6], [7]), ([0], [2, 6]), ([0, 1], [2, 6]), ([0], [2, 6, 9]),
      ([0, 1], [2, 6, 9]), ([3], [7, 8]), ([3, 4], [7, 8]), ([3, 4, 5], [7, 8]),
      ([3, 4, 5, 6], [7, 8]), ([0], [2, 6, 9, 4]), ([0, 1], [2, 6, 9, 4])].map fun p =>
        Sum.elim (X p.1) (X p.2)) := by
    decide +kernel
  rw [e, List.map_map]
  rfl

/-- Scalars of the completion stay scalars, and the completion embeds. -/
theorem ofCompletion_injective_and_scalar (c : k) :
    Function.Injective (ofCompletion (n := n) v) ∧
      ofCompletion (n := n) v (algebraMap k _ c) = algebraMap k _ c :=
  ⟨ofCompletion_injective v n, AlgHom.commutes _ c⟩

/-- The Cartan factor conjugates `D_n ⊗ D_n` as `Ad_𝒦` does. -/
theorem cartanFactor_conj (x : DoubleTorus k v n) :
    (cartanFactor (n := n) v).val * ofCompletion v (toCompletion v x) =
      ofCompletion v (toCompletion v (adCartan v x)) *
        (cartanFactor (n := n) v).val :=
  cartanFactor_mul_ofCompletion v x

/-- The relations of `CartanRel` hold in every algebra to which the completion maps, for an
invertible element that conjugates as the Cartan factor. -/
theorem cartanRel_lift {S : Type*} [Ring S] [Algebra k S] (j : Completion k v n →ₐ[k] S)
    (R₀ : Sˣ) (h : ∀ x : DoubleTorus k v n, (R₀ : S) * j (toCompletion v x) =
      j (toCompletion v (adCartan v x)) * R₀)
    {x y : CartanFree k v n} (hxy : CartanRel v x y) :
    FreeAlgebra.lift k (Sum.elim (⇑j) fun b => bif b then (R₀ : S) else ↑R₀⁻¹) x =
      FreeAlgebra.lift k (Sum.elim (⇑j) fun b => bif b then (R₀ : S) else ↑R₀⁻¹) y := by
  cases hxy <;> simp [h]

/-- The relations do not relate `1` to `0`, nor the Cartan factor to `0`. -/
theorem not_cartanRel_zero :
    ¬ CartanRel (n := n) v 1 0 ∧ ¬ CartanRel (n := n) v (FreeAlgebra.ι k (Sum.inr true)) 0 := by
  obtain ⟨S, _, _, j, R₀, hj, h⟩ := exists_cartanFactor_extension v n
  have h1 : (1 : S) ≠ 0 := fun e => one_ne_zero (hj (by simpa using e) : (1 : Completion k v n) = 0)
  refine ⟨fun r => h1 ?_, fun r => h1 ?_⟩
  · simpa using cartanRel_lift v j R₀ h r
  · have e := cartanRel_lift v j R₀ h r
    simp only [FreeAlgebra.lift_ι_apply, Sum.elim_inr, cond_true, map_zero] at e
    simpa [e] using R₀.mul_inv.symm

/-- The extension is the universal algebra with such an element. -/
theorem existsUnique_lift {S : Type*} [Ring S] [Algebra k S] (j : Completion k v n →ₐ[k] S)
    (R₀ : Sˣ) (h : ∀ x : DoubleTorus k v n, (R₀ : S) * j (toCompletion v x) =
      j (toCompletion v (adCartan v x)) * R₀) :
    ∃! g : CartanExtension k v n →ₐ[k] S,
      g.comp (ofCompletion v) = j ∧ g (cartanFactor (n := n) v).val = R₀ := by
  rw [cartanFactor_eq_adjoinedUnit]
  refine existsUnique_of_exists_of_unique (exists_algHom_cartanExtension v j h) ?_
  rintro f g ⟨rfl, f₂⟩ ⟨g₁, g₂⟩
  refine RingQuot.ringQuot_ext' k f g (FreeAlgebra.hom_ext (funext fun z => ?_))
  match z with
  | .inl c => exact (DFunLike.congr_fun g₁ c).symm
  | .inr true => exact f₂.trans g₂.symm
  | .inr false =>
    exact congrArg (fun u : Sˣ => ((u⁻¹ : Sˣ) : S))
      (show Units.map (f : CartanExtension k v n →* S) (adjoinedUnit v) =
        Units.map (g : CartanExtension k v n →* S) (adjoinedUnit v) from
          Units.ext (f₂.trans g₂.symm))

/-- The logarithm `H i` is the only function with integer values and `K i ⊗ 1 = q ^ H i`. -/
theorem eq_logarithmK (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) (i : Fin n)
    {H : (Fin n → ℤ) × (Fin n → ℤ) → ℤ}
    (h : (LogExtension.of _ _ _ (firstFactor v (imageK v i)) : LogTorus k v n) =
      LogExtension.ofFun _ _ _ fun h => (((v ^ 2) ^ H h : kˣ) : k)) :
    H = (logarithmK v i).1 := by
  have h1 := (of_injective_and_ofFun_injective firstFactor_imageK secondFactor_imageK' hv).2
    (h.symm.trans (logarithmK v i).2)
  have h2 : ¬ IsOfFinOrder (v ^ 2) := fun h => by
    obtain ⟨m, hm, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    exact hv (2 * m) (by omega) (by rw [← Units.val_pow_eq_pow_val, pow_mul, h, Units.val_one])
  exact funext fun h => injective_zpow_iff_not_isOfFinOrder.2 h2 (Units.ext (congrFun h1 h))

/-- The function `q ^ (∑ c i j H i ⊗ H' j)` of the logarithms without rounding: its exponent at a
point of the root lattice is the value of the invariant form. -/
theorem cartanExponential_eq : cartanExponential v n = LogExtension.ofFun (v ^ 2) _ _ fun h =>
    (((v ^ 2) ^ (CartanMatrix.A n *ᵥ h.1 ⬝ᵥ h.2) : kˣ) : k) := by
  refine congrArg _ (funext fun h => ?_)
  rw [← Int.floor_intCast (R := ℚ) (_ ⬝ᵥ _), ← sum_inverseCartan]
  rfl

/-- It is the function whose series is the Cartan factor of the completed tensor square of
`D_q(𝔟)`. -/
theorem cartanExponential_cartanR : ∃ f,
    cartanExponential v n = LogExtension.ofFun (v ^ 2) _ _ f ∧
      cartanR k (v ^ 2) n = HahnSeries.C (LogExtension.ofFun (v ^ 2) _ _ f) :=
  ⟨_, rfl, rfl⟩

/-- It conjugates `D_n ⊗ D_n` as `Ad_𝒦` does. -/
theorem cartanExponential_mul (x : DoubleTorus k v n) :
    cartanExponential v n * LogExtension.of _ _ _ x =
      LogExtension.of _ _ _ (adCartan v x) * cartanExponential v n := by
  rw [cartanExponential_eq]
  exact cartanFunction_mul_of firstFactor_imageK secondFactor_imageK' x

/-- For `q` no root of unity the algebra that `D_n ⊗ D_n` and the Cartan factor generate is realised
by functions of the logarithms in exactly one way. -/
theorem nonempty_unique_logRealisation [NeZero n] (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) :
    Nonempty (Unique (LogRealisation k v n)) := by
  obtain ⟨ψ, -, h⟩ := existsUnique_realisation firstFactor_imageK secondFactor_imageK' hv
    (g := (ofCompletion v).comp (toCompletion v))
    ((ofCompletion_injective v n).comp (toCompletion_injective v)) (adjoinedUnit_mul_ofCompletion v)
  exact ⟨⟨⟨ψ, (h ψ).2 rfl⟩⟩, fun φ => Subtype.ext ((h _).1 φ.2)⟩

/-- This realisation is faithful, and in it the Cartan factor is the function
`q ^ (∑ c i j H i ⊗ H' j)`. -/
theorem logRealisation_cartanFactor [NeZero n] (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1)
    (ψ : LogRealisation k v n) : Function.Injective ψ.1 ∧
      ∃ h, ψ.1 ⟨(cartanFactor v).val, h⟩ = cartanExponential v n := by
  obtain ⟨φ, h1, h2⟩ := existsUnique_realisation firstFactor_imageK secondFactor_imageK' hv
    (g := (ofCompletion v).comp (toCompletion v))
    ((ofCompletion_injective v n).comp (toCompletion_injective v)) (adjoinedUnit_mul_ofCompletion v)
  rw [cartanFactor_eq_adjoinedUnit]
  exact ⟨(h2 _).1 ψ.2 ▸ h1, Algebra.subset_adjoin (.inr (.inl rfl)), ψ.apply_adjoinedUnit v hv _⟩

/-- For `n = 1` the Cartan factor carries `X_A ⊗ 1` to `X_A ⊗ K'`. -/
theorem cartanFactor_value :
    (cartanFactor (n := 1) v).val * ofCompletion v (toCompletion v (mono v (var vA) 0)) =
      ofCompletion v (toCompletion v (mono v (var vA) (exponentK' 0))) *
        (cartanFactor (n := 1) v).val := by
  rw [cartanFactor_conj, (adCartan_values v).1]

/-- Conjugation by the Cartan factor moves total degrees by unboundedly much downwards, taking
`X_C ^ N ⊗ 1`, of degree `N`, to degree `-2 N`: it is an automorphism of `D_n ⊗ D_n`
(`cartanFactor_automorphism`), as p.21 says, and not a continuous map of its series. -/
theorem cartanFactor_degree_unbounded (N : ℕ) :
    (cartanFactor (n := 1) v).val * ofCompletion v (single (N : ℤ) (mono v ((N : ℤ) • var vC) 0)) =
      ofCompletion v (single (-2 * (N : ℤ))
          (mono v ((N : ℤ) • var vC) ((-N : ℤ) • exponentK' 0))) *
        (cartanFactor (n := 1) v).val := by
  have h1 : toCompletion v (mono v ((N : ℤ) • var vC) 0) =
      single (N : ℤ) (mono v ((N : ℤ) • var vC) 0) := by
    rw [toCompletion_mono]
    congr 2
    simp [sum_discVertex, var, vA, vB, vC, vD]
  have h2 : toCompletion v (mono v ((N : ℤ) • var vC) ((-N : ℤ) • exponentK' 0)) =
      single (-2 * (N : ℤ)) (mono v ((N : ℤ) • var vC) ((-N : ℤ) • exponentK' 0)) := by
    rw [toCompletion_mono]
    congr 2
    simp [sum_discVertex, exponentK'_one, var, vA, vB, vC, vD]
    ring
  rw [← h1, ← h2, cartanFactor_conj, adCartan_mono_one]
  simp [var, vA, vC]

/-- On `D_n ⊗ D_n` conjugation by the Cartan factor is an automorphism of algebras, for every `n`,
and the conjugation of the extension acts there by it. -/
theorem cartanFactor_automorphism :
    ∃ σ : DoubleTorus k v n ≃ₐ[k] DoubleTorus k v n, ∀ x,
      (cartanFactor (n := n) v).val * ofCompletion v (toCompletion v x) *
          (↑(cartanFactor (n := n) v)⁻¹ : CartanExtension k v n) =
        ofCompletion v (toCompletion v (σ x)) := by
  obtain ⟨σ, hσ⟩ := exists_algEquiv_eq_adCartan (n := n) v
  exact ⟨σ, fun x => by rw [cartanFactor_conj, hσ, Units.mul_inv_cancel_right]⟩

/-- The Cartan factor is no element of the completion: it would move the lowest degree of a
series. -/
theorem cartanFactor_not_mem_range [NeZero n] :
    (cartanFactor (n := n) v).val ∉ (ofCompletion (n := n) v).range := by
  rintro ⟨c, hc⟩
  change ofCompletion v c = _ at hc
  let i : Fin n := ⟨0, NeZero.pos n⟩
  let a : DiscVertex n → ℤ :=
    Pi.single (pathVertex false i 0) 1
  have hW : pathWeight n a = Pi.single i 1 := by
    rw [pathWeight_pathVertex]
    simp [pieceWeight]
  have hshift : cartanShift (Sum.elim a (0 : DiscVertex n → ℤ)) = Sum.elim a (exponentK' i) := by
    rw [cartanShift_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, map_zero, hW, sum_single_smul]
    simp
  have hdeg : totalDegree n (Sum.elim a (0 : DiscVertex n → ℤ)) <
      totalDegree n (Sum.elim a (exponentK' i)) := by
    have hK : 0 < ∑ u, exponentK' i u := by
      simp only [exponentK', pathExponent, Finset.sum_apply, Pi.single_apply]
      rw [Finset.sum_comm]
      simp [Finset.filter_true_of_mem]
      omega
    simp [totalDegree, Fintype.sum_sum_type, hK]
  have h := cartanFactor_conj v (mono v a (0 : DiscVertex n → ℤ))
  rw [← hc, ← map_mul, ← map_mul, mono, adCartan, ← QuantumTorus.basis_apply,
    Module.Basis.constr_basis, hshift, QuantumTorus.basis_apply] at h
  have h' := ofCompletion_injective v n h
  rw [toCompletion, QuantumTorus.lift_e, QuantumTorus.lift_e] at h'
  have hc0 : c ≠ 0 := fun e => by
    have h1 := (cartanFactor (n := n) v).mul_inv
    rw [← hc, e, map_zero, zero_mul] at h1
    exact one_ne_zero (ofCompletion_injective v n (by simpa using h1.symm) :
      (1 : Completion k v n) = 0)
  have h2 := congrArg (fun z : Completion k v n => z.coeff
    (c.order + totalDegree n (Sum.elim a (0 : DiscVertex n → ℤ)))) h'
  simp only [coeff_mul_single_add] at h2
  conv_rhs at h2 => rw [show c.order + totalDegree n (Sum.elim a (0 : DiscVertex n → ℤ)) =
      (c.order + totalDegree n (Sum.elim a (0 : DiscVertex n → ℤ)) -
        totalDegree n (Sum.elim a (exponentK' i))) + totalDegree n (Sum.elim a (exponentK' i))
      by ring, coeff_single_mul_add, coeff_eq_zero_of_lt_order (by omega), mul_zero]
  have hunit : IsUnit (QuantumTorus.e v (quiverForm (doubleMatrix n))
      (Sum.elim a (0 : DiscVertex n → ℤ))) := QuantumTorus.isUnit_e _
  exact hc0 (coeff_order_eq_zero.1 (hunit.mul_left_eq_zero.1 h2))

/-- The values of `P ∘ Ad_𝒦` on p.23, for every `n` and `i' = i + 1`: with `X₁, …` the `Λ`-path of
`θ i'` in the left disc and `Y₁, …` the `V`-path of `i'` in the right one, `X_(2θ+1)`, `X₁ Y₁` and
`Y_(2i'+1)` go to `q^(2θ) X₁ ⋯ X_(2θ+1) Y₁`, to the inverse of `q^(2n) X₁ ⋯ X_(2θ) Y₁ ⋯ Y_(2i')`
and to `q^(2i') X₁ Y₁ ⋯ Y_(2i'+1)`. -/
theorem flip_adCartan_values (i : Fin n) :
    let q : k := ((v ^ 2 : kˣ) : k)
    let X := (List.finRange (2 * (i.rev : ℕ) + 3)).map fun l =>
      DiscTorus.monomial v (Pi.single (pathVertex true i.rev l) (1 : ℤ))
    let Y := (List.finRange (2 * (i : ℕ) + 3)).map fun l =>
      DiscTorus.monomial v (Pi.single (pathVertex false i l) (1 : ℤ))
    let x₁ : DiscVertex n → ℤ := Pi.single (pathVertex true i.rev 0) 1
    let y₁ : DiscVertex n → ℤ := Pi.single (pathVertex false i 0) 1
    let xlast : DiscVertex n → ℤ := Pi.single (pathVertex true i.rev (Fin.last _)) 1
    let ylast : DiscVertex n → ℤ := Pi.single (pathVertex false i (Fin.last _)) 1
    flip v (adCartan v (mono v xlast 0)) =
        q ^ (2 * (i.rev : ℕ) + 2) •
          (firstFactor v X.prod * secondFactor v (DiscTorus.monomial v y₁)) ∧
      flip v (adCartan v (mono v x₁ y₁)) *
          (q ^ (2 * n) • (firstFactor v (X.take (2 * (i.rev : ℕ) + 2)).prod *
            secondFactor v (Y.take (2 * (i : ℕ) + 2)).prod)) = 1 ∧
      flip v (adCartan v (mono v 0 ylast)) =
        q ^ (2 * (i : ℕ) + 2) •
          (firstFactor v (DiscTorus.monomial v x₁) * secondFactor v Y.prod) := by
  intro q X Y x₁ y₁ xlast ylast
  have hval : ∀ a b, flip v (adCartan v (mono v a b)) =
      mono v (b + ∑ j, pathWeight n a j • exponentK' j)
        (a - ∑ l, pathWeight n b l • exponentK l) := by
    intro a b
    rw [mono, adCartan, ← QuantumTorus.basis_apply, Module.Basis.constr_basis, flip,
      QuantumTorus.map_e, swapExponent_cartanShift, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hlast : ∀ s (j : Fin n), pathVertex s j (Fin.last _) = pathVertex (!s) j.rev 0 := by
    intro s j
    have := j.isLt
    unfold pathVertex
    rw [dif_neg (by simp; omega), dif_pos (by simp)]
    ext <;> simp [Fin.val_rev] <;> omega
  have hX : xlast = y₁ := by
    simp only [xlast, y₁]; rw [hlast, Bool.not_true, Fin.rev_rev]
  have hY : ylast = x₁ := by simp only [ylast, x₁]; rw [hlast, Bool.not_false]
  have hWx : pathWeight n x₁ = -Pi.single i 1 := by
    rw [pathWeight_pathVertex]; simp [pieceWeight]
  have hWy : pathWeight n y₁ = Pi.single i 1 := by
    rw [pathWeight_pathVertex]; simp [pieceWeight]
  have hord : ∀ (s : Bool) (j : Fin n) (J : ℕ), J < 2 * (j : ℕ) + 3 →
      q ^ J • (((List.finRange (2 * (j : ℕ) + 3)).map fun l =>
        DiscTorus.monomial v (Pi.single (pathVertex s j l) (1 : ℤ))).take (J + 1)).prod =
      QuantumTorus.e v _ (pathExponent s j (J + 1)) := by
    intro s j J hJ
    have h := PathTerm.Sanity.pathMonomial_ordered v (1 : k) s j J hJ
    rw [PathTerm.Sanity.pathMonomial_eq, one_smul, one_mul] at h
    rw [h, List.map_take]
  have hfull : ∀ (s : Bool) (j : Fin n), q ^ (2 * (j : ℕ) + 2) •
      ((List.finRange (2 * (j : ℕ) + 3)).map fun l =>
        DiscTorus.monomial v (Pi.single (pathVertex s j l) (1 : ℤ))).prod =
      QuantumTorus.e v _ (pathExponent s j (2 * (j : ℕ) + 3)) := fun s j => by
    rw [← hord s j _ (Nat.lt_succ_self _), List.take_of_length_le (by simp)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hX, hval, hWy, map_zero, ← smul_mul_assoc, ← map_smul, hfull true i.rev]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero, zero_add, sum_single_smul]
    exact ((firstFactor_mul_secondFactor v _ _).1).symm
  · have e1 := hord true i.rev (2 * (i.rev : ℕ) + 1) (by omega)
    have e2 := hord false i (2 * (i : ℕ) + 1) (by omega)
    have hn : q ^ (2 * n) = q ^ (2 * (i.rev : ℕ) + 1) * q ^ (2 * (i : ℕ) + 1) := by
      rw [← pow_add]; congr 1; have := i.isLt; simp only [Fin.val_rev]; omega
    rw [hval, hWx, hWy, hn, mul_smul, ← mul_smul_comm, ← smul_mul_assoc, ← map_smul, ← map_smul,
      e1, e2, (firstFactor_mul_secondFactor v _ _).1, mono, mono, QuantumTorus.e_mul_e]
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, sum_single_smul]
    have p1 : y₁ + -exponentK' i = -pathExponent true i.rev (2 * (i.rev : ℕ) + 1 + 1) := by
      rw [exponentK', pathExponent_succ true i.rev (J := 2 * (i.rev : ℕ) + 2) (by omega)]
      rw [show (⟨2 * (i.rev : ℕ) + 2, _⟩ : Fin (2 * (i.rev : ℕ) + 3)) = Fin.last _ from rfl]
      simp only [y₁, hlast]
      rw [Bool.not_true, Fin.rev_rev]
      abel
    have p2 : x₁ - exponentK i = -pathExponent false i (2 * (i : ℕ) + 1 + 1) := by
      rw [exponentK, pathExponent_succ false i (J := 2 * (i : ℕ) + 2) (by omega)]
      rw [show (⟨2 * (i : ℕ) + 2, _⟩ : Fin (2 * (i : ℕ) + 3)) = Fin.last _ from rfl]
      simp only [x₁, hlast, Bool.not_false]
      abel
    rw [p1, p2]
    have hself : ∀ a : DiscVertex n → ℤ, quiverForm (discMatrix n) a a = 0 := fun a => by
      have := form_discMatrix_swap a a; omega
    rw [form_doubleMatrix, map_neg, map_neg, AddMonoidHom.neg_apply, AddMonoidHom.neg_apply,
      hself, hself, neg_zero, add_zero, zpow_zero, Units.val_one, one_smul,
      show Sum.elim (-pathExponent true i.rev (2 * (i.rev : ℕ) + 1 + 1))
          (-pathExponent false i (2 * (i : ℕ) + 1 + 1)) +
        Sum.elim (pathExponent true i.rev (2 * (i.rev : ℕ) + 1 + 1))
          (pathExponent false i (2 * (i : ℕ) + 1 + 1)) = 0 by ext (u | u) <;> simp,
      QuantumTorus.e_zero]
  · rw [hY, hval, hWx, map_zero, ← mul_smul_comm, ← map_smul, hfull false i]
    simp only [Pi.zero_apply, Pi.neg_apply, zero_smul, Finset.sum_const_zero, add_zero, zero_sub,
      neg_smul, Finset.sum_neg_distrib, neg_neg, sum_single_smul]
    exact ((firstFactor_mul_secondFactor v _ _).1).symm

/-- The flip of `D_n ⊗ D_n` is an involution. -/
theorem flip_flip (x : DoubleTorus k v n) : flip v (flip v x) = x := by
  have h : (flip v).comp (flip v) = AlgHom.id k (DoubleTorus k v n) :=
    QuantumTorus.algHom_ext fun a => by
      simp only [AlgHom.comp_apply, flip, QuantumTorus.map_e, AlgHom.id_apply]
      congr 1
      ext (i | i) <;> rfl
  exact DFunLike.congr_fun h x

/-- The flip of the completion is an involution. -/
theorem flipCompletion_flipCompletion' (x : Completion k v n) :
    flipCompletion v (flipCompletion v x) = x := by
  ext d
  exact flip_flip v _

/-- The flip of the completion is multiplicative. -/
theorem flipCompletion_mul' (x y : Completion k v n) :
    flipCompletion v (x * y) = flipCompletion v x * flipCompletion v y := by
  simpa using flipCompletion_list_prod (v := v) [x, y]

/-- The values of p.23 inside the extension, where the Cartan factor acts by conjugation. -/
theorem cartanFactor_values (i : Fin n) :
    let x₁ : DiscVertex n → ℤ := Pi.single (pathVertex true i.rev 0) 1
    let y₁ : DiscVertex n → ℤ := Pi.single (pathVertex false i 0) 1
    (cartanFactor (n := n) v).val * ofCompletion v (toCompletion v (mono v x₁ y₁)) *
        (↑(cartanFactor (n := n) v)⁻¹ : CartanExtension k v n) =
      ofCompletion v (toCompletion v (mono v
        (x₁ - exponentK i) (y₁ - exponentK' i))) := by
  intro x₁ y₁
  rw [cartanFactor_conj, Units.mul_inv_cancel_right, mono, adCartan, ← QuantumTorus.basis_apply,
    Module.Basis.constr_basis, cartanShift_eq, Sum.elim_comp_inl, Sum.elim_comp_inr,
    show pathWeight n x₁ = -Pi.single i 1 by rw [pathWeight_pathVertex]; simp [pieceWeight],
    show pathWeight n y₁ = Pi.single i 1 by rw [pathWeight_pathVertex]; simp [pieceWeight]]
  simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, sum_single_smul, sub_eq_add_neg, mono]

/-- Proposition `P ∘ Ad_𝒦 = M_N ∘ σ` of p.22 on the variables of `Z_n`, for every `n`: the flipped
conjugate of the variable at `a` is the monomial at `σ a` of the seed made by the monomial maps
of the mutations of the half twist, read in `D_n ⊗ D_n`. -/
theorem flip_adCartan_halfTwist (hn : 1 ≤ n) {σ : Equiv.Perm (TwiceVertex n)}
    (hσ : IsHalfTwistPermutation n σ) (a : TwiceVertex n) :
    flip v (adCartan v (inclusion v n (TwiceTorus.monomial v (Pi.single a 1)))) =
      inclusion v n (TwiceTorus.monomial v (GreenRun.seedAfter (-quiverForm (twiceMatrix n))
        (unitSeed n) (halfTwistMutations n) (σ a))) := by
  have hi : ∀ c, inclusion v n (TwiceTorus.monomial v c) =
      QuantumTorus.e v _ (exponentPullback n c) := fun c => QuantumTorus.map_e _ _ _
  rw [seedAfter_halfTwistMutations, hi, hi, adCartan, ← QuantumTorus.basis_apply,
    Module.Basis.constr_basis, flip, QuantumTorus.map_e,
    swapExponent_cartanShift_unit hn hσ a]

/-- In the extension, conjugation by the Cartan factor and then `P` is `M_N ∘ σ` on the variables
of `Z_n`, the proposition of p.22, for every `n`. -/
theorem cartanFactor_halfTwist (hn : 1 ≤ n) {σ : Equiv.Perm (TwiceVertex n)}
    (hσ : IsHalfTwistPermutation n σ) (a : TwiceVertex n) :
    (cartanFactor (n := n) v).val *
        ofCompletion v (toCompletion v (inclusion v n (TwiceTorus.monomial v (Pi.single a 1)))) *
        (↑(cartanFactor (n := n) v)⁻¹ : CartanExtension k v n) =
      ofCompletion v (toCompletion v (flip v (inclusion v n (TwiceTorus.monomial v
        (GreenRun.seedAfter (-quiverForm (twiceMatrix n)) (unitSeed n) (halfTwistMutations n)
          (σ a)))))) := by
  rw [cartanFactor_conj, Units.mul_inv_cancel_right, ← flip_adCartan_halfTwist v hn hσ a,
    flip_flip]

/-- All three values of p.23 as conjugations in the extension followed by `P`: for `i' = i + 1`,
`X_(2θ+1)`, `X₁ Y₁` and `Y_(2i'+1)` go to the flips of `q^(2θ) X₁ ⋯ X_(2θ+1) Y₁`, of the inverse
of `q^(2n) X₁ ⋯ X_(2θ) Y₁ ⋯ Y_(2i')` and of `q^(2i') X₁ Y₁ ⋯ Y_(2i'+1)`. -/
theorem cartanFactor_path_values (i : Fin n) :
    let q : k := ((v ^ 2 : kˣ) : k)
    let X := (List.finRange (2 * (i.rev : ℕ) + 3)).map fun l =>
      DiscTorus.monomial v (Pi.single (pathVertex true i.rev l) (1 : ℤ))
    let Y := (List.finRange (2 * (i : ℕ) + 3)).map fun l =>
      DiscTorus.monomial v (Pi.single (pathVertex false i l) (1 : ℤ))
    let x₁ : DiscVertex n → ℤ := Pi.single (pathVertex true i.rev 0) 1
    let y₁ : DiscVertex n → ℤ := Pi.single (pathVertex false i 0) 1
    let xlast : DiscVertex n → ℤ := Pi.single (pathVertex true i.rev (Fin.last _)) 1
    let ylast : DiscVertex n → ℤ := Pi.single (pathVertex false i (Fin.last _)) 1
    let T := fun z => (cartanFactor (n := n) v).val * ofCompletion v (toCompletion v z) *
      (↑(cartanFactor (n := n) v)⁻¹ : CartanExtension k v n)
    T (mono v xlast 0) = ofCompletion v (toCompletion v (flip v (q ^ (2 * (i.rev : ℕ) + 2) •
        (firstFactor v X.prod * secondFactor v (DiscTorus.monomial v y₁))))) ∧
      T (mono v x₁ y₁) * ofCompletion v (toCompletion v (flip v (q ^ (2 * n) •
          (firstFactor v (X.take (2 * (i.rev : ℕ) + 2)).prod *
            secondFactor v (Y.take (2 * (i : ℕ) + 2)).prod)))) = 1 ∧
      T (mono v 0 ylast) = ofCompletion v (toCompletion v (flip v (q ^ (2 * (i : ℕ) + 2) •
        (firstFactor v (DiscTorus.monomial v x₁) * secondFactor v Y.prod)))) := by
  intro q X Y x₁ y₁ xlast ylast T
  obtain ⟨h1, h2, h3⟩ := flip_adCartan_values v i
  have hT : ∀ z, T z = ofCompletion v (toCompletion v (adCartan v z)) := fun z => by
    simp only [T]
    rw [cartanFactor_conj, Units.mul_inv_cancel_right]
  refine ⟨?_, ?_, ?_⟩
  · rw [hT, ← h1, flip_flip]
  · rw [hT, ← map_mul, ← map_mul, ← flip_flip v (adCartan v (mono v x₁ y₁)), ← map_mul, h2,
      map_one, map_one, map_one]
  · rw [hT, ← h3, flip_flip]

/-- For every `n` the conjugation by the Cartan factor on `D_q(𝔟) ⊗ D_q(𝔟)` is that of
`q ^ (∑ c i j H i ⊗ H' j)` on the generators: `E i ⊗ 1`, `1 ⊗ E i`, `F i ⊗ 1` and `1 ⊗ F i` go to
`E i ⊗ K' i`, `K i ⁻¹ ⊗ E i`, `F i ⊗ K' i ⁻¹` and `K i ⊗ F i`. -/
theorem cartanFactor_generators (I : {I : k // I * I = -1}) (i : Fin n) :
    let c := (cartanFactor (n := n) v).val
    let j := fun x y => ofCompletion v (tensorSquareToCompletion v I (x ⊗ₜ[k] y))
    c * j (BorelDouble.E k _ n i) 1 = j (BorelDouble.E k _ n i) (BorelDouble.K' k _ n i) * c ∧
      c * j 1 (BorelDouble.E k _ n i) =
        j (BorelDouble.Kinv k _ n i) (BorelDouble.E k _ n i) * c ∧
      c * j (BorelDouble.F k _ n i) 1 =
        j (BorelDouble.F k _ n i) (BorelDouble.K'inv k _ n i) * c ∧
      c * j 1 (BorelDouble.F k _ n i) = j (BorelDouble.K k _ n i) (BorelDouble.F k _ n i) * c := by
  intro c j
  obtain ⟨hE, hF, hK, hK'⟩ := embedding_values v I i
  have hKinv : (embedding v I).1 (BorelDouble.Kinv k (v ^ 2) n i) =
      QuantumTorus.e v _ (-exponentK i) :=
    embedding_mk v I (.Kinv i)
  have hK'inv : (embedding v I).1 (BorelDouble.K'inv k (v ^ 2) n i) =
      QuantumTorus.e v _ (-exponentK' i) := embedding_mk v I (.K'inv i)
  have hj : ∀ x y, j x y = ofCompletion v (toCompletion v
      (firstFactor v ((embedding v I).1 x) * secondFactor v ((embedding v I).1 y))) := fun x y => by
    simp only [j, tensorSquareToCompletion, AlgHom.comp_apply, tensorEmbedding_tmul]
  have hpiece : ∀ (s : Bool) (l : Fin n) (J : ℕ), J ∈ Finset.Icc 1 (2 * (l : ℕ) + 2) →
      pathWeight n (pathExponent s l J) = if s then -Pi.single l.rev 1 else Pi.single l 1 := by
    intro s l J hJ
    rw [Finset.mem_Icc] at hJ
    rw [pathWeight_pathExponent s l (by omega), pieceWeight, if_pos (by omega)]
  have hone : (1 : DiscTorus k v n) = QuantumTorus.e v _ 0 := (QuantumTorus.e_zero).symm
  have had : ∀ a b : DiscVertex n → ℤ, adCartan v (mono v a b) =
      mono v (a - ∑ l, pathWeight n b l • exponentK l)
        (b + ∑ l, pathWeight n a l • exponentK' l) := fun a b => by
    rw [mono, adCartan, ← QuantumTorus.basis_apply, Module.Basis.constr_basis, cartanShift_eq,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hm := fun a b => (firstFactor_mul_secondFactor (n := n) v a b).1
  simp only [hj, map_one, hone, hE, hF, hK, hK', hKinv, hK'inv, imageE, imageF, imageK, imageK',
    pathImage, Finset.smul_sum, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, hm, c]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · refine Finset.sum_congr rfl fun J hJ => ?_
    rw [cartanFactor_conj, had, hpiece _ _ J hJ]
    simp [-zsmul_eq_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Conjugation by the R-matrix in the extension, followed by `P`, is the half twist on `Z_n`:
`R · x = P(y) · R` for a series `y` with coefficients in `Z_n`, and `y = Φ x`, left denominators
cleared, for the birational map `Φ = μ_N ⋯ μ_1 ∘ σ`. -/
theorem universalRImage_conj_halfTwist (hn : 1 ≤ n)
    (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) {σ : Equiv.Perm (TwiceVertex n)}
    (hσ : IsHalfTwistPermutation n σ) :
    ∃ Φ : TwiceField k v n ≃ₐ[k] TwiceField k v n,
      (∀ a, Φ (twiceCoordinate v a) =
        coordinatesAlong (algebraMap k _ ((v ^ 2 : kˣ) : k)) (twiceExchange n)
          (twiceCoordinate v) (halfTwistMutations n) (σ a)) ∧
      ∀ x : TwiceTorus k v n, ∃ y : Completion k v n,
        (∀ d, y.coeff d ∈ (inclusion v n).range) ∧
        universalRImage v * ofCompletion v (toCompletion v (inclusion v n x)) =
          ofCompletion v (flipCompletion v y) * universalRImage v ∧
        ∀ A B : TwiceTorus k v n,
          TwiceTorus.toField v n A * Φ (TwiceTorus.toField v n x) = TwiceTorus.toField v n B →
          toCompletion v (inclusion v n A) * y = toCompletion v (inclusion v n B) := by
  obtain ⟨Φ, hΦ, -, hcompl, hrel⟩ := exists_halfTwist_algEquiv hn hv hσ
    (args_map_exponentPullback hn)
  refine ⟨Φ, hΦ, fun x => ?_⟩
  obtain ⟨y, hy, h⟩ := hcompl x
  refine ⟨y, hy, ?_, fun A B hAB => ?_⟩
  · have h' := congrArg (flipCompletion v) h
    rw [flipCompletion_flipCompletion', flipCompletion_mul', flipCompletion_flipCompletion'] at h'
    rw [universalRImage, mul_assoc, cartanFactor_conj, ← mul_assoc, ← map_mul, h', map_mul,
      mul_assoc]
  · obtain ⟨R, hR⟩ := isUnit_quasiRMatrix_image (v := v) (n := n)
      ⟨pow_ne_zero 2 v.ne_zero, fun m hm => by rw [← pow_mul]; exact hv _ (by omega)⟩
    have h1 : flipCompletion v (1 : Completion k v n) = 1 := flipCompletion_list_prod []
    have hu : IsUnit (flipCompletion v R.val) :=
      ⟨⟨flipCompletion v R.val, flipCompletion v R⁻¹.val,
        by rw [← flipCompletion_mul', R.mul_inv, h1],
        by rw [← flipCompletion_mul', R.inv_mul, h1]⟩, rfl⟩
    exact hu.mul_right_cancel (by rw [mul_assoc, hR, ← h, hrel x A B hAB])

/-- `Ad_𝒦` extends to an automorphism of `D_n ⊗ D_n`, as on p.21: conjugation by the Cartan factor
maps the image of `D_n ⊗ D_n` onto itself by an algebra automorphism, which with
`cartanFactor_generators` is `Ad_𝒦` on the image of `D_q(𝔟) ⊗ D_q(𝔟)`. -/
theorem cartanFactor_conj_automorphism :
    ∃ Φ : DoubleTorus k v n ≃ₐ[k] DoubleTorus k v n, ∀ x,
      (cartanFactor (n := n) v).val * ofCompletion v (toCompletion v x) *
          (↑(cartanFactor (n := n) v)⁻¹ : CartanExtension k v n) =
        ofCompletion v (toCompletion v (Φ x)) := by
  obtain ⟨σ, hσ⟩ := exists_algEquiv_eq_adCartan (n := n) v
  exact ⟨σ, fun x => by rw [cartanFactor_conj, Units.mul_inv_cancel_right, hσ]⟩

/-- The Cartan factor is not `1`. -/
theorem cartanFactor_ne_one : (cartanFactor (n := 1) v).val ≠ 1 := fun h => by
  have h1 := cartanFactor_value v
  rw [h, one_mul, mul_one] at h1
  have h2 := toCompletion_injective v (ofCompletion_injective v 1 h1)
  simp only [mono, ← QuantumTorus.basis_apply] at h2
  have h3 := congrFun ((QuantumTorus.basis v (quiverForm (doubleMatrix 1))).injective h2)
    (Sum.inr vA)
  revert h3
  decide

/-- For `n = 1` the R-matrix is `Ψ^q` of the image of `E ⊗ F`, with its sign, followed on the right
by the Cartan factor, for every field and every `v`. -/
theorem universalRImage_one :
    universalRImage v *
        ((cartanFactor (n := 1) v)⁻¹ : (CartanExtension k v 1)ˣ).val =
      ofCompletion v (dilogSeries v (v ^ 2) (toCompletion v (mono v (var vA) (var vC) +
        mono v (var vA + var vB) (var vC) + mono v (var vA) (var vC + var vD) +
        mono v (var vA + var vB) (var vC + var vD)))) := by
  rw [universalRImage, Units.mul_inv_cancel_right, quasiRMatrix_one v]

/-- In the image of `U_q(sl₂)` the four dilogarithms of the products of a monomial of the image
of `E` with one of that of `F` stand left of the Cartan factor, in this order. -/
theorem universalRImage_image_one (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1)
    :
    universalRImage v =
      ofCompletion v
        (dilogSeries v (v ^ 2) (toCompletion v (mono v (var vA) (var vC))) *
          dilogSeries v (v ^ 2) (toCompletion v (mono v (var vA + var vB) (var vC))) *
          dilogSeries v (v ^ 2) (toCompletion v (mono v (var vA) (var vC + var vD))) *
          dilogSeries v (v ^ 2) (toCompletion v (mono v (var vA + var vB) (var vC + var vD)))) *
        (cartanFactor (n := 1) v).val := by
  rw [universalRImage, quasiRMatrix_image_one v hv]

end QuantumGroup.ClusterRealisation.UniversalRMatrixSanity

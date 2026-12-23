/-
Tests for the embedding of `D_q(𝔟)` in the quantum torus of the punctured disc.
-/
import Canon.Lemmas.QuantumGroup.BorelDouble.Triangular
import Canon.Lemmas.QuantumGroup.ClusterRealisation.EmbeddingValues
import Canon.QuantumGroup.ClusterRealisation.Embedding
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Data.Matrix.Basis

/-!
# Tests: the embedding of `D_q(𝔟)` in `D_n`

The generators have the values of p.13, with `√(-1)`, the inverses of the `K`s go to the
inverse monomials, and these values determine the map. It is injective where `q ^ 4 ≠ 1`, and at
`q = 1`, `n = 2` it is not, as `D_n` is then commutative and `D_q(𝔟)` is not.  The formulas hold
with ordered products for every `n`, the examples `n = 1`, `2` are written out in the variables of
the figures, and Faddeev's realisation comes back under the change of variables of p.29.
-/

namespace QuantumGroup.ClusterRealisation.EmbeddingSanity

open Cluster Skein

variable {k : Type*} [Field k] (v : kˣ) (I : {I : k // I * I = -1}) {n : ℕ}

/-- The value on a generator, read through the quotient map. -/
theorem embedding_generator (x : BorelDouble.Gen n) :
    (embedding v I).1 (BorelDouble.mk k (v ^ 2) n (FreeAlgebra.ι k x)) = embeddingGen v I x :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ x)

/-- `K i` and `K' i` go to the monomials of the whole `V`- and `Λ`-paths. -/
theorem embedding_K (i : Fin n) :
    (embedding v I).1 (BorelDouble.K k (v ^ 2) n i) =
        DiscTorus.monomial v (pathExponent false i (2 * (i : ℕ) + 3)) ∧
      (embedding v I).1 (BorelDouble.K' k (v ^ 2) n i) =
        DiscTorus.monomial v (pathExponent true i.rev (2 * (i.rev : ℕ) + 3)) :=
  ⟨embedding_generator v I (.K i), embedding_generator v I (.K' i)⟩

/-- The inverse of `K i` goes to the monomial of the negated exponent. -/
theorem embedding_Kinv (i : Fin n) :
    (embedding v I).1 (BorelDouble.Kinv k (v ^ 2) n i) = DiscTorus.monomial v (-exponentK i) ∧
      (embedding v I).1 (BorelDouble.K'inv k (v ^ 2) n i) = DiscTorus.monomial v (-exponentK' i) :=
  ⟨embedding_generator v I (.Kinv i), embedding_generator v I (.K'inv i)⟩

/-- `E i` and `F (θ i)` go to `√(-1)` times the sums along the `V`- and `Λ`-path of `i`. -/
theorem embedding_E_F (i : Fin n) :
    (embedding v I).1 (BorelDouble.E k (v ^ 2) n i) = (I : k) • pathImage v false i ∧
      (embedding v I).1 (BorelDouble.F k (v ^ 2) n i.rev) = (I : k) • pathImage v true i := by
  refine ⟨embedding_generator v I (.E i), (embedding_generator v I (.F i.rev)).trans ?_⟩
  rw [embeddingGen, imageF, Fin.rev_rev]

/-- Over `ℂ`, with `√(-1)` the imaginary unit, `E i` and `F (θ i)` go to the images of p.13. -/
theorem embedding_sqrt (w : ℂˣ) (i : Fin n) :
    (embedding w ⟨Complex.I, Complex.I_mul_I⟩).1 (BorelDouble.E ℂ (w ^ 2) n i) =
        Complex.I • pathImage w false i ∧
      (embedding w ⟨Complex.I, Complex.I_mul_I⟩).1 (BorelDouble.F ℂ (w ^ 2) n i.rev) =
        Complex.I • pathImage w true i :=
  embedding_E_F w ⟨Complex.I, Complex.I_mul_I⟩ i

/-- The map is injective where `q ^ 4 ≠ 1`. -/
theorem embedding_injective [NeZero n] (hv : (((v ^ 2 : kˣ) : k)) ^ 4 ≠ 1) :
    Function.Injective (embedding (n := n) v I).1 :=
  embedding_injective_of_ne v I hv

/-- The source's case: over `ℂ(v)`, with `v` the variable and `√(-1)` the imaginary unit, `q = v²`
is formal, so the map is an embedding. -/
theorem embedding_formal (v : (RatFunc ℂ)ˣ) (hv : (v : RatFunc ℂ) = RatFunc.X) (m : ℕ) :
    Transcendental ℤ ((v ^ 2 : (RatFunc ℂ)ˣ) : RatFunc ℂ) ∧
      Function.Injective (embedding (n := m) v ⟨RatFunc.C Complex.I,
        by rw [← map_mul, Complex.I_mul_I, map_neg, map_one]⟩).1 := by
  have h : Transcendental ℤ ((v ^ 2 : (RatFunc ℂ)ˣ) : RatFunc ℂ) := by
    rw [Units.val_pow_eq_pow_val, hv]
    exact ((RatFunc.transcendental_X (K := ℂ)).restrictScalars
      (FaithfulSMul.algebraMap_injective ℤ ℂ)).pow two_pos
  refine ⟨h, (embedding v _).2 ?_⟩
  convert h
  exact Subsingleton.elim _ _

/-- The products `K i K' i` go to central monomials, as the theorem of p.13 needs for the descent
to `U_q`. -/
theorem embedding_KK_central (i : Fin n) :
    (embedding v I).1 (BorelDouble.K k (v ^ 2) n i * BorelDouble.K' k (v ^ 2) n i) ∈
      Subalgebra.center k (DiscTorus k v n) := by
  rw [map_mul, show (embedding v I).1 (BorelDouble.K k (v ^ 2) n i) = imageK v i from
      embedding_generator v I (.K i),
    show (embedding v I).1 (BorelDouble.K' k (v ^ 2) n i) = imageK' v i from
      embedding_generator v I (.K' i)]
  exact (imageK_mul_imageK' v i).2

/-- An algebra map with these values on `E i`, `F i`, `K i` and `K' i` is the embedding. -/
theorem embedding_unique (ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n)
    (h : ∀ i, ι (BorelDouble.E k _ n i) = imageE v I i ∧ ι (BorelDouble.F k _ n i) = imageF v I i ∧
      ι (BorelDouble.K k _ n i) = imageK v i ∧ ι (BorelDouble.K' k _ n i) = imageK' v i) :
    ι = (embedding v I).1 := by
  have hinv : ∀ {a b c : BorelDouble k (v ^ 2) n}, b * a = 1 → a * c = 1 →
      ι a = (embedding v I).1 a → ι b = (embedding v I).1 c := by
    intro a b c h₁ h₂ h₃
    refine left_inv_eq_right_inv (a := ι a) ?_ ?_
    · rw [← map_mul, h₁, map_one]
    · rw [h₃, ← map_mul, h₂, map_one]
  have hrel : ∀ {a b : FreeAlgebra k (BorelDouble.Gen n)}, BorelDouble.Rel k (v ^ 2) n a b →
      BorelDouble.mk k (v ^ 2) n a = BorelDouble.mk k (v ^ 2) n b :=
    fun r => RingQuot.mkAlgHom_rel k r
  refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun g => ?_))
  change ι (BorelDouble.mk k _ n (FreeAlgebra.ι k g)) =
    (embedding v I).1 (BorelDouble.mk k _ n (FreeAlgebra.ι k g))
  cases g with
  | E i => exact (h i).1.trans (embedding_generator v I (.E i)).symm
  | F i => exact (h i).2.1.trans (embedding_generator v I (.F i)).symm
  | K i => exact (h i).2.2.1.trans (embedding_generator v I (.K i)).symm
  | K' i => exact (h i).2.2.2.trans (embedding_generator v I (.K' i)).symm
  | Kinv i =>
    exact hinv (a := BorelDouble.K k _ n i)
      ((map_mul _ _ _).symm.trans ((hrel (BorelDouble.Rel.Kinv_K i)).trans (map_one _)))
      ((map_mul _ _ _).symm.trans ((hrel (BorelDouble.Rel.K_Kinv i)).trans (map_one _)))
      ((h i).2.2.1.trans (embedding_generator v I (.K i)).symm)
  | K'inv i =>
    exact hinv (a := BorelDouble.K' k _ n i)
      ((map_mul _ _ _).symm.trans ((hrel (BorelDouble.Rel.K'inv_K' i)).trans (map_one _)))
      ((map_mul _ _ _).symm.trans ((hrel (BorelDouble.Rel.K'_K'inv i)).trans (map_one _)))
      ((h i).2.2.2.trans (embedding_generator v I (.K' i)).symm)

/-- With the signs `1`, `-1` for the two `√(-1)` the map has the values of p.13 up to these signs. -/
theorem signedHom_eq (i : Fin n) :
    signedHom v (BorelDouble.E k (v ^ 2) n i) = pathImage v false i ∧
      signedHom v (BorelDouble.F k (v ^ 2) n i.rev) = -pathImage v true i ∧
      signedHom v (BorelDouble.K k (v ^ 2) n i) = imageK v i ∧
      signedHom v (BorelDouble.K' k (v ^ 2) n i) = imageK' v i :=
  ⟨(signedHom_values v i).1.trans (one_smul k _),
    by rw [(signedHom_values v i.rev).2.1, Fin.rev_rev, neg_one_smul],
    (signedHom_values v i).2.2⟩

/-- The map with the signs is injective where `q ^ 2` is neither `1` nor `-1`. -/
theorem signedHom_injective [NeZero n] (h1 : ((v ^ 2 : kˣ) : k) ^ 2 ≠ 1)
    (h2 : ((v ^ 2 : kˣ) : k) ^ 2 ≠ -1) : Function.Injective (signedHom (n := n) v) :=
  (embedding_of_hom h1 h2 (signedHom v) fun i => ⟨(signedHom_values v i).1.trans (one_smul k _),
    (signedHom_values v i).2.1.trans (neg_one_smul k _), (signedHom_values v i).2.2⟩).1

/-- The matrix units `e₁₂`, `e₂₃` on the two `E`s, `0` on the `F`s, `1` on every `K`, `K'`. -/
def matrixValue : BorelDouble.Gen 2 → Matrix (Fin 3) (Fin 3) ℂ
  | .E i => if i = 0 then Matrix.single 0 1 1 else Matrix.single 1 2 1
  | .F _ => 0
  | _ => 1

/-- At `q = 1` and `n = 2` the map is not injective: the two `E`s do not commute, their images do. -/
theorem embedding_not_injective_one_two :
    ¬ Function.Injective (embedding (k := ℂ) (n := 2) 1 ⟨Complex.I, Complex.I_mul_I⟩).1 := by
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
  intro hinj
  have h : BorelDouble.E ℂ ((1 : ℂˣ) ^ 2) 2 0 * BorelDouble.E ℂ _ 2 1 =
      BorelDouble.E ℂ _ 2 1 * BorelDouble.E ℂ _ 2 0 := hinj (by
    rw [map_mul, map_mul, (embedding_E_F 1 _ 0).1, (embedding_E_F 1 _ 1).1, smul_mul_smul_comm,
      smul_mul_smul_comm]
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

/-- The variable `X u` of a vertex. -/
noncomputable def var (u : DiscVertex n) : DiscTorus k v n :=
  DiscTorus.monomial v (Pi.single u 1)

/-- A variable multiplied on the right onto a monomial against which the form is `-2`, times `q`,
is the monomial of the sum. -/
theorem q_smul_monomial_mul_var (a : DiscVertex n → ℤ) (u : DiscVertex n)
    (h : quiverForm (discMatrix n) a (Pi.single u 1) = -2) :
    ((v ^ 2 : kˣ) : k) • (DiscTorus.monomial v a * var v u) =
      DiscTorus.monomial v (a + Pi.single u 1) := by
  simp [var, DiscTorus.monomial, QuantumTorus.e_mul_e, h, smul_smul]

/-- A piece of a path pairs to `-2` with the next vertex. -/
theorem form_piece_next (s : Bool) (i : Fin n) {j : ℕ} (hj : j + 1 < 2 * i + 3) :
    quiverForm (discMatrix n) (pathExponent s i (j + 1))
      (Pi.single (pathVertex s i ⟨j + 1, hj⟩) 1) = -2 := by
  have h1 := form_pathExponent_self s i (J := j) (J' := j + 1) (by omega) (by omega)
  have h2 : quiverForm (discMatrix n) (pathExponent s i (j + 1)) (pathExponent s i (j + 1)) = 0 := by
    have := form_discMatrix_swap (pathExponent s i (j + 1)) (pathExponent s i (j + 1))
    omega
  rw [pathExponent_succ s i hj, map_add, h2, zero_add] at h1
  exact h1

/-- The ordered product of the variables of the first `j + 1` vertices of a path, times `q ^ j`,
is the monomial of their exponents. -/
theorem ordered_product (s : Bool) (i : Fin n) :
    ∀ (j : ℕ) (hj : j < 2 * (i : ℕ) + 3),
      ((v ^ 2 : kˣ) : k) ^ j •
          (List.ofFn fun l : Fin (j + 1) => var v (pathVertex s i ⟨l, l.2.trans_le hj⟩)).prod =
        DiscTorus.monomial v (pathExponent s i (j + 1))
  | 0, hj => by
    simp [pathExponent_succ s i hj, pathExponent_zero, var]
  | j + 1, hj => by
    rw [List.ofFn_succ', List.prod_concat, pow_succ', mul_smul, ← smul_mul_assoc]
    refine (congrArg (fun x => ((v ^ 2 : kˣ) : k) • (x * _))
      (ordered_product s i j (by omega))).trans ?_
    exact (q_smul_monomial_mul_var v _ _ (form_piece_next s i hj)).trans
      (congrArg _ (pathExponent_succ s i hj).symm)

/-- The sum along a path, written with ordered products of the variables. -/
theorem pathImage_ordered (s : Bool) (i : Fin n) :
    pathImage v s i = ∑ j : Fin (2 * (i : ℕ) + 2), ((v ^ 2 : kˣ) : k) ^ (j : ℕ) •
      (List.ofFn fun l : Fin (j + 1) =>
        var v (pathVertex s i ⟨l, l.2.trans_le (j.2.trans (by omega))⟩)).prod := by
  rw [Finset.sum_congr rfl fun (j : Fin _) _ => ordered_product v s i j (j.2.trans (by omega)),
    pathImage]
  refine (Finset.sum_bij' (fun j _ => j.1 + 1) (fun m hm => ⟨m - 1, by simp at hm; omega⟩)
    ?_ ?_ ?_ ?_ ?_).symm <;> simp [DiscTorus.monomial] <;> omega

/-- The two displayed formulas of the theorem for every `n`: `E` and `F` go to `√(-1)` times the
sums of the ordered products along the paths, the product of `j + 1` variables carrying `q ^ j`. -/
theorem embedding_E_F_ordered (i : Fin n) :
    (embedding v I).1 (BorelDouble.E k (v ^ 2) n i) =
        (I : k) • ∑ j : Fin (2 * (i : ℕ) + 2), ((v ^ 2 : kˣ) : k) ^ (j : ℕ) •
          (List.ofFn fun l : Fin (j + 1) =>
            var v (pathVertex false i ⟨l, l.2.trans_le (j.2.trans (by omega))⟩)).prod ∧
      (embedding v I).1 (BorelDouble.F k (v ^ 2) n i.rev) =
        (I : k) • ∑ j : Fin (2 * (i : ℕ) + 2), ((v ^ 2 : kˣ) : k) ^ (j : ℕ) •
          (List.ofFn fun l : Fin (j + 1) =>
            var v (pathVertex true i ⟨l, l.2.trans_le (j.2.trans (by omega))⟩)).prod := by
  rw [← pathImage_ordered, ← pathImage_ordered]
  exact embedding_E_F v I i

/-- The other two formulas: `K` and `K'` go to the ordered products of the whole paths, `i'` the
number of the node from `1`, times `q ^ (2 i')`. -/
theorem embedding_K_ordered (i : Fin n) :
    (embedding v I).1 (BorelDouble.K k (v ^ 2) n i) = ((v ^ 2 : kˣ) : k) ^ (2 * (i : ℕ) + 2) •
        (List.ofFn fun l : Fin (2 * (i : ℕ) + 3) => var v (pathVertex false i l)).prod ∧
      (embedding v I).1 (BorelDouble.K' k (v ^ 2) n i.rev) =
        ((v ^ 2 : kˣ) : k) ^ (2 * (i : ℕ) + 2) •
          (List.ofFn fun l : Fin (2 * (i : ℕ) + 3) => var v (pathVertex true i l)).prod := by
  refine ⟨(embedding_K v I i).1.trans (ordered_product v false i _ (by omega)).symm,
    (embedding_K v I i.rev).2.trans ?_⟩
  rw [Fin.rev_rev]
  exact (ordered_product v true i _ (by omega)).symm

/-- Two variables nested as in the examples. -/
theorem nested_two (a b : DiscVertex n)
    (h : quiverForm (discMatrix n) (Pi.single a 1) (Pi.single b 1) = -2) :
    var v a * (1 + ((v ^ 2 : kˣ) : k) • var v b) =
      DiscTorus.monomial v (Pi.single a 1) +
        DiscTorus.monomial v (Pi.single a 1 + Pi.single b 1) := by
  rw [mul_add, mul_one, mul_smul_comm, ← q_smul_monomial_mul_var v _ b h]
  rfl

/-- Four variables nested as in the examples. -/
theorem nested_four (a b c d : DiscVertex n)
    (h₁ : quiverForm (discMatrix n) (Pi.single a 1) (Pi.single b 1) = -2)
    (h₂ : quiverForm (discMatrix n) (Pi.single a 1 + Pi.single b 1) (Pi.single c 1) = -2)
    (h₃ : quiverForm (discMatrix n) (Pi.single a 1 + Pi.single b 1 + Pi.single c 1)
      (Pi.single d 1) = -2) :
    let q := ((v ^ 2 : kˣ) : k)
    var v a * (1 + q • (var v b * (1 + q • (var v c * (1 + q • var v d))))) =
      DiscTorus.monomial v (Pi.single a 1) +
        DiscTorus.monomial v (Pi.single a 1 + Pi.single b 1) +
        DiscTorus.monomial v (Pi.single a 1 + Pi.single b 1 + Pi.single c 1) +
        DiscTorus.monomial v (Pi.single a 1 + Pi.single b 1 + Pi.single c 1 + Pi.single d 1) := by
  intro q
  rw [← q_smul_monomial_mul_var v _ d h₃, ← q_smul_monomial_mul_var v _ c h₂,
    ← q_smul_monomial_mul_var v _ b h₁, show DiscTorus.monomial v (Pi.single a 1) = var v a from rfl]
  simp only [q, mul_add, mul_one, smul_add, mul_smul_comm, smul_mul_assoc, mul_assoc, smul_smul,
    add_assoc]

/-- The vertices `1, …, 4` of the figure of `D_1`: left, bottom, right, top. -/
def oneVertex : Fin 4 → DiscVertex 1 :=
  ![⟨false, .of 0 1 1 (by decide), by decide⟩, ⟨false, .of 1 1 0 (by decide), by decide⟩,
    ⟨true, .of 0 1 1 (by decide), by decide⟩, ⟨true, .of 1 1 0 (by decide), by decide⟩]

/-- The variables `X_1, …, X_4` of the figure of `D_1`, counted from `0`. -/
noncomputable def oneVar (a : Fin 4) : DiscTorus k v 1 := var v (oneVertex a)

/-- The vertices `1, …, 10` of the figure of `D_2`. -/
def twoVertex : Fin 10 → DiscVertex 2 :=
  ![⟨false, .of 0 2 1 (by decide), by decide⟩, ⟨false, .of 1 2 0 (by decide), by decide⟩,
    ⟨true, .of 0 1 2 (by decide), by decide⟩, ⟨false, .of 0 1 2 (by decide), by decide⟩,
    ⟨false, .of 1 1 1 (by decide), by decide⟩, ⟨false, .of 2 1 0 (by decide), by decide⟩,
    ⟨true, .of 1 1 1 (by decide), by decide⟩, ⟨true, .of 0 2 1 (by decide), by decide⟩,
    ⟨true, .of 1 2 0 (by decide), by decide⟩, ⟨true, .of 2 1 0 (by decide), by decide⟩]

/-- The variables `X_1, …, X_10` of the figure of `D_2`, counted from `0`. -/
noncomputable def twoVar (a : Fin 10) : DiscTorus k v 2 := var v (twoVertex a)

/-- For `n = 1`, `E` goes to `√(-1) X_1 (1 + q X_2)`. -/
theorem embedding_E_one :
    (embedding v I).1 (BorelDouble.E k (v ^ 2) 1 0) =
      (I : k) • (oneVar v 0 * (1 + ((v ^ 2 : kˣ) : k) • oneVar v 1)) := by
  rw [(embedding_E_F v I 0).1, oneVar, oneVar, nested_two v _ _ (by decide +kernel), pathImage,
    show Finset.Icc 1 (2 * ((0 : Fin 1) : ℕ) + 2) = {1, 2} by decide,
    Finset.sum_pair (by decide),
    show pathExponent false (0 : Fin 1) 1 = Pi.single (oneVertex 0) 1 by decide +kernel,
    show pathExponent false (0 : Fin 1) 2 =
      Pi.single (oneVertex 0) 1 + Pi.single (oneVertex 1) 1 by decide +kernel]
  rfl

/-- For `n = 1`, `F` goes to `√(-1) X_3 (1 + q X_4)`. -/
theorem embedding_F_one :
    (embedding v I).1 (BorelDouble.F k (v ^ 2) 1 0) =
      (I : k) • (oneVar v 2 * (1 + ((v ^ 2 : kˣ) : k) • oneVar v 3)) := by
  rw [show (0 : Fin 1) = Fin.rev 0 by decide, (embedding_E_F v I 0).2, oneVar, oneVar,
    nested_two v _ _ (by decide +kernel), pathImage,
    show Finset.Icc 1 (2 * ((0 : Fin 1) : ℕ) + 2) = {1, 2} by decide,
    Finset.sum_pair (by decide),
    show pathExponent true (0 : Fin 1) 1 = Pi.single (oneVertex 2) 1 by decide +kernel,
    show pathExponent true (0 : Fin 1) 2 =
      Pi.single (oneVertex 2) 1 + Pi.single (oneVertex 3) 1 by decide +kernel]
  rfl

/-- Faddeev's four elements, by the change of variables of p.29: `X_1`, `q X_1 X_2`, `X_3` and
`q X_3 X_4`. -/
noncomputable def faddeev : Fin 4 → DiscTorus k v 1 :=
  ![oneVar v 0, ((v ^ 2 : kˣ) : k) • (oneVar v 0 * oneVar v 1), oneVar v 2,
    ((v ^ 2 : kˣ) : k) • (oneVar v 2 * oneVar v 3)]

/-- The exponents of Faddeev's four elements. -/
def faddeevExponent : Fin 4 → DiscVertex 1 → ℤ :=
  ![Pi.single (oneVertex 0) 1, Pi.single (oneVertex 0) 1 + Pi.single (oneVertex 1) 1,
    Pi.single (oneVertex 2) 1, Pi.single (oneVertex 2) 1 + Pi.single (oneVertex 3) 1]

/-- Faddeev's elements are monomials in Weyl order. -/
theorem faddeev_eq (a : Fin 4) : faddeev v a = DiscTorus.monomial v (faddeevExponent a) := by
  fin_cases a
  · rfl
  · exact q_smul_monomial_mul_var v _ _ (by decide +kernel)
  · rfl
  · exact q_smul_monomial_mul_var v _ _ (by decide +kernel)

/-- They satisfy Faddeev's relations: neighbours in the cyclic order `q ^ (-2)`-commute and
opposite ones commute. -/
theorem faddeev_relations (a : Fin 4) :
    faddeev v a * faddeev v (a + 1) =
        (((v ^ 2) ^ (-2 : ℤ) : kˣ) : k) • (faddeev v (a + 1) * faddeev v a) ∧
      faddeev v a * faddeev v (a + 2) = faddeev v (a + 2) * faddeev v a := by
  have h : ∀ a : Fin 4, quiverForm (discMatrix 1) (faddeevExponent a) (faddeevExponent (a + 1)) -
      quiverForm (discMatrix 1) (faddeevExponent (a + 1)) (faddeevExponent a) = -4 ∧
    quiverForm (discMatrix 1) (faddeevExponent a) (faddeevExponent (a + 2)) -
      quiverForm (discMatrix 1) (faddeevExponent (a + 2)) (faddeevExponent a) = 0 := by
    decide +kernel
  simp only [faddeev_eq, DiscTorus.monomial]
  constructor
  · rw [QuantumTorus.e_mul_e_comm, (h a).1, show (v ^ 2) ^ (-2 : ℤ) = v ^ (-4 : ℤ) by group]
  · rw [QuantumTorus.e_mul_e_comm, (h a).2, zpow_zero, Units.val_one, one_smul]

/-- Faddeev's realisation is recovered: `E ↦ √(-1) (w₁ + w₂)`, `F ↦ √(-1) (w₃ + w₄)`,
`K ↦ q w₂ w₃`, `K' ↦ q w₄ w₁`. -/
theorem embedding_faddeev :
    (embedding v I).1 (BorelDouble.E k (v ^ 2) 1 0) =
        (I : k) • (faddeev v 0 + faddeev v 1) ∧
      (embedding v I).1 (BorelDouble.F k (v ^ 2) 1 0) =
        (I : k) • (faddeev v 2 + faddeev v 3) ∧
      (embedding v I).1 (BorelDouble.K k (v ^ 2) 1 0) =
        ((v ^ 2 : kˣ) : k) • (faddeev v 1 * faddeev v 2) ∧
      (embedding v I).1 (BorelDouble.K' k (v ^ 2) 1 0) =
        ((v ^ 2 : kˣ) : k) • (faddeev v 3 * faddeev v 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [embedding_E_one, mul_add, mul_one, mul_smul_comm]
    rfl
  · rw [embedding_F_one, mul_add, mul_one, mul_smul_comm]
    rfl
  · rw [faddeev_eq v 1]
    refine (embedding_K v I 0).1.trans ((congrArg _ ?_).trans
      (q_smul_monomial_mul_var v _ _ ?_).symm) <;> decide +kernel
  · rw [faddeev_eq v 3]
    refine (embedding_K v I 0).2.trans ((congrArg _ ?_).trans
      (q_smul_monomial_mul_var v _ _ ?_).symm) <;> decide +kernel

/-- The example for `n = 2`: `E_1`, `E_2`, `F_1` and `F_2`. -/
theorem embedding_two :
    let q := ((v ^ 2 : kˣ) : k)
    let X := twoVar v
    (embedding v I).1 (BorelDouble.E k (v ^ 2) 2 0) = (I : k) • (X 0 * (1 + q • X 1)) ∧
      (embedding v I).1 (BorelDouble.E k (v ^ 2) 2 1) =
        (I : k) • (X 3 * (1 + q • (X 4 * (1 + q • (X 5 * (1 + q • X 6)))))) ∧
      (embedding v I).1 (BorelDouble.F k (v ^ 2) 2 0) =
        (I : k) • (X 2 * (1 + q • (X 6 * (1 + q • (X 9 * (1 + q • X 4)))))) ∧
      (embedding v I).1 (BorelDouble.F k (v ^ 2) 2 1) = (I : k) • (X 7 * (1 + q • X 8)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [twoVar]
  · rw [(embedding_E_F v I 0).1, nested_two v _ _ (by decide +kernel), pathImage,
      show Finset.Icc 1 (2 * ((0 : Fin 2) : ℕ) + 2) = {1, 2} by decide,
      Finset.sum_pair (by decide),
      show pathExponent false (0 : Fin 2) 1 = Pi.single (twoVertex 0) 1 by decide +kernel,
      show pathExponent false (0 : Fin 2) 2 =
        Pi.single (twoVertex 0) 1 + Pi.single (twoVertex 1) 1 by decide +kernel]
    rfl
  · rw [(embedding_E_F v I 1).1, nested_four v _ _ _ _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel), pathImage,
      show Finset.Icc 1 (2 * ((1 : Fin 2) : ℕ) + 2) = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      show pathExponent false (1 : Fin 2) 1 = Pi.single (twoVertex 3) 1 by decide +kernel,
      show pathExponent false (1 : Fin 2) 2 =
        Pi.single (twoVertex 3) 1 + Pi.single (twoVertex 4) 1 by decide +kernel,
      show pathExponent false (1 : Fin 2) 3 = Pi.single (twoVertex 3) 1 +
        Pi.single (twoVertex 4) 1 + Pi.single (twoVertex 5) 1 by decide +kernel,
      show pathExponent false (1 : Fin 2) 4 = Pi.single (twoVertex 3) 1 +
        Pi.single (twoVertex 4) 1 + Pi.single (twoVertex 5) 1 + Pi.single (twoVertex 6) 1 by
          decide +kernel]
    simp [DiscTorus.monomial, add_assoc]
  · rw [show (0 : Fin 2) = Fin.rev 1 by decide, (embedding_E_F v I 1).2,
      nested_four v _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel), pathImage,
      show Finset.Icc 1 (2 * ((1 : Fin 2) : ℕ) + 2) = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      show pathExponent true (1 : Fin 2) 1 = Pi.single (twoVertex 2) 1 by decide +kernel,
      show pathExponent true (1 : Fin 2) 2 =
        Pi.single (twoVertex 2) 1 + Pi.single (twoVertex 6) 1 by decide +kernel,
      show pathExponent true (1 : Fin 2) 3 = Pi.single (twoVertex 2) 1 +
        Pi.single (twoVertex 6) 1 + Pi.single (twoVertex 9) 1 by decide +kernel,
      show pathExponent true (1 : Fin 2) 4 = Pi.single (twoVertex 2) 1 +
        Pi.single (twoVertex 6) 1 + Pi.single (twoVertex 9) 1 + Pi.single (twoVertex 4) 1 by
          decide +kernel]
    simp [DiscTorus.monomial, add_assoc]
  · rw [show (1 : Fin 2) = Fin.rev 0 by decide, (embedding_E_F v I 0).2,
      nested_two v _ _ (by decide +kernel), pathImage,
      show Finset.Icc 1 (2 * ((0 : Fin 2) : ℕ) + 2) = {1, 2} by decide,
      Finset.sum_pair (by decide),
      show pathExponent true (0 : Fin 2) 1 = Pi.single (twoVertex 7) 1 by decide +kernel,
      show pathExponent true (0 : Fin 2) 2 =
        Pi.single (twoVertex 7) 1 + Pi.single (twoVertex 8) 1 by decide +kernel]
    rfl

/-- For `n = 2`, the products of the theorem's formulas for the `K`s on the variables of the
figure. -/
theorem embedding_K_two :
    let q := ((v ^ 2 : kˣ) : k)
    let X := twoVar v
    (embedding v I).1 (BorelDouble.K k (v ^ 2) 2 0) = q ^ 2 • (X 0 * X 1 * X 2) ∧
      (embedding v I).1 (BorelDouble.K k (v ^ 2) 2 1) = q ^ 4 • (X 3 * X 4 * X 5 * X 6 * X 7) ∧
      (embedding v I).1 (BorelDouble.K' k (v ^ 2) 2 1) = q ^ 2 • (X 7 * X 8 * X 3) ∧
      (embedding v I).1 (BorelDouble.K' k (v ^ 2) 2 0) =
        q ^ 4 • (X 2 * X 6 * X 9 * X 4 * X 0) := by
  have h0 : List.ofFn (pathVertex (n := 2) false 0) = List.map twoVertex [0, 1, 2] := by
    decide +kernel
  have h1 : List.ofFn (pathVertex (n := 2) false 1) = List.map twoVertex [3, 4, 5, 6, 7] := by
    decide +kernel
  have h2 : List.ofFn (pathVertex (n := 2) true 0) = List.map twoVertex [7, 8, 3] := by
    decide +kernel
  have h3 : List.ofFn (pathVertex (n := 2) true 1) = List.map twoVertex [2, 6, 9, 4, 0] := by
    decide +kernel
  refine ⟨(embedding_K_ordered v I 0).1.trans ?_, (embedding_K_ordered v I 1).1.trans ?_,
    (show BorelDouble.K' k (v ^ 2) 2 1 = BorelDouble.K' k (v ^ 2) 2 (Fin.rev 0) from rfl) ▸
      (embedding_K_ordered v I 0).2.trans ?_,
    (show BorelDouble.K' k (v ^ 2) 2 0 = BorelDouble.K' k (v ^ 2) 2 (Fin.rev 1) from rfl) ▸
      (embedding_K_ordered v I 1).2.trans ?_⟩
  all_goals
    rw [show ∀ (s : Bool) (i : Fin 2), (List.ofFn fun l => var v (pathVertex s i l)) =
      (List.ofFn (pathVertex s i)).map (var v) from fun s i => List.ofFn_comp' _ _]
  · rw [h0]; simp [twoVar, mul_assoc]
  · rw [h1]; simp [twoVar, mul_assoc]
  · rw [h2]; simp [twoVar, mul_assoc]
  · rw [h3]; simp [twoVar, mul_assoc]

/-- For `n = 1` `K` goes to the monomial of `X_1 X_2 X_3`. -/
theorem embedding_K_one :
    (embedding v I).1 (BorelDouble.K k (v ^ 2) 1 0) = DiscTorus.monomial v
      (Pi.single (oneVertex 0) 1 + Pi.single (oneVertex 1) 1 + Pi.single (oneVertex 2) 1) :=
  (embedding_K v I 0).1.trans (congrArg (DiscTorus.monomial v) (by decide +kernel))

end QuantumGroup.ClusterRealisation.EmbeddingSanity

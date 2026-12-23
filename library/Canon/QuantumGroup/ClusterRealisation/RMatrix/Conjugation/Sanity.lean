/-
Tests for conjugation by the R-matrix.
-/
import Canon.Lemmas.FurtherTheory.ClusterRealisation.AdRMatrix
import Canon.Lemmas.FurtherTheory.ClusterRealisation.CoproductIntertwining
import Canon.QuantumGroup.ClusterRealisation.RMatrix.Conjugation
import Canon.QuantumGroup.ClusterRealisation.UniversalRMatrix.Sanity

/-!
# Tests: conjugation by the R-matrix

In the extension by the Cartan factor it is the conjugation by the universal R-matrix, and the only
map with this property.  For every `n` it carries every coproduct to the opposite coproduct, as
conjugation by a universal R-matrix must; so it fixes those of `K i` and `K' i`.  It moves monomials
up in degree.
-/

namespace FurtherTheory.ClusterRealisation.ConjugationSanity

open Cluster Skein HahnSeries TensorProduct QuasiRFactorisation NoncommutativeDilog
open QuantumGroup QuantumGroup.ClusterRealisation
open QuantumGroup.ClusterRealisation.RMatrixSanity
open QuantumGroup.ClusterRealisation.UniversalRMatrixSanity

variable {k : Type*} [Field k] {v : kˣ} {n : ℕ}

/-- Conjugation by the quasi R-matrix follows that by the Cartan factor, `Ad_R x · R̄ = R̄ · Ad_𝒦 x`:
it is the composite of the two. -/
theorem adRMatrix_mul_quasi (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) (x : DoubleTorus k v n) :
    adRMatrix v hv x * quasiRMatrix v = quasiRMatrix v * toCompletion v (adCartan v x) :=
  adRMatrix_mul_quasiRMatrix hv x

/-- The values at the first variables of the `i`-th paths, which are frozen: up to conjugation by the
quasi R-matrix, that of the left factor gets `K' i` on the right, and that of the right factor gets
`(K i)⁻¹` on the left. -/
theorem adRMatrix_frozen (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) (i : Fin n) :
    adRMatrix v hv (mono v (var (pathVertex false i 0)) 0) * quasiRMatrix v =
        quasiRMatrix v * toCompletion v (mono v (var (pathVertex false i 0)) (exponentK' i)) ∧
      adRMatrix v hv (mono v 0 (var (pathVertex false i 0))) * quasiRMatrix v =
        quasiRMatrix v * toCompletion v (mono v (-exponentK i) (var (pathVertex false i 0))) := by
  obtain ⟨h, h', -⟩ := adCartan_path_values (v := v) i
  exact ⟨h ▸ adRMatrix_mul_quasi hv _, h' ▸ adRMatrix_mul_quasi hv _⟩

/-- It is conjugation by the universal R-matrix: `R x = Ad_R x R` in the extension. -/
theorem universalRImage_mul (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) (x : DoubleTorus k v n) :
    universalRImage v * ofCompletion v (toCompletion v x) =
      ofCompletion v (adRMatrix v hv x) * universalRImage v :=
  universalRImage_mul_ofCompletion hv x

/-- Nothing else has this property. -/
theorem adRMatrix_unique (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) (x : DoubleTorus k v n)
    (y : Completion k v n)
    (h : universalRImage v * ofCompletion v (toCompletion v x) =
      ofCompletion v y * universalRImage v) :
    y = adRMatrix v hv x := by
  have hu : IsUnit (universalRImage (n := n) v) :=
    ((isUnit_quasiRMatrix_image (isGeneric_sq hv)).map (ofCompletion v)).mul (Units.isUnit _)
  rw [universalRImage_mul hv] at h
  exact (ofCompletion_injective v n (hu.mul_right_cancel h)).symm

/-- It is a map of algebras, the identity on scalars. -/
theorem adRMatrix_scalar (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) (c : k)
    (x y : DoubleTorus k v n) :
    adRMatrix v hv (algebraMap k _ c + x * y) =
      algebraMap k _ c + adRMatrix v hv x * adRMatrix v hv y := by
  rw [map_add, map_mul, AlgHom.commutes]

/-- The images of `K i` and `K' i` in both factors commute with the pairs of path products. -/
theorem form_pairExponents_grouplike {c : DiscVertex n ⊕ DiscVertex n → ℤ}
    (hc : c ∈ pairExponents n) (i : Fin n) :
    quiverForm (doubleMatrix n) c (Sum.elim (exponentK i) (exponentK i)) = 0 ∧
      quiverForm (doubleMatrix n) c (Sum.elim (exponentK' i) (exponentK' i)) = 0 := by
  simp only [pairExponents, List.mem_flatMap, List.mem_map, List.mem_range'_1] at hc
  obtain ⟨p, hp, j, hj, rfl⟩ := hc
  rw [mem_pathWord] at hp
  have hlt := p.1.isLt
  have hw : pathWeight n (pathExponent false p.1.rev j) +
      pathWeight n (pathExponent true p.1 p.2) = 0 := by
    rw [pathWeight_pathExponent false p.1.rev (by omega),
      pathWeight_pathExponent true p.1 (by omega), pieceWeight, pieceWeight]
    rw [Fin.val_rev] at *
    simp [(by omega : 0 < j), (by omega : j ≤ 2 * (n - ((p.1 : ℕ) + 1)) + 2), hp.2,
      (by omega : 0 < p.2)]
  have hsum : ∀ l, pathWeight n (pathExponent true p.1 p.2) l =
      -pathWeight n (pathExponent false p.1.rev j) l := fun l => by
    have := congrFun hw l
    simp only [Pi.add_apply, Pi.zero_apply] at this
    omega
  constructor <;> rw [form_doubleMatrix]
  · rw [form_discMatrix_swap (exponentK i), form_exponentK_eq,
      form_discMatrix_swap (exponentK i), form_exponentK_eq]
    simp [hsum]
  · rw [form_discMatrix_swap (exponentK' i), form_exponentK'_eq,
      form_discMatrix_swap (exponentK' i), form_exponentK'_eq]
    simp [hsum]

/-- An exponent that the pairs do not see passes the quasi R-matrix. -/
theorem commute_quasiRMatrix (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1)
    (a : DiscVertex n ⊕ DiscVertex n → ℤ)
    (h : ∀ c ∈ pairExponents n, quiverForm (doubleMatrix n) c a = 0) :
    Commute (quasiRMatrix v) (toCompletion v (QuantumTorus.e v _ a)) := by
  have hq := isGeneric_sq hv
  rw [quasiRMatrix_image_eq_prod hq]
  refine Commute.list_prod_left _ _ fun z hz => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz
  have hpos := totalDegree_pairExponents_pos hc
  rw [dilogSeries_toCompletion_e hq hpos, toCompletion_eq_torusToHahn, torusToHahn_e]
  have := hahnDilog_mul_hahnMono_nonneg (t := v) (m := 0) form_doubleMatrix_swap hq.pow_ne_one
    hpos (a := a) (by simpa using h c hc)
  simpa [Commute, SemiconjBy, hahnMono] using this

/-- For every `n` conjugation by the R-matrix fixes the coproducts `K i ⊗ K i`, `K' i ⊗ K' i`,
which equal their opposites. -/
theorem adRMatrix_comul_K (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) (i : Fin n) :
    adRMatrix v hv (mono v (exponentK i) (exponentK i)) =
        toCompletion v (mono v (exponentK i) (exponentK i)) ∧
      adRMatrix v hv (mono v (exponentK' i) (exponentK' i)) =
        toCompletion v (mono v (exponentK' i) (exponentK' i)) := by
  have hfix : ∀ a b, pathWeight n a = 0 → pathWeight n b = 0 →
      adCartan v (mono v a b) = mono v a b := fun a b ha hb => by
    rw [mono, adCartan, ← QuantumTorus.basis_apply, Module.Basis.constr_basis, cartanShift_eq,
      Sum.elim_comp_inl, Sum.elim_comp_inr, ha, hb, QuantumTorus.basis_apply]
    simp
  have hR := isUnit_quasiRMatrix_image (n := n) (isGeneric_sq hv)
  constructor <;> refine hR.mul_right_cancel ?_ <;> rw [adRMatrix_mul_quasi hv]
  · rw [hfix _ _ (pathWeight_exponentK i) (pathWeight_exponentK i)]
    exact commute_quasiRMatrix hv _ fun c hc => (form_pairExponents_grouplike hc i).1
  · rw [hfix _ _ (pathWeight_exponentK' i) (pathWeight_exponentK' i)]
    exact commute_quasiRMatrix hv _ fun c hc => (form_pairExponents_grouplike hc i).2

/-- Two maps of algebras that agree at an invertible element agree at its inverse. -/
theorem map_inverse {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B] {f g : A →ₐ[k] B}
    {a b : A} (h : a * b = 1) (h' : b * a = 1) (e : f a = g a) : f b = g b := by
  rw [← mul_one (f b), ← map_one g, ← h, map_mul, ← e, ← mul_assoc, ← map_mul, h', map_one,
    one_mul]

/-- For every `n` conjugation by the R-matrix carries the coproduct of every element of `D_q(𝔟)` to
the opposite coproduct, `R Δ(x) R⁻¹ = Δᵒᵖ(x)`, the defining property of a universal R-matrix. -/
theorem adRMatrix_comul (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) (x : BorelDouble k (v ^ 2) n) :
    adRMatrix v hv (tensorEmbedding v (signedHom v) (BorelDouble.comul k (v ^ 2) n x)) =
      toCompletion v (QuantumGroup.ClusterRealisation.flip v
        (tensorEmbedding v (signedHom v) (BorelDouble.comul k (v ^ 2) n x))) := by
  have hq := isGeneric_sq hv
  have hR := isUnit_quasiRMatrix_image (n := n) hq
  let D := (tensorEmbedding v (signedHom v)).comp (BorelDouble.comul k (v ^ 2) n)
  let f := (adRMatrix v hv).comp D
  let g := ((toCompletion v).comp (QuantumGroup.ClusterRealisation.flip v)).comp D
  have hE (i : Fin n) : f (BorelDouble.E k (v ^ 2) n i) = g (BorelDouble.E k (v ^ 2) n i) :=
    hR.mul_right_cancel ((adRMatrix_mul_quasi hv _).trans (quasiRMatrix_mul_comul_E hq i))
  have hF (i : Fin n) : f (BorelDouble.F k (v ^ 2) n i) = g (BorelDouble.F k (v ^ 2) n i) :=
    hR.mul_right_cancel ((adRMatrix_mul_quasi hv _).trans (quasiRMatrix_mul_comul_F hq i))
  have hflip (a : DiscVertex n → ℤ) :
      QuantumGroup.ClusterRealisation.flip v (mono v a a) = mono v a a := by
    rw [← (firstFactor_mul_secondFactor v a a).1, flip_tensor,
      (firstFactor_mul_secondFactor v a a).2, (firstFactor_mul_secondFactor v a a).1]
  have hval (i : Fin n) : D (BorelDouble.K k (v ^ 2) n i) = mono v (exponentK i) (exponentK i) ∧
      D (BorelDouble.K' k (v ^ 2) n i) = mono v (exponentK' i) (exponentK' i) := by
    refine ⟨(comulImage_values v i).2.2.1.trans ?_, (comulImage_values v i).2.2.2.trans ?_⟩
    · rw [(signedHom_values v i).2.2.1, imageK, (firstFactor_mul_secondFactor v _ _).1]
    · rw [(signedHom_values v i).2.2.2, imageK', (firstFactor_mul_secondFactor v _ _).1]
  have hK (i : Fin n) : f (BorelDouble.K k (v ^ 2) n i) = g (BorelDouble.K k (v ^ 2) n i) := by
    show adRMatrix v hv (D _) = toCompletion v (QuantumGroup.ClusterRealisation.flip v (D _))
    rw [(hval i).1, hflip]
    exact (adRMatrix_comul_K hv i).1
  have hK' (i : Fin n) : f (BorelDouble.K' k (v ^ 2) n i) = g (BorelDouble.K' k (v ^ 2) n i) := by
    show adRMatrix v hv (D _) = toCompletion v (QuantumGroup.ClusterRealisation.flip v (D _))
    rw [(hval i).2, hflip]
    exact (adRMatrix_comul_K hv i).2
  have rel {a b} (h : BorelDouble.Rel k (v ^ 2) n (a * b) 1) :
      BorelDouble.mk k (v ^ 2) n a * BorelDouble.mk k (v ^ 2) n b = 1 := by
    rw [← map_mul, BorelDouble.mk_rel k (v ^ 2) n h, map_one]
  suffices h : f = g from AlgHom.congr_fun h x
  refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun y => ?_))
  cases y with
  | E i => exact hE i
  | F i => exact hF i
  | K i => exact hK i
  | K' i => exact hK' i
  | Kinv i => exact map_inverse (f := f) (g := g) (rel (.K_Kinv i)) (rel (.Kinv_K i)) (hK i)
  | K'inv i =>
    exact map_inverse (f := f) (g := g) (rel (.K'_K'inv i)) (rel (.K'inv_K' i)) (hK' i)

/-- The value at `X_A ⊗ 1` starts in degree four, that of `X_A ⊗ K'`, and not in degree one; so
conjugation by the R-matrix is not the inclusion. -/
theorem adRMatrix_ne_toCompletion (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) :
    adRMatrix v hv (mono v (var vA) 0) ≠ toCompletion (n := 1) v (mono v (var vA) 0) := by
  intro h
  have e := adRMatrix_mul_quasi hv (mono v (var vA) 0)
  rw [h, (adCartan_values v).1, quasiRMatrix_one, toCompletion_mono, toCompletion_mono] at e
  have hd : (∑ i, var vA i + ∑ i, exponentK' (n := 1) 0 i) = 4 ∧
      (∑ i, var vA i + ∑ i, (0 : DiscVertex 1 → ℤ) i) = 1 := by decide
  rw [hd.1, hd.2] at e
  have e1 := congrArg (fun z : Completion k v 1 => z.coeff 1) e
  have hl : ∀ (z : Completion k v 1) m,
      (single 1 m * z).coeff 1 = m * z.coeff 0 := fun z m => by
    simpa using coeff_single_mul_add (r := m) (x := z) (a := 0) (b := (1 : ℤ))
  have hr : ∀ (z : Completion k v 1) m,
      (z * single 4 m).coeff 1 = z.coeff (-3) * m := fun z m => by
    simpa using coeff_mul_single_add (r := m) (x := z) (a := -3) (b := (4 : ℤ))
  simp only [hl, hr] at e1
  have h0 : ∀ u : Completion k v 1, (dilogSeries v (v ^ 2) u).coeff (-3) = 0 ∧
      (dilogSeries v (v ^ 2) u).coeff 0 = 1 := fun u => by
    simp [dilogSeries, QuantumGroup.ClusterRealisation.dilogCoeff]
  rw [(h0 _).1, (h0 _).2, zero_mul, mul_one, mono, ← QuantumTorus.basis_apply] at e1
  exact (QuantumTorus.basis v (quiverForm (doubleMatrix 1))).ne_zero _ e1

end FurtherTheory.ClusterRealisation.ConjugationSanity

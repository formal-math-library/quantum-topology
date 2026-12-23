/-
The unitary comodules of the coordinate ring of `SL_n`: a C*-tensor category with the fusion
rules of `SU(n)`.
-/
import Canon.Lemmas.Hecke.Seminormal.AdmissibleField
import Canon.Lemmas.KazhdanWenzl.IsTensor
import Canon.Lemmas.KazhdanWenzl.WordSemisimple
import Canon.Lemmas.QuantumMatrix.ConjTranspose
import Canon.Lemmas.TensorCat.GrothendieckEquivalence
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.TensorCat.Witnesses.UnitaryComod

/-!
# The unitary comodules of `O(SL_n)`

The coordinate ring `O(SL_n) = O_1(SL_n)` over the complex numbers carries the conjugate
transpose `x i j ↦ x j i`, a conjugate-linear ring endomorphism.  Its unitary comodules
(`TensorCat.UnitaryComod`) are the unitary representations of the compact group `SU(n)`: a
finite-dimensional Hilbert space with a coaction whose matrix of coefficients in an orthonormal
basis is carried to its transpose by the conjugate transpose, which for the functions on `SU(n)`
says that the matrices of the representation are unitary.

## Main results

* `QuantumGroup.OqSL.wordUnitaryComod`: the tensor powers of the vector comodule, with the words
  as an orthonormal basis, are unitary comodules.
* `QuantumGroup.OqSL.exists_unitaryComod_toFDComod_eq`: every finite-dimensional comodule of
  `O(SL_n)` carries an inner product for which it is unitary.
* `QuantumGroup.OqSL.isTensorEquivalent_unitaryComod`: forgetting the inner products is a tensor
  equivalence of the unitary comodules with the finite-dimensional comodules.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open scoped TensorProduct ComplexConjugate

namespace QuantumGroup

namespace OqSL

variable (n : ℕ)

/-- The conjugate transpose of the coordinate ring `O(SL_n) = O_1(SL_n)`. -/
abbrev conjTransposeOne : ConjRingEnd (OqSL ℂ 1 n).1 where
  toRingHom := conjTranspose (q := 1) (by simp)
  map_smul' := conjTranspose_smul _

/-- The conjugate transpose of a monomial is the monomial of the exchanged words. -/
theorem conjTransposeOne_mono {m : ℕ} (I J : Fin m → Fin n) :
    (conjTransposeOne n).toRingHom (mono 1 n I J) = mono 1 n J I := by
  rw [mono_eq_prod, mono_eq_prod, map_list_prod, List.map_ofFn]
  congr 2
  funext a
  exact conjTranspose_x (q := 1) (by simp) (I a) (J a)

/-- The inner product on the free module on the words of length `m` for which the words are
orthonormal. -/
@[reducible]
def wordCore (m : ℕ) : InnerProductSpace.Core ℂ ((Fin m → Fin n) →₀ ℂ) where
  inner v w := ∑ I : Fin m → Fin n, conj (v I) * w I
  conj_inner_symm v w := by
    change conj (∑ I : Fin m → Fin n, conj (w I) * v I) = ∑ I : Fin m → Fin n, conj (v I) * w I
    rw [map_sum]
    exact Finset.sum_congr rfl fun I _ => by rw [map_mul, Complex.conj_conj, mul_comm]
  re_inner_nonneg v := by
    rw [map_sum]
    refine Finset.sum_nonneg fun I _ => ?_
    rw [← Complex.normSq_eq_conj_mul_self]
    exact Complex.normSq_nonneg _
  add_left v v' w := by
    change ∑ I : Fin m → Fin n, conj ((v + v') I) * w I =
      ∑ I : Fin m → Fin n, conj (v I) * w I + ∑ I : Fin m → Fin n, conj (v' I) * w I
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun I _ => by rw [Finsupp.add_apply, map_add, add_mul]
  smul_left v w r := by
    change ∑ I : Fin m → Fin n, conj ((r • v) I) * w I =
      conj r * ∑ I : Fin m → Fin n, conj (v I) * w I
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun I _ => by
      rw [Finsupp.smul_apply, smul_eq_mul, map_mul, mul_assoc]
  definite v hv := by
    have hv' : ∑ I : Fin m → Fin n, conj (v I) * v I = 0 := hv
    have h0 : ∀ I : Fin m → Fin n, conj (v I) * v I = ((Complex.normSq (v I) : ℝ) : ℂ) :=
      fun I => (Complex.normSq_eq_conj_mul_self).symm
    rw [Finset.sum_congr rfl fun I _ => h0 I, ← Complex.ofReal_sum, Complex.ofReal_eq_zero] at hv'
    ext I
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun I _ => Complex.normSq_nonneg (v I)).1 hv' I
      (Finset.mem_univ I)
    exact Complex.normSq_eq_zero.1 h1

/-- The comodule on the words of length `m` is unitary for the inner product for which the words
are orthonormal: its matrix of coefficients is the matrix of the monomials, which the conjugate
transpose carries to its transpose. -/
theorem wordCore_unitary (m : ℕ) :
    letI : NormedAddCommGroup ((Fin m → Fin n) →₀ ℂ) :=
      @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _ (wordCore n m)
    letI : InnerProductSpace ℂ ((Fin m → Fin n) →₀ ℂ) :=
      InnerProductSpace.ofCore (wordCore n m).toCore
    ∀ v w : (Fin m → Fin n) →₀ ℂ,
      innerCoeff (OqSL ℂ 1 n).1 v (wordCoact (1 : ℂˣ) n m w) =
        (conjTransposeOne n).toRingHom
          (innerCoeff (OqSL ℂ 1 n).1 w (wordCoact (1 : ℂˣ) n m v)) := by
  classical
  let _ : NormedAddCommGroup ((Fin m → Fin n) →₀ ℂ) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _ (wordCore n m)
  let _ : InnerProductSpace ℂ ((Fin m → Fin n) →₀ ℂ) :=
    InnerProductSpace.ofCore (wordCore n m).toCore
  have hinner : ∀ K I : Fin m → Fin n,
      inner ℂ (Finsupp.single K (1 : ℂ)) (Finsupp.single I (1 : ℂ)) =
        if K = I then (1 : ℂ) else 0 := by
    intro K I
    change ∑ L : Fin m → Fin n, conj (Finsupp.single K (1 : ℂ) L) * Finsupp.single I (1 : ℂ) L = _
    simp only [Finsupp.single_apply, apply_ite conj, map_one, map_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ K]
    simp [eq_comm]
  have hbasis : ∀ K J : Fin m → Fin n,
      innerCoeff (OqSL ℂ 1 n).1 (Finsupp.single K (1 : ℂ))
        (wordCoact (1 : ℂˣ) n m (Finsupp.single J (1 : ℂ))) = mono 1 n K J := by
    intro K J
    rw [wordCoact_single, map_sum]
    simp only [innerCoeff_tmul, hinner, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq Finset.univ K]
    simp
  have hleft : ∀ (w : (Fin m → Fin n) →₀ ℂ) (K : Fin m → Fin n),
      innerCoeff (OqSL ℂ 1 n).1 (Finsupp.single K (1 : ℂ)) (wordCoact (1 : ℂˣ) n m w) =
        (conjTransposeOne n).toRingHom (innerCoeff (OqSL ℂ 1 n).1 w
          (wordCoact (1 : ℂˣ) n m (Finsupp.single K (1 : ℂ)))) := by
    intro w K
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add w w' hw hw' => rw [map_add, map_add, hw, hw', innerCoeff_add_left, map_add]
    | single J c =>
      have hc : (Finsupp.single J c : (Fin m → Fin n) →₀ ℂ) = c • Finsupp.single J (1 : ℂ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hc, map_smul, map_smul, hbasis, innerCoeff_smul_left, (conjTransposeOne n).map_smul',
        hbasis, conjTransposeOne_mono, Complex.conj_conj]
  intro v w
  induction v using Finsupp.induction_linear with
  | zero => simp [innerCoeff_zero_left]
  | add v v' hv hv' => rw [innerCoeff_add_left, hv, hv', map_add, map_add, map_add]
  | single K c =>
    have hc : (Finsupp.single K c : (Fin m → Fin n) →₀ ℂ) = c • Finsupp.single K (1 : ℂ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hc, innerCoeff_smul_left, hleft, map_smul, map_smul, (conjTransposeOne n).map_smul']

/-- The comodule on the words of length `m`, as a unitary comodule: the words are
orthonormal. -/
def wordUnitaryComod (m : ℕ) : UnitaryComod (OqSL ℂ 1 n).1 (conjTransposeOne n) :=
  UnitaryComod.ofCore (wordComodule (1 : ℂˣ) n m) (wordCore n m) (wordCore_unitary n m)

/-- Every finite-dimensional comodule of `O(SL_n)` is the comodule of a unitary comodule: it is a
direct sum of simple comodules, each of which is a retract of a comodule on words, and the inner
products of the words pull back. -/
theorem exists_unitaryComod_toFDComod_eq (M : FDComod ℂ (OqSL ℂ 1 n).1) :
    ∃ V : UnitaryComod (OqSL ℂ 1 n).1 (conjTransposeOne n), V.toFDComod = M := by
  have ht : HeckeAlgebraB.ContentRep.Admissible ((1 : ℂˣ) ^ 2) :=
    HeckeAlgebraB.ContentRep.admissible_sq_of_sq_eq_one 1 (one_pow 2)
  obtain ⟨N, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ :=
    ((isSemisimple_fdComod 1 n ht).isSemisimpleObject M).exists_bicone
  choose m i r hir using fun t => @exists_retract_wordComodule _ _ 1 n ht (S t) (hS t)
  refine UnitaryComod.exists_toFDComod_eq M (fun t => wordUnitaryComod n (m t))
    (fun t => e.hom ≫ b.π t ≫ i t) fun v hv => ?_
  have hsum : ∑ t, (e.hom ≫ b.π t ≫ i t) ≫ (r t ≫ b.ι t ≫ e.inv) = 𝟙 M := by
    have h1 : ∀ t, (e.hom ≫ b.π t ≫ i t) ≫ (r t ≫ b.ι t ≫ e.inv) =
        e.hom ≫ (b.π t ≫ b.ι t) ≫ e.inv := by
      intro t
      simp only [Category.assoc, reassoc_of% (hir t)]
    rw [Finset.sum_congr rfl fun t _ => h1 t, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      IsBilimit.total hb, Category.id_comp, e.hom_inv_id]
  have h2 : ∀ t,
      FDComod.Hom.toLinearMap ((e.hom ≫ b.π t ≫ i t) ≫ (r t ≫ b.ι t ≫ e.inv)) v = 0 := by
    intro t
    rw [FDComod.toLinearMap_comp, LinearMap.comp_apply]
    have h3 : FDComod.Hom.toLinearMap (e.hom ≫ b.π t ≫ i t) v = 0 := hv t
    rw [h3, map_zero]
  have h4 : FDComod.Hom.toLinearMap (∑ t, (e.hom ≫ b.π t ≫ i t) ≫ (r t ≫ b.ι t ≫ e.inv)) v =
      ∑ t, FDComod.Hom.toLinearMap ((e.hom ≫ b.π t ≫ i t) ≫ (r t ≫ b.ι t ≫ e.inv)) v := by
    have h5 : FDComod.Hom.toLinearMap (∑ t, (e.hom ≫ b.π t ≫ i t) ≫ (r t ≫ b.ι t ≫ e.inv)) =
        ∑ t, FDComod.Hom.toLinearMap ((e.hom ≫ b.π t ≫ i t) ≫ (r t ≫ b.ι t ≫ e.inv)) :=
      map_sum (FDComod.homSubmodule M M).subtype _ _
    rw [h5, LinearMap.sum_apply]
  rw [hsum, Finset.sum_congr rfl fun t _ => h2 t, Finset.sum_const_zero] at h4
  exact h4

/-- Forgetting the inner products of the unitary comodules of `O(SL_n)` is essentially
surjective. -/
instance : (UnitaryComod.forget (OqSL ℂ 1 n).1 (conjTransposeOne n)).EssSurj where
  mem_essImage M := by
    obtain ⟨V, hV⟩ := exists_unitaryComod_toFDComod_eq n M
    exact ⟨V, ⟨eqToIso hV⟩⟩

instance : (UnitaryComod.forget (OqSL ℂ 1 n).1 (conjTransposeOne n)).IsEquivalence where

/-- Forgetting the inner products is a tensor equivalence of the unitary comodules of `O(SL_n)`
with its finite-dimensional comodules. -/
theorem isTensorEquivalent_unitaryComod :
    IsTensorEquivalent ℂ (UnitaryComod (OqSL ℂ 1 n).1 (conjTransposeOne n))
      (FDComod ℂ (OqSL ℂ 1 n).1) :=
  ⟨UnitaryComod.forget _ _, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩

end OqSL

end QuantumGroup

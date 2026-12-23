import Canon.Other.Proofs.Lemmas.QuantumGroup.QuasiRMatrix.Unique
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixAction

/-!
# Independence of the R-matrix of the word

For a datum of finite type the R-matrix and the twist on modules of type one do not depend on the
reduced word of the longest element, at any parameter `ζ`, roots of unity included: their
components of each degree are the images of one element of `U_A ⊗ U_A`, as the integral form is
flat over `ℚ[q, q⁻¹]` and the quasi-R-matrix at generic parameter does not depend on the word.

## Main statements

* `Canon.LusztigSpecialisation.IsRMatrixAction.eq_of_isFiniteType`: for the R-matrix.
* `Canon.LusztigSpecialisation.IsInverseRibbonAction.eq_of_isFiniteType`: for the twist.
-/

noncomputable section

open TensorProduct

namespace Canon.LusztigSpecialisation

open QuantumGroup (rMatrixMonomialE rMatrixMonomialF quasiRMonomial quasiRCoefficient
  qFactorial_ne_zero parameterIsGeneric_qVar)
open lusztigForm (laurentQ map_laurentQ evalLaurent_map_laurentQ)
open NegativeHalf (qVar_pow_ne_one)

attribute [local instance] lusztigForm.laurentRatFuncAlgebra lusztigForm.scalarTower_generic
  lusztigForm.isFractionRing_laurent lusztigForm.isDedekindDomain_laurent

variable {I : Type*} {D : CartanDatum I}

variable (D) in
/-- The coefficient of a monomial of the R-matrix as a Laurent polynomial. -/
def laurentRCoefficient (word : List I) (m : Fin word.length → ℕ) : LaurentPolynomial ℚ :=
  ∏ r, ((laurentQ ^ D.d (word.get r) : (LaurentPolynomial ℚ)ˣ) : LaurentPolynomial ℚ) ^
      (m r * (m r + 1) / 2) *
    (1 - (((laurentQ ^ D.d (word.get r)) ^ 2)⁻¹ : (LaurentPolynomial ℚ)ˣ)) ^ m r *
      qFactorial (laurentQ ^ D.d (word.get r)) (m r)

/-- At `q = ζ` the Laurent coefficient is that of the R-matrix. -/
lemma evalLaurent_laurentRCoefficient [Fintype I] {k : Type*} [Field k] [CharZero k] (ζ : kˣ)
    (word : List I) (m : Fin word.length → ℕ) :
    evalLaurent ζ (laurentRCoefficient D word m) = rMatrixCoefficient D ζ word m := by
  simp only [laurentRCoefficient, rMatrixCoefficient, map_prod, map_mul, map_pow, map_sub,
    map_one, map_qFactorial, evalLaurent_map_laurentQ]
  refine Finset.prod_congr rfl fun r _ => ?_
  have h : ∀ u : (LaurentPolynomial ℚ)ˣ, evalLaurent ζ (u : LaurentPolynomial ℚ) =
      (Units.map (evalLaurent ζ : LaurentPolynomial ℚ →* k) u : k) := fun _ => rfl
  simp only [h, map_pow, map_inv, evalLaurent_map_laurentQ]

/-- In `U ⊗ U` a scaled pair of divided monomials is a term of the quasi-R-matrix. -/
lemma includeTensor_laurentRCoefficient_smul {word : List I} (m : Fin word.length → ℕ)
    {x y : lusztigForm D}
    (hx : (x : GenericQuantumGroup D) = rMatrixMonomialE D.rootLattice qVar word m)
    (hy : (y : GenericQuantumGroup D) = rMatrixMonomialF D.rootLattice qVar word m) :
    HopfSubalgebra.includeTensor (RatFunc ℚ) (lusztigForm D)
        (laurentRCoefficient D word m • (x ⊗ₜ[LaurentPolynomial ℚ] y)) =
      quasiRMonomial D qVar word m := by
  rw [map_smul, HopfSubalgebra.includeTensor_tmul, hx, hy, rMatrixMonomialE, rMatrixMonomialF,
    prod_ofFn_smul, prod_ofFn_smul, smul_tmul_smul, quasiRMonomial]
  rw [← algebraMap_smul (RatFunc ℚ) (laurentRCoefficient D word m), smul_smul]
  congr 1
  have h : ∀ u : (LaurentPolynomial ℚ)ˣ, rationalLaurentHom (u : LaurentPolynomial ℚ) =
      (Units.map (rationalLaurentHom : LaurentPolynomial ℚ →* RatFunc ℚ) u : RatFunc ℚ) :=
    fun _ => rfl
  change rationalLaurentHom _ * _ = _
  simp only [laurentRCoefficient, map_prod, map_mul, map_pow, map_sub, map_one, map_qFactorial,
    map_inv, h, map_laurentQ, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  have := qFactorial_ne_zero (parameterIsGeneric_qVar (D := D) (word.get r)) (m r)
  simp only [quasiRCoefficient]
  field_simp

/-- In each degree the scaled pairs of divided monomials have the same sum in `U_A ⊗ U_A` for all
words of the longest element. -/
theorem sum_laurentRCoefficient_smul_eq (hD : D.IsFiniteType) {word word' : List I}
    (hw : D.IsLongestWord word) (hw' : D.IsLongestWord word') (β : I →₀ ℤ)
    {S : Finset (Fin word.length → ℕ)} {S' : Finset (Fin word'.length → ℕ)}
    (hS : ∀ m, m ∈ S ↔ ∑ r, m r • D.wordRoot word r = β)
    (hS' : ∀ m, m ∈ S' ↔ ∑ r, m r • D.wordRoot word' r = β) :
    ∑ m ∈ S, laurentRCoefficient D word m •
        (formMonomialE D word m ⊗ₜ[LaurentPolynomial ℚ] formMonomialF D word m) =
      ∑ m ∈ S', laurentRCoefficient D word' m •
        (formMonomialE D word' m ⊗ₜ[LaurentPolynomial ℚ] formMonomialF D word' m) := by
  refine HopfSubalgebra.includeTensor_injective (K := RatFunc ℚ) (lusztigForm D) ?_
  rw [map_sum, map_sum,
    Finset.sum_congr rfl fun m _ =>
      includeTensor_laurentRCoefficient_smul m (coe_formMonomialE D word m)
        (coe_formMonomialF D word m),
    Finset.sum_congr rfl fun m _ =>
      includeTensor_laurentRCoefficient_smul m (coe_formMonomialE D word' m)
        (coe_formMonomialF D word' m)]
  exact QuantumGroup.sum_quasiRMonomial_eq qVar_pow_ne_one hD hw hw' β hS hS'

variable [Fintype I] {k : Type*} [Field k] [CharZero k] {ζ s : kˣ}

omit [Fintype I] in
/-- The weight of a monomial is that of its degree. -/
lemma monomialWeight_eq_rootHom (word : List I) (m : Fin word.length → ℕ) :
    monomialWeight D word m = D.weightLattice.rootHom (∑ r, m r • D.wordRoot word r) := by
  simp [monomialWeight, map_sum, map_nsmul]

omit [Fintype I] in
/-- Finite sums over the exponents of a word, gathered by degree. -/
lemma finsum_eq_sum_degree {M : Type*} [AddCommMonoid M] (hD : D.IsFiniteType) {word : List I}
    (hw : D.IsReducedWord word) {g : (Fin word.length → ℕ) → M} {B : Finset (I →₀ ℤ)}
    (hg : ∀ m, g m ≠ 0 → ∑ r, m r • D.wordRoot word r ∈ B) :
    ∑ᶠ m, g m =
      ∑ β ∈ B, ∑ m ∈ (QuantumGroup.finite_setOf_sum_wordRoot hD hw β).toFinset, g m := by
  classical
  rw [← Finset.sum_biUnion fun a _ b _ hab => Finset.disjoint_left.2 fun m ha hb => hab ?_]
  · refine finsum_eq_sum_of_support_subset _ fun m hm => ?_
    simpa using hg m hm
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ha hb
    exact ha.symm.trans hb

/-- Sums of the two formulas that agree degree by degree agree. -/
lemma finsum_rMatrixSum_eq {M : Type*} [AddCommGroup M] [Module k M] (hD : D.IsFiniteType)
    {word word' : List I} (hw : D.IsLongestWord word) (hw' : D.IsLongestWord word')
    (Φ : lusztigForm D →+ lusztigForm D →+ M)
    (hΦ : ∀ (c : LaurentPolynomial ℚ) a b, Φ (c • a) b = evalLaurent ζ c • Φ a b ∧
      Φ a (c • b) = evalLaurent ζ c • Φ a b)
    (f : (I → ℤ) → k)
    {g : (Fin word.length → ℕ) → M} {g' : (Fin word'.length → ℕ) → M}
    (hg : ∀ m, g m =
      (rMatrixCoefficient D ζ word m * f (monomialWeight D word m)) •
        Φ (formMonomialE D word m) (formMonomialF D word m))
    (hg' : ∀ m, g' m =
      (rMatrixCoefficient D ζ word' m * f (monomialWeight D word' m)) •
        Φ (formMonomialE D word' m) (formMonomialF D word' m))
    (hfin : (Function.support g).Finite) (hfin' : (Function.support g').Finite) :
    ∑ᶠ m, g m = ∑ᶠ m, g' m := by
  classical
  set B : Finset (I →₀ ℤ) := hfin.toFinset.image (fun m => ∑ r, m r • D.wordRoot word r) ∪
    hfin'.toFinset.image fun m => ∑ r, m r • D.wordRoot word' r
  rw [finsum_eq_sum_degree hD hw.1 (B := B) fun m hm => Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 hm)),
    finsum_eq_sum_degree hD hw'.1 (B := B) fun m hm => Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (hfin'.mem_toFinset.2 hm))]
  refine Finset.sum_congr rfl fun β _ => ?_
  let ψ : lusztigForm D ⊗[LaurentPolynomial ℚ] lusztigForm D →+ M :=
    TensorProduct.liftAddHom Φ fun c a b => (hΦ c a b).1.trans (hΦ c a b).2.symm
  have key : ∀ {word : List I} (hw : D.IsReducedWord word) {g : (Fin word.length → ℕ) → M},
      (∀ m, g m = (rMatrixCoefficient D ζ word m * f (monomialWeight D word m)) •
        Φ (formMonomialE D word m) (formMonomialF D word m)) →
      ∑ m ∈ (QuantumGroup.finite_setOf_sum_wordRoot hD hw β).toFinset, g m =
        f (D.weightLattice.rootHom β) • ψ (∑ m ∈ (QuantumGroup.finite_setOf_sum_wordRoot hD hw
          β).toFinset, laurentRCoefficient D word m •
            (formMonomialE D word m ⊗ₜ[LaurentPolynomial ℚ] formMonomialF D word m)) := by
    intro word hw g hg
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Set.Finite.mem_toFinset] at hm
    rw [hg, monomialWeight_eq_rootHom, show ∑ r, m r • D.wordRoot word r = β from hm,
      mul_comm, mul_smul, TensorProduct.smul_tmul', TensorProduct.liftAddHom_tmul, (hΦ _ _ _).1,
      evalLaurent_laurentRCoefficient]
  rw [key hw.1 hg, key hw'.1 hg']
  congr 2
  exact sum_laurentRCoefficient_smul_eq hD hw hw' β (fun m => by simp) (fun m => by simp)

variable {word word' : List I}
  {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]
  {W : Type*} [AddCommGroup W] [Module k W] [Module (LusztigSpecialisation D ζ) W]
  [IsScalarTower k (LusztigSpecialisation D ζ) W]

/-- The action of the R-matrix does not depend on the word of the longest element. -/
theorem IsRMatrixAction.eq_of_isFiniteType (hD : D.IsFiniteType)
    {R R' : V ⊗[k] W →ₗ[k] V ⊗[k] W} (h : IsRMatrixAction D ζ s word V W R)
    (h' : IsRMatrixAction D ζ s word' V W R') : R = R' := by
  obtain ⟨-, hw, hV, hW, h⟩ := h
  obtain ⟨-, hw', -, -, h'⟩ := h'
  refine TensorProduct.ext' fun v w => ?_
  refine Submodule.iSup_induction (motive := fun v => R (v ⊗ₜ w) = R' (v ⊗ₜ w))
    _ (hV ▸ Submodule.mem_top (x := v)) (fun μ v hv => ?_) (by simp)
    (fun a b ha hb => by simp [add_tmul, ha, hb])
  refine Submodule.iSup_induction (motive := fun w => R (v ⊗ₜ w) = R' (v ⊗ₜ w))
    _ (hW ▸ Submodule.mem_top (x := w)) (fun ν w hw₁ => ?_) (by simp)
    (fun a b ha hb => by simp [tmul_add, ha, hb])
  obtain ⟨hfin, hR⟩ := h μ ν v hv w hw₁
  obtain ⟨hfin', hR'⟩ := h' μ ν v hv w hw₁
  rw [hR, hR']
  let Φ : lusztigForm D →+ lusztigForm D →+ V ⊗[k] W :=
    AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => (ofForm D ζ a • v) ⊗ₜ (ofForm D ζ b • w))
        fun b b' => by rw [map_add, add_smul, tmul_add])
      fun a a' => AddMonoidHom.ext fun b => by simp [add_smul, add_tmul]
  exact finsum_rMatrixSum_eq hD hw hw' Φ
    (fun c a b => by simp [Φ, ofForm_smul, smul_tmul', smul_assoc])
    (fun γ => ((s ^ (D.symmetriserGcd * D.weightExponent (μ + γ) (ν - γ)) : kˣ) : k))
    (fun m => rfl) (fun m => rfl) hfin hfin'

/-- The twist does not depend on the word of the longest element. -/
theorem IsInverseRibbonAction.eq_of_isFiniteType (hD : D.IsFiniteType) {θ θ' : V →ₗ[k] V}
    (h : IsInverseRibbonAction D ζ s word V θ) (h' : IsInverseRibbonAction D ζ s word' V θ') :
    θ = θ' := by
  obtain ⟨-, hw, _, hV, h⟩ := h
  obtain ⟨-, hw', -, -, h'⟩ := h'
  refine LinearMap.ext fun v => ?_
  refine Submodule.iSup_induction (motive := fun v => θ v = θ' v)
    _ (hV ▸ Submodule.mem_top (x := v)) (fun μ v hv => ?_) (by simp)
    (fun a b ha hb => by simp [ha, hb])
  let S := weightSpace D ζ V μ
  let f : S →ₗ[k] S := (θ.comp S.subtype).codRestrict S fun w => (h μ w w.2).1
  have hf : Function.Injective f := fun a b e => Subtype.ext (pivotalElement_smul_injective (by
    have e' : θ a = θ b := congrArg Subtype.val e
    simp only
    rw [← (h μ a a.2).2.2, ← (h μ b b.2).2.2, e']))
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.1 hf ⟨θ' v, (h' μ v hv).1⟩
  have hu' : θ u = θ' v := congrArg Subtype.val hu
  obtain ⟨-, hfin, hsum⟩ := h μ u u.2
  obtain ⟨-, hfin', hsum'⟩ := h' μ v hv
  rw [← hu'] at hfin' hsum'
  let Φ : lusztigForm D →+ lusztigForm D →+ V :=
    AddMonoidHom.mk' (fun a => AddMonoidHom.mk'
        (fun b => (HopfAlgebra.antipode k (ofForm D ζ b) * ofForm D ζ a) • θ u)
        fun b b' => by rw [map_add, map_add, add_mul, add_smul])
      fun a a' => AddMonoidHom.ext fun b => by simp [mul_add, add_smul]
  have e := finsum_rMatrixSum_eq hD hw hw' Φ
    (fun c a b => by simp [Φ, ofForm_smul, smul_assoc])
    (fun γ => ((s ^ (-(D.symmetriserGcd * D.weightExponent (μ + γ) (μ + γ))) : kˣ) : k))
    (g := fun m => drinfeldTerm D ζ s word V m μ (θ u))
    (g' := fun m => drinfeldTerm D ζ s word' V m μ (θ u))
    (fun m => rfl) (fun m => rfl) hfin hfin'
  rw [hsum, hsum'] at e
  exact (congrArg θ (pivotalElement_smul_injective e).symm).trans hu'

end Canon.LusztigSpecialisation

end

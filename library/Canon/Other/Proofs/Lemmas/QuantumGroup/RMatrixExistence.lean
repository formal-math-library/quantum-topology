import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.IntegralForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord
import Canon.Other.Proofs.Lemmas.QuantumGroup.GenericSpecialisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuasiRMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixHighest
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Commutation
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Weights

/-!
# The R-matrix at a transcendental parameter

On finite-dimensional modules of type one at a transcendental `ζ` the universal R-matrix exists,
is invertible, exchanges the comultiplication with the opposite one, and is diagonal on a highest
weight vector in the first factor.
-/

noncomputable section

open TensorProduct

namespace Canon

namespace CartanDatum

variable {I : Type*} [Fintype I] {D : CartanDatum I}

lemma weightForm_add_left (μ μ' ν : I → ℤ) :
    D.weightForm (μ + μ') ν = D.weightForm μ ν + D.weightForm μ' ν := by
  classical
  rw [weightForm, weightForm, weightForm, ← add_div, ← add_dotProduct]
  congr 2
  ext i
  simp only [Pi.add_apply]
  push_cast
  ring

lemma weightForm_add_right (μ ν ν' : I → ℤ) :
    D.weightForm μ (ν + ν') = D.weightForm μ ν + D.weightForm μ ν' := by
  rw [weightForm_comm, weightForm_add_left, weightForm_comm ν, weightForm_comm ν']

lemma weightExponent_add_left (μ μ' ν : I → ℤ) :
    D.weightExponent (μ + μ') ν = D.weightExponent μ ν + D.weightExponent μ' ν := by
  have : (D.weightExponent (μ + μ') ν : ℚ) = D.weightExponent μ ν + D.weightExponent μ' ν := by
    rw [weightExponent_cast, weightExponent_cast, weightExponent_cast, weightForm_add_left,
      mul_add]
  exact_mod_cast this

lemma weightExponent_add_right (μ ν ν' : I → ℤ) :
    D.weightExponent μ (ν + ν') = D.weightExponent μ ν + D.weightExponent μ ν' := by
  have : (D.weightExponent μ (ν + ν') : ℚ) = D.weightExponent μ ν + D.weightExponent μ ν' := by
    rw [weightExponent_cast, weightExponent_cast, weightExponent_cast, weightForm_add_right,
      mul_add]
  exact_mod_cast this

lemma weightExponent_comm (μ ν : I → ℤ) : D.weightExponent μ ν = D.weightExponent ν μ := by
  rw [weightExponent, weightExponent, weightForm_comm]

/-- A simple root in the second argument reads off the value on its coroot. -/
lemma IsFiniteType.gcd_mul_weightExponent_root (h : D.IsFiniteType) (μ : I → ℤ) (i : I) :
    (D.symmetriserGcd : ℤ) * D.weightExponent μ (D.weightLattice.rootHom (Finsupp.single i 1)) =
      (D.weightDenominator : ℤ) * ((D.d i : ℤ) * μ i) := by
  have : Nonempty I := ⟨i⟩
  have hg : (D.symmetriserGcd : ℚ) ≠ 0 := Nat.cast_ne_zero.2 D.symmetriserGcd_pos.ne'
  have e : ((D.symmetriserGcd : ℤ) : ℚ) *
      (D.weightExponent μ (D.weightLattice.rootHom (Finsupp.single i 1)) : ℚ) =
      ((D.weightDenominator : ℤ) : ℚ) * (((D.d i : ℤ) : ℚ) * (μ i : ℚ)) := by
    rw [weightExponent_cast, h.weightForm_rootHom, D.weightPairing_single]
    push_cast
    field_simp
  exact_mod_cast e

end CartanDatum

lemma prod_ofFn_sum_eq {S ι : Type*} [Semiring S] [Fintype ι] :
    ∀ {n : ℕ} (f : Fin n → ι → S), (List.ofFn fun r => ∑ j, f r j).prod =
      ∑ m : Fin n → ι, (List.ofFn fun r => f r (m r)).prod
  | 0, f => by simp
  | n + 1, f => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_sum_eq, Finset.sum_mul_sum,
      ← Fintype.sum_prod_type', ← (Fin.consEquiv fun _ => ι).sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [List.ofFn_succ]

lemma prod_ofFn_smul_mul {K S : Type*} [CommSemiring K] [Semiring S] [Algebra K S] :
    ∀ {n : ℕ} (c : Fin n → K) (a b : Fin n → S), (∀ r t, Commute (a r) (b t)) →
      (List.ofFn fun r => c r • (a r * b r)).prod =
        (∏ r, c r) • ((List.ofFn a).prod * (List.ofFn b).prod)
  | 0, c, a, b, _ => by simp
  | n + 1, c, a, b, h => by
    have hb : Commute ((List.ofFn fun r : Fin n => a r.succ).prod) (b 0) :=
      Commute.list_prod_left _ _ fun x hx => by
        obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hx
        exact h _ _
    simp only [List.ofFn_succ, List.prod_cons,
      prod_ofFn_smul_mul (fun r => c r.succ) (fun r => a r.succ) (fun r => b r.succ)
        fun r t => h _ _, Fin.prod_univ_succ, smul_mul_smul_comm]
    congr 1
    rw [mul_assoc (a 0), ← mul_assoc (b 0), ← hb.eq]
    simp only [mul_assoc]

lemma prod_ofFn_smul {K S : Type*} [CommSemiring K] [Semiring S] [Algebra K S] {n : ℕ}
    (c : Fin n → K) (a : Fin n → S) :
    (List.ofFn fun r => c r • a r).prod = (∏ r, c r) • (List.ofFn a).prod := by
  have h := prod_ofFn_smul_mul c a (fun _ => (1 : S)) fun _ _ => Commute.one_right _
  simpa [List.ofFn_const] using h

namespace LusztigSpecialisation

open QuantumGroup
open NegativeHalf (qVar_pow_ne_one)

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  (hζ : Function.Injective (evalLaurent ζ))
  {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V] [FiniteDimensional k V]

section shift

variable (hD : D.IsFiniteType) {w : List I} (hw : D.IsReducedWord w) (hV : IsTypeOne D ζ V)

include hD hw hV in
lemma rootVectorE_apply_mem (r : Fin w.length) {μ : I → ℤ} {v : V}
    (hv : v ∈ weightSpace D ζ V μ) :
    genericAction D hζ V (rootVectorE D.rootLattice qVar w r) v ∈
      weightSpace D ζ V (μ + D.weightLattice.rootHom (D.wordRoot w r)) := by
  obtain ⟨B⟩ := nonempty_wordBasis (k := RatFunc ℚ) (q := qVar) qVar_pow_ne_one hD hw
  refine genericAction_mem_weightSpace hζ hV (fun i => ?_) hv
  rw [← B.posHom_vec, K_mul_posHom, RootDatum.TriangularModel.Pos.twist_of_mem (B.mem_degree r),
    map_smul, smul_mul_assoc, D.form_single_one_left, CartanDatum.weightLattice_rootHom_apply]

include hD hw hV in
lemma rootVectorF_apply_mem (r : Fin w.length) {μ : I → ℤ} {v : V}
    (hv : v ∈ weightSpace D ζ V μ) :
    genericAction D hζ V (rootVectorF D.rootLattice qVar w r) v ∈
      weightSpace D ζ V (μ - D.weightLattice.rootHom (D.wordRoot w r)) := by
  obtain ⟨B⟩ := nonempty_wordBasis (k := RatFunc ℚ) (q := qVar) qVar_pow_ne_one hD hw
  obtain ⟨c, -, hc⟩ := exists_rootVectorF_eq_smul_negImage (R := D.rootLattice) (q := qVar)
    qVar_pow_ne_one B hD hw r
  have e : negImage D.rootLattice (qVar : (RatFunc ℚ)ˣ) = negHom D qVar :=
    RootDatum.TriangularModel.Pos.hom_ext fun i => by simp
  rw [hc, genericAction_smul, LinearMap.smul_apply, e, sub_eq_add_neg, ← map_neg]
  refine Submodule.smul_mem _ _ (genericAction_mem_weightSpace hζ hV (fun i => ?_) hv)
  rw [K_mul_negHom, RootDatum.TriangularModel.Pos.twist_of_mem (B.mem_degree r), map_smul,
    smul_mul_assoc, map_neg, LinearMap.neg_apply, D.form_single_one_left, map_neg, Pi.neg_apply,
    CartanDatum.weightLattice_rootHom_apply, mul_neg]

omit [FiniteDimensional k V] in
lemma pow_apply_mem {T : Module.End k V} {δ : I → ℤ}
    (hT : ∀ μ, ∀ v ∈ weightSpace D ζ V μ, T v ∈ weightSpace D ζ V (μ + δ)) :
    ∀ n : ℕ, ∀ μ, ∀ v ∈ weightSpace D ζ V μ, (T ^ n) v ∈ weightSpace D ζ V (μ + n • δ)
  | 0, μ, v, hv => by simpa using hv
  | n + 1, μ, v, hv => by
    rw [pow_succ', Module.End.mul_apply, succ_nsmul, ← add_assoc]
    exact hT _ _ (pow_apply_mem hT n μ v hv)

omit [FiniteDimensional k V] in
lemma prod_apply_mem : ∀ {n : ℕ} (T : Fin n → Module.End k V) (δ : Fin n → I → ℤ),
    (∀ r μ, ∀ v ∈ weightSpace D ζ V μ, T r v ∈ weightSpace D ζ V (μ + δ r)) →
      ∀ μ, ∀ v ∈ weightSpace D ζ V μ, (List.ofFn T).prod v ∈ weightSpace D ζ V (μ + ∑ r, δ r)
  | 0, T, δ, _, μ, v, hv => by simpa using hv
  | n + 1, T, δ, h, μ, v, hv => by
    rw [List.ofFn_succ, List.prod_cons, Module.End.mul_apply, Fin.sum_univ_succ, add_comm (δ 0),
      ← add_assoc]
    exact h 0 _ _ (prod_apply_mem _ _ (fun r => h r.succ) μ v hv)

omit [FiniteDimensional k V] in
lemma genericAction_prod_ofFn_smul {n : ℕ} (c : Fin n → RatFunc ℚ)
    (x : Fin n → GenericQuantumGroup D) (m : Fin n → ℕ) :
    genericAction D hζ V (List.ofFn fun r => c r • x r ^ m r).prod =
      (∏ r, ratHom hζ (c r)) • (List.ofFn fun r => genericAction D hζ V (x r) ^ m r).prod := by
  rw [map_list_prod, List.map_ofFn, ← prod_ofFn_smul]
  congr 2
  ext1 r
  simp [genericAction_smul, map_pow]

variable [Fintype I]

omit [Fintype I] in
include hD hw hV in
lemma rMatrixMonomialE_apply_mem (m : Fin w.length → ℕ) {μ : I → ℤ} {v : V}
    (hv : v ∈ weightSpace D ζ V μ) :
    genericAction D hζ V (rMatrixMonomialE D.rootLattice qVar w m) v ∈
      weightSpace D ζ V (μ + monomialWeight D w m) := by
  rw [rMatrixMonomialE, genericAction_prod_ofFn_smul, LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (prod_apply_mem _ _
    (fun r => pow_apply_mem (fun _ _ => rootVectorE_apply_mem hζ hD hw hV r) (m r)) μ v hv)

omit [Fintype I] in
include hD hw hV in
lemma rMatrixMonomialF_apply_mem (m : Fin w.length → ℕ) {μ : I → ℤ} {v : V}
    (hv : v ∈ weightSpace D ζ V μ) :
    genericAction D hζ V (rMatrixMonomialF D.rootLattice qVar w m) v ∈
      weightSpace D ζ V (μ - monomialWeight D w m) := by
  rw [rMatrixMonomialF, genericAction_prod_ofFn_smul, LinearMap.smul_apply, sub_eq_add_neg,
    monomialWeight, ← Finset.sum_neg_distrib]
  refine Submodule.smul_mem _ _ (prod_apply_mem _ _ (fun r => ?_) μ v hv)
  rw [← smul_neg]
  refine pow_apply_mem (fun _ _ h => ?_) (m r)
  rw [← sub_eq_add_neg]
  exact rootVectorF_apply_mem hζ hD hw hV r h

omit [Fintype I] in
include hD hw hV in
/-- Root vectors act nilpotently, with one bound for all of them. -/
lemma exists_rootVector_pow_eq_zero :
    ∃ N : ℕ, ∀ r, genericAction D hζ V (rootVectorE D.rootLattice qVar w r) ^ N = 0 ∧
      genericAction D hζ V (rootVectorF D.rootLattice qVar w r) ^ N = 0 := by
  classical
  obtain ⟨s, _, b, wt, hb⟩ := exists_weightBasis D ζ V hV
  refine ⟨Fintype.card s + 1, fun r => ?_⟩
  have key : ∀ (T : Module.End k V) (δ : I → ℤ), δ ≠ 0 →
      (∀ μ, ∀ v ∈ weightSpace D ζ V μ, T v ∈ weightSpace D ζ V (μ + δ)) →
        T ^ (Fintype.card s + 1) = 0 := by
    intro T δ hδ hT
    refine b.ext fun a => ?_
    by_contra hne
    rw [LinearMap.zero_apply] at hne
    have hne' : ∀ j : Fin (Fintype.card s + 1), (T ^ (j : ℕ)) (b a) ≠ 0 := fun j h0 => hne (by
      rw [show Fintype.card s + 1 = (Fintype.card s + 1 - j) + j by omega, pow_add,
        Module.End.mul_apply, h0, map_zero])
    have hex : ∀ j : Fin (Fintype.card s + 1), ∃ c, wt c = wt a + (j : ℕ) • δ := fun j => by
      have hmem := pow_apply_mem hT j _ _ (hb a)
      obtain ⟨c, hc⟩ : ∃ c, b.repr ((T ^ (j : ℕ)) (b a)) c ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne' j (b.repr.injective (by ext c; simp [hall c]))
      exact ⟨c, eq_of_repr_ne_zero hζ b hb (mem_weightSpace.1 hmem).1 hc⟩
    choose c hc using hex
    have hinj : Function.Injective c := fun j j' e => by
      have h := (hc j).symm.trans (e ▸ hc j')
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hδ
      have hi' := congrFun h i
      simp only [Pi.add_apply, add_right_inj, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply] at hi'
      exact Fin.ext (by exact_mod_cast mul_right_cancel₀ hi hi')
    simpa using Fintype.card_le_of_injective c hinj
  have hne : D.weightLattice.rootHom (D.wordRoot w r) ≠ 0 := fun h =>
    CartanDatum.wordRoot_ne_zero w r (hD.eq_zero_of_rootHom_eq_zero h)
  refine ⟨key _ _ hne fun μ v hv => rootVectorE_apply_mem hζ hD hw hV r hv,
    key _ _ (neg_ne_zero.2 hne) fun μ v hv => ?_⟩
  rw [← sub_eq_add_neg]
  exact rootVectorF_apply_mem hζ hD hw hV r hv

omit [Fintype I] [FiniteDimensional k V] in
include hD hw in
/-- Root vectors in the `E i` kill vectors killed by every `E i`. -/
lemma rootVectorE_apply_eq_zero (r : Fin w.length) {v : V}
    (hv : ∀ i, genericAction D hζ V (QuantumGroup.E i) v = 0) :
    genericAction D hζ V (rootVectorE D.rootLattice qVar w r) v = 0 := by
  obtain ⟨B⟩ := nonempty_wordBasis (k := RatFunc ℚ) (q := qVar) qVar_pow_ne_one hD hw
  rw [← B.posHom_vec]
  have hy := B.mem_degree r
  generalize B.vec r = y at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    rcases List.eq_nil_or_concat u with rfl | ⟨u, l, rfl⟩
    · exact absurd hu.symm (by simpa using CartanDatum.wordRoot_ne_zero (D := D) w r)
    · simp [map_mul, hv]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, genericAction_smul, LinearMap.smul_apply, ha, smul_zero]

omit [Fintype I] [FiniteDimensional k V] in
include hD hw in
/-- A monomial with a positive exponent kills vectors killed by every `E i`. -/
lemma rMatrixMonomialE_apply_eq_zero {m : Fin w.length → ℕ} (hm : m ≠ 0) {v : V}
    (hv : ∀ i, genericAction D hζ V (QuantumGroup.E i) v = 0) :
    genericAction D hζ V (rMatrixMonomialE D.rootLattice qVar w m) v = 0 := by
  rw [rMatrixMonomialE, genericAction_prod_ofFn_smul, LinearMap.smul_apply]
  refine smul_eq_zero_of_right _ ?_
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hm
  have key : ∀ t, m t ≠ 0 →
      (genericAction D hζ V (rootVectorE D.rootLattice qVar w t) ^ m t) v = 0 := fun t ht => by
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero ht
    rw [he, pow_succ, Module.End.mul_apply, rootVectorE_apply_eq_zero hζ hD hw t hv, map_zero]
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  rcases prod_smul_eq_zero (A := Module.End k V) (fun a => map_zero a) (v := v)
      (l := List.ofFn fun t => genericAction D hζ V (rootVectorE D.rootLattice qVar w t) ^ m t)
      (fun a ha => by
        obtain ⟨t, rfl⟩ := List.mem_ofFn.1 ha
        rcases eq_or_ne (m t) 0 with ht | ht
        · exact Or.inl (by simp [ht])
        · exact Or.inr (key t ht)) with ⟨-, h⟩ | h
  · exact absurd ((key r hr).symm.trans (h _ (List.mem_ofFn.2 ⟨r, rfl⟩))) (Ne.symm hv0)
  · exact h

end shift

variable [Fintype I] {s : kˣ} {word : List I}
  {W : Type*} [AddCommGroup W] [Module k W] [Module (LusztigSpecialisation D ζ) W]
  [IsScalarTower k (LusztigSpecialisation D ζ) W] [FiniteDimensional k W]

omit [FiniteDimensional k V] [FiniteDimensional k W] in
include hζ in
/-- The R-matrix is diagonal where the first vector is killed by every `E i`. -/
lemma IsRMatrixAction.apply_of_highest (hD : D.IsFiniteType) {R : V ⊗[k] W →ₗ[k] V ⊗[k] W}
    (h : IsRMatrixAction D ζ s word V W R) {μ ν : I → ℤ} {v : V} {w : W}
    (hv : v ∈ weightSpace D ζ V μ) (hE : ∀ i, genericAction D hζ V (QuantumGroup.E i) v = 0)
    (hw : w ∈ weightSpace D ζ W ν) :
    R (v ⊗ₜ w) = ((s ^ (D.symmetriserGcd * D.weightExponent μ ν) : kˣ) : k) • (v ⊗ₜ w) := by
  obtain ⟨-, hword, -, -, hR⟩ := h
  rw [(hR μ ν v hv w hw).2, finsum_eq_single _ 0 fun m hm => ?_]
  · have hone : ∀ u : lusztigForm D, (u : GenericQuantumGroup D) = 1 → u = 1 :=
      fun u h => Subtype.ext h
    rw [rMatrixTerm, hone (formMonomialE D word 0) (by simp [rMatrixMonomialE, qFactorial_zero]),
      hone (formMonomialF D word 0) (by simp [rMatrixMonomialF, qFactorial_zero]), map_one,
      one_smul, one_smul]
    simp [rMatrixCoefficient, monomialWeight, qFactorial_zero]
  · rw [rMatrixTerm, ← genericAction_coe hζ (formMonomialE D word m) v, coe_formMonomialE,
      rMatrixMonomialE_apply_eq_zero hζ hD hword.1 hm hE, zero_tmul, smul_zero]

include hζ in
/-- The R-matrix preserves the sum of the weights. -/
lemma IsRMatrixAction.commute_K (hD : D.IsFiniteType) {R : V ⊗[k] W →ₗ[k] V ⊗[k] W}
    (h : IsRMatrixAction D ζ s word V W R) (γ : I →₀ ℤ) :
    R ∘ₗ TensorProduct.map (genericAction D hζ V (QuantumGroup.K γ))
        (genericAction D hζ W (QuantumGroup.K γ)) =
      TensorProduct.map (genericAction D hζ V (QuantumGroup.K γ))
        (genericAction D hζ W (QuantumGroup.K γ)) ∘ₗ R := by
  obtain ⟨-, hword, hV, hW, hR⟩ := h
  obtain ⟨_, _, b, wt, hb⟩ := exists_weightBasis D ζ V hV
  obtain ⟨_, _, b', wt', hb'⟩ := exists_weightBasis D ζ W hW
  refine (b.tensorProduct b').ext fun ⟨a, c⟩ => ?_
  rw [Module.Basis.tensorProduct_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    TensorProduct.map_tmul, genericAction_K_apply hζ (hb a), genericAction_K_apply hζ (hb' c),
    smul_tmul_smul, map_smul, (hR _ _ _ (hb a) _ (hb' c)).2]
  have hfin := (hR _ _ _ (hb a) _ (hb' c)).1
  rw [map_finsum _ hfin, smul_finsum' _ hfin]
  refine finsum_congr fun m => ?_
  have h1 := rMatrixMonomialE_apply_mem hζ hD hword.1 hV m (hb a)
  have h2 := rMatrixMonomialF_apply_mem hζ hD hword.1 hW m (hb' c)
  rw [← coe_formMonomialE, genericAction_coe] at h1
  rw [← coe_formMonomialF, genericAction_coe] at h2
  rw [rMatrixTerm, map_smul, TensorProduct.map_tmul, genericAction_K_apply hζ h1,
    genericAction_K_apply hζ h2, smul_tmul_smul, smul_comm, ← Units.val_mul, ← Units.val_mul,
    ← zpow_add, ← zpow_add]
  congr 4
  rw [D.weightPairing_add_left, D.weightPairing_sub_left]
  ring

omit [Fintype I] in
/-- On weight vectors, an operator that multiplies `v ⊗ w` by a scalar of their weights. -/
lemma exists_weightScalar (hV : IsTypeOne D ζ V) (hW : IsTypeOne D ζ W)
    (hζ : Function.Injective (evalLaurent ζ)) (f : (I → ℤ) → (I → ℤ) → kˣ) :
    ∃ P : V ⊗[k] W →ₗ[k] V ⊗[k] W, Function.Bijective P ∧
      ∀ μ ν, ∀ v ∈ weightSpace D ζ V μ, ∀ w ∈ weightSpace D ζ W ν,
        P (v ⊗ₜ w) = (f μ ν : k) • (v ⊗ₜ w) := by
  obtain ⟨S, _, b, wt, hb⟩ := exists_weightBasis D ζ V hV
  obtain ⟨T, _, b', wt', hb'⟩ := exists_weightBasis D ζ W hW
  let B := b.tensorProduct b'
  let P := B.equiv (B.unitsSMul fun p => f (wt p.1) (wt' p.2)) (Equiv.refl _)
  refine ⟨P.toLinearMap, P.bijective, fun μ ν v hv w hw => ?_⟩
  have hP : ∀ a c, P (b a ⊗ₜ b' c) = (f (wt a) (wt' c) : k) • (b a ⊗ₜ b' c) := fun a c => by
    have := B.equiv_apply (a, c) (B.unitsSMul fun p => f (wt p.1) (wt' p.2)) (Equiv.refl _)
    simpa [B, P, Module.Basis.tensorProduct_apply, Module.Basis.unitsSMul_apply, Units.smul_def]
      using this
  rw [← b.sum_repr v, ← b'.sum_repr w]
  simp only [sum_tmul, tmul_sum, map_sum, smul_tmul_smul, map_smul, LinearEquiv.coe_coe, hP,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  rcases eq_or_ne (b.repr v a * b'.repr w c) 0 with h | h
  · simp [h]
  · obtain ⟨ha, hc⟩ := mul_ne_zero_iff.1 h
    rw [eq_of_repr_ne_zero hζ b hb (mem_weightSpace.1 hv).1 ha,
      eq_of_repr_ne_zero hζ b' hb' (mem_weightSpace.1 hw).1 hc, smul_comm]

lemma ratHom_quasiRCoefficient (d n : ℕ) :
    ratHom hζ (quasiRCoefficient (qVar ^ d) n) =
      ((ζ ^ d : kˣ) : k) ^ (n * (n + 1) / 2) * (1 - (((ζ ^ d) ^ 2)⁻¹ : kˣ)) ^ n *
        (qFactorial (ζ ^ d) n)⁻¹ := by
  simp only [quasiRCoefficient, map_mul, map_pow, map_sub, map_one, map_inv₀,
    map_qFactorial_qVar, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, ratHom_qVar]

variable (V W) in
/-- The exchange of the comultiplication with its opposite, for the two generators of `i`. -/
def IsExchange (R : V ⊗[k] W →ₗ[k] V ⊗[k] W) (i : I) : Prop :=
  R ∘ₗ (TensorProduct.map (genericAction D hζ V (QuantumGroup.E i))
          (genericAction D hζ W (QuantumGroup.K (Finsupp.single i 1))) +
        (genericAction D hζ W (QuantumGroup.E i)).lTensor V) =
      ((genericAction D hζ V (QuantumGroup.E i)).rTensor W +
        TensorProduct.map (genericAction D hζ V (QuantumGroup.K (Finsupp.single i 1)))
          (genericAction D hζ W (QuantumGroup.E i))) ∘ₗ R ∧
    R ∘ₗ ((genericAction D hζ V (QuantumGroup.F i)).rTensor W +
        TensorProduct.map (genericAction D hζ V (QuantumGroup.K (-Finsupp.single i 1)))
          (genericAction D hζ W (QuantumGroup.F i))) =
      (TensorProduct.map (genericAction D hζ V (QuantumGroup.F i))
          (genericAction D hζ W (QuantumGroup.K (-Finsupp.single i 1))) +
        (genericAction D hζ W (QuantumGroup.F i)).lTensor V) ∘ₗ R

/-- The R-matrix exists, is invertible and exchanges the comultiplication with the opposite. -/
theorem exists_isRMatrixAction (hD : D.IsFiniteType) (hs : s ^ D.weightDenominator = ζ)
    (hword : D.IsLongestWord word) (hV : IsTypeOne D ζ V) (hW : IsTypeOne D ζ W) :
    ∃ R, IsRMatrixAction D ζ s word V W R ∧ Function.Bijective R ∧
      ∀ i, IsExchange (D := D) hζ V W R i := by
  classical
  let _ : Algebra (RatFunc ℚ) (Module.End k (V ⊗[k] W)) :=
    RingHom.toAlgebra' ((algebraMap k _).comp (ratHom hζ)) fun c x => Algebra.commutes _ x
  have hsmul : ∀ (c : RatFunc ℚ) (x : Module.End k (V ⊗[k] W)), c • x = ratHom hζ c • x :=
    fun c x => (Algebra.smul_def c x).trans (Algebra.smul_def (ratHom hζ c) x).symm
  let π : GenericQuantumGroup D →ₐ[RatFunc ℚ] Module.End k (V ⊗[k] W) :=
    AlgHom.mk' (((Module.End.rTensorAlgHom k V W).toRingHom).comp (genericAction D hζ V))
      fun c x => by
        rw [hsmul]
        exact (congrArg (Module.End.rTensorAlgHom k V W) (genericAction_smul hζ c x)).trans
          (map_smul _ _ _)
  let π' : GenericQuantumGroup D →ₐ[RatFunc ℚ] Module.End k (V ⊗[k] W) :=
    AlgHom.mk' (((Module.End.lTensorAlgHom k W V).toRingHom).comp (genericAction D hζ W))
      fun c x => by
        rw [hsmul]
        exact (congrArg (Module.End.lTensorAlgHom k W V) (genericAction_smul hζ c x)).trans
          (map_smul _ _ _)
  have hπ : ∀ x, π x = (genericAction D hζ V x).rTensor W := fun x => rfl
  have hπ' : ∀ x, π' x = (genericAction D hζ W x).lTensor V := fun x => rfl
  have hc : ∀ x y, Commute (π x) (π' y) := fun x y => by
    rw [hπ, hπ', Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
  obtain ⟨N, hN⟩ := exists_rootVector_pow_eq_zero hζ hD hword.1 hV
  obtain ⟨N', hN'⟩ := exists_rootVector_pow_eq_zero hζ hD hword.1 hW
  set M := N + N' + 1 with hM
  have hnil : IsRootNilpotent π π' M word := fun r => by
    constructor
    · rw [hπ, map_pow, hM, add_assoc, pow_add, (hN r).1, zero_mul]; simp
    · rw [hπ', map_pow, hM, show N + N' + 1 = N' + (N + 1) by omega, pow_add, (hN' r).2, zero_mul]
      simp
  set Θ := quasiRMatrix π π' M word with hΘ
  obtain ⟨P, hP, hPapp⟩ := exists_weightScalar hV hW hζ
    fun μ ν => s ^ (D.symmetriserGcd * D.weightExponent μ ν)
  -- the action of `P * Θ` is that of the formula
  have hR : IsRMatrixAction D ζ s word V W (P ∘ₗ Θ) := by
    refine ⟨hs, hword, hV, hW, fun μ ν v hv w hw => ?_⟩
    have hsupp : Function.support (fun m => rMatrixTerm D ζ s word V W m μ ν v w) ⊆
        Set.range fun (m : Fin word.length → Fin M) r => (m r : ℕ) := by
      intro m hm
      by_contra hout
      have hex : ∃ r, M ≤ m r := by
        by_contra hall
        push Not at hall
        exact hout ⟨fun r => ⟨m r, hall r⟩, rfl⟩
      obtain ⟨r, hr⟩ := hex
      refine hm ?_
      have h0 : genericAction D hζ V (rMatrixMonomialE D.rootLattice qVar word m) = 0 := by
        rw [rMatrixMonomialE, genericAction_prod_ofFn_smul, List.prod_eq_zero, smul_zero]
        exact List.mem_ofFn.2 ⟨r, pow_eq_zero_of_le (show N ≤ m r by omega) (hN r).1⟩
      show rMatrixTerm D ζ s word V W m μ ν v w = 0
      rw [rMatrixTerm, ← genericAction_coe hζ (formMonomialE D word m) v, coe_formMonomialE, h0,
        LinearMap.zero_apply, zero_tmul,
        smul_zero]
    refine ⟨(Set.finite_range _).subset hsupp, ?_⟩
    have hinj : Function.Injective fun (m : Fin word.length → Fin M) r => (m r : ℕ) :=
      fun a b e => funext fun r => Fin.ext (congrFun e r)
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.map ⟨_, hinj⟩) (by
        rw [Finset.coe_map, Finset.coe_univ, Set.image_univ]; exact hsupp),
      Finset.sum_map, LinearMap.comp_apply, hΘ, quasiRMatrix]
    simp only [← Fin.sum_univ_eq_sum_range]
    rw [prod_ofFn_sum_eq, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [hsmul, Function.Embedding.coeFn_mk, map_pow]
    rw [prod_ofFn_smul_mul _ _ _ fun r t => ((hc _ _).pow_pow _ _)]
    set m' : Fin word.length → ℕ := fun r => (m r : ℕ)
    have e1 := congrArg (fun T : Module.End k V => T v)
      (genericAction_prod_ofFn_smul hζ (V := V)
        (fun r => (qFactorial (qVar ^ D.d (word.get r)) (m' r))⁻¹)
        (fun r => rootVectorE D.rootLattice qVar word r) m')
    have e2 := congrArg (fun T : Module.End k W => T w)
      (genericAction_prod_ofFn_smul hζ (V := W)
        (fun r => (qFactorial (qVar ^ D.d (word.get r)) (m' r))⁻¹)
        (fun r => rootVectorF D.rootLattice qVar word r) m')
    simp only [map_inv₀, map_qFactorial_qVar, LinearMap.smul_apply] at e1 e2
    rw [← rMatrixMonomialE, ← coe_formMonomialE, genericAction_coe] at e1
    rw [← rMatrixMonomialF, ← coe_formMonomialF, genericAction_coe] at e2
    have hAB : ((List.ofFn fun r => π (rootVectorE D.rootLattice qVar word r) ^ (m r : ℕ)).prod *
        (List.ofFn fun r => π' (rootVectorF D.rootLattice qVar word r) ^ (m r : ℕ)).prod)
          (v ⊗ₜ w) =
        ((List.ofFn fun r =>
            genericAction D hζ V (rootVectorE D.rootLattice qVar word r) ^ (m r : ℕ)).prod v) ⊗ₜ
          ((List.ofFn fun r =>
            genericAction D hζ W (rootVectorF D.rootLattice qVar word r) ^ (m r : ℕ)).prod w) := by
      simp only [← map_pow]
      rw [show (List.ofFn fun r => π (rootVectorE D.rootLattice qVar word r ^ (m r : ℕ))).prod =
          π (List.ofFn fun r => rootVectorE D.rootLattice qVar word r ^ (m r : ℕ)).prod by
            rw [map_list_prod, List.map_ofFn]; rfl,
        show (List.ofFn fun r => π' (rootVectorF D.rootLattice qVar word r ^ (m r : ℕ))).prod =
          π' (List.ofFn fun r => rootVectorF D.rootLattice qVar word r ^ (m r : ℕ)).prod by
            rw [map_list_prod, List.map_ofFn]; rfl,
        hπ, hπ', Module.End.mul_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
        map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
      rfl
    rw [LinearMap.smul_apply, hAB, map_smul, hPapp _ _ _
        (prod_apply_mem _ _ (fun r => pow_apply_mem
          (fun _ _ => rootVectorE_apply_mem hζ hD hword.1 hV r) (m' r)) μ v hv) _
        (prod_apply_mem _ (fun r => -(m' r • D.weightLattice.rootHom (D.wordRoot word r)))
          (fun r => by
            rw [← smul_neg]
            refine pow_apply_mem (fun _ _ h => ?_) (m' r)
            rw [← sub_eq_add_neg]
            exact rootVectorF_apply_mem hζ hD hword.1 hW r h) ν w hw),
      Finset.sum_neg_distrib, ← sub_eq_add_neg, ← monomialWeight, rMatrixTerm, e1, e2,
      smul_tmul_smul, smul_smul, smul_smul]
    congr 1
    have hf : ∀ r, qFactorial (ζ ^ D.d (word.get r)) (m' r) ≠ 0 := fun r => by
      rw [← map_qFactorial_qVar hζ]
      exact (map_ne_zero _).2 (qFactorial_ne_zero (parameterIsGeneric_qVar _) _)
    rw [mul_comm _ (((s ^ _ : kˣ) : k)), mul_comm _ (((s ^ _ : kˣ) : k)), mul_assoc]
    congr 1
    rw [rMatrixCoefficient, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    have := hf r
    rw [ratHom_quasiRCoefficient]
    simp only [m'] at this ⊢
    field_simp
  refine ⟨P ∘ₗ Θ, hR, ?_, fun i => ?_⟩
  · -- each factor of the product is one plus a nilpotent operator
    have hu : IsUnit Θ := by
      rw [hΘ, quasiRMatrix]
      refine list_prod_mem (S := IsUnit.submonoid _) fun a ha => ?_
      obtain ⟨r, rfl⟩ := List.mem_ofFn.1 ha
      set z := π (rootVectorE D.rootLattice qVar word r) *
        π' (rootVectorF D.rootLattice qVar word r) with hz
      have hzn : ∀ n, π (rootVectorE D.rootLattice qVar word r ^ n) *
          π' (rootVectorF D.rootLattice qVar word r ^ n) = z ^ n := fun n => by
        rw [map_pow, map_pow, hz, (hc _ _).mul_pow]
      have hzero : IsNilpotent z := ⟨M, by rw [← hzn, (hnil r).1, zero_mul]⟩
      simp only [hzn]
      rw [hM, Finset.sum_range_succ']
      simp only [pow_zero, quasiRCoefficient, qFactorial_zero, Nat.zero_mul, Nat.zero_div,
        inv_one, mul_one, one_smul, pow_succ, ← smul_mul_assoc, ← Finset.sum_mul]
      refine IsNilpotent.isUnit_add_one ?_
      refine Commute.isNilpotent_mul_left (Commute.sum_left _ _ _ fun n _ => ?_) hzero
      exact ((Commute.refl z).pow_left n).smul_left _
    rw [LinearMap.coe_comp]
    exact hP.comp ((Module.End.isUnit_iff _).1 hu)
  · have hE := quasiRMatrix_mul_E (π := π) (π' := π') qVar_pow_ne_one hD hword hc hnil i
    have hF := quasiRMatrix_mul_F (π := π) (π' := π') qVar_pow_ne_one hD hword hc hnil i
    rw [← hΘ] at hE hF
    simp only [Ki_eq, hπ, hπ', Module.End.mul_eq_comp, LinearMap.rTensor_comp_lTensor,
      show D.rootLattice.root i = Finsupp.single i 1 from rfl] at hE hF
    obtain ⟨_, _, b, wt, hb⟩ := exists_weightBasis D ζ V hV
    obtain ⟨_, _, b', wt', hb'⟩ := exists_weightBasis D ζ W hW
    have hgen : ∀ (δ : I →₀ ℤ) (a : GenericQuantumGroup D), (∀ j,
        QuantumGroup.K (Finsupp.single j 1) * a =
          ((qVar ^ ((D.d j : ℤ) * D.weightLattice.rootHom δ j) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
            (a * QuantumGroup.K (Finsupp.single j 1))) →
        (∀ μ, ∀ v ∈ weightSpace D ζ V μ, genericAction D hζ V a v ∈
            weightSpace D ζ V (μ + D.weightLattice.rootHom δ)) ∧
          ∀ μ, ∀ w ∈ weightSpace D ζ W μ, genericAction D hζ W a w ∈
            weightSpace D ζ W (μ + D.weightLattice.rootHom δ) :=
      fun δ a h => ⟨fun μ v hv => genericAction_mem_weightSpace hζ hV h hv,
        fun μ v hv => genericAction_mem_weightSpace hζ hW h hv⟩
    have hEm := hgen (Finsupp.single i 1) (QuantumGroup.E i) fun j => by
      rw [K_mul_E, CartanDatum.weightLattice_rootHom_apply]
      simp [D.symmetrizable j i, CartanDatum.rootLattice]
      rfl
    have hFm := hgen (-Finsupp.single i 1) (QuantumGroup.F i) fun j => by
      rw [K_mul_F, CartanDatum.weightLattice_rootHom_apply, map_neg, mul_neg]
      simp [D.symmetrizable j i, CartanDatum.rootLattice]
      rfl
    have hs' : ∀ μ : I → ℤ, s ^ (D.symmetriserGcd *
        D.weightExponent μ (D.weightLattice.rootHom (Finsupp.single i 1))) =
          ζ ^ ((D.d i : ℤ) * μ i) := fun μ => by
      rw [hD.gcd_mul_weightExponent_root, zpow_mul, zpow_natCast, hs]
    have hPE : P ∘ₗ (TensorProduct.map (genericAction D hζ V (QuantumGroup.E i))
          (genericAction D hζ W (QuantumGroup.K (-Finsupp.single i 1))) +
          (genericAction D hζ W (QuantumGroup.E i)).lTensor V) =
        ((genericAction D hζ V (QuantumGroup.E i)).rTensor W +
          TensorProduct.map (genericAction D hζ V (QuantumGroup.K (Finsupp.single i 1)))
            (genericAction D hζ W (QuantumGroup.E i))) ∘ₗ P := by
      refine (b.tensorProduct b').ext fun ⟨a, c⟩ => ?_
      simp only [Module.Basis.tensorProduct_apply, LinearMap.comp_apply, LinearMap.add_apply,
        TensorProduct.map_tmul, LinearMap.lTensor_tmul, map_add, hPapp _ _ _ (hb a) _ (hb' c),
        map_smul, LinearMap.rTensor_tmul, genericAction_K_apply hζ (hb a),
        genericAction_K_apply hζ (hb' c), tmul_smul, ← smul_tmul',
        hPapp _ _ _ (hEm.1 _ _ (hb a)) _ (hb' c), hPapp _ _ _ (hb a) _ (hEm.2 _ _ (hb' c)),
        smul_smul, ← Units.val_mul, smul_add]
      congr 3
      · rw [D.weightExponent_add_left, mul_add, zpow_add, map_neg, D.weightPairing_single, one_mul,
          D.weightExponent_comm (D.weightLattice.rootHom _) (wt' c), hs', zpow_neg]
        rw [mul_comm, mul_inv_cancel_right]
      · rw [D.weightExponent_add_right, mul_add, zpow_add, hs', D.weightPairing_single, one_mul]
    have hPF : P ∘ₗ ((genericAction D hζ V (QuantumGroup.F i)).rTensor W +
          TensorProduct.map (genericAction D hζ V (QuantumGroup.K (Finsupp.single i 1)))
            (genericAction D hζ W (QuantumGroup.F i))) =
        (TensorProduct.map (genericAction D hζ V (QuantumGroup.F i))
            (genericAction D hζ W (QuantumGroup.K (-Finsupp.single i 1))) +
          (genericAction D hζ W (QuantumGroup.F i)).lTensor V) ∘ₗ P := by
      have hneg : ∀ μ ν : I → ℤ, D.weightExponent μ (-ν) = -D.weightExponent μ ν := fun μ ν => by
        have h0 := D.weightExponent_add_right μ ν (-ν)
        rw [add_neg_cancel, show D.weightExponent μ 0 = 0 by
          simpa using D.weightExponent_add_right μ 0 0] at h0
        omega
      refine (b.tensorProduct b').ext fun ⟨a, c⟩ => ?_
      simp only [Module.Basis.tensorProduct_apply, LinearMap.comp_apply, LinearMap.add_apply,
        TensorProduct.map_tmul, LinearMap.lTensor_tmul, map_add, hPapp _ _ _ (hb a) _ (hb' c),
        map_smul, LinearMap.rTensor_tmul, genericAction_K_apply hζ (hb a),
        genericAction_K_apply hζ (hb' c), tmul_smul, ← smul_tmul',
        hPapp _ _ _ (hFm.1 _ _ (hb a)) _ (hb' c), hPapp _ _ _ (hb a) _ (hFm.2 _ _ (hb' c)),
        smul_smul, ← Units.val_mul, smul_add]
      congr 3
      · rw [D.weightExponent_add_left, mul_add, zpow_add, map_neg,
          D.weightExponent_comm (-D.weightLattice.rootHom _) (wt' c),
          hneg, mul_neg, zpow_neg, hs', map_neg, D.weightPairing_single, one_mul, zpow_neg]
      · rw [D.weightExponent_add_right, mul_add, zpow_add, map_neg, hneg, mul_neg, zpow_neg, hs',
          D.weightPairing_single, one_mul, mul_left_comm, mul_inv_cancel, mul_one]
    constructor
    · rw [LinearMap.comp_assoc, hE, ← LinearMap.comp_assoc, hPE, LinearMap.comp_assoc]
    · rw [LinearMap.comp_assoc, hF, ← LinearMap.comp_assoc, hPF, LinearMap.comp_assoc]

end LusztigSpecialisation

end Canon

end

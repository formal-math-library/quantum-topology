import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.AntipodeSquare
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.BeadCongruence

/-!
# The formal universal invariant and congruences

A coefficient of the universal invariant may be computed at any higher truncation, and the
invariant modulo the relations only depends on the classes of the R-matrix and its inverse, so
not on the reduced word.

## Main statements

* `Canon.FormalQuantumGroup.coeff_universalInvariantSeries`: higher truncations agree.
* `Canon.FormalQuantumGroup.universalInvariantSeries_sub_mem`: congruent R-matrices give
  congruent invariants.
-/

open scoped TensorProduct
open PowerSeries MulOpposite

noncomputable section

namespace Canon.FormalQuantumGroup

open SlicedTangle SlicedTangle.StrandTrace

variable {I : Type*} {k : Type*} [CommRing k] {n : ℕ}
  {T₁ : TwoSidedIdeal (PowerSeries (Free I k))}
  {T : TwoSidedIdeal (PowerSeries (⨂[k] _ : Fin n, Free I k))}

section Invariant

variable [Algebra ℚ k] (d : I → kˣ)

/-- A series without terms below `ℏ^M` lies in an ideal that contains `ℏ^M`. -/
theorem mem_of_coeff_eq {A : Type*} [Ring A] {U : TwoSidedIdeal (PowerSeries A)} {M : ℕ}
    (hM : (X : PowerSeries A) ^ M ∈ U) {u v : PowerSeries A}
    (h : ∀ m < M, coeff m u = coeff m v) : u - v ∈ U := by
  have e : u - v = X ^ M * PowerSeries.mk fun j ↦ coeff (j + M) (u - v) := by
    ext m
    rw [coeff_X_pow_mul']
    split_ifs with hm
    · rw [coeff_mk, Nat.sub_add_cancel hm]
    · rw [map_sub, h m (by omega), sub_self]
  rw [e]
  exact U.mul_mem_right _ _ hM

/-- The antipode, as a linear map of series. -/
def antipodeLinear : PowerSeries (Free I k) →ₗ[k] PowerSeries (Free I k) :=
  (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ (antipodeSeries d).toLinearMap

theorem antipodeLinear_apply (u : PowerSeries (Free I k)) :
    antipodeLinear d u = (antipodeSeries d u).unop := rfl

theorem antipodeLinear_X_mul (u : PowerSeries (Free I k)) :
    antipodeLinear d (X * u) = X * antipodeLinear d u := by
  have hS := antipodeSeries_scalarSeries d (X : PowerSeries k)
  rw [scalarSeries, PowerSeries.map_X] at hS
  rw [antipodeLinear_apply, antipodeLinear_apply, map_mul, hS, unop_mul, unop_op,
    (PowerSeries.commute_X _).eq]

/-- The value read from the words of beads of a bottom tangle diagram. -/
def wordValue (T : BottomTangleDiagram n) :
    BeadCalculus.Words k (Polynomial (Free I k)) T.diagram.strandTrace →ₗ[k]
      PowerSeries (⨂[k] _ : Fin n, Free I k) :=
  (powerMap (polySeries (Free I k)) n).toLinearMap ∘ₗ
    (PiTensorProduct.reindex k (fun _ : Fin T.diagram.strandTrace.numPieces ↦ Polynomial (Free I k))
        (Equiv.ofBijective _ T.bijective_component).symm).toLinearMap ∘ₗ
      PiTensorProduct.map (fun _ ↦ BeadCalculus.readFrom 0)

omit [Algebra ℚ k] in
theorem wordValue_readable (hT : ∀ (j : Fin n), ∀ r ∈ T₁, legSeries (k := k) j r ∈ T)
    (D : BottomTangleDiagram n) : IsReadable T₁ T (wordValue (I := I) (k := k) D) := fun f l ↦ by
  set e := Equiv.ofBijective _ D.bijective_component with he
  set g : Fin n → Polynomial (Free I k) := fun j ↦ BeadCalculus.readFrom 0 (f (e j)) with hg
  set c := powerMap (polySeries (Free I k)) n
    (PiTensorProduct.tprod k (Function.update g (e.symm l) 1))
  refine ⟨seriesMulRight c ∘ₗ (legSeries (k := k) (e.symm l)).toLinearMap,
    ⟨fun u ↦ by simp [legSeries, mapAlgHom_apply, mul_assoc],
      fun u hu ↦ T.mul_mem_right _ _ (hT _ u hu)⟩, fun a ↦ ?_⟩
  have hread : (fun j ↦ BeadCalculus.readFrom 0 (Function.update f l a (e j))) =
      Pi.mulSingle (e.symm l) (TensorAlgebra.lift k LinearMap.id a) *
        Function.update g (e.symm l) 1 := by
    funext j
    rcases eq_or_ne j (e.symm l) with rfl | hj
    · simp [BeadCalculus.readFrom_zero]
    · rw [Function.update_of_ne (fun h ↦ hj (by rw [← h, Equiv.symm_apply_apply]))]
      simp [hj, hg]
  rw [wordValue, LinearMap.comp_apply, LinearMap.comp_apply, PiTensorProduct.map_tprod,
    LinearEquiv.coe_coe]
  erw [PiTensorProduct.reindex_tprod]
  simp only [Equiv.symm_symm, ← he, hread, AlgHom.toLinearMap_apply, LinearMap.comp_apply,
    seriesMulRight_apply]
  rw [← PiTensorProduct.tprod_mul_tprod, map_mul,
    show PiTensorProduct.tprod k (Pi.mulSingle (e.symm l) (TensorAlgebra.lift k LinearMap.id a)) =
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ Polynomial (Free I k)) (e.symm l)
        (TensorAlgebra.lift k LinearMap.id a) from
        (PiTensorProduct.singleAlgHom_apply ..).symm]
  simp only [powerMap, tensorPowerLift_single, AlgHom.comp_apply]
  rfl

variable [Fintype I] [DecidableEq I] (D : CartanDatum I) {w w' : List I}
  (hS : IsStandardData D d w) (hS' : IsStandardData D d w')

/-- The value of the bead calculus at a truncation. -/
def truncValue (h : IsStandardData D d w) (K : ℕ) (B : BottomTangleDiagram n) :
    PowerSeries (⨂[k] _ : Fin n, Free I k) :=
  wordValue B (BeadCalculus.decorate (legTrunc d K) (crossingTrunc D d w h K)
    (cupTrunc D d w K) (capTrunc D d w K) B.diagram)

/-- Congruent R-matrices and balanced elements give congruent truncated values. -/
theorem truncValue_sub_mem {M : ℕ} (hT : ∀ (j : Fin n), ∀ r ∈ T₁, legSeries (k := k) j r ∈ T)
    (hM₁ : (X : PowerSeries (Free I k)) ^ M ∈ T₁)
    (hM : (X : PowerSeries (⨂[k] _ : Fin n, Free I k)) ^ M ∈ T)
    (hanti : ∀ r ∈ T₁, antipodeLinear d r ∈ T₁)
    (hR : rMatrixSeries D d w hS - rMatrixSeries D d w' hS' ∈ TwoSidedIdeal.span
      {x | ∃ (l : Fin 2) (r : _), r ∈ T₁ ∧ legSeries (k := k) l r = x})
    (hR' : rMatrixInvSeries D d w hS - rMatrixInvSeries D d w' hS' ∈ TwoSidedIdeal.span
      {x | ∃ (l : Fin 2) (r : _), r ∈ T₁ ∧ legSeries (k := k) l r = x})
    (hg : ∀ e, balancedSeries D d w e - balancedSeries D d w' e ∈ T₁)
    {K K' : ℕ} (hK : M ≤ K) (hK' : M ≤ K') (B : BottomTangleDiagram n) :
    truncValue d D hS K B - truncValue d D hS' K' B ∈ T := by
  set U := TwoSidedIdeal.span {x | ∃ (l : Fin 2) (r : _), r ∈ T₁ ∧ legSeries (k := k) l r = x}
  have hU : (X : PowerSeries (⨂[k] _ : Fin 2, Free I k)) ^ M ∈ U :=
    TwoSidedIdeal.subset_span ⟨0, X ^ M, hM₁, by simp [legSeries, mapAlgHom_apply]⟩
  set σ : Bool → PowerSeries (Free I k) →ₗ[k] PowerSeries (Free I k) :=
    fun b ↦ if b then antipodeLinear d else LinearMap.id with hσ
  have hleg : ∀ K, M ≤ K → ∀ b z,
      wordSeries (legTrunc d K b z) - σ b (z : PowerSeries (Free I k)) ∈ T₁ := fun K hK b z ↦ by
    cases b
    · simp [legTrunc, hσ, T₁.zero_mem]
    · refine mem_of_coeff_eq hM₁ fun m hm ↦ ?_
      simp only [legTrunc, LinearMap.comp_apply, if_true, wordSeries_ι, hσ, antipodeLinear_apply]
      exact coeff_antipodeTrunc d z (by omega)
  have htr : ∀ (u : PowerSeries (Free I k)) K, M ≤ K →
      (trunc K u : PowerSeries (Free I k)) - u ∈ T₁ := fun u K hK ↦
    mem_of_coeff_eq hM₁ fun m hm ↦ by simp [coeff_trunc, show m < K by omega]
  have hcong : ∀ {u v : PowerSeries (Free I k)}, u - v ∈ T₁ →
      (trunc K u : PowerSeries (Free I k)) - (trunc K' v : PowerSeries (Free I k)) ∈ T₁ :=
    fun {u v} h ↦ by
      have := T₁.sub_mem (T₁.add_mem (htr u K hK) h) (htr v K' hK')
      convert this using 1
      abel
  refine IsReadable.addWord_sub_mem (σ := σ) hM (fun b ↦ ?_) (hleg K hK) (hleg K' hK') (fun o ↦ ?_)
    (fun a ↦ ?_) (fun a ↦ ?_) _ _ _ (wordValue_readable hT B) _
  · cases b
    · exact ⟨fun u ↦ rfl, fun u hu ↦ hu⟩
    · exact ⟨antipodeLinear_X_mul d, hanti⟩
  · have hp : ∀ K, M ≤ K → ∀ u : PowerSeries (⨂[k] _ : Fin 2, Free I k),
        pairSeries (pairTrunc K u) - u ∈ U := fun K hK u ↦
      mem_of_coeff_eq hU fun m hm ↦ coeff_pairSeries_pairTrunc u (by omega)
    have key : ∀ u v, u - v ∈ U → pairSeries (pairTrunc K u) - pairSeries (pairTrunc K' v) ∈ U :=
      fun u v h ↦ by
        have := U.sub_mem (U.add_mem (hp K hK u) h) (hp K' hK' v)
        convert this using 1
        abel
    cases o
    · exact key _ _ hR'
    · exact key _ _ hR
  · rcases a with ⟨u, b⟩
    cases b
    · simpa [cupTrunc] using hcong (hg 1)
    · simp [cupTrunc, T₁.zero_mem]
  · rcases a with ⟨u, b⟩
    cases b
    · simp [capTrunc, T₁.zero_mem]
    · simpa [capTrunc] using hcong (hg (-1))

/-- The series of the invariant agrees with every higher truncation below the truncation. -/
theorem coeff_universalInvariantSeries (B : BottomTangleDiagram n) {m K : ℕ} (hm : m < K) :
    coeff m (universalInvariantSeries D d w hS B) = coeff m (truncValue d D hS K B) := by
  have e : coeff m (universalInvariantSeries D d w hS B) =
      coeff m (truncValue d D hS (m + 1) B) := by
    simp [universalInvariantSeries, truncValue, wordValue]
  rw [e]
  have h := truncValue_sub_mem (T₁ := TwoSidedIdeal.span {(X : PowerSeries (Free I k)) ^ (m + 1)})
    (T := TwoSidedIdeal.span {(X : PowerSeries (⨂[k] _ : Fin n, Free I k)) ^ (m + 1)})
    d D hS hS (M := m + 1) (fun j r hr ↦ ?_) (TwoSidedIdeal.subset_span rfl)
    (TwoSidedIdeal.subset_span rfl) (fun r hr ↦ ?_) (by simp)
    (by simp) (fun e ↦ by simp) le_rfl
    (show m + 1 ≤ K by omega) B
  · have := mem_span_X_pow h (by omega : m < m + 1)
    rwa [map_sub, sub_eq_zero] at this
  · have hz := mem_of_coeff_eq (U := TwoSidedIdeal.span
        {(X : PowerSeries (⨂[k] _ : Fin n, Free I k)) ^ (m + 1)}) (M := m + 1)
      (TwoSidedIdeal.subset_span rfl) (u := legSeries (k := k) j r) (v := 0) fun i hi ↦ by
        simp [legSeries, mapAlgHom_apply, mem_span_X_pow hr hi,
          -PiTensorProduct.singleAlgHom_apply]
    rwa [sub_zero] at hz
  · obtain ⟨v, rfl⟩ := (X_pow_dvd_iff (n := m + 1)).2 fun i hi ↦ mem_span_X_pow hr hi
    have : ∀ p, antipodeLinear d (X ^ p * v) = X ^ p * antipodeLinear d v := fun p ↦ by
      induction p with
      | zero => simp
      | succ p ih => rw [pow_succ', mul_assoc, antipodeLinear_X_mul, ih, mul_assoc]
    rw [this]
    exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span rfl)

include hS in
omit [DecidableEq I] in
/-- The balanced element does not depend on the reduced word of the longest element. -/
theorem balancedSeries_word (hS' : IsStandardData D d w') (e : ℤ) :
    balancedSeries D d w e = balancedSeries D d w' e := by
  classical
  have hsum : ∀ {v : List I}, IsStandardData D d v →
      (fun i ↦ ∑ r : Fin v.length, D.wordRoot v r i) = fun i ↦ D.twoRho i := fun {v} hv ↦ by
    funext i
    have hD := hv.isFiniteType
    have : ∑ r : Fin v.length, D.wordRoot v r = D.twoRho := by
      rw [CartanDatum.twoRho, finsum_mem_eq_finite_toFinset_sum _ hD.finite_positiveRoots,
        show hD.finite_positiveRoots.toFinset = Finset.univ.image (D.wordRoot v) from
          Finset.coe_injective (by simp [hv.isLongestWord.range_wordRoot hD]),
        Finset.sum_image fun r _ r' _ h ↦ hv.isLongestWord.1.wordRoot_injective hD h]
    rw [← this]
    exact (Finsupp.finsetSum_apply ..).symm
  simp only [balancedSeries, congrFun (hsum hS), congrFun (hsum hS')]

/-- Congruent R-matrices give congruent universal invariants, and so the invariant does not depend
on the reduced word when the R-matrix does not. -/
theorem universalInvariantSeries_sub_mem
    (hR : rMatrixSeries D d w hS - rMatrixSeries D d w' hS' ∈ relationIdeal d D.a 2)
    (hR' : rMatrixInvSeries D d w hS - rMatrixInvSeries D d w' hS' ∈ relationIdeal d D.a 2)
    (B : BottomTangleDiagram n) :
    universalInvariantSeries D d w hS B - universalInvariantSeries D d w' hS' B ∈
      relationIdeal d D.a n := by
  refine (TwoSidedIdeal.mem_iInf _).2 fun M ↦ ?_
  set R₁ := TwoSidedIdeal.span ({x | Rel d D.a x} ∪ {(X : PowerSeries (Free I k)) ^ M})
  set R := TwoSidedIdeal.span
    ({x | ∃ (i : Fin n) (r : _), Rel d D.a r ∧ legSeries i r = x} ∪
      {(X : PowerSeries (⨂[k] _ : Fin n, Free I k)) ^ M})
  have hMR : (X : PowerSeries (⨂[k] _ : Fin n, Free I k)) ^ M ∈ R :=
    TwoSidedIdeal.subset_span (Or.inr rfl)
  have h₂ : relationIdeal d D.a 2 ≤ TwoSidedIdeal.span
      {x | ∃ (l : Fin 2) (r : _), r ∈ R₁ ∧ legSeries (k := k) l r = x} := fun x hx ↦ by
    refine TwoSidedIdeal.span_le.2 ?_ ((TwoSidedIdeal.mem_iInf _).1 hx M)
    rintro y (⟨i, r, hr, rfl⟩ | rfl)
    · exact TwoSidedIdeal.subset_span ⟨i, r, TwoSidedIdeal.subset_span (Or.inl hr), rfl⟩
    · exact TwoSidedIdeal.subset_span ⟨0, X ^ M, TwoSidedIdeal.subset_span (Or.inr rfl),
        by simp [legSeries, mapAlgHom_apply]⟩
  have hleg : ∀ j : Fin n, R₁ ≤ R.comap (legSeries (k := k) j) := fun j ↦ by
    refine TwoSidedIdeal.span_le.2 ?_
    rintro y (hy | rfl) <;> rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap]
    · exact TwoSidedIdeal.subset_span (Or.inl ⟨j, y, hy, rfl⟩)
    · simpa [legSeries, mapAlgHom_apply] using hMR
  have hanti : ∀ r ∈ R₁, antipodeLinear d r ∈ R₁ := fun r hr ↦ by
    have hsym : ∀ i j, (d i : k) * (D.a i j : k) = (d j : k) * (D.a j i : k) := fun i j ↦ by
      rw [hS.coe_scaling, hS.coe_scaling]
      have := congrArg (fun n : ℤ ↦ (n : k)) (D.symmetrizable i j)
      push_cast at this
      exact this
    let J : TwoSidedIdeal (PowerSeries (Free I k)) := .mk' {y | antipodeLinear d y ∈ R₁}
      (by simp [R₁.zero_mem]) (fun hx hy ↦ by simpa using R₁.add_mem hx hy)
      (fun hx ↦ by simpa using R₁.neg_mem hx)
      (fun hy ↦ by simpa [antipodeLinear_apply] using R₁.mul_mem_right _ _ hy)
      (fun hx ↦ by simpa [antipodeLinear_apply] using R₁.mul_mem_left _ _ hx)
    have hJ : R₁ ≤ J := by
      refine TwoSidedIdeal.span_le.2 ?_
      rintro y (hy | rfl) <;> rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
      · exact (TwoSidedIdeal.mem_iInf _).1
          (antipodeSeries_mem hsym (fun _ _ h ↦ D.a_nonpos h) (HAdic.subset_closedSpan _ hy)) M
      · change antipodeLinear d _ ∈ R₁
        rw [antipodeLinear_apply, map_pow,
          show antipodeSeries d (X : PowerSeries (Free I k)) = op X by
            have hX := antipodeSeries_scalarSeries d (X : PowerSeries k)
            rwa [scalarSeries, PowerSeries.map_X] at hX]
        exact TwoSidedIdeal.subset_span (Or.inr (by simp))
    have := hJ hr
    rwa [TwoSidedIdeal.mem_mk'] at this
  have h := truncValue_sub_mem d D hS hS' (T₁ := R₁) (T := R)
    (fun j r hr ↦ (TwoSidedIdeal.mem_comap _).1 (hleg j hr))
    (TwoSidedIdeal.subset_span (Or.inr rfl)) hMR hanti (h₂ hR) (h₂ hR')
    (fun e ↦ by rw [balancedSeries_word d D hS hS' e, sub_self]; exact R₁.zero_mem)
    le_rfl le_rfl B
  have e₁ := mem_of_coeff_eq hMR fun m hm ↦ coeff_universalInvariantSeries d D hS B hm
  have e₂ := mem_of_coeff_eq hMR fun m hm ↦ coeff_universalInvariantSeries d D hS' B hm
  have := R.sub_mem (R.add_mem e₁ h) e₂
  convert this using 1
  abel


end Invariant

end Canon.FormalQuantumGroup

end

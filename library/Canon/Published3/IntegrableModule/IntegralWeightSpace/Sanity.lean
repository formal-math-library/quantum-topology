/-
Tests of the weight spaces of the integral form of an integrable highest weight module.
-/
import Canon.Published3.IntegrableModule.IntegralWeightSpace
import Canon.Published3.QuantumGroup.IntegralWeightSpace.Sanity
import Canon.QuantumGroup.IntegrableForm.Sanity
import Canon.Lemmas.Crystal.Loop.Singular
import Canon.Lemmas.Links3.IntegrableModule.IntegralWeightSpace

/-!
# The weight spaces of the integral form of `V(λ)`, tested

The integral form of `V(λ)` is the direct sum of its weight spaces, and the weight space for `ν`
consists of the vectors `Q v_λ` with `Q` in `_A f(ν)`.  It is spanned over `ℤ[q, q⁻¹]` by the
vectors `θ_(i₁)^(a₁) ⋯ θ_(iᵣ)^(aᵣ) v_λ` of this weight, and it is free with a finite basis of
vectors `b v_λ`, `b` in the canonical basis.  The weight space of `0` is `ℤ[q, q⁻¹] v_λ`, and that
of `n` times an index `i` is spanned by `θ_i^(n) v_λ`; it vanishes exactly for `n > ⟨h_i, λ⟩`.
-/

namespace Published3.IntegrableModule.IntegralWeightSpaceSanity

open QuantumGroup

variable {I P : Type*} [AddCommGroup P] {C : CartanDatum I} (W : WeightLattice C P) (lam : P)
  (hlam : W.IsDominant lam)

private theorem smul_smul_vector (a : laurentSubalgebra ℤ ℚ) (Q : LusztigAlgebraB C) :
    (a • Q) • QuantumGroup.IntegrableModule.vector W lam hlam =
      a • Q • QuantumGroup.IntegrableModule.vector W lam hlam :=
  smul_assoc (a : RatFunc ℚ) Q _

/-- The weight space for `ν` consists of the vectors `Q v_λ` with `Q` in `_A f(ν)`. -/
theorem mem_integralWeightSpace_iff (ν : I →₀ ℕ) (x : QuantumGroup.IntegrableModule W lam hlam) :
    x ∈ integralWeightSpace W lam hlam ν ↔
      ∃ Q ∈ LusztigAlgebra.integralWeightSpace C ν,
        x = Q • QuantumGroup.IntegrableModule.vector W lam hlam :=
  (QuantumGroup.IntegrableModule.mem_integralForm_and_mem_weightSpace_iff W lam hlam ν x).trans
    (exists_congr fun _ => (and_assoc).symm)

/-- The sum of the weight spaces is direct. -/
theorem iSupIndep_integralWeightSpace : iSupIndep (integralWeightSpace W lam hlam) := by
  have := W.free
  refine iSupIndep.mono (s := fun ν => (IntegrableModule.Carrier.weightSpace C
    (IntegrableModule.labels W lam) ν).restrictScalars (laurentSubalgebra ℤ ℚ)) (fun ν => ?_)
    fun ν x hx => (IntegrableModule.weightSpace_eq_of_free W lam hlam ν).le hx.2
  have h := IntegrableModule.iSupIndep_weightSpace C (IntegrableModule.labels W lam) ν
  rw [← Submodule.disjoint_restrictScalars_iff (S := laurentSubalgebra ℤ ℚ)] at h
  simpa only [Submodule.restrictScalars_iSup] using h

/-- The integral form is the sum of its weight spaces. -/
theorem iSup_integralWeightSpace :
    ⨆ ν, integralWeightSpace W lam hlam ν = IntegrableModule.integralForm W lam hlam := by
  refine le_antisymm (iSup_le fun _ => inf_le_left) (Submodule.span_le.mpr ?_)
  rintro _ ⟨Q, hQ, rfl⟩
  have h := (Published3.IntegralWeightSpaceSanity.integralForm_eq_iSup C).2.ge hQ
  clear hQ
  induction h using Submodule.iSup_induction' with
  | mem ν Q hQ =>
    exact Submodule.mem_iSup_of_mem ν
      ((mem_integralWeightSpace_iff W lam hlam ν _).mpr ⟨Q, hQ, rfl⟩)
  | zero =>
    rw [zero_smul]
    exact zero_mem _
  | add Q Q' _ _ h h' =>
    rw [add_smul]
    exact add_mem h h'

/-- A family of submodules of the weight spaces that spans the integral form consists of the whole
weight spaces. -/
theorem eq_integralWeightSpace_of_le_iSup
    (S : (I →₀ ℕ) → Submodule (laurentSubalgebra ℤ ℚ) (QuantumGroup.IntegrableModule W lam hlam))
    (hS : ∀ ν, S ν ≤ integralWeightSpace W lam hlam ν)
    (h : IntegrableModule.integralForm W lam hlam ≤ ⨆ ν, S ν) (ν : I →₀ ℕ) :
    integralWeightSpace W lam hlam ν = S ν := by
  refine le_antisymm (fun x hx => ?_) (hS ν)
  have h1 := h hx.1
  rw [iSup_split_single _ ν, Submodule.mem_sup] at h1
  obtain ⟨a, ha, b, hb, rfl⟩ := h1
  have hb' : b ∈ ⨆ (μ) (_ : μ ≠ ν), integralWeightSpace W lam hlam μ :=
    iSup₂_mono (fun μ _ => hS μ) hb
  have h2 : b = 0 := Submodule.disjoint_def.mp (iSupIndep_integralWeightSpace W lam hlam ν) b
    ((Submodule.add_mem_iff_right _ (hS ν ha)).mp hx) hb'
  rwa [h2, add_zero]

/-- The weight space for `ν` is spanned over `ℤ[q, q⁻¹]` by the products of divided powers of weight
`ν`, applied to the highest weight vector. -/
theorem integralWeightSpace_eq_span (ν : I →₀ ℕ) :
    integralWeightSpace W lam hlam ν = Submodule.span (laurentSubalgebra ℤ ℚ)
      {x | ∃ w : List (I × ℕ), (w.map fun p => Finsupp.single p.1 p.2).sum = ν ∧
        x = (w.map fun p => dividedPowerB
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d p.1)
          (LusztigAlgebraB.theta C p.1) p.2).prod •
            QuantumGroup.IntegrableModule.vector W lam hlam} := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨Q, hQ, rfl⟩ := (mem_integralWeightSpace_iff W lam hlam ν x).mp hx
    clear hx
    rw [Published3.IntegralWeightSpaceSanity.integralWeightSpace_eq_span] at hQ
    induction hQ using Submodule.span_induction with
    | mem Q hQ =>
      obtain ⟨w, hw, rfl⟩ := hQ
      exact Submodule.subset_span ⟨w, hw, rfl⟩
    | zero =>
      rw [zero_smul]
      exact zero_mem _
    | add Q Q' _ _ h h' =>
      rw [add_smul]
      exact add_mem h h'
    | smul a Q _ h =>
      rw [smul_smul_vector]
      exact Submodule.smul_mem _ a h
  · rintro _ ⟨w, rfl, rfl⟩
    exact (mem_integralWeightSpace_iff W lam hlam _ _).mpr
      ⟨_, Published3.IntegralWeightSpaceSanity.prod_mem_integralWeightSpace C w, rfl⟩

/-- The weight space for `ν` is free over `ℤ[q, q⁻¹]`, with a finite basis of the nonzero vectors
`b v_λ` with `b` of weight `ν` in the canonical basis. -/
theorem exists_basis_integralWeightSpace (ν : I →₀ ℕ) :
    Finite {b : LusztigAlgebraB C // (b ∈ LusztigAlgebraB.canonicalBasis C ∧
      b • QuantumGroup.IntegrableModule.vector W lam hlam ≠ 0) ∧
        b ∈ LusztigAlgebraB.weightSpace C ν} ∧
    ∃ B : Module.Basis {b : LusztigAlgebraB C // (b ∈ LusztigAlgebraB.canonicalBasis C ∧
        b • QuantumGroup.IntegrableModule.vector W lam hlam ≠ 0) ∧
          b ∈ LusztigAlgebraB.weightSpace C ν}
        (laurentSubalgebra ℤ ℚ) (integralWeightSpace W lam hlam ν),
      ∀ b, (B b : QuantumGroup.IntegrableModule W lam hlam) =
        (b : LusztigAlgebraB C) • QuantumGroup.IntegrableModule.vector W lam hlam := by
  obtain ⟨B, hB⟩ := IntegrableFormSanity.exists_basis_integralForm W lam hlam
  let g (ν : I →₀ ℕ) (b : {b : LusztigAlgebraB C // (b ∈ LusztigAlgebraB.canonicalBasis C ∧
      b • QuantumGroup.IntegrableModule.vector W lam hlam ≠ 0) ∧
        b ∈ LusztigAlgebraB.weightSpace C ν}) : QuantumGroup.IntegrableModule W lam hlam :=
    (b : LusztigAlgebraB C) • QuantumGroup.IntegrableModule.vector W lam hlam
  have hli : LinearIndependent (laurentSubalgebra ℤ ℚ) (g ν) := by
    have hg : g ν = fun b => (B ⟨b.1, b.2.1⟩ : QuantumGroup.IntegrableModule W lam hlam) :=
      funext fun b => (hB ⟨b.1, b.2.1⟩).symm
    rw [hg]
    exact (B.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)).comp
      (fun b : {b : LusztigAlgebraB C // (b ∈ LusztigAlgebraB.canonicalBasis C ∧
        b • QuantumGroup.IntegrableModule.vector W lam hlam ≠ 0) ∧
          b ∈ LusztigAlgebraB.weightSpace C ν} => ⟨b.1, b.2.1⟩)
      fun a b h => Subtype.ext (congrArg (fun x => x.1) h)
  have hS := eq_integralWeightSpace_of_le_iSup W lam hlam
    (fun ν => Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range (g ν)))
    (fun ν => Submodule.span_le.mpr ?_) (fun x hx => ?_) ν
  · refine ⟨?_, (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hS.symm), fun b => ?_⟩
    · exact ((LusztigAlgebraB.finite_canonicalBasis_inter_weightSpace C ν).subset
        fun b hb => ⟨hb.1.1, hb.2⟩).to_subtype
    · rw [Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]
  · rintro _ ⟨b, rfl⟩
    exact (mem_integralWeightSpace_iff W lam hlam ν _).mpr
      ⟨b, ⟨LusztigAlgebraB.mem_integralForm_of_mem_canonicalBasis C b.2.1.1, b.2.2⟩, rfl⟩
  · have h := Submodule.apply_mem_span_image_of_mem_span (Submodule.subtype _)
      (B.span_eq.ge (Submodule.mem_top (x := ⟨x, hx⟩)))
    refine Submodule.span_le.mpr ?_ h
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    obtain ⟨ν, hν⟩ := (LusztigAlgebraB.canonicalBasis_subset_signedBasis C b.2.1).1
    exact Submodule.mem_iSup_of_mem ν (Submodule.subset_span ⟨⟨b.1, b.2, hν⟩, (hB b).symm⟩)

/-- The weight space for `0` is `ℤ[q, q⁻¹] v_λ`. -/
theorem integralWeightSpace_zero :
    integralWeightSpace W lam hlam 0 = Submodule.span (laurentSubalgebra ℤ ℚ)
      {QuantumGroup.IntegrableModule.vector W lam hlam} := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨Q, hQ, rfl⟩ := (mem_integralWeightSpace_iff W lam hlam 0 x).mp hx
    rw [Published3.IntegralWeightSpaceSanity.integralWeightSpace_zero,
      Submodule.mem_span_singleton] at hQ
    obtain ⟨a, rfl⟩ := hQ
    refine Submodule.mem_span_singleton.mpr ⟨a, ?_⟩
    rw [smul_smul_vector, one_smul]
  · rintro _ rfl
    exact (mem_integralWeightSpace_iff W lam hlam 0 _).mpr
      ⟨1, (Published3.IntegralWeightSpaceSanity.integralWeightSpace_zero C).ge
        (Submodule.mem_span_singleton_self 1), (one_smul _ _).symm⟩

/-- The weight space for `n` times an index `i` is spanned over `ℤ[q, q⁻¹]` by `θ_i^(n) v_λ`. -/
theorem integralWeightSpace_single (i : I) (n : ℕ) :
    integralWeightSpace W lam hlam (Finsupp.single i n) = Submodule.span (laurentSubalgebra ℤ ℚ)
      {dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) n • QuantumGroup.IntegrableModule.vector W lam hlam} := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨Q, hQ, rfl⟩ := (mem_integralWeightSpace_iff W lam hlam _ x).mp hx
    rw [Published3.IntegralWeightSpaceSanity.integralWeightSpace_single,
      Submodule.mem_span_singleton] at hQ
    obtain ⟨a, rfl⟩ := hQ
    exact Submodule.mem_span_singleton.mpr ⟨a, (smul_smul_vector W lam hlam a _).symm⟩
  · rintro _ rfl
    exact (mem_integralWeightSpace_iff W lam hlam _ _).mpr
      ⟨_, (Published3.IntegralWeightSpaceSanity.integralWeightSpace_single C i n).ge
        (Submodule.mem_span_singleton_self _), rfl⟩

/-- The weight space for `n` times an index `i` vanishes exactly for `n > ⟨h_i, λ⟩`. -/
theorem integralWeightSpace_single_eq_bot_iff (i : I) (n : ℕ) :
    integralWeightSpace W lam hlam (Finsupp.single i n) = ⊥ ↔ W.coroot i lam < n := by
  rw [integralWeightSpace_single, Submodule.span_singleton_eq_bot]
  have hn : (n ≤ IntegrableModule.labels W lam i) ↔ (n : ℤ) ≤ W.coroot i lam :=
    Int.le_toNat (hlam i)
  rw [← not_le, ← hn]
  refine ⟨fun h h' => IntegrableModule.RootForm.dividedPower_smul_vector_ne_zero C
    (IntegrableModule.labels W lam) i h' h, fun h => ?_⟩
  exact (Submodule.mem_bot _).mp
    ((IntegrableModule.weightSpace_single_eq_bot C (IntegrableModule.labels W lam)
      (not_le.mp h)).le (Submodule.subset_span
        ⟨_, LusztigAlgebraB.dividedPower_theta_mem_weightSpace C _ i n, rfl⟩))

end Published3.IntegrableModule.IntegralWeightSpaceSanity

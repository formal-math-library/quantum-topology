/-
Tests for the principal gradation.
-/
import Canon.Published.Lie.PrincipalGradation
import Canon.Algebra.Lie.SLTwoTriple.Kostant
import Canon.Lemmas.Lie.Sl2Roots

/-!
# Tests for `Published.Lie.principalGradation`

* The components are the eigenspaces of `ad ρ̌`, and those of the principal grading of the library
  for Chevalley generators.
* The Lie algebra is the direct sum of the components, and the bracket adds the degrees.
* Chevalley generators have the degrees `1` and `-1`.
-/

namespace Published.Lie

namespace PrincipalGradationSanity

open LieAlgebra Module

variable {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
  [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H g] (b : (IsKilling.rootSystem H).Base)

/-- Property. The Cartan subalgebra has degree `0`. -/
theorem mem_of_mem_cartan {x : g} (hx : x ∈ H) : x ∈ principalGradation b 0 :=
  Submodule.mem_sup_left (Submodule.mem_iSup_of_mem rfl hx)

/-- Property. A root vector has the height of its root as its degree. -/
theorem mem_of_mem_rootSpace {β : H.root} {x : g}
    (hx : x ∈ rootSpace H ((IsKilling.rootSystem H).root β)) :
    x ∈ principalGradation b (b.height β) :=
  Submodule.mem_sup_right (Submodule.mem_iSup_of_mem β (Submodule.mem_iSup_of_mem rfl hx))

/-- Property. The components span the Lie algebra. -/
theorem iSup_principalGradation : ⨆ j, principalGradation b j = ⊤ := by
  rw [eq_top_iff, ← LieSubmodule.top_toSubmodule (R := K) (L := H) (M := g),
    ← LieModule.iSup_genWeightSpace_eq_top' K H g, LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun χ x hx => ?_
  by_cases h : χ.IsZero
  · refine Submodule.mem_iSup_of_mem 0 (mem_of_mem_cartan b ?_)
    rw [h] at hx
    rwa [← LieSubalgebra.mem_toLieSubmodule, ← rootSpace_zero_eq K g H]
  · let β : H.root := ⟨χ, by simpa using h⟩
    exact Submodule.mem_iSup_of_mem _ (mem_of_mem_rootSpace b (β := β) hx)

/-- There is an element of the Cartan subalgebra on which every simple root has the value `1`: half
the sum of the positive coroots. -/
theorem exists_rhoCheck : ∃ ρ : H, ∀ i ∈ b.support, (IsKilling.rootSystem H).root i ρ = 1 := by
  have h : LinearIndependent K fun i : b.support => (IsKilling.rootSystem H).root i :=
    b.linearIndepOn_root
  let e := Basis.extend h.linearIndepOn_id
  refine ⟨(evalEquiv K H).symm (e.constr K fun _ => 1), fun i hi => ?_⟩
  rw [apply_evalEquiv_symm_apply]
  have h1 : e ⟨_, Basis.subset_extend h.linearIndepOn_id ⟨⟨i, hi⟩, rfl⟩⟩ =
      (IsKilling.rootSystem H).root i := Basis.extend_apply_self _ _
  rw [← h1, Basis.constr_basis]

/-- Property. The value of a root at this element is its height. -/
theorem root_apply_rhoCheck {ρ : H} (hρ : ∀ i ∈ b.support, (IsKilling.rootSystem H).root i ρ = 1)
    (β : H.root) : (IsKilling.rootSystem H).root β ρ = b.height β := by
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int β
  rw [b.height_eq_sum hf, hf, LinearMap.sum_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [LinearMap.smul_apply, hρ i hi, zsmul_one]

/-- Comparison. The components of the principal gradation are the eigenspaces of `ad ρ̌`, where `ρ̌`
is the element of the Cartan subalgebra on which the simple roots have the value `1`. -/
theorem principalGradation_eq_eigenspace {ρ : H}
    (hρ : ∀ i ∈ b.support, (IsKilling.rootSystem H).root i ρ = 1) (d : ℤ) :
    principalGradation b d = (ad K g ρ).eigenspace (d : K) := by
  have hle : ∀ d : ℤ, principalGradation b d ≤ (ad K g ρ).eigenspace (d : K) := by
    intro d
    refine sup_le (iSup_le fun hd x hx => ?_) (iSup₂_le fun β hβ x hx => ?_)
    · obtain rfl : d = 0 := hd
      rw [End.mem_eigenspace_iff, Int.cast_zero, zero_smul]
      exact congrArg Subtype.val (LieModule.IsTrivial.trivial ρ (⟨x, hx⟩ : H))
    · have hβ' : b.height β = d := hβ
      rw [End.mem_eigenspace_iff, ← hβ', ← root_apply_rhoCheck b hρ]
      exact IsKilling.lie_eq_smul_of_mem_rootSpace hx ρ
  have hind : iSupIndep fun d : ℤ => (ad K g ρ).eigenspace (d : K) :=
    (Module.End.eigenspaces_iSupIndep (ad K g (ρ : g))).comp Int.cast_injective
  exact congrFun ((hind.le_iff_eq_of_iSup_eq_top (iSup_principalGradation b)).1 hle) d

/-- Property. The Lie algebra is the direct sum of the components. -/
theorem isInternal_principalGradation : DirectSum.IsInternal (principalGradation b) := by
  obtain ⟨ρ, hρ⟩ := exists_rhoCheck b
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ (iSup_principalGradation b)
  rw [show principalGradation b = fun d : ℤ => (ad K g ρ).eigenspace (d : K) from
    funext (principalGradation_eq_eigenspace b hρ)]
  exact (Module.End.eigenspaces_iSupIndep (ad K g (ρ : g))).comp Int.cast_injective

/-- Property. The bracket adds the degrees. -/
theorem lie_mem_principalGradation {i j : ℤ} {x y : g} (hx : x ∈ principalGradation b i)
    (hy : y ∈ principalGradation b j) : ⁅x, y⁆ ∈ principalGradation b (i + j) := by
  obtain ⟨ρ, hρ⟩ := exists_rhoCheck b
  rw [principalGradation_eq_eigenspace b hρ, End.mem_eigenspace_iff, ad_apply] at hx hy ⊢
  rw [leibniz_lie, hx, hy, smul_lie, lie_smul, ← add_smul, Int.cast_add]

omit [FiniteDimensional K g] [IsKilling K g] in
/-- On the sum `2ρ̌` of the positive coroots the simple roots have the value `2`. -/
theorem lie_twoRhoCheck_e {ι : Type*} [Fintype ι] [DecidableEq ι] {H : LieSubalgebra K g}
    (b : LieAlgebra.Basis ι H) (j : ι) : ⁅b.twoRhoCheck, b.e j⁆ = (2 : K) • b.e j := by
  set M := (b.A.submatrix (↑) (↑) : Matrix (Finset.univ : Finset ι) (Finset.univ : Finset ι)
    ℤ).map (Int.cast : ℤ → K) with hM
  have hdet : M.det ≠ 0 := by
    intro h0
    have h1 : (b.A.submatrix (↑) (↑) : Matrix (Finset.univ : Finset ι) (Finset.univ : Finset ι)
        ℤ).det = b.A.det :=
      Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv Finset.mem_univ) b.A
    have h2 := ((Int.castRingHom K).map_det (b.A.submatrix (↑) (↑) :
      Matrix (Finset.univ : Finset ι) (Finset.univ : Finset ι) ℤ)).trans h0
    rw [h1] at h2
    exact b.nondegen.det_ne_zero (by simpa using h2)
  have h2 : M.mulVec (M⁻¹.mulVec fun _ => (2 : K)) = fun _ => 2 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  simp only [LieAlgebra.Basis.twoRhoCheck, LieAlgebra.Basis.twoRhoCheckOn, ← hM, sum_lie, smul_lie,
    b.lie_h_e, ← Int.cast_smul_eq_zsmul K, smul_smul, ← Finset.sum_smul]
  congr 1
  exact Eq.trans (Finset.sum_congr rfl fun k _ => mul_comm _ _)
    (congrFun h2 ⟨j, Finset.mem_univ j⟩)

omit [H.IsCartanSubalgebra] in
/-- Comparison. With the notation of Chevalley generators, the components are those of the principal
grading of the Lie algebra. -/
theorem principalGradation_eq_principalGrading {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : LieAlgebra.Basis ι H) (d : ℤ) : principalGradation b.base d = b.principalGrading d := by
  have := b.isCartanSubalgebra
  have hmem : b.twoRhoCheck ∈ H := sum_mem fun k _ => H.smul_mem _ (b.h' k).2
  set ρ : H := (2⁻¹ : K) • ⟨b.twoRhoCheck, hmem⟩ with hρdef
  have h2 : (b.twoRhoCheck : g) = (2 : K) • (ρ : g) := by
    simp [hρdef]
  have hρ : ∀ i ∈ b.base.support, (IsKilling.rootSystem H).root i ρ = 1 := by
    intro i hi
    obtain ⟨j, hj⟩ := b.baseSupportEquiv.surjective ⟨i, hi⟩
    have h1 : (IsKilling.rootSystem H).root i = b.baseSupp j := by
      rw [← b.coe_baseSupportEquiv_apply j, hj]
      rfl
    have h3 := lie_twoRhoCheck_e b j
    have h4 := b.baseSupp_apply_smul_e j ⟨b.twoRhoCheck, hmem⟩
    have h5 : b.baseSupp j ⟨b.twoRhoCheck, hmem⟩ = 2 :=
      smul_left_injective K (b.sl2 j).e_ne_zero (h4.trans h3)
    rw [h1, hρdef, map_smul, h5, smul_eq_mul, inv_mul_cancel₀ two_ne_zero]
  rw [principalGradation_eq_eigenspace b.base hρ, LieAlgebra.Basis.principalGrading, h2]
  ext x
  simp only [End.mem_eigenspace_iff, ad_apply, smul_lie, mul_smul]
  exact (smul_right_injective g (two_ne_zero' K)).eq_iff.symm

/-- Property. The root vectors of `-β` have the opposite degree of those of `β`. -/
theorem mem_of_mem_rootSpace_neg {β : H.root} {x : g}
    (hx : x ∈ rootSpace H (-(IsKilling.rootSystem H).root β)) :
    x ∈ principalGradation b (-b.height β) := by
  obtain ⟨ρ, hρ⟩ := exists_rhoCheck b
  let γ : H.root := ⟨-β.1, by simpa using (Finset.mem_filter.1 β.2).2⟩
  have h1 : (IsKilling.rootSystem H).root γ = -(IsKilling.rootSystem H).root β := by
    ext y
    simp [γ]
  have h2 : b.height γ = -b.height β := by
    have h3 := root_apply_rhoCheck b hρ γ
    rw [h1, LinearMap.neg_apply, root_apply_rhoCheck b hρ] at h3
    exact_mod_cast h3.symm
  rw [← h2]
  exact mem_of_mem_rootSpace b (h1 ▸ hx)

omit [H.IsCartanSubalgebra] in
/-- Example. Chevalley generators have the degrees `1` and `-1`. -/
theorem generators_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (b : LieAlgebra.Basis ι H) (i : ι) :
    b.e i ∈ principalGradation b.base 1 ∧ b.f i ∈ principalGradation b.base (-1) := by
  have := b.isCartanSubalgebra
  have h1 : (IsKilling.rootSystem H).root (b.baseSupportEquiv i) = b.baseSupp i :=
    b.coe_baseSupportEquiv_apply i
  have h2 := b.base.height_one_of_mem_support (b.baseSupportEquiv i).2
  have h3 := mem_of_mem_rootSpace b.base (β := b.baseSupportEquiv i) (x := b.e i) (by
    rw [h1]
    exact (LieModule.mem_genWeightSpace _ _ _).2 fun x => ⟨1, by simp⟩)
  have h4 := mem_of_mem_rootSpace_neg b.base (β := b.baseSupportEquiv i) (x := b.f i) (by
    rw [h1]
    exact (LieModule.mem_genWeightSpace _ _ _).2 fun x =>
      ⟨1, by simp [← eq_neg_iff_add_eq_zero]⟩)
  rw [h2] at h3 h4
  exact ⟨h3, h4⟩

/-- Property. The degree of a nonzero homogeneous element is unique. -/
theorem eq_of_mem_of_mem {i j : ℤ} {x : g} (hx : x ≠ 0) (hi : x ∈ principalGradation b i)
    (hj : x ∈ principalGradation b j) : i = j := by
  by_contra hij
  exact hx (Submodule.disjoint_def.1
    ((isInternal_principalGradation b).submodule_iSupIndep.pairwiseDisjoint hij) x hi hj)

/-- Example. In `sl₂` the matrices `e`, `h` and `f` have the degrees `1`, `0` and `-1`, and `f` does
not have degree `1`. -/
theorem principalGradation_sl2 :
    Sl2Chevalley.e ℚ ∈ principalGradation (Sl2Chevalley.basis ℚ).base 1 ∧
      Sl2Chevalley.h ℚ ∈ principalGradation (Sl2Chevalley.basis ℚ).base 0 ∧
      Sl2Chevalley.f ℚ ∈ principalGradation (Sl2Chevalley.basis ℚ).base (-1) ∧
      Sl2Chevalley.f ℚ ∉ principalGradation (Sl2Chevalley.basis ℚ).base 1 := by
  obtain ⟨he, hf⟩ := generators_mem (Sl2Chevalley.basis ℚ) ()
  refine ⟨he, mem_of_mem_cartan _ (Sl2Chevalley.hCartan ℚ).2, hf, fun h => ?_⟩
  exact absurd (eq_of_mem_of_mem _ ((Sl2Chevalley.basis ℚ).sl2 ()).f_ne_zero h hf) (by decide)

end PrincipalGradationSanity

end Published.Lie

import Canon.Other.Proofs.Lemmas.QuantumGroup.DualWeylCriterion
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.SingularSpace
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylFiltrationCharacter

/-!
# The dimension of the singular vectors of a module with a dual Weyl filtration

Singular vectors lift along a map whose kernel has a dual Weyl filtration, and a dual Weyl module
has a line of them, in the weight below which all its weights lie. So in a module with a dual Weyl
filtration the dimension of the singular vectors of a weight depends on the character alone; in
particular it does not vary with the parameter.

## Main statements

* `Canon.LusztigSpecialisation.finrank_weightSpace_contragredient`
* `Canon.LusztigSpecialisation.exists_singular_lift`
* `Canon.LusztigSpecialisation.finrank_singularSpace_eq_of_formalCharacter_eq`
-/

noncomputable section

open Module CategoryTheory

namespace Canon.LusztigSpecialisation

open lusztigForm

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ : kˣ}

section Contragredient

variable {Q W : Type u} [AddCommGroup Q] [Module k Q] [Module (LusztigSpecialisation D ζ) Q]
  [IsScalarTower k (LusztigSpecialisation D ζ) Q] [AddCommGroup W] [Module k W]
  [Module (LusztigSpecialisation D ζ) W] [IsScalarTower k (LusztigSpecialisation D ζ) W]

/-- The weight spaces of a contragredient are dual to those of the negative weights. -/
theorem finrank_weightSpace_contragredient [FiniteDimensional k W] {d : Q ≃ₗ[k] Module.Dual k W}
    (hd : ∀ (h : LusztigSpecialisation D ζ) (x : Q) (w : W),
      d (h • x) w = d x (HopfAlgebra.antipode k h • w))
    (hW : IsTypeOne D ζ W) (ν : I → ℤ) :
    finrank k (weightSpace D ζ Q ν) = finrank k (weightSpace D ζ W (-ν)) := by
  let Φ : weightSpace D ζ Q ν →ₗ[k] Module.Dual k (weightSpace D ζ W (-ν)) :=
    ((weightSpace D ζ W (-ν)).subtype.dualMap ∘ₗ d.toLinearMap).domRestrict (weightSpace D ζ Q ν)
  have hinj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun x hx => by
    refine Subtype.ext (d.map_eq_zero_iff.1 (LinearMap.ext fun w => ?_))
    have hw : w ∈ ⨆ ρ, weightSpace D ζ W ρ := by
      rw [show ⨆ ρ, weightSpace D ζ W ρ = ⊤ from hW]; trivial
    induction hw using Submodule.iSup_induction' with
    | mem ρ w hw =>
      rcases eq_or_ne ρ (-ν) with rfl | h
      · exact LinearMap.congr_fun hx ⟨w, hw⟩
      · exact apply_eq_zero_of_weight_ne hd h x.2 hw
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
  have hsurj : Function.Surjective Φ := fun f => by
    let Z := FinDimModule.of k (LusztigSpecialisation D ζ) W
    let e : Q ≃ₗ[LusztigSpecialisation D ζ] (Zᘁ : FinDimModule k (LusztigSpecialisation D ζ)) :=
      { d with map_smul' := fun h x => LinearMap.ext fun w => hd h x w }
    obtain ⟨u, hu, huzero, hufix⟩ := hW.exists_projection (-ν)
    let p : W →ₗ[k] weightSpace D ζ W (-ν) :=
      LinearMap.codRestrict _ (Algebra.lsmul k k W u) hu
    let φ : Module.Dual k Z := f ∘ₗ p
    have hφ := mem_weightSpace_rightDual (X := Z) hW (μ := -ν) (φ := φ) fun ρ hρ x hx =>
      (congrArg f (Subtype.ext (huzero ρ hρ x hx) : p x = 0)).trans (map_zero f)
    rw [neg_neg] at hφ
    refine ⟨⟨e.symm φ, map_mem_weightSpace e.symm.toLinearMap hφ⟩, LinearMap.ext fun w => ?_⟩
    show d (d.symm φ) w.1 = f w
    exact (LinearMap.congr_fun (d.apply_symm_apply φ) w.1).trans
      (congrArg f (Subtype.ext (hufix W _ w.2)))
  rw [(LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩).finrank_eq, Subspace.dual_finrank_eq]

end Contragredient

section Weights

variable (hD : D.IsFiniteType)
include hD

/-- Two dominant weights in one orbit of the Weyl group are equal. -/
lemma eq_of_weylGroup_apply_natCast {a b : I → ℕ} {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : w ∈ D.weightLattice.weylGroup) (h : w (fun i => (a i : ℤ)) = fun i => (b i : ℤ)) :
    a = b := by
  cases @nonempty_fintype I hD.1
  have := finiteDimensional_weylModule (k := ℚ) (ζ := 1) (n := a) hD
  have := finiteDimensional_weylModule (k := ℚ) (ζ := 1) (n := b) hD
  have ha := isGreatestWeight_weylModule (k := ℚ) (ζ := 1) (n := a) hD
  have hb := isGreatestWeight_weylModule (k := ℚ) (ζ := 1) (n := b) hD
  obtain ⟨x, hx, ex⟩ := ha.2.2 _ (h ▸ weightSpace_weylGroup_ne_bot hw ha.2.1)
  have h' : w⁻¹ (fun i => (b i : ℤ)) = fun i => (a i : ℤ) := by
    rw [← h]; exact w.symm_apply_apply _
  obtain ⟨y, hy, ey⟩ := hb.2.2 _ (h' ▸ weightSpace_weylGroup_ne_bot (inv_mem hw) hb.2.1)
  rw [ex, add_assoc, left_eq_add, ← map_add] at ey
  have hx0 := ((add_eq_zero_iff_of_nonneg hx hy).1
    (hD.rootHom_injective (ey.trans (map_zero _).symm))).1
  rw [hx0, map_zero, add_zero] at ex
  exact funext fun i => by exact_mod_cast congrFun ex i

end Weights

section DualWeylModule

variable (hD : D.IsFiniteType) {m : I → ℕ} {Q : Type u} [AddCommGroup Q] [Module k Q]
  [Module (LusztigSpecialisation D ζ) Q] [IsScalarTower k (LusztigSpecialisation D ζ) Q]
  (hQ : IsContragredientOf k (LusztigSpecialisation D ζ) Q (WeylModule D ζ m))
include hD hQ

/-- A dual Weyl module has one line of singular vectors. -/
theorem exists_finrank_singularSpace_dualWeyl :
    ∃ l : I → ℕ, (∃ w ∈ D.weightLattice.weylGroup,
        w (-fun i => (l i : ℤ)) = fun i => (m i : ℤ)) ∧
      finrank k (singularSpace D ζ Q fun i => (l i : ℤ)) = 1 ∧
      ∀ μ : I → ℤ, μ ≠ (fun i => (l i : ℤ)) → singularSpace D ζ Q μ = ⊥ := by
  cases @nonempty_fintype I hD.1
  obtain ⟨d, hd⟩ := hQ
  obtain ⟨l, ⟨w₁, hw₁, hw₁m⟩, -⟩ := exists_lowest_weight (ζ := ζ) hD m
  obtain ⟨m', ⟨w, hw, hwm⟩, η, hη, hηw, hηspan, hηF⟩ := exists_lowest_weight (ζ := ζ) hD l
  obtain rfl : m = m' := eq_of_weylGroup_apply_natCast hD (mul_mem hw hw₁) (by
    rw [LinearEquiv.mul_apply, ← hwm, ← hw₁m, ← map_neg, neg_neg])
  have := finiteDimensional_weylModule (ζ := ζ) (n := m) hD
  have : FiniteDimensional k Q := Module.Finite.equiv d.symm
  have htop : ∀ {ν}, weightSpace D ζ Q ν ≠ ⊥ → ∃ x : I →₀ ℤ, 0 ≤ x ∧
      (fun i => (l i : ℤ)) = ν + D.weightLattice.rootHom x := fun hν =>
    exists_of_weightSpace_dualWeyl_ne_bot hD hw hwm hη hηw hηspan hηF hd hν
  have hsing : singularSpace D ζ Q (fun i => (l i : ℤ)) = weightSpace D ζ Q fun i => (l i : ℤ) :=
    le_antisymm (singularSpace_le_weightSpace _) fun v hv => mem_singularSpace.2 ⟨hv,
      fun i r hr => by
        by_contra hne
        obtain ⟨x, hx, ex⟩ := htop ((Submodule.ne_bot_iff _).2
          ⟨_, dividedE_smul_mem_weightSpace_add i hv r, hne⟩)
        rw [show (fun j => (fun i => (l i : ℤ)) j + (r : ℤ) * D.a j i) =
            (fun i => (l i : ℤ)) + D.weightLattice.rootHom (Finsupp.single i (r : ℤ)) by
          funext j; simp [CartanDatum.weightLattice, mul_comm], add_assoc, left_eq_add,
          ← map_add] at ex
        have := ((add_eq_zero_iff_of_nonneg (Finsupp.single_nonneg.2 (Int.natCast_nonneg r)) hx).1
          (hD.rootHom_injective (ex.trans (map_zero _).symm))).1
        exact hr (by exact_mod_cast Finsupp.single_eq_zero.1 this)⟩
  refine ⟨l, ⟨w, hw, hwm⟩, ?_, fun μ hμ => (Submodule.eq_bot_iff _).2 fun v hv => ?_⟩
  · rw [hsing, finrank_weightSpace_contragredient hd (isTypeOne_weylModule D ζ m), hηspan,
      finrank_span_singleton hη]
  obtain ⟨hv, hE⟩ := mem_singularSpace.1 hv
  by_contra hv0
  have hdom := isDominant_of_highest hv hv0 hE
  obtain ⟨n, rfl⟩ : ∃ n : I → ℕ, μ = fun i => (n i : ℤ) :=
    ⟨fun i => (μ i).toNat, funext fun i => (Int.toNat_of_nonneg (hdom i)).symm⟩
  obtain ⟨σ, hσ⟩ := exists_weylModuleHom_of_highest hv hE
  obtain ⟨x, hx, ex⟩ := exists_of_weylModuleHom_ne_zero hD hw hwm hη hηspan hd (σ := σ)
    fun h => hv0 (by rw [← hσ, h, LinearMap.zero_apply])
  obtain ⟨y, hy, ey⟩ := htop ((Submodule.ne_bot_iff _).2 ⟨v, hv, hv0⟩)
  rw [ex, add_assoc, left_eq_add, ← map_add] at ey
  have hx0 := ((add_eq_zero_iff_of_nonneg hx hy).1
    (hD.rootHom_injective (ey.trans (map_zero _).symm))).1
  rw [hx0, map_zero, add_zero] at ex
  exact hμ ex

end DualWeylModule

section Lift

variable {V Q : Type u} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V] [FiniteDimensional k V] [AddCommGroup Q]
  [Module k Q] [Module (LusztigSpecialisation D ζ) Q]
  [IsScalarTower k (LusztigSpecialisation D ζ) Q] (hD : D.IsFiniteType) (hV : IsTypeOne D ζ V)
  {g : V →ₗ[LusztigSpecialisation D ζ] Q}
include hD hV

/-- Singular vectors lift along maps whose kernel has a dual Weyl filtration. -/
theorem exists_singular_lift (hg : Function.Surjective g)
    (hker : HasDualWeylFiltration D ζ (LinearMap.ker g)) {μ : I → ℤ} {y : Q}
    (hy : y ∈ singularSpace D ζ Q μ) : ∃ x ∈ singularSpace D ζ V μ, g x = y := by
  cases @nonempty_fintype I hD.1
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, zero_mem _, map_zero g⟩
  have : FiniteDimensional k Q := Module.Finite.of_surjective (g.restrictScalars k) hg
  obtain ⟨hy, hE⟩ := mem_singularSpace.1 hy
  obtain ⟨n, rfl⟩ : ∃ n : I → ℕ, μ = fun i => (n i : ℤ) :=
    ⟨fun i => (μ i).toNat,
      funext fun i => (Int.toNat_of_nonneg (isDominant_of_highest hy hy0 hE i)).symm⟩
  obtain ⟨σ, hσ⟩ := exists_weylModuleHom_of_highest hy hE
  have := finiteDimensional_weylModule (ζ := ζ) (n := n) hD
  let E := LinearMap.ker (g ∘ₗ LinearMap.fst _ V (WeylModule D ζ n) -
    σ ∘ₗ LinearMap.snd _ V (WeylModule D ζ n))
  have hmem : ∀ x, x ∈ E ↔ g x.1 = σ x.2 := fun x => by
    simp [E, LinearMap.mem_ker, sub_eq_zero]
  have : FiniteDimensional k E :=
    Module.Finite.of_injective (E.subtype.restrictScalars k) E.injective_subtype
  let p : E →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n := LinearMap.snd _ _ _ ∘ₗ E.subtype
  have hp : Function.Surjective p := fun z => by
    obtain ⟨x, hx⟩ := hg (σ z)
    exact ⟨⟨(x, z), (hmem _).2 hx⟩, rfl⟩
  let κ : LinearMap.ker g →ₗ[LusztigSpecialisation D ζ] LinearMap.ker p :=
    { toFun := fun x => ⟨⟨(x.1, 0), (hmem _).2
          ((show g x.1 = 0 from x.2).trans (map_zero σ).symm)⟩, rfl⟩
      map_add' := fun a b => Subtype.ext (Subtype.ext (Prod.ext rfl (zero_add _).symm))
      map_smul' := fun a b => Subtype.ext (Subtype.ext (Prod.ext rfl (smul_zero _).symm)) }
  have hκ : Function.Bijective κ := by
    refine ⟨fun a b h => Subtype.ext (congrArg (fun x => x.1.1.1) h), fun z => ?_⟩
    have hz : z.1.1.2 = 0 := z.2
    refine ⟨⟨z.1.1.1, ?_⟩, Subtype.ext (Subtype.ext (Prod.ext rfl hz.symm))⟩
    rw [LinearMap.mem_ker, (hmem _).1 z.1.2, hz, map_zero]
  obtain ⟨s, hs⟩ :=
    exists_section_weylModule hD ((hV.prod (isTypeOne_weylModule D ζ n)).submodule E) hp
      (hker.of_linearEquiv (LinearEquiv.ofBijective κ hκ))
  let τ : WeylModule D ζ n →ₗ[LusztigSpecialisation D ζ] V :=
    LinearMap.fst _ _ _ ∘ₗ E.subtype ∘ₗ s
  refine ⟨τ (weylVector D ζ n), mem_singularSpace.2
    ⟨map_mem_weightSpace τ weylVector_mem_weightSpace, fun i r hr => ?_⟩, ?_⟩
  · rw [← map_smul, dividedE_smul_weylVector i hr, map_zero]
  · have := (hmem _).1 (s (weylVector D ζ n)).2
    rwa [show (s (weylVector D ζ n)).1.2 = weylVector D ζ n from LinearMap.congr_fun hs _,
      hσ] at this

/-- The singular vectors of an extension by a module with a dual Weyl filtration. -/
theorem finrank_singularSpace_of_exact {U : Type u} [AddCommGroup U] [Module k U]
    [Module (LusztigSpecialisation D ζ) U] [IsScalarTower k (LusztigSpecialisation D ζ) U]
    {f : U →ₗ[LusztigSpecialisation D ζ] V} (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hU : HasDualWeylFiltration D ζ U) (μ : I → ℤ) :
    finrank k (singularSpace D ζ V μ) =
      finrank k (singularSpace D ζ U μ) + finrank k (singularSpace D ζ Q μ) := by
  have hsub : ∀ {A B : Type u} [AddCommGroup A] [Module k A] [Module (LusztigSpecialisation D ζ) A]
      [IsScalarTower k (LusztigSpecialisation D ζ) A] [AddCommGroup B] [Module k B]
      [Module (LusztigSpecialisation D ζ) B] [IsScalarTower k (LusztigSpecialisation D ζ) B]
      (h : A →ₗ[LusztigSpecialisation D ζ] B), ∀ x ∈ singularSpace D ζ A μ,
      h x ∈ singularSpace D ζ B μ := fun h x hx => mem_singularSpace.2
    ⟨map_mem_weightSpace h (mem_singularSpace.1 hx).1, fun i r hr => by
      rw [← map_smul, (mem_singularSpace.1 hx).2 i r hr, map_zero]⟩
  let φ : singularSpace D ζ U μ →ₗ[k] singularSpace D ζ V μ :=
    (f.restrictScalars k).restrict (hsub f)
  let ψ : singularSpace D ζ V μ →ₗ[k] singularSpace D ζ Q μ :=
    (g.restrictScalars k).restrict (hsub g)
  have hker' : HasDualWeylFiltration D ζ (LinearMap.ker g) :=
    hU.of_linearEquiv ((LinearEquiv.ofInjective f hf).trans
      (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.1 hfg).symm))
  have hψ : Function.Surjective ψ := fun ⟨y, hy⟩ => by
    obtain ⟨x, hx, rfl⟩ := exists_singular_lift hD hV hg hker' hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have hkψ : LinearMap.ker ψ = LinearMap.range φ := by
    ext ⟨x, hx⟩
    refine ⟨fun hx' => ?_, ?_⟩
    · obtain ⟨y, rfl⟩ := (hfg x).1 (congrArg Subtype.val (LinearMap.mem_ker.1 hx'))
      refine ⟨⟨y, mem_singularSpace.2 ⟨mem_weightSpace_of_map_mem hf (mem_singularSpace.1 hx).1,
        fun i r hr => hf ?_⟩⟩, rfl⟩
      rw [map_smul, map_zero, (mem_singularSpace.1 hx).2 i r hr]
    · rintro ⟨y, hy⟩
      refine LinearMap.mem_ker.2 (Subtype.ext ?_)
      show g x = 0
      rw [show x = f y.1 from (congrArg Subtype.val hy).symm]
      exact (hfg _).2 ⟨_, rfl⟩
  have hφ : Function.Injective φ := fun a b h => Subtype.ext (hf (congrArg Subtype.val h))
  have : FiniteDimensional k U := Module.Finite.of_injective (f.restrictScalars k) hf
  have h1 := ψ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hψ, finrank_top, hkψ, LinearMap.finrank_range_of_inj hφ] at h1
  omega

end Lift

/-- The negation of weights on formal sums. -/
private def negWeights : AddMonoidAlgebra ℤ (I → ℤ) →+* AddMonoidAlgebra ℤ (I → ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (negAddMonoidHom : (I → ℤ) →+ (I → ℤ))

private lemma coeff_negWeights (χ : AddMonoidAlgebra ℤ (I → ℤ)) (ν : I → ℤ) :
    (negWeights χ).coeff ν = χ.coeff (-ν) := by
  conv_lhs => rw [← neg_neg ν]
  exact Finsupp.mapDomain_apply neg_injective χ.coeff (-ν)

/-- The dimension of the singular vectors of a dual Weyl module read off its character. -/
private lemma finrank_singularSpace_dualWeyl_eq_coeff (hD : D.IsFiniteType) {m' : I → ℕ}
    {Q : Type u} [AddCommGroup Q] [Module k Q] [Module (LusztigSpecialisation D ζ) Q]
    [IsScalarTower k (LusztigSpecialisation D ζ) Q] [FiniteDimensional k Q]
    (hQ : IsContragredientOf k (LusztigSpecialisation D ζ) Q (WeylModule D ζ m')) {n m : I → ℕ}
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ D.weightLattice.weylGroup)
    (hwm : w (-fun i => (n i : ℤ)) = fun i => (m i : ℤ)) :
    (finrank k (singularSpace D ζ Q fun i => (n i : ℤ)) : ℤ) =
      (negWeights (formalCharacter D ζ Q) * D.alternatingSum D.weylVector).coeff
        ((fun i => (m i : ℤ)) + D.weylVector) := by
  classical
  cases @nonempty_fintype I hD.1
  set μ : I → ℤ := fun i => (n i : ℤ) with hμ
  have hWm := finiteDimensional_weylModule (ζ := ζ) (n := m') hD
  obtain ⟨l, ⟨v, hv, hvm⟩, hl, hne⟩ := exists_finrank_singularSpace_dualWeyl hD hQ
  obtain ⟨d, hd⟩ := hQ
  have hchar : negWeights (formalCharacter D ζ
      Q) =
      formalCharacter D ζ (WeylModule D ζ m') := by
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun ν => ?_)
    rw [coeff_negWeights, formalCharacter_coeff, formalCharacter_coeff,
      finrank_weightSpace_contragredient hd (isTypeOne_weylModule D ζ m'), neg_neg]
  have hmult := weylMultiplicity_weylModule (ζ := ζ) hD m' fun i => (m i : ℤ)
  rw [weylMultiplicity, if_pos (show D.weightLattice.IsDominant fun i => (m i : ℤ) from
    fun i => Int.natCast_nonneg _)] at hmult
  rw [hchar, hmult]
  by_cases hnl : n = l
  · subst hnl
    have hmm : m = m' := eq_of_weylGroup_apply_natCast hD
      (mul_mem hv (inv_mem hw)) (by
        rw [LinearEquiv.mul_apply, ← hwm, ← hvm]
        exact congrArg v (w.symm_apply_apply _))
    rw [hl, hmm, if_pos rfl, Nat.cast_one]
  · rw [hne μ fun h => hnl (funext fun i => Int.natCast_inj.1 (congrFun h i)), finrank_bot,
      Nat.cast_zero, if_neg fun h => hnl ?_]
    refine eq_of_weylGroup_apply_natCast hD (mul_mem (inv_mem hv) hw) ?_
    rw [LinearEquiv.mul_apply, ← neg_inj, ← map_neg, ← map_neg, hwm, h, ← hvm]
    exact v.symm_apply_apply _

/-- The dimension of the singular vectors read off the character. -/
private lemma finrank_singularSpace_eq_coeff (hD : D.IsFiniteType) {V : Type u} [AddCommGroup V]
    [Module k V] [Module (LusztigSpecialisation D ζ) V]
    [IsScalarTower k (LusztigSpecialisation D ζ) V] [FiniteDimensional k V]
    (hV : IsTypeOne D ζ V) (hT : HasDualWeylFiltration D ζ V) {n m : I → ℕ}
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ D.weightLattice.weylGroup)
    (hwm : w (-fun i => (n i : ℤ)) = fun i => (m i : ℤ)) :
    (finrank k (singularSpace D ζ V fun i => (n i : ℤ)) : ℤ) =
      (negWeights (formalCharacter D ζ V) * D.alternatingSum D.weylVector).coeff
        ((fun i => (m i : ℤ)) + D.weylVector) := by
  classical
  cases @nonempty_fintype I hD.1
  set μ : I → ℤ := fun i => (n i : ℤ) with hμ
  obtain ⟨N, S, h0, htop, hS⟩ := hT
  suffices key : ∀ j : Fin (N + 1), HasDualWeylFiltration D ζ (S j) ∧
      (finrank k (singularSpace D ζ (S j) μ) : ℤ) =
        (negWeights (formalCharacter D ζ (S j)) * D.alternatingSum D.weylVector).coeff
          ((fun i => (m i : ℤ)) + D.weylVector) by
    let e : V ≃ₗ[LusztigSpecialisation D ζ] S (Fin.last N) :=
      Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ htop.symm)
    obtain ⟨-, h⟩ := key (Fin.last N)
    rw [formalCharacter_congr e, ← h]
    refine congrArg Nat.cast (LinearEquiv.finrank_eq (?_ : singularSpace D ζ V μ ≃ₗ[k] _))
    refine (LinearEquiv.ofSubmodules (e.restrictScalars k) _ _ ?_)
    refine le_antisymm ?_ fun y hy => ⟨e.symm y, mem_singularSpace.2
      ⟨map_mem_weightSpace e.symm.toLinearMap (mem_singularSpace.1 hy).1, fun i r hr => by
        rw [← map_smul, (mem_singularSpace.1 hy).2 i r hr, map_zero]⟩, e.apply_symm_apply y⟩
    rintro _ ⟨x, hx, rfl⟩
    exact mem_singularSpace.2 ⟨map_mem_weightSpace e.toLinearMap (mem_singularSpace.1 hx).1,
      fun i r hr => by
        show ofForm D ζ (dividedE D i r) • e x = 0
        rw [← map_smul, (mem_singularSpace.1 hx).2 i r hr, map_zero]⟩
  intro j
  induction j using Fin.induction with
  | zero =>
    have : Subsingleton (S 0) := by rw [h0]; infer_instance
    refine ⟨⟨0, fun _ => ⊥, rfl, Subsingleton.elim _ _, fun j => j.elim0⟩, ?_⟩
    rw [formalCharacter_of_subsingleton, map_zero, zero_mul, Module.finrank_zero_of_subsingleton]
    simp
  | succ j ih =>
    obtain ⟨hU, ih⟩ := ih
    obtain ⟨hle, m', hQ⟩ := hS j
    have : FiniteDimensional k (S j.succ) :=
      Module.Finite.of_injective ((S j.succ).subtype.restrictScalars k) Subtype.val_injective
    have hV' := hV.submodule (S j.succ)
    have hfg : Function.Exact (Submodule.inclusion hle)
        ((S j.castSucc).submoduleOf (S j.succ)).mkQ := fun y =>
      (Submodule.Quotient.mk_eq_zero _).trans
        ⟨fun h => ⟨⟨_, h⟩, Subtype.ext rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩
    refine ⟨HasDualWeylFiltration.of_exact (Submodule.inclusion_injective hle)
      (Submodule.mkQ_surjective _) hfg hU
      ((hasWeylFiltration_weylModule m').hasDualWeylFiltration hQ), ?_⟩
    rw [finrank_singularSpace_of_exact hD hV' (Submodule.inclusion_injective hle)
        (Submodule.mkQ_surjective _) hfg hU μ,
      formalCharacter_of_exact hV' (Submodule.inclusion_injective hle)
        (Submodule.mkQ_surjective _) hfg, map_add negWeights, add_mul, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Nat.cast_add, ih]
    refine congrArg (_ + ·) ?_
    have := finiteDimensional_weylModule (ζ := ζ) (n := m') hD
    have : FiniteDimensional k (↥(S j.succ) ⧸ (S j.castSucc).submoduleOf (S j.succ)) :=
      Module.Finite.equiv hQ.choose.symm
    exact finrank_singularSpace_dualWeyl_eq_coeff hD hQ hw hwm

/-- **The dimension of the singular vectors of a weight depends on the character alone**, for
modules with dual Weyl filtrations at any two parameters. -/
theorem finrank_singularSpace_eq_of_formalCharacter_eq (hD : D.IsFiniteType) {ζ' : kˣ}
    {V : Type u} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
    [IsScalarTower k (LusztigSpecialisation D ζ) V] [FiniteDimensional k V]
    {V' : Type u} [AddCommGroup V'] [Module k V'] [Module (LusztigSpecialisation D ζ') V']
    [IsScalarTower k (LusztigSpecialisation D ζ') V'] [FiniteDimensional k V']
    (hV : IsTypeOne D ζ V) (hVT : HasDualWeylFiltration D ζ V)
    (hV' : IsTypeOne D ζ' V') (hV'T : HasDualWeylFiltration D ζ' V')
    (h : formalCharacter D ζ V = formalCharacter D ζ' V') (μ : I → ℤ) :
    finrank k (singularSpace D ζ V μ) = finrank k (singularSpace D ζ' V' μ) := by
  cases @nonempty_fintype I hD.1
  by_cases hμ : D.weightLattice.IsDominant μ
  · obtain ⟨n, rfl⟩ : ∃ n : I → ℕ, μ = fun i => (n i : ℤ) :=
      ⟨fun i => (μ i).toNat, funext fun i => (Int.toNat_of_nonneg (hμ i)).symm⟩
    obtain ⟨m, ⟨w, hw, hwm⟩, -⟩ := exists_lowest_weight (ζ := ζ) hD n
    exact_mod_cast (finrank_singularSpace_eq_coeff hD hV hVT hw hwm).trans
      ((congrArg (fun χ => (negWeights χ * D.alternatingSum D.weylVector).coeff
        ((fun i => (m i : ℤ)) + D.weylVector)) h).trans
        (finrank_singularSpace_eq_coeff hD hV' hV'T hw hwm).symm)
  · have h0 : ∀ {η : kˣ} (W : Type u) [AddCommGroup W] [Module k W]
        [Module (LusztigSpecialisation D η) W] [IsScalarTower k (LusztigSpecialisation D η) W]
        [FiniteDimensional k W], singularSpace D η W μ = ⊥ := fun W => by
      intros
      refine (Submodule.eq_bot_iff _).2 fun v hv => by_contra fun hv0 => hμ ?_
      exact isDominant_of_highest (mem_singularSpace.1 hv).1 hv0 (mem_singularSpace.1 hv).2
    rw [h0 V, h0 V', finrank_bot, finrank_bot]

end Canon.LusztigSpecialisation

end

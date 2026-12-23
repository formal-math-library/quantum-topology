import Canon.Other.Proofs.Lemmas.HopfAlgebra.NegligibleRetract
import Canon.Other.Proofs.Lemmas.QuantumGroup.FilteredComponent
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Closure
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Existence
import Canon.Other.Proofs.Lemmas.QuantumGroup.WallPair
import Canon.Other.Proofs.QuantumGroup.TiltingCategory

/-!
# Negligibility of tilting modules outside the alcove

Let `x = n + ρ` have a wall weight `p` next to it, mirrored below `x`. Then `T(n)` is a direct
summand of `T(p - ρ) ⊗ W` for a tilting module `W` whose weights are no longer than `x - p`, and
`T(p - ρ)` is negligible, its layers being on walls; so `T(n)` is negligible. This extends to every
weight that exceeds such a weight coordinatewise.

The summand is found by induction on the wall weight: an indecomposable summand with the layer `x`
cannot have its highest weight at the lower member of a pair, since the map of that Weyl module
into it would make the Weyl module a retract of a negligible module.

## Main statements

* `Canon.LusztigSpecialisation.isNegligibleModule_of_isWallPair`
* `Canon.LusztigSpecialisation.isNegligibleModule_of_not_mem`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Finsupp Module

namespace Canon.LusztigSpecialisation

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ s : kˣ}
  {word : List I}

/-- The negative of a weight of a module is a weight of its dual. -/
theorem weightSpace_rightDual_ne_bot {X : FinDimModule k (LusztigSpecialisation D ζ)}
    (hX : IsTypeOne D ζ X) {μ : I → ℤ} (hμ : weightSpace D ζ X μ ≠ ⊥) :
    weightSpace D ζ (Xᘁ : FinDimModule k (LusztigSpecialisation D ζ)) (-μ) ≠ ⊥ := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hμ
  obtain ⟨u, -, hzero, hfix⟩ := hX.exists_projection μ
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual k X, f v ≠ 0 := by
    by_contra! hf
    exact hv0 ((Module.forall_dual_apply_eq_zero_iff k v).1 hf)
  refine (Submodule.ne_bot_iff _).2 ⟨f ∘ₗ Algebra.lsmul k k X u, mem_weightSpace_rightDual hX
    fun ρ hρ x hx => (congrArg f (hzero ρ hρ x hx)).trans (map_zero f), fun h0 => hf ?_⟩
  rw [← hfix X v hv]
  exact LinearMap.congr_fun h0 v

/-- The negative of a weight of the dual of a module is a weight of the module. -/
theorem weightSpace_ne_bot_of_rightDual (hD : D.IsFiniteType)
    {X : FinDimModule k (LusztigSpecialisation D ζ)} (hX : IsTypeOne D ζ X) {μ : I → ℤ}
    (hμ : weightSpace D ζ (Xᘁ : FinDimModule k (LusztigSpecialisation D ζ)) μ ≠ ⊥) :
    weightSpace D ζ X (-μ) ≠ ⊥ := by
  let e := FinDimModule.pivotalMap (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD) X
  obtain ⟨v, hv, hv0⟩ :=
    (Submodule.ne_bot_iff _).1 (weightSpace_rightDual_ne_bot (isTypeOne_rightDual hX) hμ)
  let f : ((Xᘁ)ᘁ : FinDimModule k (LusztigSpecialisation D ζ)) →ₗ[LusztigSpecialisation D ζ] X :=
    { e.inv.hom.hom.hom with map_smul' := FinDimModule.comm_apply e.inv }
  refine (Submodule.ne_bot_iff _).2 ⟨f v, map_mem_weightSpace f hv, fun h0 => hv0 ?_⟩
  have h1 := congrArg e.hom.hom.hom.hom h0
  rwa [map_zero, show e.hom.hom.hom.hom (f v) = v from
    LinearMap.congr_fun (congrArg (fun m => m.hom.hom.hom) e.inv_hom_id) v] at h1

/-- The greatest weights of two modules add up to that of their tensor product. -/
theorem isGreatestWeight_tensor (hD : D.IsFiniteType)
    {X Y : FinDimModule k (LusztigSpecialisation D ζ)} (hX : IsTypeOne D ζ X)
    (hY : IsTypeOne D ζ Y) {a b : I → ℤ} (ha : IsGreatestWeight D ζ X a)
    (hb : IsGreatestWeight D ζ Y b) :
    IsGreatestWeight D ζ (X ⊗ Y : FinDimModule k (LusztigSpecialisation D ζ)) (a + b) := by
  classical
  obtain ⟨s, _, e, we, he⟩ := exists_weightBasis D ζ X hX
  obtain ⟨t, _, f, wf, hf⟩ := exists_weightBasis D ζ Y hY
  let B : Basis (s × t) k (X ⊗ Y : FinDimModule k (LusztigSpecialisation D ζ)) := e.tensorProduct f
  have hB : ∀ p, B p ∈ weightSpace D ζ (X ⊗ Y : FinDimModule k (LusztigSpecialisation D ζ))
      (we p.1 + wf p.2) := fun p => by
    rw [show B p = e p.1 ⊗ₜ[k] f p.2 from Basis.tensorProduct_apply e f p.1 p.2]
    exact tmul_mem_weightSpace (he p.1) (hf p.2)
  have key : ∀ {ι : Type u} [Fintype ι] {U : Type u} [AddCommGroup U] [Module k U]
      [Module (LusztigSpecialisation D ζ) U] [IsScalarTower k (LusztigSpecialisation D ζ) U]
      (B : Basis ι k U) (wt : ι → I → ℤ), (∀ p, B p ∈ weightSpace D ζ U (wt p)) →
      ∀ μ, weightSpace D ζ U μ ≠ ⊥ ↔ ∃ p, wt p = μ := by
    intro ι _ U _ _ _ _ B wt hwt μ
    have := Module.Finite.of_basis B
    refine ⟨fun hμ => ?_, ?_⟩
    · by_contra hc
      refine hμ (Submodule.finrank_eq_zero.1 ?_)
      rw [finrank_eq_card_of_basis_mem iSupIndep_weightSpace B wt hwt, Nat.card_eq_zero]
      exact Or.inl ⟨fun x => hc ⟨x.1, x.2⟩⟩
    · rintro ⟨p, rfl⟩
      exact (Submodule.ne_bot_iff _).2 ⟨B p, hwt p, B.ne_zero p⟩
  obtain ⟨x, hx⟩ := (key e we he a).1 ha.2.1
  obtain ⟨y, hy⟩ := (key f wf hf b).1 hb.2.1
  refine ⟨hD, (key B _ hB _).2 ⟨(x, y), by rw [hx, hy]⟩, fun μ hμ => ?_⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := (key B _ hB μ).1 hμ
  obtain ⟨η, hη, h1⟩ := ha.2.2 _ ((key e we he _).2 ⟨x, rfl⟩)
  obtain ⟨η', hη', h2⟩ := hb.2.2 _ ((key f wf hf _).2 ⟨y, rfl⟩)
  exact ⟨η + η', add_nonneg hη hη', by rw [h1, h2, map_add]; abel⟩

variable [Fintype I]

/-- For each weight `ν` there is a tilting module whose weights, and those of its dual, are no
longer than `ν` and whose dual has all conjugates of `ν` as weights. -/
theorem exists_tilting_weightForm_le (hD : D.IsFiniteType) (ν : I → ℤ) :
    ∃ V : FinDimModule k (LusztigSpecialisation D ζ), tiltingModules D ζ V ∧
      (∀ μ, weightSpace D ζ V μ ≠ ⊥ → D.weightForm μ μ ≤ D.weightForm ν ν) ∧
      (∀ μ, weightSpace D ζ (Vᘁ : FinDimModule k (LusztigSpecialisation D ζ)) μ ≠ ⊥ →
        D.weightForm μ μ ≤ D.weightForm ν ν) ∧
      ∀ w ∈ D.weightLattice.weylGroup,
        weightSpace D ζ (Vᘁ : FinDimModule k (LusztigSpecialisation D ζ)) (w ν) ≠ ⊥ := by
  obtain ⟨g, hg, hdom⟩ := hD.exists_apply_dominant (-ν)
  obtain ⟨c, hc⟩ : ∃ c : I → ℕ, g (-ν) = fun i => (c i : ℤ) :=
    ⟨fun i => (g (-ν) i).toNat, funext fun i => (Int.toNat_of_nonneg (hdom i)).symm⟩
  obtain ⟨V, hV, hT⟩ := exists_isHighestWeightTilting hD (ζ := ζ) c
  have hnorm : D.weightForm (fun i => (c i : ℤ)) (fun i => (c i : ℤ)) = D.weightForm ν ν := by
    rw [← hc, hD.weightForm_self_weylGroup hg, CartanDatum.weightForm_neg_self]
  have hle : ∀ μ, weightSpace D ζ V μ ≠ ⊥ → D.weightForm μ μ ≤ D.weightForm ν ν := fun μ hμ => by
    rw [← hnorm]
    exact hD.weightForm_self_le_of_below (l := fun i => (c i : ℤ))
      (fun i => Int.natCast_nonneg _) (P := fun μ => weightSpace D ζ V μ ≠ ⊥)
      (fun μ i h => weightSpace_weylGroup_ne_bot (Subgroup.subset_closure ⟨i, rfl⟩) h)
      (fun μ h => hT.2.2.2.2 μ h) hμ
  refine ⟨V, ⟨hV, hT.1⟩, hle, fun μ hμ => ?_, fun w hw => ?_⟩
  · rw [← CartanDatum.weightForm_neg_self μ]
    exact hle _ (weightSpace_ne_bot_of_rightDual hD hV hμ)
  · rw [show w ν = -(w (g⁻¹ (g (-ν)))) by
      rw [← LinearEquiv.mul_apply g⁻¹, inv_mul_cancel, show (1 : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (-ν) = -ν
        from rfl, map_neg, neg_neg]]
    refine weightSpace_rightDual_ne_bot hV (weightSpace_weylGroup_ne_bot hw
      (weightSpace_weylGroup_ne_bot (inv_mem hg) ?_))
    rw [hc]
    exact hT.2.2.2.1

omit [Fintype I] in
/-- The layers of a retract are layers of the module. -/
theorem weylMultiplicity_ne_zero_of_retraction (hD : D.IsFiniteType) {Z V : Type u}
    [AddCommGroup Z] [Module k Z] [Module (LusztigSpecialisation D ζ) Z]
    [IsScalarTower k (LusztigSpecialisation D ζ) Z] [AddCommGroup V] [Module k V]
    [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
    [FiniteDimensional k V] (hV : IsTypeOne D ζ V) (hW : HasWeylFiltration D ζ V)
    {i : Z →ₗ[LusztigSpecialisation D ζ] V} {r : V →ₗ[LusztigSpecialisation D ζ] Z}
    (h : r ∘ₗ i = LinearMap.id) {κ : I → ℤ} (hκ : weylMultiplicity D ζ Z κ ≠ 0) :
    weylMultiplicity D ζ V κ ≠ 0 := by
  have hi : Function.Injective i := fun a b e => by
    rw [← show r (i a) = a from LinearMap.congr_fun h a, e]
    exact LinearMap.congr_fun h b
  refine weylMultiplicity_ne_zero_of_isCompl hD hV hW (p := LinearMap.range i)
    (q := LinearMap.ker ((LinearEquiv.ofInjective i hi).toLinearMap ∘ₗ r))
    (LinearMap.isCompl_of_proj fun x => ?_)
    (by rwa [← weylMultiplicity_congr (LinearEquiv.ofInjective i hi)])
  obtain ⟨_, a, rfl⟩ := x
  exact Subtype.ext (congrArg i (LinearMap.congr_fun h a))

section WallPair

variable [IsAlgClosed k] (hD : D.IsFiniteType) (hgcd : D.symmetriserGcd = 1)
  (hρ : D.weylProduct ζ D.weylVector ≠ 0) (hs : s ^ D.weightDenominator = ζ)
  (hmono : ∀ V : FinDimModule k (LusztigSpecialisation D ζ), IsTypeOne D ζ V →
    HasCommutingMonodromy D ζ s V word)

include hD hgcd hρ hs hmono

/-- The highest weight of a retract of `M ⊗ Vᘁ` is not the lower member of a pair next to a layer
of `M`. -/
theorem false_of_lower_member {x q : I → ℤ} {r : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)}
    (hx : D.IsWallPair (orderOf ζ) x q r) (hx0 : D.weylProduct ζ x ≠ 0)
    {M V : FinDimModule k (LusztigSpecialisation D ζ)} (hM : tiltingModules D ζ M)
    (hMi : IsIndecomposableModule (LusztigSpecialisation D ζ) M) (hV : tiltingModules D ζ V)
    (hVle : ∀ μ, weightSpace D ζ V μ ≠ ⊥ → D.weightForm μ μ ≤ D.weightForm (x - q) (x - q))
    (hWle : ∀ μ, weightSpace D ζ (Vᘁ : FinDimModule k (LusztigSpecialisation D ζ)) μ ≠ ⊥ →
      D.weightForm μ μ ≤ D.weightForm (x - q) (x - q))
    {σ : I → ℤ} (hσ : weylMultiplicity D ζ M σ ≠ 0) (hσq : σ + D.weylVector = q)
    {a b : I → ℕ} (ha : (fun i => (a i : ℤ)) + D.weylVector = r x)
    (hb : (fun i => (b i : ℤ)) + D.weylVector = x)
    {Z : FinDimModule k (LusztigSpecialisation D ζ)}
    (hZb : weightSpace D ζ Z (fun i => (b i : ℤ)) = ⊥)
    {h₀ : WeylModule D ζ a →ₗ[LusztigSpecialisation D ζ] Z} (h₀0 : h₀ ≠ 0)
    {i : Z →ₗ[LusztigSpecialisation D ζ] (M ⊗ Vᘁ : FinDimModule k (LusztigSpecialisation D ζ))}
    {π : (M ⊗ Vᘁ : FinDimModule k (LusztigSpecialisation D ζ)) →ₗ[LusztigSpecialisation D ζ] Z}
    (hπ : π ∘ₗ i = LinearMap.id) : False := by
  classical
  have hl : orderOf (ζ ^ D.symmetriserGcd) = orderOf ζ := by rw [hgcd, pow_one]
  have hfin := finite_weylModule_of_isFiniteType (k := k) (ζ := ζ) hD
  let A := weylModuleObject D ζ hD a
  let W : FinDimModule k (LusztigSpecialisation D ζ) := Vᘁ
  have hW : IsTypeOne D ζ W := isTypeOne_rightDual hV.1
  have hA : IsTypeOne D ζ A := isTypeOne_weylModule D ζ a
  have hAW : HasWeylFiltration D ζ A := hasWeylFiltration_weylModule a
  let toHom : ∀ {X Y : FinDimModule k (LusztigSpecialisation D ζ)},
      (X →ₗ[LusztigSpecialisation D ζ] Y) → (X ⟶ Y) := fun g =>
    ⟨FGModuleCat.ofHom (g.restrictScalars k), fun a => LinearMap.ext fun x => g.map_smul a x⟩
  let toLin : ∀ {X Y : FinDimModule k (LusztigSpecialisation D ζ)},
      (X ⟶ Y) → (X →ₗ[LusztigSpecialisation D ζ] Y) := fun f =>
    { f.hom.hom.hom with map_smul' := FinDimModule.comm_apply f }
  -- the adjoint of the inclusion
  let g : A ⊗ V ⟶ M := (tensorRightHomEquiv A V W M).symm (toHom (i ∘ₗ h₀))
  let u : A ⟶ (A ⊗ V) ⊗ W := (ρ_ A).inv ≫ A ◁ η_ V W ≫ (α_ A V W).inv
  let φ : Module.End (LusztigSpecialisation D ζ) (A ⊗ V : FinDimModule k _) →+
      (A →ₗ[LusztigSpecialisation D ζ] Z) :=
    AddMonoidHom.mk' (fun e => toLin (u ≫ (toHom e ≫ g) ▷ W ≫ toHom π)) fun e e' => by
      rw [show toHom (e + e') = toHom e + toHom e' from rfl, Preadditive.add_comp,
        MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]
      rfl
  have hφ1 : φ 1 = h₀ := by
    have h1 : u ≫ g ▷ W = toHom (i ∘ₗ h₀) := by
      simp only [u, Category.assoc]
      exact (tensorRightHomEquiv A V W M).apply_symm_apply _
    show toLin (u ≫ (toHom 1 ≫ g) ▷ W ≫ toHom π) = h₀
    rw [show toHom (1 : Module.End (LusztigSpecialisation D ζ) (A ⊗ V : FinDimModule k _)) ≫ g = g
      from Category.id_comp g, ← Category.assoc, h1]
    exact LinearMap.ext fun v => LinearMap.congr_fun hπ (h₀ v)
  -- a summand of `W(a) ⊗ V` through which the map factors has all layers at the wall weight
  obtain ⟨p, p', hpp, hpi, hp⟩ :=
    exists_indecomposable_summand_of_addMonoidHom k φ (hφ1 ▸ h₀0)
  have : FiniteDimensional k p :=
    Module.Finite.of_injective (p.subtype.restrictScalars k) p.injective_subtype
  let P := FinDimModule.of k (LusztigSpecialisation D ζ) p
  have hAV1 : IsTypeOne D ζ (A ⊗ V : FinDimModule k _) := isTypeOne_tensor hA hV.1
  have hAV : HasWeylFiltration D ζ (A ⊗ V : FinDimModule k _) :=
    hasWeylFiltration_tensor_of_isFiniteType hD hAW hV.2.1
  have hP1 : IsTypeOne D ζ P := hAV1.submodule p
  have hPW : HasWeylFiltration D ζ P := hAV.of_isCompl hD hAV1 hpp
  let sub : P ⟶ A ⊗ V := toHom p.subtype
  let proj : A ⊗ V ⟶ P := toHom (p.projectionOnto p' hpp)
  have hgp : toLin (sub ≫ g) ≠ 0 := fun e => hp <| by
    have e' : sub ≫ g = 0 :=
      FinDimModule.hom_ext (FGModuleCat.hom_ext (LinearMap.ext fun v => LinearMap.congr_fun e v))
    show toLin (u ≫ (toHom (p.subtype ∘ₗ p.projectionOnto p' hpp) ≫ g) ▷ W ≫ toHom π) = 0
    rw [show toHom (p.subtype ∘ₗ p.projectionOnto p' hpp) = proj ≫ sub from rfl,
      Category.assoc proj sub g, e', comp_zero, MonoidalPreadditive.zero_whiskerRight, zero_comp,
      comp_zero]
    rfl
  obtain ⟨τ₀, hτ₀, c₀, hc₀, hc₀e⟩ := exists_affineWeyl_of_hom_ne_zero hD hs hP1 hPW hM.1 hM.2.1
    hMi (hmono M hM.1) (g := toLin (sub ≫ g)) hgp hσ
  have hPlayer : ∀ τ, weylMultiplicity D ζ P τ ≠ 0 → τ + D.weylVector = q := by
    intro τ hτ
    obtain ⟨c₁, hc₁, hc₁e⟩ := exists_affineWeyl_of_weylMultiplicity_ne_zero hD hs hP1 hPW hpi
      (hmono P hP1) hτ₀ hτ
    have hAVτ : weylMultiplicity D ζ (A ⊗ V : FinDimModule k _) τ ≠ 0 :=
      weylMultiplicity_ne_zero_of_isCompl hD hAV1 hAV hpp hτ
    obtain ⟨α, hα, w, hw, hwt⟩ :=
      exists_of_weylMultiplicity_tensor_ne_zero hD hA hAW hV.1 hAVτ
    obtain rfl : α = fun i => (a i : ℤ) := by
      by_contra hne
      exact hα ((weylMultiplicity_weylModule hD a α).trans (if_neg hne))
    rw [ha] at hwt
    have hc : (w.toAffineEquiv)⁻¹ * (c₁ * c₀) ∈ D.affineWeylGroup (orderOf ζ) := by
      rw [hl] at hc₀ hc₁
      exact mul_mem (inv_mem (D.toAffineEquiv_mem_affineWeylGroup hw)) (mul_mem hc₁ hc₀)
    have hcq : ((w.toAffineEquiv)⁻¹ * (c₁ * c₀)) q = w.symm (τ + D.weylVector) := by
      show w.symm (c₁ (c₀ q)) = _
      rw [← hσq, hc₀e, hc₁e]
    have hle : D.weightForm (r x - ((w.toAffineEquiv)⁻¹ * (c₁ * c₀)) q)
        (r x - ((w.toAffineEquiv)⁻¹ * (c₁ * c₀)) q) ≤ D.weightForm (x - q) (x - q) := by
      rw [hcq, ← hD.weightForm_self_weylGroup hw, map_sub, LinearEquiv.apply_symm_apply,
        ← CartanDatum.weightForm_neg_self, neg_sub]
      exact hVle _ hwt
    have hfix := hx.apply_eq_of_le hD (Or.inr rfl) hc hle
    rw [hcq, LinearEquiv.symm_apply_eq] at hfix
    have hw1 : w = 1 := hD.eq_one_of_apply_pos hw hx.pos fun j => by
      rw [← hfix]
      have : 0 ≤ τ j := isDominant_of_weylMultiplicity_ne_zero hτ j
      simp [CartanDatum.weylVector]
      omega
    rw [hfix, hw1]
    rfl
  have hPneg : IsNegligibleModule (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD) P :=
    isNegligibleModule_of_layers_singular hD hρ hP1 hPW hpi fun τ hτ => by
      rw [hPlayer τ hτ, hx.weylProduct_eq_zero hD]
  -- an indecomposable summand of its product with the dual splits off `W(a)`
  let f₁ := toLin (u ≫ proj ▷ W)
  let g₁ := toLin ((sub ≫ g) ▷ W ≫ toHom π)
  have hgf : g₁ ∘ₗ f₁ ≠ 0 := fun e => hp <| by
    show toLin (u ≫ (toHom (p.subtype ∘ₗ p.projectionOnto p' hpp) ≫ g) ▷ W ≫ toHom π) = 0
    rw [show toHom (p.subtype ∘ₗ p.projectionOnto p' hpp) = proj ≫ sub from rfl,
      show u ≫ ((proj ≫ sub) ≫ g) ▷ W ≫ toHom π =
          (u ≫ proj ▷ W) ≫ ((sub ≫ g) ▷ W ≫ toHom π) by
        rw [Category.assoc proj sub g, comp_whiskerRight]; simp only [Category.assoc]]
    exact e
  obtain ⟨y, y', hyy, hyi, hy⟩ := exists_indecomposable_component k hgf
  have : FiniteDimensional k y :=
    Module.Finite.of_injective (y.subtype.restrictScalars k) y.injective_subtype
  have hWW : HasWeylFiltration D ζ W :=
    ((tiltingModules_isClosedUnderRightDuals (ζ := ζ) hD).prop_rightDual V hV).2.1
  have hPW1 : IsTypeOne D ζ (P ⊗ W : FinDimModule k _) := isTypeOne_tensor hP1 hW
  have hPWW : HasWeylFiltration D ζ (P ⊗ W : FinDimModule k _) :=
    hasWeylFiltration_tensor_of_isFiniteType hD hPW hWW
  have hy1 : IsTypeOne D ζ y := hPW1.submodule y
  have hyW : HasWeylFiltration D ζ y := hPWW.of_isCompl hD hPW1 hyy
  let f₂ := y.projectionOnto y' hyy ∘ₗ f₁
  have hf₂ : f₂ ≠ 0 := fun e => hy (by
    show g₁ ∘ₗ y.subtype ∘ₗ f₂ = 0
    rw [e, LinearMap.comp_zero, LinearMap.comp_zero])
  have hlayer : ∀ κ, weylMultiplicity D ζ y κ ≠ 0 →
      κ = (fun j => (b j : ℤ)) ∨ κ = fun j => (a j : ℤ) := by
    intro κ hκ
    obtain ⟨α, hα, c, hc, hce⟩ := exists_affineWeyl_of_hom_ne_zero hD hs hA hAW hy1 hyW hyi
      (hmono (FinDimModule.of k _ y) hy1) (g := f₂) hf₂ hκ
    obtain rfl : α = fun i => (a i : ℤ) := by
      by_contra hne
      exact hα ((weylMultiplicity_weylModule hD a α).trans (if_neg hne))
    rw [ha] at hce
    rw [hl] at hc
    obtain ⟨τ, hτ, w, hw, hwt⟩ := exists_of_weylMultiplicity_tensor_ne_zero hD hP1 hPW hW
      (weylMultiplicity_ne_zero_of_isCompl hD hPW1 hPWW hyy hκ)
    rw [hPlayer τ hτ] at hwt
    set e := (w.toAffineEquiv)⁻¹ * c⁻¹ * r with he
    have hem : e ∈ D.affineWeylGroup (orderOf ζ) :=
      mul_mem (mul_mem (inv_mem (D.toAffineEquiv_mem_affineWeylGroup hw)) (inv_mem hc)) hx.mem
    have hex : e x = w.symm (κ + D.weylVector) := by
      show w.symm (c.symm (r x)) = _
      rw [← hce, AffineEquiv.symm_apply_apply]
    have hle : D.weightForm (e x - q) (e x - q) ≤ D.weightForm (x - q) (x - q) := by
      rw [hex, ← hD.weightForm_self_weylGroup hw, map_sub, LinearEquiv.apply_symm_apply]
      exact hWle _ hwt
    have hmem := hx.eq_or_eq e hem (le_antisymm hle (hx.le_dist e hem))
    have hpos : ∀ j, 0 < (κ + D.weylVector) j := fun j => by
      have : 0 ≤ κ j := isDominant_of_weylMultiplicity_ne_zero hκ j
      simp [CartanDatum.weylVector]
      omega
    have hw1 : w = 1 := hD.eq_one_of_apply_pos hw (hx.pos_of_eq hD hmem) fun j => by
      rw [hex, LinearEquiv.apply_symm_apply]
      exact hpos j
    rw [hex, hw1, show (1 : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)).symm (κ + D.weylVector) = κ + D.weylVector
      from rfl] at hmem
    exact hmem.imp (fun h1 => add_right_cancel (h1.trans hb.symm))
      fun h1 => add_right_cancel (h1.trans ha.symm)
  obtain ⟨η, hη, hη0, hηe⟩ := hx.exists_eq_add_rootHom
  obtain ⟨ret, hret⟩ := exists_retraction_of_two_layers hD hη hη0 (σ := b) (a := a)
    (add_right_cancel (b := D.weylVector) (by rw [hb, add_right_comm, ha, ← hηe]))
    hy1 hyW hlayer hZb (f := f₂) (h := g₁ ∘ₗ y.subtype) hy
  have hneg : IsNegligibleModule (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD) A :=
    hPneg.of_retract_tensor (i := y.subtype ∘ₗ f₂) (r := ret ∘ₗ y.projectionOnto y' hyy)
      (LinearMap.ext fun v => by
        show ret (y.projectionOnto y' hyy (f₂ v : y)) = v
        rw [Submodule.projectionOnto_apply_left]
        exact LinearMap.congr_fun hret v)
  have hdim : LinearMap.trace k A (Algebra.lsmul k k A (pivotalElement D ζ)) = 0 := hneg 1
  have h2 := trace_pivotalElement_mul_weylProduct ζ hD a
  rw [show LinearMap.trace k (WeylModule D ζ a)
      (Algebra.lsmul k k (WeylModule D ζ a) (pivotalElement D ζ)) = 0 from hdim, zero_mul, ha,
    hD.weylProduct_affineWeylGroup hx.mem, hx.det_linear] at h2
  exact hx0 (by simpa using h2.symm)

/-- If `x = n + ρ` is next to a wall weight `q = m + ρ`, then `T(n)` is a retract of the tensor
product of `T(m)` with the dual of a tilting module with short weights. -/
theorem exists_retraction_tensor {V : FinDimModule k (LusztigSpecialisation D ζ)}
    (hV : tiltingModules D ζ V) {N : ℚ}
    (hVle : ∀ μ, weightSpace D ζ V μ ≠ ⊥ → D.weightForm μ μ ≤ N)
    (hWle : ∀ μ, weightSpace D ζ (Vᘁ : FinDimModule k (LusztigSpecialisation D ζ)) μ ≠ ⊥ →
      D.weightForm μ μ ≤ N)
    {n m : I → ℕ} {r : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)}
    (hx : D.IsWallPair (orderOf ζ) ((fun i => (n i : ℤ)) + D.weylVector)
      ((fun i => (m i : ℤ)) + D.weylVector) r)
    (hx0 : D.weylProduct ζ ((fun i => (n i : ℤ)) + D.weylVector) ≠ 0)
    (hN : D.weightForm ((fun i => (n i : ℤ)) - fun i => (m i : ℤ))
      ((fun i => (n i : ℤ)) - fun i => (m i : ℤ)) = N)
    (hmem : weightSpace D ζ (Vᘁ : FinDimModule k (LusztigSpecialisation D ζ))
      ((fun i => (n i : ℤ)) - fun i => (m i : ℤ)) ≠ ⊥)
    {T M : FinDimModule k (LusztigSpecialisation D ζ)} (hT : IsTypeOne D ζ T)
    (hTn : IsHighestWeightTilting D ζ T n) (hM : IsTypeOne D ζ M)
    (hMm : IsHighestWeightTilting D ζ M m) :
    ∃ (i : T →ₗ[LusztigSpecialisation D ζ] (M ⊗ Vᘁ : FinDimModule k (LusztigSpecialisation D ζ)))
      (π : (M ⊗ Vᘁ : FinDimModule k (LusztigSpecialisation D ζ)) →ₗ[LusztigSpecialisation D ζ] T),
      π ∘ₗ i = LinearMap.id := by
  classical
  induction hd : (D.weightPairing (fun i => (m i : ℤ)) D.twoRho).toNat
    using Nat.strong_induction_on generalizing n m r T M with
  | _ d ih =>
  have hl : orderOf (ζ ^ D.symmetriserGcd) = orderOf ζ := by rw [hgcd, pow_one]
  have hW : tiltingModules D ζ (Vᘁ : FinDimModule k (LusztigSpecialisation D ζ)) :=
    (tiltingModules_isClosedUnderRightDuals (ζ := ζ) hD).prop_rightDual V hV
  let MW : FinDimModule k (LusztigSpecialisation D ζ) := M ⊗ Vᘁ
  have hMW : tiltingModules D ζ MW :=
    have := tiltingModules_isMonoidal (k := k) (ζ := ζ) hD
    ObjectProperty.prop_tensor (P₁ := tiltingModules D ζ) (P₂ := tiltingModules D ζ)
      (Q := tiltingModules D ζ) ⟨hM, hMm.1⟩ hW
  have hposOf : ∀ {X : FinDimModule k (LusztigSpecialisation D ζ)} {κ : I → ℤ},
      weylMultiplicity D ζ X κ ≠ 0 → ∀ j, 0 < (κ + D.weylVector) j := fun {X κ} h j => by
    have : 0 ≤ κ j := isDominant_of_weylMultiplicity_ne_zero h j
    simp [CartanDatum.weylVector]
    omega
  have hMlink : ∀ {m' : I → ℕ} {M' : FinDimModule k (LusztigSpecialisation D ζ)},
      IsTypeOne D ζ M' → IsHighestWeightTilting D ζ M' m' → ∀ {κ : I → ℤ},
      weylMultiplicity D ζ M' κ ≠ 0 → ∃ c ∈ D.affineWeylGroup (orderOf ζ),
        c ((fun i => (m' i : ℤ)) + D.weylVector) = κ + D.weylVector := by
    intro m' M' hM' hMm' κ hκ
    rw [← hl]
    exact exists_affineWeyl_of_weylMultiplicity_ne_zero hD hs hM' hMm'.1.1 hMm'.2.1
      (hmono M' hM') (hMm'.2.2.isMaximalWeight.weylMultiplicity_ne_zero hD hM' hMm'.1.1) hκ
  have hdist : D.weightForm (((fun i => (n i : ℤ)) + D.weylVector) -
      ((fun i => (m i : ℤ)) + D.weylVector)) (((fun i => (n i : ℤ)) + D.weylVector) -
      ((fun i => (m i : ℤ)) + D.weylVector)) = N := by rwa [add_sub_add_right_eq_sub]
  have hmMult := hMm.2.2.isMaximalWeight.weylMultiplicity_ne_zero hD hM hMm.1.1
  have hnMW : weylMultiplicity D ζ MW (fun i => (n i : ℤ)) ≠ 0 := by
    refine weylMultiplicity_tensor_ne_zero hD hM hMm.1.1 hW.1 (fun i => Int.natCast_nonneg _)
      hmMult hmem fun σ hσ w hw hwt => ?_
    obtain ⟨c, hc, hce⟩ := hMlink hM hMm hσ
    have h1 := hx.apply_eq_of_le hD (Or.inl rfl)
      (mul_mem (D.toAffineEquiv_mem_affineWeylGroup hw) hc) (by
        show D.weightForm (_ - w (c _)) (_ - w (c _)) ≤ _
        rw [hce, hdist]
        exact hWle _ hwt)
    rw [← hce]
    exact h1
  -- the summand with the layer `n`, of highest weight `n₁`
  obtain ⟨p, p', hpp, hpi, hpn⟩ := exists_isCompl_weylMultiplicity_ne_zero hMW.1 hnMW
  have : FiniteDimensional k p :=
    Module.Finite.of_injective (p.subtype.restrictScalars k) p.injective_subtype
  let Z := FinDimModule.of k (LusztigSpecialisation D ζ) p
  have hZ1 : IsTypeOne D ζ Z := hMW.1.submodule p
  have hZT : IsTilting D ζ Z := hMW.2.of_isCompl hD hMW.1 hpp
  obtain ⟨n₁, hn₁⟩ := hZT.exists_isHighestWeightTilting hD hZ1 hpi
  have hn₁m := hn₁.2.2.isMaximalWeight.weylMultiplicity_ne_zero hD hZ1 hZT.1
  obtain ⟨a₀, ha₀, ha₀e⟩ := exists_affineWeyl_of_weylMultiplicity_ne_zero hD hs hZ1 hZT.1 hpi
    (hmono Z hZ1) hpn hn₁m
  rw [hl] at ha₀
  obtain ⟨σ, hσ, w, hw, hwt⟩ := exists_of_weylMultiplicity_tensor_ne_zero hD hM hMm.1.1 hW.1
    (weylMultiplicity_ne_zero_of_isCompl hD hMW.1 hMW.2.1 hpp hn₁m)
  obtain ⟨c, hc, hce⟩ := hMlink hM hMm hσ
  -- the pair next to `σ + ρ`
  obtain ⟨x', hx', hpair⟩ := hx.exists_translate hD hc (by rw [hce]; exact hposOf hσ)
  rw [hce] at hpair
  set x := (fun i => (n i : ℤ)) + D.weylVector
  set r' := c * r * c⁻¹
  have hr'c : ∀ z, r' (c z) = c (r z) := fun z => by
    show c (r (c.symm (c z))) = c (r z)
    rw [AffineEquiv.symm_apply_apply]
  have hset : ∀ z, z = x' ∨ z = r' x' ↔ z = c x ∨ z = c (r x) := fun z => by
    rcases hx' with rfl | rfl
    · rw [hr'c]
    · rw [hr'c, hx.apply_apply hD, or_comm]
  have hpull : ∃ g ∈ D.affineWeylGroup (orderOf ζ),
      g ((fun i => (m i : ℤ)) + D.weylVector) = (fun i => (m i : ℤ)) + D.weylVector ∧
      c (g x) = x' := by
    rcases hx' with rfl | rfl
    exacts [⟨1, one_mem _, rfl, rfl⟩, ⟨r, hx.mem, hx.apply_eq, rfl⟩]
  have hdist' : D.weightForm (x' - (σ + D.weylVector)) (x' - (σ + D.weylVector)) = N := by
    obtain ⟨g, hg, hgm, hgx⟩ := hpull
    rw [← hgx, ← hce, ← hgm, hD.weightForm_self_affine_sub hc, hgm]
    conv_lhs => rw [← hgm, hD.weightForm_self_affine_sub hg]
    exact hdist
  -- the highest weight is a member of that pair
  have hmember : (fun i => (n₁ i : ℤ)) + D.weylVector = x' ∨
      (fun i => (n₁ i : ℤ)) + D.weylVector = r' x' := by
    set z := (w.toAffineEquiv)⁻¹ * a₀
    have hzm : z ∈ D.affineWeylGroup (orderOf ζ) :=
      mul_mem (inv_mem (D.toAffineEquiv_mem_affineWeylGroup hw)) ha₀
    have hzx : z x = w.symm ((fun i => (n₁ i : ℤ)) + D.weylVector) := by
      show w.symm (a₀ x) = _
      rw [ha₀e]
    have hle : D.weightForm (z x - (σ + D.weylVector)) (z x - (σ + D.weylVector)) ≤ N := by
      rw [hzx, ← hD.weightForm_self_weylGroup hw, map_sub, LinearEquiv.apply_symm_apply]
      exact hWle _ hwt
    obtain ⟨g, hg, -, hgx⟩ := hpull
    have hzm' : z * g⁻¹ * c⁻¹ ∈ D.affineWeylGroup (orderOf ζ) :=
      mul_mem (mul_mem hzm (inv_mem hg)) (inv_mem hc)
    have hzx' : (z * g⁻¹ * c⁻¹) x' = z x := by
      show z (g.symm (c.symm x')) = z x
      rw [← hgx, AffineEquiv.symm_apply_apply, AffineEquiv.symm_apply_apply]
    have h1 := hpair.eq_or_eq _ hzm' (le_antisymm (hdist'.symm ▸ hzx'.symm ▸ hle)
      (hpair.le_dist _ hzm'))
    rw [hzx', hzx] at h1
    have hw1 : w = 1 := hD.eq_one_of_apply_pos hw (hpair.pos_of_eq hD h1) fun j => by
      rw [LinearEquiv.apply_symm_apply]
      exact hposOf hn₁m j
    rw [hw1] at h1
    exact h1
  obtain ⟨b', hb'⟩ : ∃ b' : I → ℕ, (fun i => (b' i : ℤ)) + D.weylVector = x' := by
    refine ⟨fun i => (x' i - 1).toNat, funext fun i => ?_⟩
    have := hpair.pos_of_eq hD (Or.inl rfl) i
    simp [CartanDatum.weylVector]
    omega
  have hx'0 : D.weylProduct ζ x' ≠ 0 := by
    obtain ⟨g, hg, -, hgx⟩ := hpull
    rw [← hgx, hD.weylProduct_affineWeylGroup hc, hD.weylProduct_affineWeylGroup hg]
    exact mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _))
      (mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) hx0)
  have hσm : ∃ e : I →₀ ℤ, 0 ≤ e ∧ (fun i => (m i : ℤ)) = σ + D.weightLattice.rootHom e :=
    hMm.2.2.2.2 σ (weightSpace_ne_bot_of_weylMultiplicity_ne_zero hD hM hMm.1.1 hσ)
  obtain ⟨m₁, rfl⟩ := exists_natCast_of_weylMultiplicity_ne_zero hσ
  rcases hmember with hup | hlow
  · -- the upper member
    obtain ⟨e, he, hme⟩ := hσm
    by_cases hm₁ : m₁ = m
    · subst hm₁
      -- `c` fixes the wall weight, so `x'` is `x`
      obtain ⟨g, hg, hgm, hgx⟩ := hpull
      have h1 := hx.eq_or_eq (c * g) (mul_mem hc hg) (by
        show D.weightForm (c (g x) - _) (c (g x) - _) = _
        rw [hgx, hdist', hdist])
      rw [AffineEquiv.coe_mul, Function.comp_apply, hgx, ← hup] at h1
      have hn : n₁ = n := by
        refine funext fun i => ?_
        rcases h1 with h1 | h1
        · simpa [x] using congrFun h1 i
        · obtain ⟨η, hη, hη0, hηe⟩ := hx.exists_eq_add_rootHom
          obtain ⟨η', hη', hη'e⟩ := hn₁.2.2.2.2 _
            (weightSpace_ne_bot_of_weylMultiplicity_ne_zero hD hZ1 hZT.1 hpn)
          rw [← h1, hη'e] at hηe
          refine absurd ((add_eq_zero_iff_of_nonneg hη' hη).1 (hD.rootHom_injective ?_)).2 hη0
          rw [map_add, map_zero]
          have := hηe
          linear_combination (norm := module) (-1 : ℤ) • this
      subst hn
      obtain ⟨e'⟩ := hTn.nonempty_linearEquiv hD hT hZ1 hn₁
      exact ⟨p.subtype ∘ₗ e'.toLinearMap, e'.symm.toLinearMap ∘ₗ p.projectionOnto p' hpp,
        LinearMap.ext fun v => by
          show e'.symm (p.projectionOnto p' hpp (p.subtype (e' v))) = v
          exact (congrArg e'.symm (Submodule.projectionOnto_apply_left hpp (e' v))).trans
            (e'.symm_apply_apply v)⟩
    · -- a smaller wall weight, where the induction excludes the layer `n`
      exfalso
      have he0 : e ≠ 0 := fun h0 => hm₁ (funext fun i => by
        have := congrFun hme i
        simp [h0] at this
        omega)
      have hlt : (D.weightPairing (fun i => (m₁ i : ℤ)) D.twoRho).toNat < d := by
        have h1 := hD.weightPairing_twoRho_lt_add_rootHom (fun i => (m₁ i : ℤ)) he he0
        rw [← hme] at h1
        have h2 : 0 ≤ D.weightPairing (fun i => (m₁ i : ℤ)) D.twoRho := by
          rw [CartanDatum.weightPairing, Finsupp.linearCombination_apply]
          refine Finset.sum_nonneg fun j _ => ?_
          refine smul_nonneg ?_ (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
          exact finsum_mem_induction (fun f : I →₀ ℤ => 0 ≤ f) le_rfl
            (fun a b ha hb => add_nonneg ha hb) (fun β hβ => hβ.2) j
        omega
      obtain ⟨T₁, hT₁, hT₁m⟩ := exists_isHighestWeightTilting hD (ζ := ζ) m₁
      have hmem₁ : weightSpace D ζ (Vᘁ : FinDimModule k (LusztigSpecialisation D ζ))
          ((fun i => (n₁ i : ℤ)) - fun i => (m₁ i : ℤ)) ≠ ⊥ := by
        obtain ⟨g, hg, hgm, hgx⟩ := hpull
        have e1 : ((fun i => (n₁ i : ℤ)) - fun i => (m₁ i : ℤ)) =
            c.linear (g.linear ((fun i => (n i : ℤ)) - fun i => (m i : ℤ))) := by
          rw [← add_sub_add_right_eq_sub _ _ D.weylVector, hup, ← hgx, ← hce,
            ← add_sub_add_right_eq_sub (fun i => (n i : ℤ)) _ D.weylVector]
          conv_lhs => rw [← hgm]
          exact ((c.toAffineMap.linearMap_vsub _ _).symm.trans
            (congrArg c.linear (g.toAffineMap.linearMap_vsub _ _).symm))
        rw [e1]
        exact weightSpace_weylGroup_ne_bot ((D.mem_affineWeylGroup_iff).1 hc).1
          (weightSpace_weylGroup_ne_bot ((D.mem_affineWeylGroup_iff).1 hg).1 hmem)
      rw [← hup] at hpair hx'0 hdist'
      obtain ⟨i₁, π₁, hπ₁⟩ := ih _ hlt hpair hx'0
        (by rwa [add_sub_add_right_eq_sub] at hdist') hmem₁ hZ1 hn₁ hT₁ hT₁m rfl
      have hTW : tiltingModules D ζ (T₁ ⊗ Vᘁ : FinDimModule k (LusztigSpecialisation D ζ)) :=
        have := tiltingModules_isMonoidal (k := k) (ζ := ζ) hD
        ObjectProperty.prop_tensor (P₁ := tiltingModules D ζ) (P₂ := tiltingModules D ζ)
          (Q := tiltingModules D ζ) ⟨hT₁, hT₁m.1⟩ hW
      obtain ⟨κ, hκ, w₁, hw₁, hwt₁⟩ := exists_of_weylMultiplicity_tensor_ne_zero hD hT₁ hT₁m.1.1
        hW.1 (weylMultiplicity_ne_zero_of_retraction hD hTW.1 hTW.2.1 hπ₁ hpn)
      obtain ⟨c₁, hc₁, hc₁e⟩ := hMlink hT₁ hT₁m hκ
      have h2 := hx.apply_eq_of_le hD (Or.inl rfl)
        (mul_mem (mul_mem (D.toAffineEquiv_mem_affineWeylGroup hw₁) hc₁) hc) (by
          show D.weightForm (x - w₁ (c₁ (c _))) (x - w₁ (c₁ (c _))) ≤ _
          rw [hce, hc₁e, hdist]
          exact hWle _ hwt₁)
      change w₁ (c₁ (c _)) = _ at h2
      rw [hce, hc₁e] at h2
      have hw1 := hD.eq_one_of_apply_pos hw₁ (hposOf hκ) fun j => h2 ▸ hx.pos j
      rw [hw1] at h2
      obtain ⟨e₁, he₁, hke⟩ :=
        hT₁m.2.2.2.2 κ (weightSpace_ne_bot_of_weylMultiplicity_ne_zero hD hT₁ hT₁m.1.1 hκ)
      rw [show κ = fun i => (m i : ℤ) from add_right_cancel h2, hme, add_assoc, ← map_add,
        left_eq_add] at hke
      exact he0 ((add_eq_zero_iff_of_nonneg he he₁).1
        (hD.rootHom_injective (hke.trans (map_zero _).symm))).1
  · -- the lower member is impossible
    exfalso
    obtain ⟨η, hη, hη0, hηe⟩ := hpair.exists_eq_add_rootHom
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hn₁.2.2.2.1
    obtain ⟨h₀, hh₀, -, -⟩ := exists_weylModuleHom_of_isMaximalWeight hD hZ1 hZT.1
      hn₁.2.2.isMaximalWeight hv hv0
    refine false_of_lower_member hD hgcd hρ hs hmono hpair hx'0 ⟨hM, hMm.1⟩ hMm.2.1 hV
      (fun μ hμ => hdist'.symm ▸ hVle μ hμ) (fun μ hμ => hdist'.symm ▸ hWle μ hμ) hσ rfl hlow hb'
      (Z := Z) ?_ (h₀ := h₀) (fun e => hv0 (by rw [← hh₀, e, LinearMap.zero_apply]))
      (i := p.subtype) (π := p.projectionOnto p' hpp)
      (LinearMap.ext fun v => Submodule.projectionOnto_apply_left hpp v)
    refine hn₁.2.2.isMaximalWeight.2 η hη hη0 |> fun h => ?_
    rwa [show (fun i => (b' i : ℤ)) = (fun i => (n₁ i : ℤ)) + D.weightLattice.rootHom η from
      add_right_cancel (b := D.weylVector) (by rw [hb', add_right_comm, hlow, ← hηe])]

/-- The indecomposable tilting module of a weight next to a wall weight is negligible. -/
theorem isNegligibleModule_of_isWallPair {n : I → ℕ} {p : I → ℤ}
    {r : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)}
    (hx : D.IsWallPair (orderOf ζ) ((fun i => (n i : ℤ)) + D.weylVector) p r)
    (hx0 : D.weylProduct ζ ((fun i => (n i : ℤ)) + D.weylVector) ≠ 0)
    {T : FinDimModule k (LusztigSpecialisation D ζ)} (hT : IsTypeOne D ζ T)
    (hTn : IsHighestWeightTilting D ζ T n) :
    IsNegligibleModule (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD) T := by
  obtain ⟨m, rfl⟩ : ∃ m : I → ℕ, p = (fun i => (m i : ℤ)) + D.weylVector :=
    ⟨fun i => (p i - 1).toNat, funext fun i => by
      have := hx.pos i
      simp [CartanDatum.weylVector]
      omega⟩
  obtain ⟨V, hV, hVle, hWle, hmem⟩ :=
    exists_tilting_weightForm_le (k := k) (ζ := ζ) hD ((fun i => (n i : ℤ)) - fun i => (m i : ℤ))
  obtain ⟨M, hM, hMm⟩ := exists_isHighestWeightTilting hD (ζ := ζ) m
  obtain ⟨i, π, hπ⟩ := exists_retraction_tensor hD hgcd hρ hs hmono hV hVle hWle hx hx0 rfl
    (hmem 1 (one_mem _)) hT hTn hM hMm
  refine IsNegligibleModule.of_retract_tensor
    (isNegligibleModule_of_layers_singular hD hρ hM hMm.1.1 hMm.2.1 fun κ hκ => ?_) hπ
  obtain ⟨c, hc, hce⟩ := exists_affineWeyl_of_weylMultiplicity_ne_zero hD hs hM hMm.1.1 hMm.2.1
    (hmono M hM) (hMm.2.2.isMaximalWeight.weylMultiplicity_ne_zero hD hM hMm.1.1) hκ
  rw [hgcd, pow_one] at hc
  rw [← hce, hD.weylProduct_affineWeylGroup hc, hx.weylProduct_eq_zero hD, mul_zero]

/-- Let each weight outside `A` lie on a wall, or exceed another such weight by a fundamental
weight, or be next to a wall weight, or be known to give a negligible module. Then all
indecomposable tilting modules of highest weight outside `A` are negligible. -/
theorem isNegligibleModule_of_not_mem (A : Set (I → ℕ))
    (hA : ∀ n ∉ A, D.weylProduct ζ ((fun i => (n i : ℤ)) + D.weylVector) = 0 ∨
      (∃ m ∉ A, ∃ e : I → ℕ, e ≠ 0 ∧ n = m + e) ∨
      (∃ p r, D.IsWallPair (orderOf ζ) ((fun i => (n i : ℤ)) + D.weylVector) p r) ∨
      ∀ T : FinDimModule k (LusztigSpecialisation D ζ), IsTypeOne D ζ T →
        IsHighestWeightTilting D ζ T n →
        IsNegligibleModule (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD) T)
    {n : I → ℕ} (hn : n ∉ A) {T : Type u} [AddCommGroup T] [Module k T]
    [Module (LusztigSpecialisation D ζ) T] [IsScalarTower k (LusztigSpecialisation D ζ) T]
    [FiniteDimensional k T] (hT : IsTypeOne D ζ T) (hTn : IsHighestWeightTilting D ζ T n) :
    IsNegligibleModule (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD) T := by
  classical
  suffices key : ∀ (d : ℕ) (n : I → ℕ), ∑ i, n i = d → n ∉ A →
      ∀ T : FinDimModule k (LusztigSpecialisation D ζ), IsTypeOne D ζ T →
        IsHighestWeightTilting D ζ T n →
        IsNegligibleModule (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD) T from
    key _ n rfl hn (FinDimModule.of k _ T) hT hTn
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro n hd hn T hT hTn
  by_cases h0 : D.weylProduct ζ ((fun i => (n i : ℤ)) + D.weylVector) = 0
  · refine isNegligibleModule_of_layers_singular hD hρ hT hTn.1.1 hTn.2.1 fun κ hκ => ?_
    obtain ⟨c, hc, hce⟩ := exists_affineWeyl_of_weylMultiplicity_ne_zero hD hs hT hTn.1.1 hTn.2.1
      (hmono T hT) (hTn.2.2.isMaximalWeight.weylMultiplicity_ne_zero hD hT hTn.1.1) hκ
    rw [hgcd, pow_one] at hc
    rw [← hce, hD.weylProduct_affineWeylGroup hc, h0, mul_zero]
  rcases hA n hn with h | ⟨m, hm, e, he, rfl⟩ | ⟨p, r, hx⟩ | h
  · exact absurd h h0
  · -- `T(m + e)` is a direct summand of `T(m) ⊗ T(e)`
    obtain ⟨M, hM, hMm⟩ := exists_isHighestWeightTilting hD (ζ := ζ) m
    obtain ⟨E, hE, hEe⟩ := exists_isHighestWeightTilting hD (ζ := ζ) e
    have := tiltingModules_isMonoidal (k := k) (ζ := ζ) hD
    have hME : tiltingModules D ζ (M ⊗ E : FinDimModule k _) :=
      ObjectProperty.prop_tensor (P₁ := tiltingModules D ζ) (P₂ := tiltingModules D ζ)
        (Q := tiltingModules D ζ) ⟨hM, hMm.1⟩ ⟨hE, hEe.1⟩
    have hgreat : IsGreatestWeight D ζ (M ⊗ E : FinDimModule k _)
        fun i => ((m + e) i : ℤ) := by
      rw [show (fun i => ((m + e) i : ℤ)) = (fun i => (m i : ℤ)) + fun i => (e i : ℤ) from
        funext fun i => by simp]
      exact isGreatestWeight_tensor hD hM hE hMm.2.2 hEe.2.2
    obtain ⟨p, q, hpq, hp⟩ := exists_isHighestWeightTilting_summand hD hME.1 hME.2 hgreat
    have : FiniteDimensional k p :=
      Module.Finite.of_injective (p.subtype.restrictScalars k) p.injective_subtype
    obtain ⟨f⟩ := hTn.nonempty_linearEquiv hD hT (hME.1.submodule p) hp
    have hlt : ∑ i, m i < d := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 he
      rw [← hd]
      exact Finset.sum_lt_sum (fun i _ => Nat.le_add_right _ _)
        ⟨j, Finset.mem_univ _, Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hj)⟩
    exact (ih _ hlt m rfl hm M hM hMm).of_retract_tensor
      (i := p.subtype ∘ₗ f.toLinearMap) (r := f.symm.toLinearMap ∘ₗ p.projectionOnto q hpq)
      (LinearMap.ext fun v => by
        show f.symm (p.projectionOnto q hpq (p.subtype (f v))) = v
        exact (congrArg f.symm (Submodule.projectionOnto_apply_left hpq (f v))).trans
          (f.symm_apply_apply v))
  · exact isNegligibleModule_of_isWallPair hD hgcd hρ hs hmono hx h0 hT hTn
  · exact h T hT hTn

end WallPair

end Canon.LusztigSpecialisation

end

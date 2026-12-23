import Canon.AlgebraicGeometry.WeilConjectures.Weight
import Canon.Lemmas.ComplementaryLemmas.SheafFormalism.Basic
import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.DerivedModules
import Canon.LinearAlgebra.RootSystem.AffineWeylGroup
import Canon.RepresentationTheory.Modular.Localization.ReflectionFunctor
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.RingTheory.Polynomial.Basic

open CategoryTheory Limits Pretriangulated

namespace RepresentationTheory.Modular.Localization.ReflectionFunctor.Sanity

section Linearization

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- `ŝ_{α,n}` fixes `(v, 1)` whenever `⟨α, v⟩ = n`: on `V̂*_1` its fixed hyperplane is
`H_{α,n} = {⟨α, -⟩ = n}`. -/
theorem linearizedAffineReflection_fixed (i : ι) (n : R) (v : N) (hv : P.root' i v = n) :
    P.linearizedAffineReflection i n (v, 1) = (v, 1) := by
  simp only [RootPairing.linearizedAffineReflection, LinearMap.prod_apply, LinearMap.coe_snd,
    Function.prod_apply, LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.coe_smulRight,
    LinearMap.coe_comp, LinearMap.coe_fst, Function.comp_apply, hv, LinearMap.smul_apply,
    LinearMap.snd_apply, smul_eq_mul, mul_one, sub_self, zero_smul, sub_zero]

/-- On the level-zero space `V̂*_0` the linearised reflection is Mathlib's coreflection `s_α`. -/
theorem linearizedAffineReflection_level_zero (i : ι) (n : R) (v : N) :
    P.linearizedAffineReflection i n (v, 0) = (P.coreflection i v, 0) := by
  simp only [RootPairing.linearizedAffineReflection, LinearMap.prod_apply, LinearMap.coe_snd,
    Function.prod_apply, LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.coe_smulRight,
    LinearMap.coe_comp, LinearMap.coe_fst, Function.comp_apply, LinearMap.smul_apply,
    LinearMap.snd_apply, smul_eq_mul, mul_zero, sub_zero, RootPairing.coreflection_apply]

/-- The genuinely affine reflection `ŝ_{α,1}` (when invertible) lies in `Ŵ`. -/
theorem linearizedAffineReflection_one_mem (i : ι) (u : (Module.End R (N × R))ˣ)
    (hu : (u : Module.End R (N × R)) = P.linearizedAffineReflection i 1) :
    u ∈ P.linearizedAffineWeylGroup :=
  Subgroup.subset_closure ⟨i, 1, by rw [hu, Int.cast_one]⟩

/-- `Ŵ` stabilises every level space `V̂*_m`: each `w ∈ Ŵ` preserves the second coordinate. -/
theorem linearizedAffineWeylGroup_mapsTo_levelSpace (w : (Module.End R (N × R))ˣ)
    (hw : w ∈ P.linearizedAffineWeylGroup) (m : R) :
    Set.MapsTo (w : Module.End R (N × R)) (RootPairing.levelSpace N m)
      (RootPairing.levelSpace N m) := by
  suffices h : ∀ p : N × R, ((w : Module.End R (N × R)) p).2 = p.2 from
    fun p hp => (h p).trans hp
  induction hw using Subgroup.closure_induction with
  | mem u hu => obtain ⟨i, n, h⟩ := hu; intro p; rw [h]; rfl
  | one => intro p; rfl
  | mul u v _ _ hu hv => intro p; rw [Units.val_mul, Module.End.mul_apply, hu, hv]
  | inv u _ hu =>
    intro p
    have h := hu ((↑u⁻¹ : Module.End R (N × R)) p)
    rwa [← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply, eq_comm] at h

/-- On `V̂*_1` the linearised reflection `ŝ_{α,n}` is Canon's affine reflection `s_{α,n}` of
`V* = N` (`P.flip.affineReflection`, catalogue rt-def-affine-weyl-group-4). -/
theorem linearizedAffineReflection_level_one (i : ι) (n : ℤ) (v : N) :
    P.linearizedAffineReflection i n (v, 1) = (P.flip.affineReflection i n v, 1) := by
  ext
  · simp only [RootPairing.linearizedAffineReflection, LinearMap.prod_apply, LinearMap.coe_snd,
      Function.prod_apply, LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.coe_smulRight,
      LinearMap.coe_comp, LinearMap.coe_fst, Function.comp_apply, LinearMap.smul_apply,
      LinearMap.snd_apply, smul_eq_mul, mul_one, sub_smul, Int.cast_smul_eq_zsmul,
      RootPairing.affineReflection_apply, RootPairing.flip_root, RootPairing.reflection_apply,
      LinearMap.flip_apply, RootPairing.flip_toLinearMap, RootPairing.flip_coroot]
    abel
  · simp only [RootPairing.linearizedAffineReflection, LinearMap.prod_apply, LinearMap.coe_snd,
      Function.prod_apply]

/-- `ŝ_{α,n}` is an involution (`⟨α, α∨⟩ = 2`). -/
theorem linearizedAffineReflection_mul_self (i : ι) (n : R) :
    P.linearizedAffineReflection i n * P.linearizedAffineReflection i n = 1 := by
  refine LinearMap.ext fun ⟨v, m⟩ => Prod.ext ?_ rfl
  simp only [RootPairing.linearizedAffineReflection, Module.End.mul_apply, LinearMap.prod_apply,
    LinearMap.coe_snd, Function.prod_apply, LinearMap.sub_apply, LinearMap.fst_apply,
    LinearMap.coe_smulRight, LinearMap.coe_comp, LinearMap.coe_fst, Function.comp_apply,
    LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul, map_sub, map_smul,
    RootPairing.root_coroot_eq_pairing, RootPairing.pairing_same, Module.End.one_apply]
  module

/-- `ŝ_{α,n}` as a unit of `End(V̂*)`. -/
theorem exists_unit_linearizedAffineReflection (i : ι) (n : R) :
    ∃ u : (Module.End R (N × R))ˣ, (u : Module.End R (N × R)) = P.linearizedAffineReflection i n :=
  ⟨⟨_, _, linearizedAffineReflection_mul_self P i n, linearizedAffineReflection_mul_self P i n⟩,
    rfl⟩

/-- Restriction to `V̂*_1` carries `Ŵ` into Canon's affine Weyl group `P.flip.affineWeylGroup`. -/
theorem linearizedAffineWeylGroup_level_one (w : (Module.End R (N × R))ˣ)
    (hw : w ∈ P.linearizedAffineWeylGroup) :
    ∃ a ∈ P.flip.affineWeylGroup, ∀ v, (w : Module.End R (N × R)) (v, 1) = (a v, 1) := by
  induction hw using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨i, n, h⟩ := hu
    exact ⟨P.flip.affineReflection i n, Subgroup.subset_closure ⟨(i, n), rfl⟩, fun v => by
      rw [h, linearizedAffineReflection_level_one]⟩
  | one => exact ⟨1, one_mem _, fun v => rfl⟩
  | mul u u' _ _ hu hu' =>
    obtain ⟨a, ha, hau⟩ := hu
    obtain ⟨a', ha', hau'⟩ := hu'
    exact ⟨a * a', mul_mem ha ha', fun v => by
      rw [Units.val_mul, Module.End.mul_apply, hau', hau, AffineEquiv.coe_mul, Function.comp_apply]⟩
  | inv u _ hu =>
    obtain ⟨a, ha, hau⟩ := hu
    refine ⟨a⁻¹, inv_mem ha, fun v => ?_⟩
    have h := hau (a⁻¹ v)
    rw [AffineEquiv.inv_def, AffineEquiv.apply_symm_apply] at h
    rw [← h, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply, AffineEquiv.inv_def]

/-- Every element of `P.flip.affineWeylGroup` is the restriction to `V̂*_1` of an element of `Ŵ`:
the restriction is onto. -/
theorem exists_linearizedAffineWeylGroup_level_one (a : N ≃ᵃ[R] N)
    (ha : a ∈ P.flip.affineWeylGroup) :
    ∃ w ∈ P.linearizedAffineWeylGroup, ∀ v, (w : Module.End R (N × R)) (v, 1) = (a v, 1) := by
  induction ha using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨⟨i, n⟩, rfl⟩ := ha
    obtain ⟨u, hu⟩ := exists_unit_linearizedAffineReflection P i n
    exact ⟨u, Subgroup.subset_closure ⟨i, n, hu⟩, fun v => by
      rw [hu, linearizedAffineReflection_level_one]⟩
  | one => exact ⟨1, one_mem _, fun v => rfl⟩
  | mul a a' _ _ ha ha' =>
    obtain ⟨w, hw, hwa⟩ := ha
    obtain ⟨w', hw', hwa'⟩ := ha'
    exact ⟨w * w', mul_mem hw hw', fun v => by
      rw [Units.val_mul, Module.End.mul_apply, hwa', hwa, AffineEquiv.coe_mul, Function.comp_apply]⟩
  | inv a _ ha =>
    obtain ⟨w, hw, hwa⟩ := ha
    refine ⟨w⁻¹, inv_mem hw, fun v => ?_⟩
    have h := hwa (a⁻¹ v)
    rw [AffineEquiv.inv_def, AffineEquiv.apply_symm_apply] at h
    rw [← h, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply, AffineEquiv.inv_def]

end Linearization

section Enlarged

variable {k B U₀ X : Type*} {A : Type*} [CommRing k] [Ring B] [Algebra k B] [Ring U₀]
  [Algebra k U₀] [CommRing A] [Algebra k A] [AddCommGroup X] {𝒜 : X → Submodule k B}
  {j : U₀ →ₐ[k] B} {τ : X → U₀ →ₐ[k] U₀} {π : U₀ →ₐ[k] A}

/-- Every object of `QC_A` is the sum of finitely many of its weight spaces. -/
theorem exists_finset_iSup_grading_eq_top (M : EnlargedWeightModuleCat 𝒜 j τ π) :
    ∃ s : Finset X, ⨆ μ ∈ s, M.grading μ = ⊤ := by
  classical
  refine ⟨M.finite_support.toFinset, eq_top_iff.2 ?_⟩
  rw [← M.iSup_grading_eq_top]
  refine iSup_le fun μ => ?_
  by_cases h : M.grading μ = ⊥
  · rw [h]; exact bot_le
  · exact le_iSup₂ (f := fun μ (_ : μ ∈ M.finite_support.toFinset) => M.grading μ) μ
      (M.finite_support.mem_toFinset.2 h)

/-- `QC_A` is strictly larger than `C_A`: `ℚ[X]`, placed in weight `0` (`X = 0`,
`U = U⁰ = A = ℚ`), is an object of `QC_A` that is not finitely generated over `A`. -/
theorem exists_not_finite :
    ∃ M : EnlargedWeightModuleCat.{0} (k := ℚ) (B := ℚ) (U₀ := ℚ) (X := PUnit) (fun _ => ⊤)
      (AlgHom.id ℚ ℚ) (fun _ => AlgHom.id ℚ ℚ) (AlgHom.id ℚ ℚ), ¬ Module.Finite ℚ M.carrier :=
  ⟨{ carrier := Polynomial ℚ
     algebraMap_smul := fun _ _ => rfl
     grading := fun _ => ⊤
     iSupIndep_grading := iSupIndep_subsingleton _
     iSup_grading_eq_top := iSup_const
     finite_support := Set.toFinite _
     smul_mem := fun _ _ _ _ _ _ => Submodule.mem_top
     weight_smul := fun _ _ _ _ => rfl }, Polynomial.not_finite⟩

/-- An object of `QC_A` isomorphic to one coming from `C_A` is finite over `A`. -/
theorem finite_of_mem_essImage {M : EnlargedWeightModuleCat 𝒜 j τ π}
    (h : (EnlargedWeightModuleCat.inclusion (𝒜 := 𝒜) (j := j) (τ := τ) (π := π)).essImage M) :
    Module.Finite A M.carrier := by
  obtain ⟨N, ⟨e⟩⟩ := h
  have : Module.Finite A N.carrier := N.finite
  exact Module.Finite.of_surjective (M := N.carrier)
    ({ toFun := e.hom.hom, map_add' := e.hom.hom.map_add, map_smul' := e.hom.map_smul_A } :
      N.carrier →ₗ[A] M.carrier)
    fun x => ⟨e.inv.hom x, congrArg (fun f : M ⟶ M => f.hom x) e.inv_hom_id⟩

/-- `C_A ⥤ QC_A` is not essentially surjective: `ℚ[X]` in weight `0` is not in its image. -/
theorem exists_not_mem_essImage :
    ∃ M : EnlargedWeightModuleCat.{0} (k := ℚ) (B := ℚ) (U₀ := ℚ) (X := PUnit) (fun _ => ⊤)
      (AlgHom.id ℚ ℚ) (fun _ => AlgHom.id ℚ ℚ) (AlgHom.id ℚ ℚ),
      ¬ EnlargedWeightModuleCat.inclusion.essImage M :=
  let ⟨M, hM⟩ := exists_not_finite
  ⟨M, fun h => hM (finite_of_mem_essImage h)⟩

end Enlarged

section DegenerateKernel

open ZeroObject

attribute [local instance] HasDerivedCategory.standard ComplementaryLemmas.TensorComplexes.derivedMonoidal
  ComplementaryLemmas.TensorComplexes.derivedSymmetric

/-- The complexes of rational vector spaces over every space, with `f^* = f_* = 𝟭`. -/
noncomputable abbrev constFormalism : AlgebraicGeometry.SheafFormalism.{0, 1, 1, 1} Type :=
  ComplementaryLemmas.constantFormalism Type (DerivedCategory (ModuleCat.{0} ℚ))

end DegenerateKernel

section Twist

variable {k G : Type*} [CommRing k] [Group G] {P : Subgroup G} (σ : G ≃* G)
  (hσ : ∀ g, σ g ∈ P ↔ g ∈ P) (ρ : Rep k P)

/-- The twist convention `σχ(g) = χ(σ⁻¹ g)`: `(σρ)(σ p) = ρ(p)`. -/
theorem autTwist_apply (p : P) : (Rep.autTwist σ hσ ρ).ρ ⟨σ p, (hσ p).2 p.2⟩ = ρ.ρ p := by
  show ρ.ρ (σ.symmRestrict hσ ⟨σ p, (hσ p).2 p.2⟩) = ρ.ρ p
  congr 1
  exact Subtype.ext (σ.symm_apply_apply p)

/-- `ι̂(B) = ι ∘ σB ∘ ι⁻¹`: `ι` intertwines `σB` on `σF(ρ)` with `ι̂(B)` on `F(σρ)`. -/
theorem coindAutTwistIso_hom_comp (B : End (Rep.coind P.subtype ρ)) :
    (Rep.coindAutTwistIso σ hσ ρ).hom ≫ (Rep.coindEndAutTwist σ hσ ρ B : _ ⟶ _) =
      (Rep.resFunctor σ.symm.toMonoidHom).map B ≫ (Rep.coindAutTwistIso σ hσ ρ).hom := by
  show _ ≫ (Rep.coindAutTwistIso σ hσ ρ).conj ((Rep.resFunctor σ.symm.toMonoidHom).map B) = _
  rw [Iso.conj_apply, Iso.hom_inv_id_assoc]

/-- `ι̂` is injective. -/
theorem coindEndAutTwist_injective : Function.Injective (Rep.coindEndAutTwist σ hσ ρ) := by
  intro B₁ B₂ h
  have h' := (Rep.coindAutTwistIso σ hσ ρ).conj.injective h
  simp only [Functor.mapEnd_apply] at h'
  exact Rep.hom_ext (Representation.IntertwiningMap.ext (congrArg (fun f => f.hom.toLinearMap) h'))

/-- `ι̂` is surjective, hence (with injectivity) the isomorphism `End(F(ρ)) ≅ End(F(σρ))`. -/
theorem coindEndAutTwist_surjective : Function.Surjective (Rep.coindEndAutTwist σ hσ ρ) := by
  intro B'
  have := Rep.full_res (k := k) (f := σ.symm.toMonoidHom) σ.symm.surjective
  obtain ⟨B, hB⟩ := (Rep.resFunctor σ.symm.toMonoidHom).map_surjective
    ((Rep.coindAutTwistIso σ hσ ρ).hom ≫ B' ≫ (Rep.coindAutTwistIso σ hσ ρ).inv)
  refine ⟨B, ?_⟩
  show (Rep.coindAutTwistIso σ hσ ρ).conj ((Rep.resFunctor σ.symm.toMonoidHom).map B) = B'
  rw [Iso.conj_apply, hB]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- `ι̂` is additive: `ι̂(B₁ + B₂) = ι̂(B₁) + ι̂(B₂)`. -/
theorem coindEndAutTwist_add (B₁ B₂ : End (Rep.coind P.subtype ρ)) :
    Rep.coindEndAutTwist σ hσ ρ (B₁ + B₂) =
      Rep.coindEndAutTwist σ hσ ρ B₁ + Rep.coindEndAutTwist σ hσ ρ B₂ := by
  show (Rep.coindAutTwistIso σ hσ ρ).conj ((Rep.resFunctor σ.symm.toMonoidHom).map (B₁ + B₂)) = _
  rw [Functor.map_add, Iso.conj_apply, Preadditive.add_comp, Preadditive.comp_add]
  rfl

/-- `ι̂` is `k`-linear: `ι̂(c B) = c ι̂(B)`; with `coindEndAutTwist_add`, multiplicativity and
bijectivity, `ι̂` is a `k`-algebra isomorphism `End_{kG}(F(ρ)) ≅ End_{kG}(F(σρ))`. -/
theorem coindEndAutTwist_smul (c : k) (B : End (Rep.coind P.subtype ρ)) :
    Rep.coindEndAutTwist σ hσ ρ (c • B) = c • Rep.coindEndAutTwist σ hσ ρ B := by
  show (Rep.coindAutTwistIso σ hσ ρ).conj ((Rep.resFunctor σ.symm.toMonoidHom).map (c • B)) = _
  rw [Functor.map_smul, Iso.conj_apply, Linear.smul_comp, Linear.comp_smul]
  rfl

/-- Degenerate case `σ = id`: `ι` is the identity on underlying functions. -/
theorem coindAutTwistIso_refl (f : Rep.coind P.subtype ρ) :
    (((Rep.coindAutTwistIso (MulEquiv.refl G) (fun _ => Iff.rfl) ρ).hom.hom
      (show Rep.res (MulEquiv.refl G).symm.toMonoidHom (Rep.coind P.subtype ρ) from f)).1 :
      G → ρ) = f.1 :=
  rfl

/-- Degenerate case `σ = id`: `ι̂(B)` acts as `B`. -/
theorem coindEndAutTwist_refl (B : End (Rep.coind P.subtype ρ)) (f : Rep.coind P.subtype ρ) :
    (((Rep.coindEndAutTwist (MulEquiv.refl G) (fun _ => Iff.rfl) ρ B).hom
      (show Rep.coind P.subtype (Rep.autTwist (MulEquiv.refl G) (fun _ => Iff.rfl) ρ) from f)).1 :
      G → ρ) = (B.hom f).1 :=
  rfl

end Twist

section Filtration

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- For `e` acting by `0` the filtration is concentrated in degree `0`:
`F^0 = V` and `F^1 = 0`. -/
theorem jacobsonMorozovFiltration_zero :
    (0 : Module.End R V).jacobsonMorozovFiltration 0 = ⊤ ∧
      (0 : Module.End R V).jacobsonMorozovFiltration 1 = ⊥ := by
  refine ⟨eq_top_iff.2 ?_, eq_bot_iff.2 ?_⟩
  · refine le_trans ?_ (le_iSup_of_le 0 (le_iSup_of_le 0 (le_iSup_of_le (by norm_num) le_rfl)))
    simp only [zero_add, pow_one, pow_zero, LinearMap.ker_zero, top_inf_eq]
    exact (LinearMap.range_eq_top.2 fun x => ⟨x, rfl⟩).ge
  · refine iSup_le fun k => iSup_le fun l => iSup_le fun h => ?_
    obtain rfl : l = k + 1 := by omega
    rw [zero_pow (Nat.succ_ne_zero k), LinearMap.range_zero]
    exact inf_le_right

/-- For `e` acting by `0`, `gr^0(V) ≅ V`. -/
theorem jacobsonMorozovGraded_zero :
    Nonempty ((0 : Module.End R V).jacobsonMorozovGraded 0 ≃ₗ[R] V) := by
  obtain ⟨h0, h1⟩ := jacobsonMorozovFiltration_zero (R := R) (V := V)
  have hbot : ((0 : Module.End R V).jacobsonMorozovFiltration (0 + 1)).comap
      ((0 : Module.End R V).jacobsonMorozovFiltration 0).subtype = ⊥ := by
    rw [zero_add, h1, Submodule.comap_bot, Submodule.ker_subtype]
  exact ⟨(Submodule.quotEquivOfEqBot _ hbot).trans (LinearEquiv.ofTop _ h0)⟩

/-- `N` raises the filtration degree by two: `N F^i ⊆ F^{i+2}`. -/
theorem map_jacobsonMorozovFiltration_le (N : Module.End R V) (i : ℤ) :
    (N.jacobsonMorozovFiltration i).map N ≤ N.jacobsonMorozovFiltration (i + 2) := by
  simp only [Module.End.jacobsonMorozovFiltration, Submodule.map_iSup]
  refine iSup_le fun k => iSup_le fun l => iSup_le fun h => ?_
  rcases k with _ | k
  · rintro _ ⟨x, hx, rfl⟩
    have hx0 : N x = 0 := by simpa using hx.1
    rw [hx0]
    exact zero_mem _
  · rintro _ ⟨_, ⟨hx1, y, rfl⟩, rfl⟩
    have hmem : N ((N ^ l) y) ∈ LinearMap.ker (N ^ (k + 1)) ⊓ LinearMap.range (N ^ (l + 1)) := by
      refine Submodule.mem_inf.2 ⟨?_, LinearMap.mem_range.2 ⟨y, ?_⟩⟩
      · rw [SetLike.mem_coe, LinearMap.mem_ker] at hx1
        rw [LinearMap.mem_ker]
        rw [← Module.End.mul_apply, ← pow_succ]
        exact hx1
      · rw [pow_succ', Module.End.mul_apply]
    exact Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem (l + 1)
      (Submodule.mem_iSup_of_mem (by push_cast at h ⊢; omega) hmem))

/-- `F^i = M_{-i}`: the filtration is Canon's monodromy filtration `Module.End.monodromyFiltration`
(nt-def-monodromy-filtration-2), reindexed to be decreasing. -/
theorem jacobsonMorozovFiltration_eq_monodromyFiltration (N : Module.End R V) (i : ℤ) :
    N.jacobsonMorozovFiltration i = N.monodromyFiltration (-i) := by
  have kmono : ∀ a b : ℕ, a ≤ b → LinearMap.ker (N ^ a) ≤ LinearMap.ker (N ^ b) := by
    intro a b hab x hx
    rw [LinearMap.mem_ker] at hx ⊢
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [add_comm, pow_add, Module.End.mul_apply, hx, map_zero]
  refine le_antisymm (iSup_le fun k => iSup_le fun l => iSup_le fun h => ?_)
    (iSup_le fun j => iSup_le fun l' => iSup_le fun h => ?_)
  · rw [inf_comm]
    exact le_iSup_of_le l (le_iSup_of_le (k + 1) (le_iSup_of_le (by push_cast; omega) le_rfl))
  · rcases l' with _ | m
    · rw [pow_zero, Module.End.one_eq_id, LinearMap.ker_id, inf_bot_eq]
      exact bot_le
    · have hk : 0 ≤ j - i := by push_cast at h; omega
      refine le_iSup_of_le (j - i).toNat (le_iSup_of_le j (le_iSup_of_le (by omega) ?_))
      rw [inf_comm]
      exact inf_le_inf_right _ (kmono _ _ (by push_cast at h; omega))

end Filtration

end RepresentationTheory.Modular.Localization.ReflectionFunctor.Sanity

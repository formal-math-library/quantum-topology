import Canon.RepresentationTheory.Lie.CoherentFamily
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Length

universe u

open CategoryTheory UniversalEnvelopingAlgebra LieModule Polynomial
open scoped TensorProduct ModuleCat

attribute [local instance 100] LieRing.ofAssociativeRing

namespace CoherentFamilySanity

section General

variable (K : Type u) [Field K] (L : Type u) [LieRing L] [LieAlgebra K L]

/-- A short complex `V → V → V` with zero maps on a zero module is short exact. -/
theorem shortExact_of_subsingleton (V : ModuleCat.{u} (UniversalEnvelopingAlgebra K L))
    [Subsingleton V] : (ShortComplex.mk (0 : V ⟶ V) (0 : V ⟶ V) (by simp)).ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff _).mpr fun x _ => ⟨x, Subsingleton.elim _ _⟩
  mono_f := (ModuleCat.mono_iff_injective _).mpr fun a b _ => Subsingleton.elim a b
  epi_g := (ModuleCat.epi_iff_surjective _).mpr fun b => ⟨b, Subsingleton.elim _ _⟩

/-- The zero `U(𝔤)`-module lies in `M_fl(U(𝔤))`. -/
theorem finiteLength_zero :
    finiteLength K L (ModuleCat.of (UniversalEnvelopingAlgebra K L) PUnit.{u + 1}) :=
  show IsFiniteLength _ PUnit from .of_subsingleton

/-- Every finite-dimensional `U(𝔤)`-module lies in `M_fl(U(𝔤))`. -/
theorem finiteLength_of_finite (V : ModuleCat.{u} (UniversalEnvelopingAlgebra K L))
    [Module.Finite K V] : finiteLength K L V :=
  isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_tower K inferInstance, isArtinian_of_tower K inferInstance⟩

/-- `M_fl(U(𝔤))` is the category `FiniteLengthModuleCat U(𝔤)` of
`Canon.RingTheory.WeylAlgebra.Holonomic`. -/
theorem finiteLengthModuleCat_eq :
    FiniteLengthModuleCat K L =
      _root_.FiniteLengthModuleCat.{u, u} (UniversalEnvelopingAlgebra K L) :=
  rfl

/-- `ch` is additive: `ch B = ch A + ch C` for a short exact sequence `0 → A → B → C → 0`. -/
theorem character_shortExact (S : ShortComplex (ModuleCat.{u} (UniversalEnvelopingAlgebra K L)))
    (hS : S.ShortExact) (h₁ : finiteLength K L S.X₁) (h₂ : finiteLength K L S.X₂)
    (h₃ : finiteLength K L S.X₃) :
    character ⟨S.X₂, h₂⟩ = character ⟨S.X₁, h₁⟩ + character ⟨S.X₃, h₃⟩ := by
  have hr : FreeAbelianGroup.of (⟨S.X₂, h₂⟩ : FiniteLengthModuleCat K L) - .of ⟨S.X₁, h₁⟩ -
      .of ⟨S.X₃, h₃⟩ ∈ grothendieckRelations K L :=
    AddSubgroup.subset_closure ⟨S, h₁, h₂, h₃, hS, rfl⟩
  have h := (QuotientAddGroup.eq_zero_iff _).mpr hr
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, sub_sub, sub_eq_zero] at h
  exact h

/-- The length of a `U(𝔤)`-module of finite length, as a homomorphism `K(M_fl(U(𝔤))) → ℤ`. -/
noncomputable def lengthHom : GrothendieckGroup K L →+ ℤ :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun V : FiniteLengthModuleCat K L =>
      ((Module.length (UniversalEnvelopingAlgebra K L) V.obj).toNat : ℤ)) (by
    rw [grothendieckRelations, AddSubgroup.closure_le]
    rintro _ ⟨S, h₁, h₂, h₃, hS, rfl⟩
    have e := Module.length_eq_add_of_exact S.f.hom S.g.hom hS.moduleCat_injective_f
      hS.moduleCat_surjective_g
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact)
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of]
    rw [e, ENat.toNat_add (Module.length_ne_top_iff.mpr h₁) (Module.length_ne_top_iff.mpr h₃)]
    push_cast
    ring)

/-- The length homomorphism sends `ch V` to the length of `V`. -/
theorem lengthHom_character (V : FiniteLengthModuleCat K L) :
    lengthHom K L (character V) =
      ((Module.length (UniversalEnvelopingAlgebra K L) V.obj).toNat : ℤ) := by
  simp [lengthHom, character, FreeAbelianGroup.lift_apply_of]

/-- `ch V = 0` exactly when `V` is the zero module. -/
theorem character_eq_zero_iff (V : FiniteLengthModuleCat K L) :
    character V = 0 ↔ Subsingleton V.obj := by
  constructor
  · intro h
    have h' := lengthHom_character K L V
    rw [h, map_zero] at h'
    have hne := Module.length_ne_top_iff.mpr V.property
    have h0 : (Module.length (UniversalEnvelopingAlgebra K L) V.obj).toNat = 0 := by omega
    rw [ENat.toNat_eq_zero] at h0
    exact Module.length_eq_zero_iff.mp (h0.resolve_right hne)
  · intro _
    have h := character_shortExact K L _ (shortExact_of_subsingleton K L V.obj) V.property
      V.property V.property
    simpa using h

set_option backward.isDefEq.respectTransparency false in
/-- Every finite-dimensional `U(𝔤)`-module lies in `M_cc(U(𝔤))`. -/
theorem tensorFiniteLength_of_finite (V : ModuleCat.{u} (UniversalEnvelopingAlgebra K L))
    [Module.Finite K V] : tensorFiniteLength K L V := by
  refine ⟨finiteLength_of_finite K L V, fun F _ _ _ _ _ => ?_⟩
  let _ := LieRingModule.ofAssociativeModule (A := UniversalEnvelopingAlgebra K L) (M := V)
  have := LieModule.ofAssociativeModule (R := K) (A := UniversalEnvelopingAlgebra K L) (M := V)
  let _ := LieRingModule.compLieHom V (ι K (L := L))
  have := LieModule.compLieHom (R := K) V (ι K (L := L))
  let φ := lift K (LieModule.toEnd K L (V ⊗[K] F))
  let inst : Module (UniversalEnvelopingAlgebra K L) (V ⊗[K] F) := Module.compHom _ φ.toRingHom
  have hT : @IsScalarTower K (UniversalEnvelopingAlgebra K L) (V ⊗[K] F) _ inst.toSMul _ :=
    @IsScalarTower.mk K (UniversalEnvelopingAlgebra K L) (V ⊗[K] F) _ inst.toSMul _
      fun k u w => by
        show φ (k • u) w = k • φ u w
        rw [map_smul]
        rfl
  have hN : @IsNoetherian (UniversalEnvelopingAlgebra K L) (V ⊗[K] F) _ _ inst :=
    @isNoetherian_of_tower K (UniversalEnvelopingAlgebra K L) (V ⊗[K] F) _ _ _ _ inst _ hT
      inferInstance
  have hA : @IsArtinian (UniversalEnvelopingAlgebra K L) (V ⊗[K] F) _ _ inst :=
    @isArtinian_of_tower K (UniversalEnvelopingAlgebra K L) (V ⊗[K] F) _ _ _ _ inst _ hT
      inferInstance
  exact (@isFiniteLength_iff_isNoetherian_isArtinian (UniversalEnvelopingAlgebra K L) _
    (V ⊗[K] F) _ inst).mpr ⟨hN, hA⟩

/-- `𝔤` acts on `V ⊗ F` by the Leibniz rule: `x(v ⊗ f) = xv ⊗ f + v ⊗ xf`. -/
theorem tensorObj_smul_tmul (V : ModuleCat.{u} (UniversalEnvelopingAlgebra K L)) (F : Type u)
    [AddCommGroup F] [Module K F] [LieRingModule L F] [LieModule K L F] (x : L) (v : V) (f : F) :
    ι K x • (show (tensorObj V F : Type u) from v ⊗ₜ[K] f) =
      ((ι K x • v) ⊗ₜ[K] f + v ⊗ₜ[K] ⁅x, f⁆ : V ⊗[K] F) := by
  let _ := LieRingModule.ofAssociativeModule (A := UniversalEnvelopingAlgebra K L) (M := V)
  have := LieModule.ofAssociativeModule (R := K) (A := UniversalEnvelopingAlgebra K L) (M := V)
  let _ := LieRingModule.compLieHom V (ι K (L := L))
  have := LieModule.compLieHom (R := K) V (ι K (L := L))
  show lift K (LieModule.toEnd K L (V ⊗[K] F)) (ι K x) (v ⊗ₜ[K] f) = _
  rw [lift_ι_apply]
  show ⁅x, v ⊗ₜ[K] f⁆ = _
  rw [TensorProduct.LieModule.lie_tmul_right]
  rfl

/-- A finite-dimensional module is in `M_cc(U(𝔤)/JU(𝔤))` once `J` kills it; here the zero module,
for every `J`. -/
theorem zero_mem_tensorFiniteLengthModulo
    (J : Set (Subalgebra.center K (UniversalEnvelopingAlgebra K L))) :
    tensorFiniteLengthModulo K L J
      (ModuleCat.of (UniversalEnvelopingAlgebra K L) PUnit.{u + 1}) := by
  have : Module.Finite K (ModuleCat.of (UniversalEnvelopingAlgebra K L) PUnit.{u + 1}) :=
    ⟨⟨∅, eq_top_iff.mpr fun x _ => by rw [Subsingleton.elim x 0]; exact zero_mem _⟩⟩
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, tensorFiniteLength_of_finite K L _⟩

/-- With no central elements imposed, `M_cc(U(𝔤)/JU(𝔤))` is `M_cc(U(𝔤))`. -/
theorem tensorFiniteLengthModulo_empty :
    tensorFiniteLengthModulo K L ∅ = tensorFiniteLength K L := by
  funext V
  simp [tensorFiniteLengthModulo]

/-- If `1 ∈ J` then `U(𝔤)/JU(𝔤) = 0` and `M_cc(U(𝔤)/JU(𝔤))` has only zero modules. -/
theorem subsingleton_of_one_mem (J : Set (Subalgebra.center K (UniversalEnvelopingAlgebra K L)))
    (hJ : 1 ∈ J) (V : ModuleCat.{u} (UniversalEnvelopingAlgebra K L))
    (hV : tensorFiniteLengthModulo K L J V) : Subsingleton V :=
  ⟨fun a b => by
    have ha := hV.1 1 hJ a
    have hb := hV.1 1 hJ b
    rw [Subalgebra.coe_one, one_smul] at ha hb
    rw [ha, hb]⟩

end General

section Polynomial

/-- The Lie algebra map `ℚ → ℚ[X]`, `c ↦ c X`. -/
noncomputable def xLieHom : ℚ →ₗ⁅ℚ⁆ ℚ[X] :=
  { LinearMap.toSpanSingleton ℚ ℚ[X] X with
    map_lie' := fun {a b : ℚ} => by
      have h₁ : ⁅a, b⁆ = 0 := by rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
      have h₂ : ⁅a • (X : ℚ[X]), b • (X : ℚ[X])⁆ = 0 := by
        rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
      simp [h₁, h₂] }

/-- `ℚ[X]` as a `U(ℚ)`-module, the generator acting by `X`. -/
noncomputable instance polyRep : Module (UniversalEnvelopingAlgebra ℚ ℚ) ℚ[X] :=
  Module.compHom ℚ[X] (lift ℚ xLieHom).toRingHom

set_option backward.isDefEq.respectTransparency false in
theorem polyRep_smul (u : UniversalEnvelopingAlgebra ℚ ℚ) (p : ℚ[X]) :
    u • p = lift ℚ xLieHom u * p := rfl

/-- The submodule `X ^ n ℚ[X]` of `ℚ[X]`. -/
noncomputable def polyRepSub (n : ℕ) : Submodule (UniversalEnvelopingAlgebra ℚ ℚ) ℚ[X] where
  carrier := {p : ℚ[X] | X ^ n ∣ p}
  add_mem' := fun ha hb => dvd_add ha hb
  zero_mem' := dvd_zero _
  smul_mem' := fun u p hp => by
    rw [polyRep_smul]
    exact Dvd.dvd.mul_left hp _

theorem polyRep_not_isArtinian : ¬ IsArtinian (UniversalEnvelopingAlgebra ℚ ℚ) ℚ[X] := by
  intro _
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes
    (⟨fun n => OrderDual.toDual (polyRepSub n), fun a b hab =>
      (show polyRepSub b ≤ polyRepSub a from fun p hp => (pow_dvd_pow X hab).trans hp)⟩ :
      ℕ →o (Submodule (UniversalEnvelopingAlgebra ℚ ℚ) ℚ[X])ᵒᵈ)
  have e : polyRepSub n = polyRepSub (n + 1) := hn (n + 1) (Nat.le_succ n)
  have hmem : (X ^ n : ℚ[X]) ∈ polyRepSub n := dvd_refl _
  rw [e] at hmem
  have h1 := natDegree_le_of_dvd (hmem : X ^ (n + 1) ∣ (X ^ n : ℚ[X]))
    (pow_ne_zero n X_ne_zero)
  simp at h1

theorem polyRep_finite : Module.Finite (UniversalEnvelopingAlgebra ℚ ℚ) ℚ[X] := by
  refine ⟨⟨({1} : Finset ℚ[X]), eq_top_iff.mpr fun p _ => ?_⟩⟩
  rw [Finset.coe_singleton, Submodule.mem_span_singleton]
  refine ⟨aeval (ι ℚ (1 : ℚ)) p, ?_⟩
  rw [polyRep_smul, mul_one, ← aeval_algHom_apply, lift_ι_apply]
  show aeval ((1 : ℚ) • X) p = p
  rw [one_smul, aeval_X_left_apply]

/-- `ℚ[X]`, with the generator of `ℚ` acting by `X`, is a finitely generated (cyclic) `U(ℚ)`-module
not in `M_fl(U(ℚ))`. -/
theorem polyRep_fg_not_finiteLength : Module.Finite (UniversalEnvelopingAlgebra ℚ ℚ) ℚ[X] ∧
    ¬ finiteLength ℚ ℚ (ModuleCat.of (UniversalEnvelopingAlgebra ℚ ℚ) ℚ[X]) :=
  ⟨polyRep_finite, fun h =>
    polyRep_not_isArtinian (isFiniteLength_iff_isNoetherian_isArtinian.mp h).2⟩

/-- The finitely generated `U(ℚ)`-module `ℚ[X]` is not in `M_cc(U(ℚ))`. -/
theorem polyRep_not_tensorFiniteLength :
    ¬ tensorFiniteLength ℚ ℚ (ModuleCat.of (UniversalEnvelopingAlgebra ℚ ℚ) ℚ[X]) :=
  fun h => polyRep_fg_not_finiteLength.2 h.1

end Polynomial

section Shifted

variable {K H : Type*} [Field K] [LieRing H] [LieAlgebra K H] [LieRing.IsNilpotent H]
  (F : Type*) [AddCommGroup F] [Module K F] [LieRingModule H F] [LieModule K H F]
  [FiniteDimensional K F] [LinearWeights K H F]

/-- Every weight `μ` of `F` gives `λ + μ ∈ S(θ, F)` (the shift is `λ + μ`, not `λ - μ`). -/
theorem mem_shiftedWeights (l : Module.Dual K H) (χ : Weight K H F) :
    l + Weight.toLinear K H F χ ∈ shiftedWeights F l := by
  rw [shiftedWeights]
  refine Multiset.mem_sum.mpr ⟨χ, Finset.mem_univ _, ?_⟩
  rw [Multiset.mem_nsmul]
  exact ⟨(zero_lt_finrank_genWeightSpace χ.genWeightSpace_ne_bot').ne',
    Multiset.mem_singleton_self _⟩

/-- `λ + μ` occurs in `S(θ, F)` with multiplicity `dim F^μ`. -/
theorem count_shiftedWeights [DecidableEq (Module.Dual K H)] (l : Module.Dual K H)
    (χ : Weight K H F) :
    (shiftedWeights F l).count (l + Weight.toLinear K H F χ) =
      Module.finrank K (genWeightSpace F χ) := by
  rw [shiftedWeights, Multiset.count_sum', Finset.sum_eq_single χ]
  · simp [Multiset.count_nsmul]
  · intro ψ _ hψ
    rw [Multiset.count_nsmul, Multiset.count_singleton, if_neg, mul_zero]
    intro h
    exact hψ (Weight.ext fun x => by
      simpa using (LinearMap.congr_fun (add_left_cancel h) x).symm)
  · intro h
    exact absurd (Finset.mem_univ χ) h

/-- For `F = 0` the family `S(θ, F)` is empty. -/
theorem shiftedWeights_of_subsingleton [Subsingleton F] (l : Module.Dual K H) :
    shiftedWeights F l = 0 := by
  simp [shiftedWeights]

/-- `S(λ, F)` is `S(0, F)`, the weights of `F` with multiplicity, shifted by `λ`. -/
theorem shiftedWeights_eq_map (l : Module.Dual K H) :
    shiftedWeights F l = (shiftedWeights F 0).map (l + ·) := by
  rw [shiftedWeights, shiftedWeights, ← Multiset.coe_mapAddMonoidHom, map_sum]
  simp only [zero_add, map_nsmul, Multiset.coe_mapAddMonoidHom, Multiset.map_singleton]

/-- `S(wλ, F) = w S(λ, F)` when `W` acts linearly on `𝔥*` and the weights of `F` with their
multiplicities (the multiset `S(0, F)`) are `W`-invariant. -/
theorem shiftedWeights_smul {W : Type*} [Group W] [DistribMulAction W (Module.Dual K H)]
    (hW : ∀ w : W, (shiftedWeights F 0).map (fun μ : Module.Dual K H => w • μ) =
      shiftedWeights F 0) (w : W) (l : Module.Dual K H) :
    shiftedWeights F (w • l) = (shiftedWeights F l).map (fun μ : Module.Dual K H => w • μ) := by
  calc shiftedWeights F (w • l) = (shiftedWeights F 0).map (w • l + ·) := shiftedWeights_eq_map F _
    _ = ((shiftedWeights F 0).map (fun μ : Module.Dual K H => w • μ)).map (w • l + ·) := by
      rw [hW w]
    _ = ((shiftedWeights F 0).map (l + ·)).map (fun μ : Module.Dual K H => w • μ) := by
      simp only [Multiset.map_map]
      congr 1
      funext μ
      simp [smul_add]
    _ = _ := by rw [← shiftedWeights_eq_map]

/-- For `F` the trivial one-dimensional module, `S(θ, F) = {θ}`. -/
theorem shiftedWeightOrbits_of_isTrivial (W : Type*) [Group W] [MulAction W (Module.Dual K H)]
    [LieModule.IsTrivial H F] (hF : Module.finrank K F = 1) (l : Module.Dual K H) :
    shiftedWeightOrbits F W l = {Quotient.mk (MulAction.orbitRel W (Module.Dual K H)) l} := by
  have htop : genWeightSpace F (0 : H → K) = ⊤ := zero_genWeightSpace_eq_top_of_nilpotent' F
  have : Nontrivial F := Module.nontrivial_of_finrank_eq_succ hF
  have : Nontrivial (genWeightSpace F (0 : H → K)) := by
    rw [htop]
    exact (LieSubmodule.nontrivial_iff_ne_bot K H F).mpr (by simp)
  have hzero : ∀ χ : Weight K H F, χ = 0 := fun χ => by
    refine Weight.isZero_iff_eq_zero.mp ?_
    by_contra hχ
    have hd := disjoint_genWeightSpace K H F (χ₁ := χ) (χ₂ := 0) hχ
    rw [htop, disjoint_top] at hd
    exact χ.genWeightSpace_ne_bot' hd
  have hS : shiftedWeights F l = {l} := by
    rw [shiftedWeights, Finset.sum_eq_single (0 : Weight K H F) (fun χ _ hχ => absurd (hzero χ) hχ)
      (fun h => absurd (Finset.mem_univ _) h)]
    have h1 : Module.finrank K (genWeightSpace F ((0 : Weight K H F) : H → K)) = 1 := by
      rw [← hF, FunLike.coe_zero, htop]
      exact finrank_top K F
    simp [h1, Weight.isZero_zero]
  rw [shiftedWeightOrbits, hS, Multiset.map_singleton]

/-- `S(θ, F)` depends only on the orbit `θ = Wλ`: replacing `λ` by `wλ` leaves it unchanged, when
`W` acts linearly on `𝔥*` and the weights of `F` with their multiplicities are `W`-invariant. -/
theorem shiftedWeightOrbits_smul {W : Type*} [Group W] [DistribMulAction W (Module.Dual K H)]
    (hW : ∀ w : W, (shiftedWeights F 0).map (fun μ : Module.Dual K H => w • μ) =
      shiftedWeights F 0) (w : W) (l : Module.Dual K H) :
    shiftedWeightOrbits F W (w • l) = shiftedWeightOrbits F W l := by
  rw [shiftedWeightOrbits, shiftedWeights_smul F hW, Multiset.map_map, shiftedWeightOrbits]
  congr 1
  funext ν
  exact Quotient.sound (MulAction.mem_orbit ν w)

end Shifted

end CoherentFamilySanity

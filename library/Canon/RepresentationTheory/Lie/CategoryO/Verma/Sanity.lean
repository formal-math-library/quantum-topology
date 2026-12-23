import Canon.Algebra.Lie.Metrized.Casimir
import Canon.RepresentationTheory.Lie.CategoryO.Verma
import Canon.RepresentationTheory.Lie.IntegralWeight.Sanity
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.RootDatum.Sanity
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

universe u

open LieAlgebra LieAlgebra.IsKilling LieModule Module UniversalEnvelopingAlgebra RootPairing

attribute [local instance 100] LieRing.ofAssociativeRing

namespace VermaSanity

section General

variable {K L : Type u} [Field K] [LieRing L] [LieAlgebra K L]

/-- The generator `v` of the Verma module of `λ` is an `H`-eigenvector of weight `λ`: `h v = λ(h) v`
(when the character of `𝔟` extending `λ` exists uniquely). -/
theorem vermaModuleOfWeight_weight (H 𝔟 : LieSubalgebra K L) (hH : H ≤ 𝔟) (l : Dual K H)
    (hu : ∃! χ : LieCharacter K 𝔟, ∀ x : H, χ ⟨x, hH x.2⟩ = l x) (h : H) :
    (ι K (h : L) • Submodule.Quotient.mk 1 : vermaModuleOfWeight H 𝔟 hH l) =
      l h • Submodule.Quotient.mk 1 := by
  have hext : extendCharacter H 𝔟 hH l = hu.exists.choose := by rw [extendCharacter, dif_pos hu]
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, hext,
    smul_eq_mul, mul_one, Algebra.smul_def, mul_one, ← hu.exists.choose_spec h]
  exact Submodule.subset_span ⟨⟨(h : L), hH h.2⟩, rfl⟩

/-- The Borel character extending the weight `0` is `0`, with no uniqueness hypothesis. -/
theorem extendCharacter_zero (H 𝔟 : LieSubalgebra K L) (hH : H ≤ 𝔟) :
    extendCharacter H 𝔟 hH 0 = 0 := by
  unfold extendCharacter
  split_ifs with h
  · exact h.unique h.exists.choose_spec
      (fun x => by simp only [LieHom.zero_apply, LinearMap.zero_apply])
  · rfl

/-- The defining left ideal of `M(0)` lies in the kernel of the augmentation `ε = counitAlgHom`. -/
theorem vermaModule_zero_le_ker (𝔟 : LieSubalgebra K L) :
    Submodule.span (UniversalEnvelopingAlgebra K L)
      (Set.range fun x : 𝔟 ↦ ι K (x : L) - algebraMap K _ ((0 : LieCharacter K 𝔟) x)) ≤
      RingHom.ker (counitAlgHom K L) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, rfl⟩
  simp only [SetLike.mem_coe, RingHom.mem_ker, LieHom.zero_apply, map_zero, sub_zero,
    counitAlgHom, lift_ι_apply]

/-- `M(0) ≠ 0` for any `𝔟`: the augmentation kills the defining ideal but not `1` (no PBW). -/
theorem vermaModule_zero_nontrivial (𝔟 : LieSubalgebra K L) : Nontrivial (inducedCharacterModule 𝔟 0) := by
  rw [Submodule.Quotient.nontrivial_iff]
  intro htop
  have h1 := vermaModule_zero_le_ker 𝔟
    (htop ▸ Submodule.mem_top : (1 : UniversalEnvelopingAlgebra K L) ∈ _)
  simp only [RingHom.mem_ker, map_one, one_ne_zero] at h1

/-- The Verma module of the weight `0` is nonzero, for any `H ≤ 𝔟`. -/
theorem vermaModuleOfWeight_zero_nontrivial (H 𝔟 : LieSubalgebra K L) (hH : H ≤ 𝔟) :
    Nontrivial (vermaModuleOfWeight H 𝔟 hH 0) := by
  unfold vermaModuleOfWeight
  rw [extendCharacter_zero]
  exact vermaModule_zero_nontrivial _

/-- The augmentation functional `[u] ↦ ε(u)` on `M(0)`. -/
noncomputable def vermaZeroCounit (𝔟 : LieSubalgebra K L) : Dual K (inducedCharacterModule 𝔟 0) :=
  (((Submodule.span (UniversalEnvelopingAlgebra K L) (Set.range fun x : 𝔟 ↦
      ι K (x : L) - algebraMap K _ ((0 : LieCharacter K 𝔟) x))).restrictScalars K).liftQ
      (counitAlgHom K L).toLinearMap (fun _ hx ↦ vermaModule_zero_le_ker 𝔟 hx)).comp
    (Submodule.Quotient.restrictScalarsEquiv K _).symm.toLinearMap

/-- `ε̄([u]) = ε(u)`. -/
theorem vermaZeroCounit_mk (𝔟 : LieSubalgebra K L) (u : UniversalEnvelopingAlgebra K L) :
    vermaZeroCounit 𝔟 (Submodule.Quotient.mk u) = counitAlgHom K L u :=
  rfl

/-- `ε̄ ≠ 0`: it takes the value `1` at the generator. -/
theorem vermaZeroCounit_ne_zero (𝔟 : LieSubalgebra K L) : vermaZeroCounit 𝔟 ≠ 0 := by
  intro h
  have h1 := vermaZeroCounit_mk 𝔟 1
  rw [h, map_one, LinearMap.zero_apply] at h1
  exact zero_ne_one h1

/-- The identity is not a Chevalley involution relative to any `H ≠ ⊥` (characteristic zero). -/
theorem not_isChevalleyInvolution_refl [CharZero K] (H : LieSubalgebra K L) (h : L) (hH : h ∈ H)
    (h0 : h ≠ 0) : ¬ IsChevalleyInvolution H (LieEquiv.refl : L ≃ₗ⁅K⁆ L) := by
  intro hc
  have e : h = -h := hc.apply_eq_neg h hH
  have h2 : (2 : K) • h = 0 := by
    rw [two_smul]; nth_rewrite 2 [e]; exact add_neg_cancel h
  exact h0 ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

end General

section Killing

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)

/-- `M(λ)` has weight `λ`, not `λ - ρ`, on its generator (unshifted convention). -/
theorem verma_weight (l : Dual K H)
    (hu : ∃! χ : LieCharacter K (standardParabolic H b ∅),
      ∀ x : H, χ ⟨x, LieSubalgebra.subset_lieSpan (Or.inl (Or.inl x.2))⟩ = l x) (h : H) :
    (ι K (h : L) • Submodule.Quotient.mk 1 : IsKilling.verma H b l) =
      l h • Submodule.Quotient.mk 1 :=
  vermaModuleOfWeight_weight H _ _ l hu h

/-- Positive root vectors kill the generator of `M(λ)`: `𝔫 v = 0` (whatever the weight). -/
theorem verma_rootVector_smul (l : Dual K H) (i : H.root) (hi : b.IsPos i) (x : L)
    (hx : x ∈ rootSpace H (i.1 : H → K)) :
    (ι K x • Submodule.Quotient.mk 1 : IsKilling.verma H b l) = 0 := by
  have hx𝔟 : x ∈ standardParabolic H b ∅ :=
    LieSubalgebra.subset_lieSpan (Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨i, hi, hx⟩)))
  have hne : (i.1 : H → K) ≠ 0 := (Finset.mem_filter.1 i.2).2
  obtain ⟨h, hh⟩ := Function.ne_iff.mp hne
  have hh𝔟 : (h : L) ∈ standardParabolic H b ∅ :=
    LieSubalgebra.subset_lieSpan (Or.inl (Or.inl h.2))
  have hlie : (⁅(⟨h, hh𝔟⟩ : standardParabolic H b ∅), ⟨x, hx𝔟⟩⁆ : standardParabolic H b ∅) =
      (i.1 : H → K) h • ⟨x, hx𝔟⟩ :=
    Subtype.ext (by
      simpa only [LieSubalgebra.coe_bracket, SetLike.mk_smul_mk,
        LieSubalgebra.coe_bracket_of_module] using lie_eq_smul_of_mem_rootSpace hx h)
  have key : ∀ χ : LieCharacter K (standardParabolic H b ∅), χ ⟨x, hx𝔟⟩ = 0 := by
    intro χ
    have hbr : χ ⁅(⟨h, hh𝔟⟩ : standardParabolic H b ∅), ⟨x, hx𝔟⟩⁆ = 0 := by
      rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, mul_comm, sub_self]
    rw [hlie, map_smul, smul_eq_mul] at hbr
    exact (mul_eq_zero.mp hbr).resolve_left hh
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
  refine Submodule.subset_span ⟨⟨x, hx𝔟⟩, ?_⟩
  dsimp only
  rw [key, map_zero, sub_zero]

/-- `M(0) ≠ 0` for every `𝔤` with nondegenerate Killing form (through the augmentation, no PBW). -/
theorem verma_zero_nontrivial : Nontrivial (IsKilling.verma H b 0) :=
  vermaModuleOfWeight_zero_nontrivial H _ _

/-- Every proper submodule of `M(λ)` dies in `L(λ)`: `L(λ)` is the quotient by the maximal one. -/
theorem simpleHighestWeight_mk_eq_zero (l : Dual K H)
    (N : Submodule (UniversalEnvelopingAlgebra K L) (IsKilling.verma H b l)) (hN : N ≠ ⊤)
    (m : IsKilling.verma H b l) (hm : m ∈ N) :
    (Submodule.Quotient.mk m : IsKilling.simpleQuotientVerma H b l) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (le_sSup (α := Submodule _ _) hN hm)

/-- `M_1 = M(0)`: the dot action of the identity fixes the trivial weight. -/
theorem dotVerma_one : IsKilling.dotVerma H b 1 = IsKilling.verma H b 0 := by
  simp only [IsKilling.dotVerma, Base.dotAction, OneMemClass.coe_one, one_smul, zero_add,
    sub_self]

/-- `L_1 = L(0)`. -/
theorem dotSimple_one : IsKilling.dotSimple H b 1 = IsKilling.simpleQuotientVerma H b 0 := by
  simp only [IsKilling.dotSimple, Base.dotAction, OneMemClass.coe_one, one_smul, zero_add,
    sub_self]

/-- A simple reflection sends the trivial weight to minus its simple root: `s_j · 0 = -α_j`. The
trivial and the linear actions both give `0`. -/
theorem dotAction_simple_zero {j : H.root} (hj : j ∈ b.support) :
    b.dotAction (weylGroup.ofIdx (rootSystem H) j) 0 = -(rootSystem H).root j := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  rw [Base.dotAction, zero_add]
  change Equiv.reflection (rootSystem H) j • b.weylVector - b.weylVector = _
  rw [Equiv.reflection_smul, Base.reflection_weylVector b hj]
  abel

/-- `M_{s_j} = M(-α_j)` for a simple root `α_j`: `M_w` depends on `w` (not the constant `M(0)`). -/
theorem dotVerma_simple {j : H.root} (hj : j ∈ b.support) :
    IsKilling.dotVerma H b (weylGroup.ofIdx (rootSystem H) j) =
      IsKilling.verma H b (-(rootSystem H).root j) := by
  show IsKilling.verma H b (b.dotAction _ 0) = _
  rw [dotAction_simple_zero H b hj]

/-- `L_{s_j} = L(-α_j)` for a simple root `α_j`. -/
theorem dotSimple_simple {j : H.root} (hj : j ∈ b.support) :
    IsKilling.dotSimple H b (weylGroup.ofIdx (rootSystem H) j) =
      IsKilling.simpleQuotientVerma H b (-(rootSystem H).root j) := by
  show IsKilling.simpleQuotientVerma H b (b.dotAction _ 0) = _
  rw [dotAction_simple_zero H b hj]

/-- The positive roots, the weights of `𝔫`. -/
def posWeights : Set (H → K) :=
  {χ | ∃ α : H.root, b.IsPos α ∧ (α.1 : H → K) = χ}

/-- A sum of two positive roots that is a weight of `𝔤` is a positive root. -/
theorem add_mem_posWeights {χ ψ : H → K} (hχ : χ ∈ posWeights H b) (hψ : ψ ∈ posWeights H b)
    (hne : genWeightSpace L (χ + ψ) ≠ ⊥) : χ + ψ ∈ posWeights H b := by
  obtain ⟨α, hα, rfl⟩ := hχ
  obtain ⟨β, hβ, rfl⟩ := hψ
  let γ : Weight K H L := ⟨_, hne⟩
  by_cases hγ : γ.IsZero
  · exfalso
    have hroot : (rootSystem H).root β = -(rootSystem H).root α := by
      ext h
      have := congr_fun hγ.eq h
      simp only [rootSystem_root_apply, LinearMap.neg_apply]
      simp [γ] at this
      simp [Weight.toLinear_apply]
      linear_combination this
    rw [RootPairing.root_eq_neg_iff] at hroot
    subst hroot
    exact (RootPairing.Base.IsPos.neg_iff_not b α).mp hβ hα
  · let γ' : H.root := ⟨γ, by simpa using hγ⟩
    have hk : (rootSystem H).root γ' = (rootSystem H).root α + (rootSystem H).root β := by
      ext h
      simp [γ', γ]
    exact ⟨γ', hα.add hβ hk, rfl⟩

/-- The weights `0` and the positive roots, those of `𝔟`. -/
def posWeightsZero : Set (H → K) :=
  {0} ∪ posWeights H b

/-- `⨁_{χ ∈ S} 𝔤_χ` is a Lie subalgebra when `S` contains every weight `χ + ψ`,
`χ, ψ ∈ S`. -/
def weightSupSubalgebra (S : Set (H → K))
    (hS : ∀ {χ ψ}, χ ∈ S → ψ ∈ S → genWeightSpace L (χ + ψ) ≠ ⊥ → χ + ψ ∈ S) :
    LieSubalgebra K L :=
  { (⨆ χ ∈ S, genWeightSpace L χ : LieSubmodule K H L).toSubmodule with
    lie_mem' := by
      intro x y hx hy
      simp only [Submodule.carrier_eq_coe, SetLike.mem_coe, LieSubmodule.mem_toSubmodule] at hx hy ⊢
      rw [← iSup_subtype''] at hx hy ⊢
      refine LieSubmodule.iSup_induction _ (motive := fun x => ⁅x, y⁆ ∈ _) hx ?_ ?_ ?_
      · rintro ⟨χ, hχ⟩ x hx
        refine LieSubmodule.iSup_induction _ (motive := fun y => ⁅x, y⁆ ∈ _) hy ?_ ?_ ?_
        · rintro ⟨ψ, hψ⟩ y hy
          have hxy := lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy
          by_cases hne : genWeightSpace L (χ + ψ) = ⊥
          · rw [hne, LieSubmodule.mem_bot] at hxy
            rw [hxy]; exact zero_mem _
          · exact LieSubmodule.mem_iSup_of_mem (⟨χ + ψ, hS hχ hψ hne⟩ : S) hxy
        · rw [lie_zero]; exact zero_mem _
        · intro y₁ y₂ h₁ h₂; rw [lie_add]; exact add_mem h₁ h₂
      · rw [zero_lie]; exact zero_mem _
      · intro x₁ x₂ h₁ h₂; rw [add_lie]; exact add_mem h₁ h₂ }

/-- `𝔥 ⊕ ⨁_{α > 0} 𝔤_α`, as a Lie subalgebra. -/
def posUpper : LieSubalgebra K L :=
  weightSupSubalgebra H (posWeightsZero H b) fun {χ ψ} hχ hψ hne => by
    rcases hχ with hχ | hχ
    · rw [Set.mem_singleton_iff.mp hχ, zero_add]; exact hψ
    rcases hψ with hψ | hψ
    · rw [Set.mem_singleton_iff.mp hψ, add_zero]; exact Or.inr hχ
    exact Or.inr (add_mem_posWeights H b hχ hψ hne)

/-- `𝔟 = 𝔭_∅ ⊆ 𝔥 ⊕ ⨁_{α > 0} 𝔤_α`. -/
theorem standardParabolic_empty_le : standardParabolic H b ∅ ≤ posUpper H b := by
  rw [standardParabolic, LieSubalgebra.lieSpan_le]
  rintro x ((hx | hx) | hx)
  · have hx' : x ∈ rootSpace H (0 : H → K) := by
      rw [rootSpace_zero_eq K L H]; exact hx
    exact LieSubmodule.mem_iSup_of_mem (i := (0 : H → K))
      (LieSubmodule.mem_iSup_of_mem (i := Or.inl rfl) hx')
  · obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 hx
    exact LieSubmodule.mem_iSup_of_mem (i := (i.1 : H → K))
      (LieSubmodule.mem_iSup_of_mem (i := Or.inr ⟨i, hi, rfl⟩) hx)
  · obtain ⟨i, hi, -⟩ := Set.mem_iUnion₂.1 hx
    exact absurd hi (Set.notMem_empty i)

/-- Every character of the Borel `𝔟 = 𝔭_∅` kills each root space that lies in `𝔟`. -/
theorem character_rootSpace_eq_zero (χ : LieCharacter K (standardParabolic H b ∅)) (i : H.root)
    (x : L) (hx : x ∈ rootSpace H (i.1 : H → K))
    (hx𝔟 : x ∈ standardParabolic H b ∅) : χ ⟨x, hx𝔟⟩ = 0 := by
  have hne : (i.1 : H → K) ≠ 0 := (Finset.mem_filter.1 i.2).2
  obtain ⟨h, hh⟩ := Function.ne_iff.mp hne
  have hh𝔟 : (h : L) ∈ standardParabolic H b ∅ :=
    LieSubalgebra.subset_lieSpan (Or.inl (Or.inl h.2))
  have hlie : (⁅(⟨h, hh𝔟⟩ : standardParabolic H b ∅), ⟨x, hx𝔟⟩⁆ : standardParabolic H b ∅) =
      (i.1 : H → K) h • ⟨x, hx𝔟⟩ :=
    Subtype.ext (by
      simpa only [LieSubalgebra.coe_bracket, SetLike.mk_smul_mk,
        LieSubalgebra.coe_bracket_of_module] using lie_eq_smul_of_mem_rootSpace hx h)
  have hbr : χ ⁅(⟨h, hh𝔟⟩ : standardParabolic H b ∅), ⟨x, hx𝔟⟩⁆ = 0 := by
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, mul_comm, sub_self]
  rw [hlie, map_smul, smul_eq_mul] at hbr
  exact (mul_eq_zero.mp hbr).resolve_left hh

/-- Characters of the Borel `𝔟 = 𝔭_∅` that agree on `𝔥` are equal. -/
theorem character_ext (χ χ' : LieCharacter K (standardParabolic H b ∅))
    (h : ∀ x : H, χ ⟨x, LieSubalgebra.subset_lieSpan (Or.inl (Or.inl x.2))⟩ =
      χ' ⟨x, LieSubalgebra.subset_lieSpan (Or.inl (Or.inl x.2))⟩) : χ = χ' := by
  ext ⟨x, hx⟩
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem x hx =>
    rcases hx with (hx | hx) | hx
    · exact h ⟨x, hx⟩
    · obtain ⟨i, -, hx⟩ := Set.mem_iUnion₂.1 hx
      exact (character_rootSpace_eq_zero H b χ i x hx _).trans
        (character_rootSpace_eq_zero H b χ' i x hx _).symm
    · obtain ⟨i, hi, -⟩ := Set.mem_iUnion₂.1 hx
      exact absurd hi (Set.notMem_empty i)
  | zero => exact (map_zero χ).trans (map_zero χ').symm
  | add x y hx hy ihx ihy =>
    have e := map_add χ (⟨x, hx⟩ : standardParabolic H b ∅) ⟨y, hy⟩
    have e' := map_add χ' (⟨x, hx⟩ : standardParabolic H b ∅) ⟨y, hy⟩
    exact e.trans ((congrArg₂ (· + ·) ihx ihy).trans e'.symm)
  | smul a x hx ihx =>
    have e := map_smul χ a (⟨x, hx⟩ : standardParabolic H b ∅)
    have e' := map_smul χ' a (⟨x, hx⟩ : standardParabolic H b ∅)
    exact e.trans ((congrArg (a • ·) ihx).trans e'.symm)
  | lie x y hx hy _ _ =>
    have e1 := LieHom.map_lie χ (⟨x, hx⟩ : standardParabolic H b ∅) ⟨y, hy⟩
    have e2 := LieHom.map_lie χ' (⟨x, hx⟩ : standardParabolic H b ∅) ⟨y, hy⟩
    rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self] at e1 e2
    exact e1.trans e2.symm

/-- `κ(t, ⁅x, y⁆) = 0` for `t ∈ 𝔥` and `x, y ∈ 𝔥 ⊕ ⨁_{α > 0} 𝔤_α`. -/
theorem killingForm_lie_posUpper (t : H) {x y : L} (hx : x ∈ posUpper H b)
    (hy : y ∈ posUpper H b) : killingForm K L (t : L) ⁅x, y⁆ = 0 := by
  have ht : (t : L) ∈ rootSpace H (0 : H → K) := by
    rw [rootSpace_zero_eq K L H]; exact t.2
  change x ∈ (⨆ χ ∈ posWeightsZero H b, genWeightSpace L χ : LieSubmodule K H L) at hx
  change y ∈ (⨆ χ ∈ posWeightsZero H b, genWeightSpace L χ : LieSubmodule K H L) at hy
  rw [← iSup_subtype''] at hx hy
  refine LieSubmodule.iSup_induction _ (motive := fun x => killingForm K L (t : L) ⁅x, y⁆ = 0)
    hx ?_ (by rw [zero_lie, map_zero]) (fun x₁ x₂ h₁ h₂ => by rw [add_lie, map_add, h₁, h₂, add_zero])
  rintro ⟨χ, hχ⟩ x hx
  change x ∈ genWeightSpace L χ at hx
  refine LieSubmodule.iSup_induction _ (motive := fun y => killingForm K L (t : L) ⁅x, y⁆ = 0)
    hy ?_ (by rw [lie_zero, map_zero]) (fun y₁ y₂ h₁ h₂ => by rw [lie_add, map_add, h₁, h₂, add_zero])
  rintro ⟨ψ, hψ⟩ y hy
  change y ∈ genWeightSpace L ψ at hy
  have hxy := lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy
  by_cases hne : genWeightSpace L (χ + ψ) = ⊥
  · rw [hne, LieSubmodule.mem_bot] at hxy
    rw [hxy, map_zero]
  by_cases h0 : χ + ψ = 0
  · have pos0 : ∀ {φ : H → K}, φ ∈ posWeights H b → φ ≠ 0 := by
      rintro _ ⟨α, -, rfl⟩
      exact (Finset.mem_filter.1 α.2).2
    rcases hχ with hχ | hχ <;> rcases hψ with hψ | hψ
    · rw [Set.mem_singleton_iff.mp hχ] at hx
      rw [Set.mem_singleton_iff.mp hψ] at hy
      have hx' : x ∈ H := by
        rw [← LieSubalgebra.mem_toLieSubmodule, ← rootSpace_zero_eq K L H]; exact hx
      have hy' : y ∈ H := by
        rw [← LieSubalgebra.mem_toLieSubmodule, ← rootSpace_zero_eq K L H]; exact hy
      have e : ⁅(⟨x, hx'⟩ : H), (⟨y, hy'⟩ : H)⁆ = (0 : H) := trivial_lie_zero _ _ _ _
      have hxy0 : ⁅x, y⁆ = 0 := by
        have := congrArg Subtype.val e
        rwa [LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero] at this
      rw [hxy0, map_zero]
    · exfalso
      rw [Set.mem_singleton_iff.mp hχ, zero_add] at h0; exact pos0 hψ h0
    · exfalso
      rw [Set.mem_singleton_iff.mp hψ, add_zero] at h0; exact pos0 hχ h0
    · exfalso
      exact pos0 (add_mem_posWeights H b hχ hψ hne) h0
  · exact killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K L H ht hxy (by rwa [zero_add])

/-- For the Borel `𝔟 = 𝔭_∅` of the positive roots of `b`, the character extending `λ ∈ 𝔥*` exists
and is unique (`x ↦ κ(t_λ, x)`, `t_λ ∈ 𝔥` dual to `λ` under the Killing form): the second
branch of `extendCharacter` is never taken for `M(λ)`. -/
theorem existsUnique_character_standardParabolic (l : Dual K H) :
    ∃! χ : LieCharacter K (standardParabolic H b ∅),
      ∀ x : H, χ ⟨x, LieSubalgebra.subset_lieSpan (Or.inl (Or.inl x.2))⟩ = l x := by
  let t : H := (cartanEquivDual H).symm l
  let χ : LieCharacter K (standardParabolic H b ∅) :=
    { toLinearMap :=
        (killingForm K L (t : L)).comp (standardParabolic H b ∅ : Submodule K L).subtype
      map_lie' := fun {x y} => by
        change killingForm K L (t : L) ⁅(x : L), (y : L)⁆ = _
        rw [killingForm_lie_posUpper H b t (standardParabolic_empty_le H b x.2)
          (standardParabolic_empty_le H b y.2), LieRing.of_associative_ring_bracket, mul_comm,
          sub_self] }
  have hχ : ∀ x : H, χ ⟨x, LieSubalgebra.subset_lieSpan (Or.inl (Or.inl x.2))⟩ = l x := by
    intro x
    change (cartanEquivDual H t) x = l x
    exact congrArg (fun f : Dual K H => f x) ((cartanEquivDual H).apply_symm_apply l)
  exact ⟨χ, hχ, fun χ' hχ' => character_ext H b χ' χ fun x => (hχ' x).trans (hχ x).symm⟩

/-- For the Borel `𝔟 = 𝔭_∅`, `extendCharacter` takes the unique character: it is `λ` on `𝔥`
(the fallback `0` is never taken). -/
theorem extendCharacter_standardParabolic_apply (l : Dual K H) (x : H) :
    extendCharacter H (standardParabolic H b ∅)
        (fun _ hx ↦ LieSubalgebra.subset_lieSpan (Or.inl (Or.inl hx))) l
        ⟨x, LieSubalgebra.subset_lieSpan (Or.inl (Or.inl x.2))⟩ = l x := by
  have hu := existsUnique_character_standardParabolic H b l
  have hext : extendCharacter H (standardParabolic H b ∅)
      (fun _ hx ↦ LieSubalgebra.subset_lieSpan (Or.inl (Or.inl hx))) l = hu.exists.choose := by
    unfold extendCharacter
    exact dif_pos hu
  rw [hext]
  exact hu.exists.choose_spec x

/-- `M(λ)` has weight `λ` on its generator, with no hypothesis: `h v = λ(h) v` (unshifted). -/
theorem verma_generator_weight (l : Dual K H) (h : H) :
    (ι K (h : L) • Submodule.Quotient.mk 1 : IsKilling.verma H b l) =
      l h • Submodule.Quotient.mk 1 :=
  verma_weight H b l (existsUnique_character_standardParabolic H b l) h

end Killing

section Dot

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N] [Fintype ι] {P : RootPairing ι K M N} (b : P.Base)

/-- `-ρ` is fixed by the dot action: `w · (-ρ) = -ρ`. -/
theorem dotAction_neg_rho (w : P.weylGroup) : b.dotAction w (-b.rho) = -b.rho := by
  simp only [Base.dotAction, neg_add_cancel, smul_zero, zero_sub]

/-- The identity acts trivially: `1 · λ = λ`. -/
theorem dotAction_one (l : M) : b.dotAction 1 l = l := by
  simp only [Base.dotAction, OneMemClass.coe_one, one_smul, add_sub_cancel_right]

end Dot

open IntegralWeightSanity in
/-- In type `A₁` (`α = 2`, `ρ = 1`) the simple reflection sends `0` to `-α`: `s · 0 = -2`. The
trivial and the linear actions both give `0`. -/
theorem dotAction_reflection_zero_rankOne :
    rankOneBase.dotAction (weylGroup.ofIdx rankOne 1) 0 = -2 := by
  rw [Base.dotAction, rho_rankOne, zero_add]
  change Equiv.reflection rankOne 1 • (1 : ℂ) - 1 = -2
  rw [Equiv.reflection_smul, RootPairing.reflection_apply]
  simp only [rankOne_root, Units.val_one, Int.cast_one, smul_eq_mul]
  norm_num

/-- The zero Lie algebra over `ℚ`. -/
def L0 : Type := Unit

instance : AddCommGroup L0 := inferInstanceAs (AddCommGroup PUnit)
instance : Module ℚ L0 := inferInstanceAs (Module ℚ PUnit)
instance : Subsingleton L0 := inferInstanceAs (Subsingleton PUnit)

instance : LieRing L0 where
  bracket _ _ := 0
  add_lie _ _ _ := Subsingleton.elim _ _
  lie_add _ _ _ := Subsingleton.elim _ _
  lie_self _ := Subsingleton.elim _ _
  leibniz_lie _ _ _ := Subsingleton.elim _ _

instance : LieAlgebra ℚ L0 where
  lie_smul _ _ _ := Subsingleton.elim _ _

instance : FiniteDimensional ℚ L0 := ⟨⟨∅, by
  ext x
  simp only [Finset.coe_empty, Submodule.span_empty, Subsingleton.elim x 0, zero_mem]⟩⟩

instance : IsLieAbelian L0 := ⟨fun _ _ => Subsingleton.elim _ _⟩

instance : IsKilling ℚ L0 := ⟨by ext x; simp only [Subsingleton.elim x 0, zero_mem]⟩

instance : IsTriangularizable ℚ (⊤ : LieSubalgebra ℚ L0) L0 :=
  ⟨fun _ => by ext x; simp only [Subsingleton.elim x 0, zero_mem]⟩

/-- The (empty) base of the empty root system of the zero Lie algebra. -/
def b0 : (rootSystem (⊤ : LieSubalgebra ℚ L0)).Base where
  support := ∅
  linearIndepOn_root := by simp only [Finset.coe_empty, linearIndepOn_empty]
  linearIndepOn_coroot := by simp only [Finset.coe_empty, linearIndepOn_empty]
  root_mem_or_neg_mem i := by
    exfalso; apply i.1.genWeightSpace_ne_bot; ext x; simp only [Subsingleton.elim x 0, zero_mem]
  coroot_mem_or_neg_mem i := by
    exfalso; apply i.1.genWeightSpace_ne_bot; ext x; simp only [Subsingleton.elim x 0, zero_mem]

/-- Degenerate case: for the zero Lie algebra, `M(0) = U(0) = ℚ` is nonzero. -/
theorem verma_L0_nontrivial : Nontrivial (IsKilling.verma (⊤ : LieSubalgebra ℚ L0) b0 0) :=
  verma_zero_nontrivial _ _

/-- Degenerate case: every automorphism of the zero Lie algebra is a Chevalley involution. -/
theorem isChevalleyInvolution_L0 (σ : L0 ≃ₗ⁅ℚ⁆ L0) :
    IsChevalleyInvolution (⊤ : LieSubalgebra ℚ L0) σ :=
  ⟨fun _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

/-- In `U(0)` every element is the scalar `ε(u)`. -/
theorem L0_eq_algebraMap (u : UniversalEnvelopingAlgebra ℚ L0) :
    u = algebraMap ℚ _ (counitAlgHom ℚ L0 u) := by
  obtain ⟨t, rfl⟩ : ∃ t, mkAlgHom ℚ L0 t = u := RingCon.mkₐ_surjective _ u
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes]; rfl
  | ι x =>
    change ι ℚ x = algebraMap ℚ _ (counitAlgHom ℚ L0 (ι ℚ x))
    rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero]
  | mul a c ha hc => rw [map_mul, map_mul, map_mul, ← ha, ← hc]
  | add a c ha hc => rw [map_add, map_add, map_add, ← ha, ← hc]

/-- Degenerate case: `L(0) = ℚ ≠ 0` for the zero Lie algebra, so `L(λ)` is not the quotient of
`M(λ)` by `⊤`. -/
theorem simpleHighestWeight_L0_nontrivial :
    Nontrivial (IsKilling.simpleQuotientVerma (⊤ : LieSubalgebra ℚ L0) b0 0) := by
  have := verma_L0_nontrivial
  rw [Submodule.Quotient.nontrivial_iff]
  suffices h : Submodule.supProper (UniversalEnvelopingAlgebra ℚ L0)
      (IsKilling.verma (⊤ : LieSubalgebra ℚ L0) b0 0) = ⊥ by
    rw [h]; exact bot_ne_top
  refine sSup_eq_bot.2 fun N hN => ?_
  by_contra hne
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  have hr : counitAlgHom ℚ L0 u ≠ 0 := by
    intro h0
    apply hm0
    rw [L0_eq_algebraMap u, h0, map_zero, Submodule.Quotient.mk_zero]
  apply hN
  rw [eq_top_iff]
  intro v _
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  set r := counitAlgHom ℚ L0 u with hrdef
  have hu : u = algebraMap ℚ _ r := L0_eq_algebraMap u
  have hw : w = (w * algebraMap ℚ _ r⁻¹) * u := by
    rw [hu, mul_assoc, ← map_mul, inv_mul_cancel₀ hr, map_one, mul_one]
  rw [hw, ← smul_eq_mul, Submodule.Quotient.mk_smul]
  exact N.smul_mem _ hm

/-- On `sl₂(ℂ)` with its diagonal Cartan `𝔥 ∋ h = E₀₀ - E₁₁`, `h ≠ 0`. -/
theorem hSl2_ne_zero : RootDatumSl2Witness.hSl2 ≠ 0 := by
  intro h0
  have h1 := RootDatumSl2Witness.coord_h₀
  have h2 : RootDatumSl2Witness.h₀ = 0 := Subtype.ext h0
  rw [h2, map_zero] at h1
  exact zero_ne_one h1

section CasimirGeneral

variable {K L : Type u} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- `id_𝔤 = Σᵢ eᵢ* ⊗ eᵢ` in `𝔤* ⊗ 𝔤`, for any basis `{eᵢ}`. -/
theorem dualTensorHomEquiv_symm_id {n : Type*} [Fintype n] [DecidableEq n] (e : Basis n K L) :
    (dualTensorHomEquiv K L L).symm LinearMap.id = ∑ i, e.coord i ⊗ₜ[K] e i := by
  rw [LinearEquiv.symm_apply_eq]
  refine e.ext fun j ↦ ?_
  simp only [map_sum, dualTensorHomEquiv, LinearEquiv.ofBijective_apply, dualTensorHom_apply,
    LinearMap.coe_sum, Finset.sum_apply, LinearMap.id_coe, id_eq, Basis.coord_apply,
    Basis.repr_self, Finsupp.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

end CasimirGeneral

/-- The form `B(x, y) = 2xy` on the one-dimensional Lie algebra `ℚ`. -/
def twoMul : LinearMap.BilinForm ℚ ℚ := 2 • LinearMap.mul ℚ ℚ

/-- `B(x, y) = 2xy` is nondegenerate. -/
theorem twoMul_nondegenerate : twoMul.Nondegenerate :=
  ⟨fun m hm => by
      simpa only [twoMul, LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, End.mul_apply,
        LinearMap.mul_apply_apply, mul_one, End.ofNat_apply, mul_eq_zero, OfNat.ofNat_ne_zero,
        false_or] using hm 1,
    fun n hn => by
      simpa only [twoMul, LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, End.mul_apply,
        LinearMap.mul_apply_apply, one_mul, End.ofNat_apply, mul_eq_zero, OfNat.ofNat_ne_zero,
        false_or] using hn 1⟩

/-- `B(x, y) = 2xy` is symmetric. -/
theorem twoMul_isSymm : twoMul.IsSymm :=
  ⟨fun x y => by simp [twoMul, mul_comm]⟩

/-- `B(x, y) = 2xy` is invariant: the bracket of the abelian Lie algebra `ℚ` is `0`. -/
theorem twoMul_lieInvariant : twoMul.lieInvariant ℚ := fun x y z => by
  have h : ∀ a b : ℚ, ⁅a, b⁆ = 0 := fun a b => by
    rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
  rw [h, h]; simp

/-- The trivial `𝔤`-module is in `C_0`: central elements act by `ε`, in particular `1` by `1`. -/
theorem trivial_mem_trivialCentralCharacter (K L : Type u) [Field K] [LieRing L]
    [LieAlgebra K L] :
    trivialCentralCharacter K L (LieModuleCat.of K L (TrivialLieModule K L K)) := by
  have key : lift K (toEnd K L (TrivialLieModule K L K)) =
      (Algebra.ofId K _).comp (counitAlgHom K L) := by
    ext x
    simp only [counitAlgHom, AlgHom.toLieHom_comp, LieHom.coe_comp, AlgHom.coe_toLieHom,
      Function.comp_apply, lift_ι_apply, LieHom.zero_apply, map_zero]
    show ⁅x, (show TrivialLieModule K L K from (1 : K))⁆ = (0 : TrivialLieModule K L K)
    exact trivial_lie_zero ..
  intro z _ m
  change lift K (toEnd K L (TrivialLieModule K L K)) z m =
    lift K (toEnd K L (TrivialLieModule K L K)) (algebraMap K _ (counitAlgHom K L z)) m
  rw [key]
  simp only [AlgHom.coe_comp, Function.comp_apply, Algebra.ofId_apply, algebraMap_end_apply,
    AlgHom.commutes]

/-- `ι(1)` is central in `U(ℚ)` (`ℚ` abelian). -/
theorem iota_one_mem_center :
    ι ℚ (1 : ℚ) ∈ Subalgebra.center ℚ (UniversalEnvelopingAlgebra ℚ ℚ) := by
  have key : ∀ t : TensorAlgebra ℚ ℚ, mkAlgHom ℚ ℚ t * ι ℚ 1 = ι ℚ 1 * mkAlgHom ℚ ℚ t := by
    intro t
    induction t using TensorAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commutes r _
    | ι x =>
      change ι ℚ x * ι ℚ 1 = ι ℚ 1 * ι ℚ x
      have h := (ι ℚ).map_lie x (1 : ℚ)
      simp only [LieRing.of_associative_ring_bracket, mul_one, one_mul, sub_self, map_zero] at h
      exact sub_eq_zero.mp h.symm
    | mul a c ha hc => rw [map_mul, mul_assoc, hc, ← mul_assoc, ha, mul_assoc]
    | add a c ha hc => rw [map_add, add_mul, mul_add, ha, hc]
  rw [Subalgebra.mem_center_iff]
  intro u
  obtain ⟨t, rfl⟩ : ∃ t, mkAlgHom ℚ ℚ t = u := RingCon.mkₐ_surjective _ u
  exact key t

/-- `ℚ` with `x ∈ 𝔤 = ℚ` acting by multiplication by `x` (the character `id`). -/
noncomputable def idCharModule : ModuleCat.{0} (UniversalEnvelopingAlgebra ℚ ℚ) :=
  letI := Module.compHom ℚ (lift ℚ (LieHom.id : ℚ →ₗ⁅ℚ⁆ ℚ)).toRingHom
  ModuleCat.of _ ℚ

/-- The character `id` of `𝔤 = ℚ` is not in `C_0`: the central `ι(1)` acts by `1 ≠ ε(ι(1)) = 0`. -/
theorem idCharModule_not_mem : ¬ trivialCentralCharacter ℚ ℚ idCharModule := by
  intro h
  have := h _ iota_one_mem_center (show idCharModule from (1 : ℚ))
  change lift ℚ (LieHom.id : ℚ →ₗ⁅ℚ⁆ ℚ) (ι ℚ 1) * 1 = lift ℚ (LieHom.id : ℚ →ₗ⁅ℚ⁆ ℚ)
    (algebraMap ℚ _ (counitAlgHom ℚ ℚ (ι ℚ 1))) * 1 at this
  simp only [ι_apply, lift_ι_apply', LieHom.coe_id, id_eq, mul_one, counitAlgHom, LieHom.coe_zero,
    Pi.zero_apply, map_zero, one_ne_zero] at this

/-- In `ZMod 4` over `ℤ`, `2` lies in a proper submodule, so it dies in the simple quotient. -/
theorem two_mem_supProper : (2 : ZMod 4) ∈ Submodule.supProper ℤ (ZMod 4) := by
  refine le_sSup (α := Submodule ℤ (ZMod 4)) (show Submodule.span ℤ {(2 : ZMod 4)} ≠ ⊤ from ?_)
    (Submodule.mem_span_singleton_self 2)
  intro htop
  have h1 : (1 : ZMod 4) ∈ Submodule.span ℤ {(2 : ZMod 4)} := htop ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
  rw [zsmul_eq_mul] at ha
  generalize (a : ZMod 4) = c at ha
  revert c; decide

/-- A simple module is its own simple quotient: in `ℚ` over `ℚ`, `1` is not in the sum of proper
submodules. -/
theorem one_not_mem_supProper : (1 : ℚ) ∉ Submodule.supProper ℚ ℚ := by
  have : Submodule.supProper ℚ ℚ = ⊥ :=
    sSup_eq_bot.2 fun N hN => (Ideal.eq_bot_or_top N).resolve_right hN
  rw [this, Submodule.mem_bot]; exact one_ne_zero

/-- Multiplication `ℤ × ℤ → ℤ` is a perfect pairing. -/
instance mulIsPerfPair : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- The roots `α_u = 2u` of `SL₂`. -/
def slTwoRoot : ℤˣ ↪ ℤ := ⟨fun u => 2 * (u : ℤ), fun u v h => by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
    first | rfl | norm_num at h⟩

/-- The coroots `α̌_u = u` of `SL₂`. -/
def slTwoCoroot : ℤˣ ↪ ℤ := ⟨fun u => (u : ℤ), fun u v h => by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
    first | rfl | norm_num at h⟩

/-- The root datum of `SL₂`: `X*(T) = X_*(T) = ℤ`, `α_u = 2u`, `α̌_u = u`. -/
def slTwo : RootPairing ℤˣ ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  root := slTwoRoot
  coroot := slTwoCoroot
  root_coroot_two u := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      rfl
  reflectionPerm_coroot u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      rfl

/-- The base `{α_1}` of `slTwo`. -/
def slTwoBase : slTwo.Base where
  support := {1}
  linearIndepOn_root := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]; decide
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]; decide
  root_mem_or_neg_mem i := by
    rcases Int.units_eq_one_or i with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, Finset.mem_singleton_self 1, rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, Finset.mem_singleton_self 1, rfl⟩)
  coroot_mem_or_neg_mem i := by
    rcases Int.units_eq_one_or i with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, Finset.mem_singleton_self 1, rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, Finset.mem_singleton_self 1, rfl⟩)

/-- Every `n ≥ 0` is a dominant weight of `SL₂`. -/
theorem natCast_mem_dominant (n : ℕ) :
    (n : ℤ) ∈ slTwo.dominantWeights (slTwoBase.support : Set ℤˣ) := fun i hi => by
  have hi : i = 1 := Finset.mem_singleton.1 hi
  subst hi
  exact ⟨n, by change (n : ℤ) * ((1 : ℤˣ) : ℤ) = n; simp only [Units.val_one, mul_one]⟩

/-- The root lattice of `SL₂` consists of even integers. -/
theorem slTwo_rootSpan_le :
    slTwo.rootSpan ℤ ≤ LinearMap.ker (Int.castAddHom (ZMod 2)).toIntLinearMap :=
  Submodule.span_le.2 (by
    rintro _ ⟨u, rfl⟩
    change ((2 * (u : ℤ) : ℤ) : ZMod 2) = 0
    push_cast; rw [show (2 : ZMod 2) = 0 from rfl, zero_mul])

/-- For `Ľ = SL₂`, `Z(Ľ) = μ₂`: the fundamental weight `1` has nontrivial central character. -/
theorem centerCharacterProjection_one_ne_zero :
    slTwoBase.centerCharacterProjection ⟨1, by exact_mod_cast natCast_mem_dominant 1⟩ ≠ 0 := by
  intro h
  have h1 := slTwo_rootSpan_le ((Submodule.Quotient.mk_eq_zero _).1 h)
  simp only [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap, Int.coe_castAddHom] at h1
  exact one_ne_zero h1

/-- For `Ľ = SL₂`, the root `2` has trivial central character. -/
theorem centerCharacterProjection_two_eq_zero :
    slTwoBase.centerCharacterProjection ⟨2, by exact_mod_cast natCast_mem_dominant 2⟩ = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨1, rfl⟩)

end VermaSanity

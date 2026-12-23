import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.CentralCharacter

universe u v w

noncomputable section

namespace UniversalEnvelopingAlgebra

open _root_.UniversalEnvelopingAlgebra.reesAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

section Old

variable (M : Type w) [AddCommGroup M] [Module R M] [Module (↥(reesAlgebra R L))ᵐᵒᵖ M]
  (𝔫' : LieSubalgebra R L) (ψ : LieAlgebra.LieCharacter R 𝔫')

/-- The Kostant functor `κℏ(M) = (M ⊗_{Uℏ(ň⁻)₂} (−ψ))^{Ň⁻}` of an ℏ-HC
bimodule `M` (`Ň⁻` acting by `dρ`, a Lie action with `ℏ dρ(y) = [ỹ, −]`, Leibniz, locally
finite): the `dρ(ň⁻)`-invariants. (Note: no hypothesis on `ψ`.) -/
def kostantOld [Module ↥(reesAlgebra R L) M] [IsScalarTower R ↥(reesAlgebra R L) M]
    [IsScalarTower R (↥(reesAlgebra R L))ᵐᵒᵖ M]
    [SMulCommClass ↥(reesAlgebra R L) (↥(reesAlgebra R L))ᵐᵒᵖ M]
    (dρ : 𝔫' →ₗ⁅R⁆ Module.End R M)
    (_hℏ : ∀ (y : 𝔫') (m : M), hbar R L • dρ y m =
      gen R (y : L) • m - MulOpposite.op (gen R (y : L)) • m)
    (hdρ : ∀ (y y' : 𝔫') (m : M),
      dρ y (MulOpposite.op (gen R (y' : L)) • m) = MulOpposite.op (gen R (y' : L)) • dρ y m +
        MulOpposite.op (gen R ((⁅y, y'⁆ : 𝔫') : L)) • m)
    (_hfin : ∀ m : M, ∃ V : Submodule R M, m ∈ V ∧ Module.Finite R V ∧
      ∀ (y : 𝔫'), ∀ v ∈ V, dρ y v ∈ V) :
    Submodule R (M ⧸ kostantRelations M 𝔫' ψ) :=
  ⨅ y : 𝔫', LinearMap.ker (kostantAd M 𝔫' ψ dρ hdρ y)

end Old

variable {M : Type w} [AddCommGroup M] [Module R M] [Module ↥(reesAlgebra R L) M]
  [Module (↥(reesAlgebra R L))ᵐᵒᵖ M] [IsScalarTower R ↥(reesAlgebra R L) M]
  [IsScalarTower R (↥(reesAlgebra R L))ᵐᵒᵖ M]
  [SMulCommClass ↥(reesAlgebra R L) (↥(reesAlgebra R L))ᵐᵒᵖ M]
  {𝔫' : LieSubalgebra R L} {ψ : LieAlgebra.LieCharacter R 𝔫'} {dρ : 𝔫' →ₗ⁅R⁆ Module.End R M}
  (hℏ : ∀ (y : 𝔫') (m : M), hbar R L • dρ y m =
    gen R (y : L) • m - MulOpposite.op (gen R (y : L)) • m)
  (hdρ : ∀ (y y' : 𝔫') (m : M),
    dρ y (MulOpposite.op (gen R (y' : L)) • m) = MulOpposite.op (gen R (y' : L)) • dρ y m +
      MulOpposite.op (gen R ((⁅y, y'⁆ : 𝔫') : L)) • m)
  (hfin : ∀ m : M, ∃ V : Submodule R M, m ∈ V ∧ Module.Finite R V ∧
    ∀ (y : 𝔫'), ∀ v ∈ V, dρ y v ∈ V)

include hℏ hfin in
/-- `[m] ∈ κℏ(M)` iff `dρ(y) m` is a Whittaker relation for every `y ∈ ň⁻`.
This is the statement for the earlier formulation `kostantOld`: membership in the
intersection of kernels is unfolded pointwise, one element `y` at a time. -/
theorem mk_mem_kostant_iff_old (m : M) :
    Submodule.Quotient.mk m ∈ kostantOld M 𝔫' ψ dρ hℏ hdρ hfin ↔
      ∀ y : 𝔫', dρ y m ∈ kostantRelations M 𝔫' ψ := by
  simp only [kostantOld, Submodule.mem_iInf, LinearMap.mem_ker]
  exact forall_congr' fun y ↦ Submodule.Quotient.mk_eq_zero _

include hℏ hfin in
/-- First and second copies agree on `κℏ(M)`: for `[m] ∈ κℏ(M)` also `ỹ m − ψ(y) m` is a
relation (`ỹ m − m ỹ = ℏ dρ(y) m`, and the relations are stable under the left `Uℏ`-action).
This is stated for the earlier formulation `kostantOld`. -/
theorem gen_smul_sub_mem_kostantRelations_old {m : M}
    (hm : Submodule.Quotient.mk m ∈ kostantOld M 𝔫' ψ dρ hℏ hdρ hfin) (y : 𝔫') :
    gen R (y : L) • m - ψ y • m ∈ kostantRelations M 𝔫' ψ := by
  have hl : ∀ (u : ↥(reesAlgebra R L)) (x : M), x ∈ kostantRelations M 𝔫' ψ →
      u • x ∈ kostantRelations M 𝔫' ψ := fun u x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y', m', rfl⟩ := hx
      rw [smul_sub, smul_comm u (MulOpposite.op _), smul_comm u (ψ y')]
      exact Submodule.subset_span ⟨y', _, rfl⟩
    | zero => rw [smul_zero]; exact zero_mem _
    | add x x' _ _ hx hx' => rw [smul_add]; exact add_mem hx hx'
    | smul r x _ hx => rw [smul_comm u r]; exact Submodule.smul_mem _ r hx
  have h1 := hl (hbar R L) _ ((mk_mem_kostant_iff_old hℏ hdρ hfin m).1 hm y)
  rw [hℏ] at h1
  have e : gen R (y : L) • m - ψ y • m = (gen R (y : L) • m - MulOpposite.op (gen R (y : L)) • m)
      + (MulOpposite.op (gen R (y : L)) • m - ψ y • m) := by abel
  rw [e]
  exact add_mem h1 (Submodule.subset_span ⟨y, m, rfl⟩)

/-- Degenerate case `ň⁻ = 0`: there are no relations to impose invariance under, and
`κℏ(M)` is the whole quotient `M ⊗_{Uℏ(0)} (−ψ) = M`.
This is stated for the earlier formulation `kostantOld`, with `ň⁻ = ⊥`. -/
theorem kostant_bot_old (ψ : LieAlgebra.LieCharacter R (⊥ : LieSubalgebra R L))
    (dρ : (⊥ : LieSubalgebra R L) →ₗ⁅R⁆ Module.End R M)
    (hℏ : ∀ (y : (⊥ : LieSubalgebra R L)) (m : M), hbar R L • dρ y m =
      gen R (y : L) • m - MulOpposite.op (gen R (y : L)) • m)
    (hdρ : ∀ (y y' : (⊥ : LieSubalgebra R L)) (m : M),
      dρ y (MulOpposite.op (gen R (y' : L)) • m) = MulOpposite.op (gen R (y' : L)) • dρ y m +
        MulOpposite.op (gen R ((⁅y, y'⁆ : (⊥ : LieSubalgebra R L)) : L)) • m)
    (hfin : ∀ m : M, ∃ V : Submodule R M, m ∈ V ∧ Module.Finite R V ∧
      ∀ (y : (⊥ : LieSubalgebra R L)), ∀ v ∈ V, dρ y v ∈ V) :
    kostantOld M ⊥ ψ dρ hℏ hdρ hfin = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine (mk_mem_kostant_iff_old hℏ hdρ hfin m).2 fun y ↦ ?_
  obtain rfl : y = 0 := Subtype.ext ((LieSubalgebra.mem_bot _).1 y.2)
  rw [map_zero, LinearMap.zero_apply]
  exact zero_mem _

/-- Agreement at `M = Dℏ` (with the bimodule structure of the reduced copy, `u • d = reduced(u) d`,
`d ũ = d reduced(u)`, and `dρ = ad|_{ň⁻}`): the relations `kostantRelations` are
`HbarDiffOperators.whittakerRelations`, and through the identification of the quotients
`kostantAd` is `adCoinvariants` and `κℏ(Dℏ)` is `kostantIndAlgebra`.
This is stated for the earlier formulation `kostantOld`. -/
theorem kostant_hbarDiffOperators_old (Dh : HbarDiffOperators.{_, _, w} R L)
    [Module ↥(reesAlgebra R L) Dh.D] [Module (↥(reesAlgebra R L))ᵐᵒᵖ Dh.D]
    [IsScalarTower R ↥(reesAlgebra R L) Dh.D] [IsScalarTower R (↥(reesAlgebra R L))ᵐᵒᵖ Dh.D]
    [SMulCommClass ↥(reesAlgebra R L) (↥(reesAlgebra R L))ᵐᵒᵖ Dh.D]
    (hl : ∀ (u : ↥(reesAlgebra R L)) (d : Dh.D), u • d = Dh.reduced u * d)
    (hr : ∀ (u : ↥(reesAlgebra R L)) (d : Dh.D), MulOpposite.op u • d = d * Dh.reduced u)
    (𝔫' : LieSubalgebra R L) (ψ : LieAlgebra.LieCharacter R 𝔫') :
    ∃ h : kostantRelations Dh.D 𝔫' ψ = Dh.whittakerRelations 𝔫' ψ,
      (∀ y : 𝔫', (Submodule.quotEquivOfEq _ _ h).toLinearMap ∘ₗ
          kostantAd Dh.D 𝔫' ψ (Dh.ad.comp 𝔫'.incl)
            (fun y y' d ↦ by
              simp only [hr, LieHom.coe_comp, Function.comp_apply, LieSubalgebra.coe_incl,
                Dh.ad_mul, Dh.ad_reduced, LieSubalgebra.coe_bracket]) y =
        Dh.adCoinvariants 𝔫' ψ y ∘ₗ (Submodule.quotEquivOfEq _ _ h).toLinearMap) ∧
      (kostantOld Dh.D 𝔫' ψ (Dh.ad.comp 𝔫'.incl)
          (fun y d ↦ by
            simp only [hl, hr, LieHom.coe_comp, Function.comp_apply, LieSubalgebra.coe_incl,
              Dh.hbar_ad])
          (fun y y' d ↦ by
            simp only [hr, LieHom.coe_comp, Function.comp_apply, LieSubalgebra.coe_incl,
              Dh.ad_mul, Dh.ad_reduced, LieSubalgebra.coe_bracket])
          (fun d ↦ (Dh.locallyFinite d).imp fun _ hV ↦ ⟨hV.1, hV.2.1, fun y ↦ hV.2.2 y⟩)).map
        (Submodule.quotEquivOfEq _ _ h).toLinearMap = Dh.kostantIndAlgebra 𝔫' ψ := by
  have h : kostantRelations Dh.D 𝔫' ψ = Dh.whittakerRelations 𝔫' ψ := by
    simp only [kostantRelations, HbarDiffOperators.whittakerRelations, hr]
  refine ⟨h, fun y ↦ Submodule.linearMap_qext _ (LinearMap.ext fun d ↦ rfl), ?_⟩
  rw [Submodule.map_equiv_eq_comap_symm]
  ext x
  obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have e : (Submodule.quotEquivOfEq _ _ h).symm (Submodule.Quotient.mk d) =
      Submodule.Quotient.mk d :=
    (LinearEquiv.symm_apply_eq _).2 (Submodule.quotEquivOfEq_mk _ _ h d).symm
  rw [Submodule.mem_comap, LinearEquiv.coe_coe, e,
    HbarDiffOperators.mk_mem_kostantIndAlgebra_iff]
  simp only [kostantOld, Submodule.mem_iInf, LinearMap.mem_ker]
  exact forall_congr' fun y ↦ (Submodule.Quotient.mk_eq_zero _).trans (h ▸ Iff.rfl)

end UniversalEnvelopingAlgebra

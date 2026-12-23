import Canon.RingTheory.Perfectoid.ZariskiClosed
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Sheaves.Skyscraper


open CategoryTheory Opposite TopologicalSpace

namespace GoodTripleWidening

abbrev twoIdeal : Ideal ℤ := Ideal.span {2}

theorem twoIdeal_mul_self_ne : twoIdeal * twoIdeal ≠ twoIdeal := by
  intro h
  have h2 : (2 : ℤ) ∈ twoIdeal * twoIdeal := by
    rw [h]
    exact Ideal.mem_span_singleton_self 2
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton] at h2
  omega

theorem twoIdeal_smul_zmod_two (a : ℤ) (ha : a ∈ twoIdeal) (x : ZMod 2) : a • x = 0 := by
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.1 ha
  have hx : x + x = 0 := by revert x; decide
  rw [mul_comm, mul_smul, two_smul, hx, smul_zero]

open Classical in
noncomputable def skyTwo : TopCat.Presheaf (ModuleCat.{0} ℤ) (TopCat.of PUnit.{1}) :=
  skyscraperPresheaf (X := TopCat.of PUnit.{1}) PUnit.unit (ModuleCat.of ℤ (ZMod 2))

noncomputable def topIso : skyTwo.obj (op ⊤) ≅ ModuleCat.of ℤ (ZMod 2) :=
  eqToIso (if_pos trivial)

theorem subsingleton_compl :
    Subsingleton (skyTwo.obj (op (⊤ : Closeds (TopCat.of PUnit.{1})).compl)) := by
  have hZ : PUnit.unit ∉ (⊤ : Closeds (TopCat.of PUnit.{1})).compl := fun h => h trivial
  have hT : Limits.IsTerminal (skyTwo.obj (op (⊤ : Closeds (TopCat.of PUnit.{1})).compl)) :=
    (if_neg hZ).symm.ndrec Limits.terminalIsTerminal
  exact (ModuleCat.isZero_iff_subsingleton).1 hT.isZero

theorem topIso_hom_inv (y : ZMod 2) : topIso.hom.hom (topIso.inv.hom y) = y := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, topIso.inv_hom_id, ModuleCat.hom_id,
    LinearMap.id_apply]

theorem topIso_inv_hom (x : skyTwo.obj (op ⊤)) : topIso.inv.hom (topIso.hom.hom x) = x := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, topIso.hom_inv_id, ModuleCat.hom_id,
    LinearMap.id_apply]

theorem isGoodTriple_skyTwo : skyTwo.IsGoodTriple twoIdeal ⊤ ⊥ where
  isCompact := by rw [Opens.coe_bot]; exact isCompact_empty
  le_compl := bot_le
  almostInjective_compl := fun a ha x _ => by
    rw [← topIso_inv_hom x, ← LinearMap.map_smul]
    have h : a • topIso.hom.hom x = 0 := twoIdeal_smul_zmod_two a ha _
    rw [h, map_zero]
  almostSurjective_compl := fun a _ y => by
    have := subsingleton_compl
    exact ⟨0, Subsingleton.elim _ _⟩
  almostInjective_open := fun a _ x _ => by
    have := subsingleton_compl
    exact Subsingleton.elim _ _

theorem not_injective_restriction :
    ¬ Function.Injective (skyTwo.map (homOfLE (le_top :
      (⊤ : Closeds (TopCat.of PUnit.{1})).compl ≤ ⊤)).op).hom := by
  intro h
  have := subsingleton_compl
  have h1 : topIso.inv.hom 1 = topIso.inv.hom 0 := h (Subsingleton.elim _ _)
  have h2 := congrArg topIso.hom.hom h1
  rw [topIso_hom_inv, topIso_hom_inv] at h2
  exact one_ne_zero h2

theorem not_isGoodTriple_skyTwo_top : ¬ skyTwo.IsGoodTriple (⊤ : Ideal ℤ) ⊤ ⊥ := by
  intro h
  have := subsingleton_compl
  have h1 := h.almostInjective_compl 1 Submodule.mem_top (topIso.inv.hom 1)
    (LinearMap.mem_ker.2 (Subsingleton.elim _ _))
  have h1' : topIso.inv.hom 1 = 0 := by simpa using h1
  have h2 := congrArg topIso.hom.hom h1'
  rw [topIso_hom_inv, map_zero] at h2
  exact one_ne_zero h2

end GoodTripleWidening

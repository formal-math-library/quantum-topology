import Canon.RingTheory.FormalGroup.Deformation
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Order

noncomputable section

universe u

open MvPowerSeries CategoryTheory

namespace FormalGroup

variable {k : Type u} [CommRing k]

/-- `Z²_sym(Γ)`: the Γ-symmetric 2-cocycles, i.e. the power series `G(x, y) ∈ k⟦x, y⟧` with
(a) `G(x, 0) = 0 = G(0, y)`, (b) `G(y, x) = G(x, y)`, and
(c) `G(x +_Γ y, z) + G(x, y) = G(x, y +_Γ z) + G(y, z)`, written as kernels and equalisers of
substitution maps. These are the `G` for which `(x +_Γ y) +_Γ εG(x, y)` is a formal group law
over `k[ε]/ε²` lifting `Γ`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §5.1, unnumbered.
Catalogue: ht-def-symmetric-2-cocycle. -/
def symmTwoCocycles (Γ : FGL k) : Submodule k (MvPowerSeries (Fin 2) k) :=
  LinearMap.ker (substAlgHom (HasSubst.X_zero (R := k) (i := (0 : Fin 2)))).toLinearMap ⊓
  LinearMap.ker (substAlgHom (HasSubst.zero_X (R := k) (i := (1 : Fin 2)))).toLinearMap ⊓
  LinearMap.eqLocus (substAlgHom (HasSubst.X_X (R := k) (i := (1 : Fin 2)) (j := 0))).toLinearMap
    LinearMap.id ⊓
  LinearMap.eqLocus
    ((substAlgHom (HasSubst.cons_subst_zero_left (0 : Fin 3) 1 2
        Γ.toFormalGroup.zero_constantCoeff)).toLinearMap +
      (substAlgHom (HasSubst.X_X (R := k) (i := (0 : Fin 3)) (j := 1))).toLinearMap)
    ((substAlgHom (HasSubst.cons_subst_zero_right (0 : Fin 3) 1 2
        Γ.toFormalGroup.zero_constantCoeff)).toLinearMap +
      (substAlgHom (HasSubst.X_X (R := k) (i := (1 : Fin 3)) (j := 2))).toLinearMap)

variable (k) in
/-- `Z¹_sym(Γ)`: the Γ-symmetric 1-cocycles, i.e. the power series `g(x) ∈ k⟦x⟧` with
`g(0) = 0`. These are the `g` for which `x +_Γ εg(x)` is a `⋆`-isomorphism between lifts of `Γ`
to `k[ε]/ε²`. The set does not depend on `Γ`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §5.1, unnumbered.
Catalogue: ht-def-symmetric-1-cocycle. -/
def symmOneCocycles : Submodule k (PowerSeries k) where
  carrier := {g | g.constantCoeff = 0}
  zero_mem' := map_zero _
  add_mem' {g g'} hg hg' := by simp_all
  smul_mem' c g hg := by simp_all

/-- The coboundary `δ : Z¹_sym(Γ) → Z²_sym(Γ)`, `δg(x, y) = g(x) + g(y) - g(x +_Γ y)`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §5.1, unnumbered.
Catalogue: ht-con-chain-complex-of-symmetric-cocycles. -/
def symmCoboundary (Γ : FGL k) : symmOneCocycles k →ₗ[k] symmTwoCocycles Γ :=
  LinearMap.codRestrict _ (((PowerSeries.substAlgHom (PowerSeries.HasSubst.X 0)).toLinearMap +
      (PowerSeries.substAlgHom (PowerSeries.HasSubst.X 1)).toLinearMap -
      (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero
        Γ.toFormalGroup.zero_constantCoeff)).toLinearMap) ∘ₗ (symmOneCocycles k).subtype)
    fun g ↦ by
      have hg : g.1.constantCoeff = 0 := by have := g.2; simp_all [symmOneCocycles]
      simp only [symmTwoCocycles, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_eqLocus,
        LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
        AlgHom.toLinearMap_apply, PowerSeries.coe_substAlgHom, coe_substAlgHom,
        Submodule.subtype_apply]
      generalize hδg : g.1.subst (X 0 : MvPowerSeries (Fin 2) k) + g.1.subst (X 1) -
        g.1.subst Γ.toFormalGroup.toPowerSeries = δg
      have key {τ : Type} (a : MvPowerSeries (Fin 2) k) (s : Fin 2 → MvPowerSeries τ k)
          (ha : a.constantCoeff = 0) (hs : HasSubst s) :
          (g.1.subst a).subst s = g.1.subst (a.subst s) :=
        subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero ha).const hs g.1
      have hδ {τ : Type} (a b : MvPowerSeries τ k) (h : HasSubst ![a, b]) : δg.subst ![a, b] =
          g.1.subst a + g.1.subst b - g.1.subst (Γ.toFormalGroup.toPowerSeries.subst ![a, b]) := by
        rw [← hδg, subst_sub h, subst_add h, key _ _ (constantCoeff_X 0) h,
          key _ _ (constantCoeff_X 1) h, key _ _ Γ.toFormalGroup.zero_constantCoeff h,
          subst_X h, subst_X h]
        rfl
      have hX (i : Fin 2) : PowerSeries.HasSubst (X i : MvPowerSeries (Fin 2) k) :=
        PowerSeries.HasSubst.X i
      have ha₁ := hδ (X (0 : Fin 2)) 0 HasSubst.X_zero
      rw [Γ.toFormalGroup.add_zero (hX 0), PowerSeries.subst_zero_of_constantCoeff_zero hg,
        _root_.add_zero, sub_self] at ha₁
      have ha₂ := hδ 0 (X (1 : Fin 2)) HasSubst.zero_X
      rw [Γ.toFormalGroup.zero_add (hX 1), PowerSeries.subst_zero_of_constantCoeff_zero hg,
        _root_.zero_add, sub_self] at ha₂
      have hb := hδ (X (1 : Fin 2)) (X 0) HasSubst.X_X
      rw [← FormalGroup.IsComm.comm, add_comm (g.1.subst (X 1)), hδg] at hb
      have hc : δg.subst ![Γ.toFormalGroup.toPowerSeries.subst ![X 0, X 1], X 2] +
          δg.subst ![X 0, X 1] =
          δg.subst ![X 0, Γ.toFormalGroup.toPowerSeries.subst ![X 1, X 2]] +
            (δg.subst ![X 1, X 2] : MvPowerSeries (Fin 3) k) := by
        rw [hδ _ _ (HasSubst.cons_subst_zero_left 0 1 2 Γ.toFormalGroup.zero_constantCoeff),
          hδ _ _ (HasSubst.cons_subst_zero_right 0 1 2 Γ.toFormalGroup.zero_constantCoeff),
          hδ (X (0 : Fin 3)) (X 1) HasSubst.X_X, hδ (X (1 : Fin 3)) (X 2) HasSubst.X_X,
          Γ.toFormalGroup.assoc]
        ring
      tauto

/-- The symmetric cocycle complex `0 → Z¹_sym(Γ) --δ--> Z²_sym(Γ) → 0` of `k`-modules, a
cochain complex concentrated in degrees `1` and `2`, with `δg(x, y) = g(x) + g(y) - g(x +_Γ y)`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §5.1, unnumbered.
Catalogue: ht-con-chain-complex-of-symmetric-cocycles. -/
def symmCocycleComplex (Γ : FGL k) : CochainComplex (ModuleCat.{u} k) ℕ :=
  CochainComplex.of
    (fun n ↦ match n with
      | 1 => ModuleCat.of k (symmOneCocycles k)
      | 2 => ModuleCat.of k (symmTwoCocycles Γ)
      | _ => ModuleCat.of k PUnit)
    (fun n ↦ match n with
      | 1 => ModuleCat.ofHom (symmCoboundary Γ)
      | _ => 0)
    (fun n ↦ match n with
      | 0 => Limits.zero_comp
      | 1 => Limits.comp_zero
      | _ + 2 => Limits.zero_comp)

variable (k) in
/-- The degree filtration `F_d Z¹_sym(Γ)`: the symmetric 1-cocycles `g` whose power series has
order at least `d` (the order of `g`, with `0` in every `F_d`).
See more: Rezk, Notes on the Hopkins–Miller theorem, §5.2, unnumbered.
Catalogue: ht-con-degree-filtration-of-the-symmetric-cocycle-complex. -/
def symmOneCocycleFiltration (d : ℕ) : Submodule k (symmOneCocycles k) where
  carrier := {g | (d : ℕ∞) ≤ g.1.order}
  zero_mem' := by simp
  add_mem' {g g'} hg hg' := (le_min hg hg').trans (PowerSeries.min_order_le_order_add _ _)
  smul_mem' c g hg := hg.trans PowerSeries.le_order_smul

/-- The degree filtration `F_d Z²_sym(Γ)`: the 2-cocycles whose lowest-degree term has total
degree at least `d` (the order of `G`, with `0` in every `F_d`).
See more: Rezk, Notes on the Hopkins–Miller theorem, §5.2, unnumbered.
Catalogue: ht-con-degree-filtration-of-the-symmetric-cocycle-complex. -/
def symmTwoCocycleFiltration (Γ : FGL k) (d : ℕ) : Submodule k (symmTwoCocycles Γ) where
  carrier := {G | (d : ℕ∞) ≤ G.1.order}
  zero_mem' := by simp
  add_mem' {G G'} hG hG' := (le_min hG hG').trans MvPowerSeries.min_order_le_add
  smul_mem' c G hG := hG.trans MvPowerSeries.le_order_smul

end FormalGroup

import Canon.Topology.Sheaves.LocalSystem
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.Topology.Sheaves.Sheafify

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace TopCat

variable {X : TopCat.{u}} {k : Type u} [Field k]

/-- A sheaf `F` of `k`-vector spaces on `X` underlies a local system if and only if it is locally
constant and all its stalks are finite-dimensional: the two clauses of the printed definition
and nothing more.
Catalogue: rt-def-local-system-2. -/
theorem LocalSystem.exists_sheaf_eq_iff (F : X.Sheaf (ModuleCat.{u} k)) :
    (∃ L : LocalSystem k X, L.sheaf = F) ↔
      F.IsLocallyConstant ∧ ∀ x : X, FiniteDimensional k (F.presheaf.stalk x) := by
  constructor
  · rintro ⟨L, rfl⟩
    exact ⟨L.isLocallyConstant, L.finiteDimensional_stalk⟩
  · rintro ⟨h, hfin⟩
    exact ⟨⟨⟨F, h⟩, hfin⟩, rfl⟩

/-- A local system is determined by its underlying sheaf: the structure carries no datum beyond
the sheaf, only the two properties of the printed definition.
Catalogue: rt-def-local-system-2. -/
theorem LocalSystem.sheaf_injective :
    Function.Injective (fun L : LocalSystem k X => L.sheaf) := by
  rintro ⟨⟨F, h⟩, hfin⟩ ⟨⟨G, h'⟩, hfin'⟩ e
  change F = G at e
  subst e
  rfl

/-- At the printed case: on the complex affine line `ℂ` with its classical (Euclidean) topology,
with coefficients in `ℂ`, there is a local system all of whose stalks are one-dimensional (the
constant sheaf with value `ℂ`).
Catalogue: rt-def-local-system-2. -/
theorem LocalSystem.exists_finrank_stalk_eq_one_complex :
    ∃ L : LocalSystem ℂ (TopCat.of ℂ),
      ∀ z : TopCat.of ℂ, Module.finrank ℂ (L.sheaf.presheaf.stalk z) = 1 := by
  let Y : TopCat.{0} := TopCat.of ℂ
  let V : ModuleCat.{0} ℂ := ModuleCat.of ℂ ℂ
  let P : Y.Presheaf (ModuleCat.{0} ℂ) := (Functor.const _).obj V
  let F : Y.Sheaf (ModuleCat.{0} ℂ) :=
    (constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} ℂ)).obj V
  have e : ∀ y : Y, F.presheaf.stalk y ≅ V := fun y => by
    haveI := IsFiltered.isConnected (OpenNhds y)ᵒᵖ
    have := Presheaf.stalkFunctor_map_unit_toSheafify_isIso y (ModuleCat.{0} ℂ) P
    exact (asIso ((Presheaf.stalkFunctor (ModuleCat.{0} ℂ) y).map
      (toSheafify (Opens.grothendieckTopology Y) P))).symm ≪≫
        colimit.isoColimitCocone ⟨constCocone _ V, isColimitConstCocone _ V⟩
  have hc : (Opens.sheafRestrict (⊤ : Opens Y) |>.obj F).IsConstant
      (Opens.grothendieckTopology (⊤ : Opens Y)) := by
    have H : Topology.IsOpenEmbedding (TopCat.Hom.hom
        (TopCat.ofHom (X := TopCat.of (⊤ : Opens Y)) ⟨_, continuous_subtype_val⟩)) :=
      (⊤ : Opens Y).isOpenEmbedding
    have := H.functor_isContinuous
    have : H.isOpenMap.functor.IsCocontinuous (Opens.grothendieckTopology (⊤ : Opens Y))
        (Opens.grothendieckTopology Y) := by
      rw [H.isOpenMap.adjunction.isCocontinuous_iff_coverPreserving]
      exact coverPreserving_opens_map (X := TopCat.of (⊤ : Opens Y)) (Y := Y)
        (TopCat.ofHom ⟨_, continuous_subtype_val⟩)
    exact Sheaf.isConstant_of_iso _
      ((H.isOpenMap.functor.pushforwardContinuousSheafificationCompatibility
        (ModuleCat.{0} ℂ) (Opens.grothendieckTopology (⊤ : Opens Y))
          (Opens.grothendieckTopology Y)).app ((Functor.const _).obj V)).symm
  refine ⟨⟨⟨F, fun _ => ⟨⊤, _root_.trivial, hc⟩⟩,
    fun y => Module.Finite.equiv (e y).toLinearEquiv.symm⟩, fun y => ?_⟩
  change Module.finrank ℂ (F.presheaf.stalk y) = 1
  rw [(e y).toLinearEquiv.finrank_eq]
  exact Module.finrank_self ℂ

end TopCat

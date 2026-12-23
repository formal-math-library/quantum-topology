/-
A mapping torus of a surface with a large group is neither exceptional interval bundle.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Manifold3.SphereSubmanifoldTorsion
import Canon.Lemmas.Surface.KleinGroup
import Canon.Lemmas.Topology.IBundleHomotopyEquiv
import Canon.Lemmas.Topology.MappingTorus.Presentation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Mapping tori that are no exceptional interval bundle

A presentation of a mapping torus is a covering map, so the fundamental group of the fibre
injects into that of the mapping torus.  If the first contains a free group of rank two, the
second is neither abelian, like that of the product of the torus and the interval, nor has it an
abelian subgroup of finite index, like that of an interval bundle over the Klein bottle.  This is
how the two exceptions of hyperbolisation are excluded for the mapping torus of a punctured
surface.

## Main results

* `MappingTorusB.IsPresentation.isEmpty_homeomorph_torusProduct`
* `MappingTorusB.IsPresentation.not_exists_isIBundle_kleinBottle`
-/

open Function Topology
open scoped unitInterval

/-- A free group of rank two has no abelian subgroup of finite index: no positive powers of the
two generators commute, as their images in `SL(2, ℤ)` do not. -/
theorem FreeGroup.not_injective_of_finiteIndex_isMulCommutative {G : Type*} [Group G]
    {A : Subgroup G} [A.FiniteIndex] [IsMulCommutative A] (φ : FreeGroup (Fin 2) →* G) :
    ¬ Injective φ := by
  intro hφ
  obtain ⟨m, hm, -, hmA⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero A.index_ne_zero_of_finite (φ (FreeGroup.of 0))
  obtain ⟨n, hn, -, hnA⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero A.index_ne_zero_of_finite (φ (FreeGroup.of 1))
  have hc : Commute (FreeGroup.of (0 : Fin 2) ^ m) (FreeGroup.of 1 ^ n) := by
    refine hφ ?_
    rw [_root_.map_mul, _root_.map_mul, map_pow, map_pow]
    exact congrArg Subtype.val (mul_comm' (⟨_, hmA⟩ : A) ⟨_, hnA⟩)
  let ρ : FreeGroup (Fin 2) →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    FreeGroup.lift ![ModularGroup.T, ModularGroup.S * ModularGroup.T * ModularGroup.S⁻¹]
  have hρ : Commute (ModularGroup.T ^ (m : ℤ))
      (ModularGroup.S * ModularGroup.T ^ (n : ℤ) * ModularGroup.S⁻¹) := by
    simpa [ρ, conj_pow] using hc.map ρ
  have h := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) ℤ => g.1 0 0) hρ.eq
  simp [ModularGroup.S_inv, ModularGroup.coe_T_zpow, -zpow_natCast] at h
  omega

namespace MappingTorusB.IsPresentation

variable {S : Type*} [TopologicalSpace S] {f : S ≃ₜ S} {M : Type*} [TopologicalSpace M]
  {q : S × ℝ → M}

/-- **The fibre of a mapping torus is `π₁`-injective.** -/
theorem exists_injective_fundamentalGroup (hq : IsPresentation f q) (x : S) :
    ∃ φ : FundamentalGroup S x →* FundamentalGroup M (q (x, 0)), Injective φ := by
  let e := (FundamentalGroup.fstMulEquiv x (0 : ℝ)).symm
  refine ⟨(FundamentalGroup.map ⟨q, hq.isCoveringMap.continuous⟩ (x, 0)).comp e.toMonoidHom, ?_⟩
  exact fun a b h => e.injective (hq.isCoveringMap.injective_path_homotopic_map _ _ h)

/-- **No product of the torus and the interval.**  A mapping torus whose fibre has a free group
of rank two in its fundamental group is not homeomorphic to `T² × [0, 1]`. -/
theorem isEmpty_homeomorph_torusProduct (hq : IsPresentation f q) {x : S}
    {φ : FreeGroup (Fin 2) →* FundamentalGroup S x} (hφ : Injective φ) :
    IsEmpty (M ≃ₜ (Circle × Circle) × I) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨ψ, hψ⟩ := hq.exists_injective_fundamentalGroup x
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, Set.left_mem_Icc.2 zero_le_one⟩
  let χ := (FundamentalGroup.fstMulEquiv (e (q (x, 0))).1 (e (q (x, 0))).2).trans
    (FundamentalGroup.torusEquiv (e (q (x, 0))).1.1 (e (q (x, 0))).1.2)
  let E := (MulEquiv.ofBijective _
    (FundamentalGroup.map_homeomorph_bijective e (q (x, 0)))).trans χ
  have : IsMulCommutative (⊤ : Subgroup (FundamentalGroup M (q (x, 0)))) :=
    ⟨⟨fun a b => Subtype.ext (E.injective
      ((map_mul E a.1 b.1).trans ((mul_comm _ _).trans (map_mul E b.1 a.1).symm)))⟩⟩
  exact FreeGroup.not_injective_of_finiteIndex_isMulCommutative (A := ⊤)
    (ψ.comp φ) (hψ.comp hφ)

/-- **No interval bundle over the Klein bottle.**  A compact mapping torus whose fibre has a
free group of rank two in its fundamental group is no interval bundle over the closed
non-orientable surface of genus two. -/
theorem not_exists_isIBundle_kleinBottle [T2Space M] [CompactSpace M] (hq : IsPresentation f q)
    {x : S} {φ : FreeGroup (Fin 2) →* FundamentalGroup S x} (hφ : Injective φ) :
    ¬ ∃ (F : Type) (_ : TopologicalSpace F) (p : M → F),
      Surface.IsNonorientableOfGenus F 2 ∧ IsIBundle p := by
  rintro ⟨F, _, p, hF, hp⟩
  obtain ⟨ψ, hψ⟩ := hq.exists_injective_fundamentalGroup x
  have : CompactSpace F := hp.compactSpace_base
  have : T2Space F := hp.t2Space_base
  obtain ⟨e, -⟩ := hp.exists_homotopyEquiv
  obtain ⟨-, A, _, _⟩ :=
    hF.fg_and_exists_finiteIndex_isMulCommutative (e (q (x, 0)))
  let E := FundamentalGroup.mulEquivOfHomotopyEquiv e (q (x, 0))
  exact FreeGroup.not_injective_of_finiteIndex_isMulCommutative (A := A)
    (E.toMonoidHom.comp (ψ.comp φ)) (E.injective.comp (hψ.comp hφ))

end MappingTorusB.IsPresentation

import Canon.Topology.Homotopy.HSpaces.Grouplike
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.GroupTheory.Perm.Basic

open unitInterval ContinuousMap

namespace HSpace.Sanity

/-- In a discrete space a homotopy is constant in time, so its two ends agree pointwise. Catalogue: ht-def-grouplike-h-space. -/
theorem homotopy_ends_eq_of_discrete {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology Y] {f₀ f₁ : C(X, Y)} (H : ContinuousMap.Homotopy f₀ f₁) (x : X) :
    f₀ x = f₁ x := by
  have h := PreconnectedSpace.constant (inferInstance : PreconnectedSpace I)
    (f := fun t : I => H (t, x)) (H.continuous.comp (continuous_id.prodMk continuous_const))
    (x := 0) (y := 1)
  simpa only [H.apply_zero, H.apply_one] using h

/-- The stage `t` of the contraction of `γ · γ⁻¹` to the constant loop: the loop that runs along
`γ` up to time `t` and back (the reparametrisation is Mathlib's
`Path.Homotopy.reflTransSymmAux`). Catalogue: ht-def-grouplike-h-space. -/
noncomputable def loopContract {X : Type*} [TopologicalSpace X] (x : X) (p : I × Path x x) :
    Path x x where
  toFun s := p.2 ⟨Path.Homotopy.reflTransSymmAux (p.1, s),
    Path.Homotopy.reflTransSymmAux_mem_I _⟩
  continuous_toFun := by fun_prop
  source' := by
    convert p.2.source using 2
    ext; simp [Path.Homotopy.reflTransSymmAux]
  target' := by
    convert p.2.source using 2
    ext; norm_num [Path.Homotopy.reflTransSymmAux]

/-- The loop contraction is jointly continuous in the time and the loop.
Catalogue: ht-def-grouplike-h-space. -/
theorem continuous_loopContract {X : Type*} [TopologicalSpace X] (x : X) :
    Continuous (loopContract x) :=
  Path.continuous_uncurry_iff.mp <|
    (continuous_snd.comp continuous_fst).eval <|
      (Path.Homotopy.continuous_reflTransSymmAux.comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).subtype_mk _

/-- The based homotopy from the constant map at the constant loop to `γ ↦ γ · γ⁻¹` on `Path x x`. Catalogue: ht-def-grouplike-h-space. -/
noncomputable def loopContraction {X : Type*} [TopologicalSpace X] (x : X) :
    HomotopyRel (ContinuousMap.const (Path x x) (HSpace.e : Path x x))
      (HSpace.hmul.comp ((ContinuousMap.id (Path x x)).prodMk
        ⟨Path.symm, Path.continuous_symm⟩)) {HSpace.e} where
  toFun := loopContract x
  continuous_toFun := continuous_loopContract x
  map_zero_left γ := by ext s; exact (Path.Homotopy.reflTransSymm γ).apply_zero s
  map_one_left γ := by ext s; exact (Path.Homotopy.reflTransSymm γ).apply_one s
  prop' := by rintro t _ rfl; ext s; rfl

/-- The symmetric group `S₃` with the discrete topology. -/
def DiscreteS3 : Type := Equiv.Perm (Fin 3)

/-- The group structure of `S₃` (helper instance). -/
instance : Group DiscreteS3 := inferInstanceAs (Group (Equiv.Perm (Fin 3)))

/-- The discrete topology on `S₃` (helper instance). -/
instance : TopologicalSpace DiscreteS3 := ⊥

/-- `S₃` is discrete (helper instance). -/
instance : DiscreteTopology DiscreteS3 := ⟨rfl⟩

/-- Test (May): the loop space `ΩY = Path x x`, with concatenation of loops as product, is
grouplike, with `χ` the reversal of loops. Catches a strict inverse (`x ⋀ χ x = e` on the nose,
false for loops) and a free homotopy that moves the basepoint loop.
Catalogue: ht-def-grouplike-h-space. -/
theorem isGrouplike_path {X : Type*} [TopologicalSpace X] (x : X) :
    HSpace.IsGrouplike (Path x x) :=
  ⟨⟨Path.symm, Path.continuous_symm⟩, Path.refl_symm, ⟨(loopContraction x).symm⟩⟩

/-- Agreement: a topological group, with its Mathlib H-space structure, is grouplike, with `χ`
the group inverse. Catches a condition that the constant map be homotopic to the identity
(contractibility) in place of `x ⋀ χ x ≃ *`, which fails for discrete groups.
Catalogue: ht-def-grouplike-h-space. -/
theorem isGrouplike_of_isTopologicalGroup (G : Type*) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] : HSpace.IsGrouplike G := by
  refine ⟨⟨fun g => g⁻¹, continuous_inv⟩, inv_one, ?_⟩
  have h : (HSpace.hmul.comp ((ContinuousMap.id G).prodMk ⟨fun g => g⁻¹, continuous_inv⟩) :
      C(G, G)) = ContinuousMap.const G HSpace.e := by
    ext g; exact mul_inv_cancel g
  rw [h]
  exact ContinuousMap.HomotopicRel.refl _

/-- Non-instance: the discrete additive monoid `ℕ`, an H-space with product `+` and unit `0`, is
not grouplike (`1 + χ 1 = 0` has no solution). Catches the vacuous condition `x ⋀ χ x ≃ x`
(satisfied by `χ = const e`) and any condition that does not force inverses.
Catalogue: ht-def-grouplike-h-space. -/
theorem not_isGrouplike_nat :
    ¬ @HSpace.IsGrouplike ℕ _ (IsTopologicalAddGroup.toHSpace ℕ) := by
  let := IsTopologicalAddGroup.toHSpace ℕ
  rintro ⟨χ, -, ⟨H⟩⟩
  have h := homotopy_ends_eq_of_discrete H.toHomotopy 1
  change 1 + χ 1 = 0 at h
  omega

/-- Agreement: a commutative topological group, with its Mathlib H-space structure, is homotopy
commutative. Catches a condition comparing `x ⋀ y` with something other than `y ⋀ x` (e.g. with
the constant map, or with a projection). Catalogue: ht-def-homotopy-commutative-h-space. -/
theorem isHomotopyCommutative_of_commGroup (G : Type*) [TopologicalSpace G] [CommGroup G]
    [IsTopologicalGroup G] : HSpace.IsHomotopyCommutative G := by
  have h : (HSpace.hmul.comp ContinuousMap.prodSwap : C(G × G, G)) = HSpace.hmul := by
    ext p; exact mul_comm p.2 p.1
  unfold HSpace.IsHomotopyCommutative
  rw [h]
  exact ContinuousMap.HomotopicRel.refl _

/-- Non-instance: the discrete symmetric group `S₃` is an H-space that is not homotopy
commutative, since `(0 1)(1 2) ≠ (1 2)(0 1)`. Catches a condition that does not involve the
twist (e.g. `φ ≃ φ`), which every H-space satisfies.
Catalogue: ht-def-homotopy-commutative-h-space. -/
theorem not_isHomotopyCommutative_discreteS3 : ¬ HSpace.IsHomotopyCommutative DiscreteS3 := by
  rintro ⟨H⟩
  have h := homotopy_ends_eq_of_discrete H.toHomotopy
    ((Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)),
      (Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)))
  change (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) =
    Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 at h
  have h0 := DFunLike.congr_fun h 0
  revert h0
  decide

end HSpace.Sanity

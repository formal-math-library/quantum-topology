/-
Tests for the Weyl group of a realization of a generalized Cartan matrix.
-/
import Canon.QuantumGroup.RealizationWeylGroup
import Canon.Lemmas.QuantumGroup.RealizationWeylGroup
import Canon.Lemmas.QuantumGroup.RealizationStandard

/-!
# Tests for `QuantumGroup.Realization.weylGroup`

* The simple reflections: each is a linear involution of the dual `h*` and an element of the
  Weyl group; `s_i α_j = α_j - a i j α_i`, so `s_i α_i = -α_i`; `s_i` fixes the linear forms that
  vanish on `α_i^∨`.  Every element of the Weyl group is a product of simple reflections.
* Relations: `s_i s_j = s_j s_i` when `a i j = 0`, `s_i s_j s_i = s_j s_i s_j` when
  `a i j = a j i = -1`, `(s_i s_j)² = (s_j s_i)²` when `a i j a j i = 2`; when
  `a i j = a j i = -2` the Weyl group is infinite.
* Examples on the standard realizations: in type `A₁` the Weyl group is `{1, -1}`, with two
  different elements, and the multiplication by `2` is not in it; in type `B₂` the product
  `s_0 s_1` has the square `-1`, which is in the Weyl group; for the affine matrix `A₁⁽¹⁾` the
  Weyl group is infinite.  With no index the Weyl group is trivial.
* The Weyl group of the weight lattice, `CartanDatum.weylGroup`: the elements of the two groups
  correspond, an element of the Weyl group of a realization acting on the coordinates
  `γ (α_j^∨)` of a linear form with integer coordinates as the corresponding element acts on
  the weight lattice.
* The Weyl group of a realization of an integer matrix over a field,
  `Matrix.Realization.weylGroup`: it is the same group, for the same simple roots and coroots.
-/

namespace QuantumGroup

namespace RealizationWeylGroup

open Module

section General

variable {I : Type*} [Fintype I] {C : CartanDatum I} {h : Type*} [AddCommGroup h] [Module ℂ h]
  (Rz : Realization C h)

/-- Each simple reflection is given by an element of the Weyl group. -/
theorem simpleReflection_mem_weylGroup (i : I) :
    ∃ s ∈ Rz.weylGroup, ∀ γ, s γ = Rz.simpleReflection i γ :=
  ⟨Rz.simpleReflectionEquiv i, Rz.simpleReflectionEquiv_mem_weylGroup i, fun _ => rfl⟩

/-- A simple reflection is an involution. -/
theorem simpleReflection_involutive (i : I) (γ : Dual ℂ h) :
    Rz.simpleReflection i (Rz.simpleReflection i γ) = γ :=
  Rz.simpleReflection_simpleReflection i γ

/-- A simple reflection is linear. -/
theorem simpleReflection_linear (i : I) (c : ℂ) (γ δ : Dual ℂ h) :
    Rz.simpleReflection i (c • γ + δ) =
      c • Rz.simpleReflection i γ + Rz.simpleReflection i δ := by
  rw [Rz.simpleReflection_add, Rz.simpleReflection_smul]

/-- The image of a simple root under a simple reflection is `s_i α_j = α_j - a i j α_i`. -/
theorem simpleReflection_root (i j : I) :
    Rz.simpleReflection i (Rz.root j) = Rz.root j - (C.cartan i j : ℂ) • Rz.root i :=
  Realization.simpleReflection_root Rz i j

/-- A simple reflection sends its simple root to the opposite. -/
theorem simpleReflection_root_self (i : I) : Rz.simpleReflection i (Rz.root i) = -Rz.root i :=
  Realization.simpleReflection_root_self Rz i

/-- A simple reflection fixes the linear forms that vanish on its simple coroot. -/
theorem simpleReflection_of_apply_coroot_eq_zero (i : I) {γ : Dual ℂ h}
    (hγ : γ (Rz.coroot i) = 0) : Rz.simpleReflection i γ = γ :=
  Realization.simpleReflection_of_apply_coroot_eq_zero Rz i hγ

/-- Every element of the Weyl group is a product of simple reflections. -/
theorem exists_list_of_mem_weylGroup {w : Dual ℂ h ≃ₗ[ℂ] Dual ℂ h} (hw : w ∈ Rz.weylGroup) :
    ∃ l : List I, ∀ γ, w γ = l.foldr (fun i δ => Rz.simpleReflection i δ) γ := by
  refine Rz.weylGroup_induction
    (P := fun w => ∃ l : List I, ∀ γ, w γ = l.foldr (fun i δ => Rz.simpleReflection i δ) γ)
    ⟨[], fun _ => rfl⟩ ?_ hw
  rintro i w ⟨l, hl⟩
  refine ⟨i :: l, fun γ => ?_⟩
  rw [List.foldr_cons, ← hl]
  rfl

/-- Two simple reflections commute when `a i j = 0`. -/
theorem simpleReflection_comm {i j : I} (hij : C.cartan i j = 0) (γ : Dual ℂ h) :
    Rz.simpleReflection i (Rz.simpleReflection j γ) =
      Rz.simpleReflection j (Rz.simpleReflection i γ) :=
  Realization.simpleReflection_comm Rz hij γ

/-- The braid relation `s_i s_j s_i = s_j s_i s_j` when `a i j = a j i = -1`. -/
theorem simpleReflection_braid {i j : I} (hij : C.cartan i j = -1) (hji : C.cartan j i = -1)
    (γ : Dual ℂ h) :
    Rz.simpleReflection i (Rz.simpleReflection j (Rz.simpleReflection i γ)) =
      Rz.simpleReflection j (Rz.simpleReflection i (Rz.simpleReflection j γ)) :=
  Realization.simpleReflection_braid Rz hij hji γ

/-- The relation `(s_i s_j)² = (s_j s_i)²` when `a i j a j i = 2`. -/
theorem simpleReflection_braid_four {i j : I} (hij : C.cartan i j * C.cartan j i = 2)
    (γ : Dual ℂ h) :
    Rz.simpleReflection i (Rz.simpleReflection j (Rz.simpleReflection i
        (Rz.simpleReflection j γ))) =
      Rz.simpleReflection j (Rz.simpleReflection i (Rz.simpleReflection j
        (Rz.simpleReflection i γ))) :=
  Realization.simpleReflection_braid_four Rz hij γ

/-- When `a i j = a j i = -2` for two indices, the Weyl group is infinite. -/
theorem infinite_weylGroup {i j : I} (hij : C.cartan i j = -2) (hji : C.cartan j i = -2) :
    (Rz.weylGroup : Set (Dual ℂ h ≃ₗ[ℂ] Dual ℂ h)).Infinite :=
  Realization.infinite_weylGroup Rz hij hji

/-- The Weyl group is trivial when there is no index. -/
theorem weylGroup_eq_bot_of_isEmpty [IsEmpty I] : Rz.weylGroup = ⊥ :=
  Realization.weylGroup_eq_bot_of_isEmpty Rz

/-- **The Weyl group of the weight lattice.**  Every element `w` of the Weyl group of a
realization acts on the linear forms with integer values on the simple coroots as an element
`w'` of the Weyl group `CartanDatum.weylGroup` of the weight lattice acts on their coordinates:
if `γ (α_j^∨) = x j` for all `j`, then `(w γ) (α_j^∨) = (w' x) j`. -/
theorem exists_mem_weylGroup_cartanDatum {w : Dual ℂ h ≃ₗ[ℂ] Dual ℂ h}
    (hw : w ∈ Rz.weylGroup) :
    ∃ w' ∈ C.weylGroup, ∀ (γ : Dual ℂ h) (x : I → ℤ), (∀ j, γ (Rz.coroot j) = x j) →
      ∀ j, w γ (Rz.coroot j) = (w' x j : ℤ) :=
  Realization.exists_mem_weylGroup_cartanDatum Rz hw

/-- Every element `w'` of the Weyl group `CartanDatum.weylGroup` of the weight lattice comes in
this way from an element `w` of the Weyl group of the realization. -/
theorem exists_mem_weylGroup_realization {w' : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw' : w' ∈ C.weylGroup) :
    ∃ w ∈ Rz.weylGroup, ∀ (γ : Dual ℂ h) (x : I → ℤ), (∀ j, γ (Rz.coroot j) = x j) →
      ∀ j, w γ (Rz.coroot j) = (w' x j : ℤ) :=
  Realization.exists_mem_weylGroup_realization Rz hw'

/-- **The Weyl group of a realization over a field.**  Read the simple roots and simple coroots
as a realization of the integer matrix `A` over the field `ℂ`: the Weyl group
`Matrix.Realization.weylGroup` of that realization is the Weyl group defined here. -/
theorem weylGroup_eq_matrix_weylGroup (hA : C.cartan.IsGeneralizedCartan)
    (R : C.cartan.Realization ℂ h) (hroot : R.simpleRoot = Rz.root)
    (hcoroot : R.simpleCoroot = Rz.coroot) : Rz.weylGroup = R.weylGroup hA :=
  Realization.weylGroup_eq_matrix_weylGroup Rz hA R hroot hcoroot

/-- The Cartan matrix of a Cartan datum is a generalized Cartan matrix, and every realization
gives a realization of this integer matrix over `ℂ` with the same simple roots, simple coroots
and Weyl group. -/
theorem exists_matrix_realization :
    ∃ (hA : C.cartan.IsGeneralizedCartan) (R : C.cartan.Realization ℂ h),
      R.simpleRoot = Rz.root ∧ R.simpleCoroot = Rz.coroot ∧ Rz.weylGroup = R.weylGroup hA :=
  Realization.exists_matrix_realization Rz

end General

section Examples

/-- The Weyl group of type `A₁`, on the standard realization, has the two elements `1` and
`-1`. -/
theorem mem_weylGroup_typeA_one (s : Dual ℂ (Fin 1 → ℂ) ≃ₗ[ℂ] Dual ℂ (Fin 1 → ℂ)) :
    s ∈ (Realization.ofDetNeZero (CartanDatum.typeA 1)
        Realization.det_typeA_one_ne_zero).weylGroup ↔
      s = 1 ∨ s = LinearEquiv.neg ℂ :=
  Realization.mem_weylGroup_typeA_one s

/-- The two elements of the Weyl group of type `A₁` are different. -/
theorem neg_ne_one_typeA_one :
    (LinearEquiv.neg ℂ : Dual ℂ (Fin 1 → ℂ) ≃ₗ[ℂ] Dual ℂ (Fin 1 → ℂ)) ≠ 1 :=
  Realization.neg_ne_one_typeA_one

/-- The multiplication by `2`, an invertible linear transformation of the dual, is not in the
Weyl group of type `A₁`. -/
theorem smul_two_notMem_weylGroup_typeA_one :
    LinearEquiv.smulOfNeZero ℂ (Dual ℂ (Fin 1 → ℂ)) (2 : ℂ) two_ne_zero ∉
      (Realization.ofDetNeZero (CartanDatum.typeA 1)
        Realization.det_typeA_one_ne_zero).weylGroup :=
  Realization.smul_two_notMem_weylGroup_typeA_one

/-- In type `B₂`, on the standard realization, the square of `s_0 s_1` is `-1`: the product
`s_0 s_1` has order four. -/
theorem simpleReflection_typeB2 (γ : Dual ℂ (Fin 2 → ℂ)) :
    (Realization.ofDetNeZero CartanDatum.typeB2 Realization.det_typeB2_ne_zero).simpleReflection 0
      ((Realization.ofDetNeZero CartanDatum.typeB2
          Realization.det_typeB2_ne_zero).simpleReflection 1
        ((Realization.ofDetNeZero CartanDatum.typeB2
            Realization.det_typeB2_ne_zero).simpleReflection 0
          ((Realization.ofDetNeZero CartanDatum.typeB2
            Realization.det_typeB2_ne_zero).simpleReflection 1 γ))) = -γ :=
  Realization.simpleReflection_typeB2 γ

/-- In type `B₂` the automorphism `-1` of the dual is in the Weyl group. -/
theorem neg_mem_weylGroup_typeB2 :
    LinearEquiv.neg ℂ ∈
      (Realization.ofDetNeZero CartanDatum.typeB2 Realization.det_typeB2_ne_zero).weylGroup :=
  Realization.neg_mem_weylGroup_typeB2

/-- The Weyl group of the affine Cartan matrix `A₁⁽¹⁾` is infinite. -/
theorem infinite_weylGroup_affineSpace :
    (Realization.affineSpace.weylGroup :
      Set (Dual ℂ (Fin 3 → ℂ) ≃ₗ[ℂ] Dual ℂ (Fin 3 → ℂ))).Infinite :=
  Realization.infinite_weylGroup_affineSpace

end Examples

end RealizationWeylGroup

end QuantumGroup

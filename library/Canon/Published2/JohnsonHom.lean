import Canon.Lemmas.Links2.GroupTheory.CommutatorClass
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# The first Johnson homomorphism of a free group

Let `F` be a free group and `H` its abelianization.  An automorphism `φ` of `F` that acts trivially
on `H` moves each `x` by an element `φ(x) x⁻¹` of the commutator subgroup, whose class in
`[F, F] / [F, [F, F]] ≅ Λ²H` depends on the class of `x` in `H` only.

## Main definitions

* `Published2.JohnsonHom.IA G`: the automorphisms of `G` that act trivially on the abelianization.
* `Published2.JohnsonHom.commutatorClass α`: the classes in `Λ²H` of the elements of `[F, F]`.
* `Published2.JohnsonHom.johnsonHom α`: the first Johnson homomorphism.
* `Published2.JohnsonHom.johnsonImage K`: its values on a group of automorphisms.
* `Published2.JohnsonHom.cubeToHom Q`: the map from `Λ³H` to `Hom(H, Λ²H)` for a bilinear form `Q`.
-/

open scoped commutatorElement

noncomputable section

namespace Published2.JohnsonHom

/-- The group of the **IA-automorphisms** of the group `G`: the automorphisms that act trivially on
its abelianization.

See more: Satoh, A survey of the Johnson homomorphisms of the automorphism groups of free groups and
related topics, arXiv:1204.0876, Section 3.2, after Definition 3.4 (after Andreadakis, 1965) -/
def IA (G : Type*) [Group G] : Subgroup (MulAut G) where
  carrier := {φ | ∀ x, Abelianization.of (φ x) = Abelianization.of x}
  mul_mem' hφ hψ x := (hφ _).trans (hψ x)
  one_mem' _ := rfl
  inv_mem' {φ} hφ x := by
    rw [← hφ, MulAut.apply_inv_self]

theorem IA.mul_inv_mem {G : Type*} [Group G] (φ : IA G) (x : G) :
    (φ : MulAut G) x * x⁻¹ ∈ commutator G := by
  rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, φ.2, map_inv, mul_inv_cancel]

section FreeGroup

variable (α : Type*)

/-- The class in `Λ²H` of an element of the commutator subgroup of a free group with abelianization
`H`: the homomorphism that sends each commutator `⁅y, z⁆` to `[y] ∧ [z]`. -/
def commutatorClass : commutator (FreeGroup α) →*
    Multiplicative (⋀[ℤ]^2 (Additive (Abelianization (FreeGroup α)))) :=
  (exists_commutatorClass α).choose

variable {α}

theorem commutatorClass_commutator (y z : FreeGroup α) :
    commutatorClass α ⟨⁅y, z⁆, Subgroup.commutator_mem_commutator trivial trivial⟩ =
      .ofAdd (exteriorPower.ιMulti ℤ 2
        ![.ofMul (Abelianization.of y), .ofMul (Abelianization.of z)]) :=
  (exists_commutatorClass α).choose_spec y z

/-- The map `[x] ↦ [φ(x) x⁻¹]` from `H` to `Λ²H` for an automorphism `φ` acting trivially on `H`. -/
def displacement (φ : IA (FreeGroup α)) :
    Additive (Abelianization (FreeGroup α)) →ₗ[ℤ] ⋀[ℤ]^2 (Additive (Abelianization (FreeGroup α))) :=
  (MonoidHom.toAdditiveLeft <| Abelianization.lift <| MonoidHom.mk'
    (fun x => commutatorClass α ⟨(φ : MulAut (FreeGroup α)) x * x⁻¹, IA.mul_inv_mem φ x⟩)
    fun x y => by
      rw [← map_conj_eq commutatorClass_commutator ⟨_, IA.mul_inv_mem φ y⟩ x, ← map_mul]
      exact congrArg _ (Subtype.ext (by simp [mul_assoc]))).toIntLinearMap

theorem displacement_of (φ : IA (FreeGroup α)) (x : FreeGroup α) :
    displacement φ (.ofMul (Abelianization.of x)) =
      (commutatorClass α ⟨(φ : MulAut (FreeGroup α)) x * x⁻¹, IA.mul_inv_mem φ x⟩).toAdd :=
  rfl

variable (α) in
/-- The **first Johnson homomorphism** of the free group `F` on `α`: an automorphism `φ` of `F` that
acts trivially on the abelianization `H` goes to the map `H → Λ²H` that sends the class of `x` to
the class of `φ(x) x⁻¹`.

Original citation: Johnson, An abelian quotient of the mapping class group I_g.
See more: Satoh, A survey of the Johnson homomorphisms of the automorphism groups of free groups and
related topics, arXiv:1204.0876 (after Johnson, 1980)
Convention: `[F, F] / [F, [F, F]] ≅ Λ²H` by `⁅y, z⁆ ↦ [y] ∧ [z]`, where `⁅y, z⁆ = y z y⁻¹ z⁻¹`. -/
def johnsonHom : IA (FreeGroup α) →* Multiplicative
    (Additive (Abelianization (FreeGroup α)) →ₗ[ℤ] ⋀[ℤ]^2 (Additive (Abelianization (FreeGroup α)))) :=
  MonoidHom.mk' (fun φ => .ofAdd (displacement φ)) fun φ ψ => by
    refine congrArg Multiplicative.ofAdd (LinearMap.ext fun a => ?_)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    change displacement (φ * ψ) (.ofMul (Abelianization.of x)) =
      displacement φ (.ofMul (Abelianization.of x)) + displacement ψ (.ofMul (Abelianization.of x))
    rw [← ψ.2 x, displacement_of φ, ψ.2 x, displacement_of, displacement_of, ← toAdd_mul, ← map_mul]
    exact congrArg (fun c => (commutatorClass α c).toAdd) (Subtype.ext (by simp))

/-- The **Johnson image** of a group `K` of automorphisms of a free group: the group of the values
of the first Johnson homomorphism at the elements of `K` that act trivially on the abelianization.

See more: T. Satoh, A survey of the Johnson homomorphisms of the automorphism groups of free groups -/
def johnsonImage (K : Subgroup (MulAut (FreeGroup α))) : AddSubgroup
    (Additive (Abelianization (FreeGroup α)) →ₗ[ℤ] ⋀[ℤ]^2 (Additive (Abelianization (FreeGroup α)))) :=
  Subgroup.toAddSubgroup' ((K.subgroupOf (IA _)).map (johnsonHom α))

end FreeGroup

/-- The linear map from `Λ³M` to `Hom(M, Λ²M)` given by a bilinear form `Q` on `M`: the element
`u ∧ v ∧ w` goes to the map `y ↦ Q(u, y) v ∧ w + Q(v, y) w ∧ u + Q(w, y) u ∧ v`.

Original citation: Johnson, An abelian quotient of the mapping class group I_g.
See more: Habiro, Massuyeau, From mapping class groups to monoids of homology cobordisms: a survey,
arXiv:1003.2512, Definition 3.6; (3.3) (after Johnson, 1980); Morita, Structure of the mapping class
groups of surfaces: a survey and a prospect, arXiv:math/9911258
Convention: a vector `u` stands for the linear form `Q(u, ·)`. -/
def cubeToHom {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (Q : LinearMap.BilinForm R M) :
    ⋀[R]^3 M →ₗ[R] M →ₗ[R] ⋀[R]^2 M :=
  exteriorPower.alternatingMapLinearEquiv
    { toFun v := (Q (v 0)).smulRight (exteriorPower.ιMulti R 2 ![v 1, v 2]) +
        (Q (v 1)).smulRight (exteriorPower.ιMulti R 2 ![v 2, v 0]) +
        (Q (v 2)).smulRight (exteriorPower.ιMulti R 2 ![v 0, v 1])
      map_update_add' := by
        intro h v i x y
        obtain rfl : h = instDecidableEqFin 3 := Subsingleton.elim _ _
        ext z
        fin_cases i <;> simp [mul_add, add_mul, add_smul] <;> abel
      map_update_smul' := by
        intro h v i c x
        obtain rfl : h = instDecidableEqFin 3 := Subsingleton.elim _ _
        ext z
        fin_cases i <;> simp [smul_smul, mul_comm c]
      map_eq_zero_of_eq' v i j h hij := by
        ext z
        fin_cases i <;> fin_cases j <;> simp at h hij <;>
          simp [h, ← smul_add, ExteriorAlgebra.ι_add_mul_swap] }

end Published2.JohnsonHom

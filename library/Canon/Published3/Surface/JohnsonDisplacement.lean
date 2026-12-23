/-
Commutators and the exterior powers of the abelianisation of a group.
-/
import Canon.Lemmas.GroupTheory.LieClassUnique
import Canon.Lemmas.GroupTheory.LowerCentralCommutator
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# The displacement of a trivector

Let `π` be a group with abelianisation `H` and lower central series `Γ₂ = [π, π]`, `Γ₃ = [π, Γ₂]`.
The class of a commutator in `Γ₂ / Γ₃` depends on the classes of its entries in `H` only, and this
gives a homomorphism `Λ²H → Γ₂ / Γ₃`.  With a bilinear form on `H`, the intersection form of a
surface, an element of `Λ³H` becomes a homomorphism from `H` to `Γ₂ / Γ₃`.  The Johnson homomorphism
describes in this way how a mapping class displaces the elements of `π`.

## Main definitions

* `Published3.commutatorWedge G`: the homomorphism `Λ²H → Γ₂ / Γ₃`.
* `Published3.johnsonDisplacement Q`: the homomorphism `Λ³H → Hom(H, Γ₂ / Γ₃)`.
-/

open scoped IsMulCommutative commutatorElement

noncomputable section

namespace Published3

section Alternating

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (Q : LinearMap.BilinForm R M) (B : M →ₗ[R] M →ₗ[R] N) (hB : B.IsAlt)

/-- An alternating bilinear map as a map of families of two vectors. -/
def pairingAlternating : M [⋀^Fin 2]→ₗ[R] N where
  toFun v := B (v 0) (v 1)
  map_update_add' {inst} v i x y := by
    obtain rfl : inst = instDecidableEqFin 2 := Subsingleton.elim _ _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp [Function.update_of_ne]
  map_update_smul' {inst} v i r x := by
    obtain rfl : inst = instDecidableEqFin 2 := Subsingleton.elim _ _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp [Function.update_of_ne]
  map_eq_zero_of_eq' v i j h hij := by
    fin_cases i <;> fin_cases j <;> simp_all [hB.self_eq_zero]

/-- The alternating map `(a, b, c) ↦ Q(a, ·) B(b, c) + Q(b, ·) B(c, a) + Q(c, ·) B(a, b)`. -/
def contractionAlternating : M [⋀^Fin 3]→ₗ[R] (M →ₗ[R] N) where
  toFun v := (Q (v 0)).smulRight (B (v 1) (v 2)) + (Q (v 1)).smulRight (B (v 2) (v 0)) +
    (Q (v 2)).smulRight (B (v 0) (v 1))
  map_update_add' {inst} v i x y := by
    obtain rfl : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals (ext a; simp [Function.update_of_ne]; module)
  map_update_smul' {inst} v i r x := by
    obtain rfl : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals (ext a; simp [Function.update_of_ne]; module)
  map_eq_zero_of_eq' v i j h hij := by
    have h1 : v 0 = v 1 ∨ v 1 = v 2 ∨ v 2 = v 0 := by
      fin_cases i <;> fin_cases j <;> simp_all
    ext a
    rcases h1 with h | h | h <;>
      simp [h, hB.self_eq_zero, ← hB.neg (v 0) (v 1), ← hB.neg (v 1) (v 2), ← hB.neg (v 2) (v 0)]

end Alternating

variable (G : Type*) [Group G]

/-- The quotients of the lower central series are abelian. -/
instance isMulCommutative_lowerCentralPiece (k : ℕ) :
    IsMulCommutative (Group.lowerCentralPiece G k) :=
  ⟨⟨fun a b => Subtype.ext
    (Subgroup.mem_center_iff.1 (Group.lowerCentralPiece_le_center k b.2) a.1)⟩⟩

variable {G} in
/-- The class of the commutator `⁅x, y⁆` in `Γ₂ / Γ₃`. -/
def commutatorClass (x y : G) : Group.lowerCentralPiece G 1 :=
  ⟨QuotientGroup.mk ⁅x, y⁆, ⁅x, y⁆,
    Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y), rfl⟩

/-- The class of a commutator as a map of the abelianisation, multiplicative in both entries. -/
def commutatorHom : Abelianization G →* Abelianization G →* Group.lowerCentralPiece G 1 :=
  Abelianization.lift (MonoidHom.mk'
    (fun x => Abelianization.lift (MonoidHom.mk' (commutatorClass x) fun y z => Subtype.ext
      (Group.LowerCentralGraded.mk_commutator_mul_right (i := 0) (j := 0) (Subgroup.mem_top x)
        (Subgroup.mem_top y) (Subgroup.mem_top z))))
    fun x y => Abelianization.hom_ext _ _ (MonoidHom.ext fun z => Subtype.ext
      (Group.LowerCentralGraded.mk_commutator_mul_left (i := 0) (j := 0) (Subgroup.mem_top x)
        (Subgroup.mem_top y) (Subgroup.mem_top z))))

/-- The class of a commutator as a bilinear map of the abelianisation. -/
def commutatorPairing : Additive (Abelianization G) →ₗ[ℤ] Additive (Abelianization G) →ₗ[ℤ]
    Additive (Group.lowerCentralPiece G 1) :=
  (AddMonoidHom.mk' (fun a => (MonoidHom.toAdditive (commutatorHom G a.toMul)).toIntLinearMap)
    fun a b => LinearMap.ext fun c =>
      congrArg Additive.ofMul (by rw [toMul_add, map_mul]; rfl)).toIntLinearMap

/-- The class of `⁅x, x⁆` is trivial. -/
theorem isAlt_commutatorPairing : (commutatorPairing G).IsAlt := fun a => by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  exact congrArg Additive.ofMul (Subtype.ext (congrArg QuotientGroup.mk (commutatorElement_self x)))

/-- The homomorphism `Λ²H → Γ₂ / Γ₃` that takes `[x] ∧ [y]` to the class of the commutator of `x`
and `y`, for any group `G`.  Here `H` is the abelianisation of `G`, `Γ₂ = [G, G]` and
`Γ₃ = [G, Γ₂]`.  It is the bracket of two elements of degree one in the Lie ring of the lower
central series.  For a free group, such as the fundamental group of a surface with boundary, it is
an isomorphism.

Original citation: Magnus, Karrass, Solitar, Combinatorial Group Theory.
See more: standard notion (Satoh, A survey of the Johnson homomorphisms, arXiv:1204.0876, Section 3.1; Darné,
Milnor invariants of braids and welded braids up to homotopy)
See more: putman-johnson-homomorphism-its p.18
Convention: the inverse of the source's map from `Γ₂ / Γ₃` to `Λ²H`, which exists for free groups, while this one exists for every group; the commutator is `⁅x, y⁆ = x y x⁻¹ y⁻¹`. -/
def commutatorWedge : ⋀[ℤ]^2 (Additive (Abelianization G)) →ₗ[ℤ]
    Additive (Group.lowerCentralPiece G 1) :=
  exteriorPower.alternatingMapLinearEquiv
    (pairingAlternating (commutatorPairing G) (isAlt_commutatorPairing G))

variable {G} in
/-- The homomorphism `Λ³H → Hom(H, Γ₂ / Γ₃)` given by a bilinear form `Q` on the abelianisation `H`
of the group `G`: with `[a, b]` the class of a commutator, it takes `a ∧ b ∧ c` to the homomorphism
`h ↦ Q(a, h) [b, c] + Q(b, h) [c, a] + Q(c, h) [a, b]`.  For the intersection form of a surface with
one boundary circle, the Johnson homomorphism of a mapping class `f` is the element of `Λ³H` that
is taken to `[x] ↦ f(x) x⁻¹`.

Original citation: Johnson, An abelian quotient of the mapping class group I_g.
See more: Habiro, Massuyeau, From mapping class groups to monoids of homology cobordisms: a survey,
arXiv:1003.2512, §3.2, (3.3) (after Johnson, 1980); Massuyeau, Lectures on mapping class groups,
braid groups and formality; Morita, Structure of the mapping class groups of surfaces: a survey and
a prospect, arXiv:math/9911258
Convention: a class `a` stands for the homomorphism `Q(a, ·)`; the commutator is `⁅x, y⁆ = x y x⁻¹ y⁻¹`; any group and any bilinear form. -/
def johnsonDisplacement (Q : LinearMap.BilinForm ℤ (Additive (Abelianization G))) :
    ⋀[ℤ]^3 (Additive (Abelianization G)) →ₗ[ℤ]
      Additive (Abelianization G) →ₗ[ℤ] Additive (Group.lowerCentralPiece G 1) :=
  exteriorPower.alternatingMapLinearEquiv
    (contractionAlternating Q (commutatorPairing G) (isAlt_commutatorPairing G))

end Published3

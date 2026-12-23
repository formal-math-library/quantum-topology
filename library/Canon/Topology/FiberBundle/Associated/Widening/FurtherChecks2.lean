import Canon.Topology.FiberBundle.Associated

namespace PrincipalBundle

open Bundle MulOpposite

universe u

section Associated

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*} [TopologicalSpace B]
  {F : Type*} [MulAction G F]

/-- Two points of `P × F` have the same class in `P ×_G F` exactly when they are related by
`(p, f) ∼ (p·g, g⁻¹ • f)`: the relation is already an equivalence relation.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, Definition 4.6.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Construction 55.4 (relation in Lecture
31); Sossinsky, Topology-2, 12.6; Freed, Bordism: old and new, (6.39).
See more: may-concise, §8, unnumbered, prose (p. 201).
Catalogue: ht-con-associated-fiber-bundle. -/
theorem Associated.mk_eq_mk_iff_associatedRel (P : PrincipalBundle.{u} G B) (x y : P.E × F) :
    Associated.mk P x = Associated.mk P y ↔ P.AssociatedRel F x y := by
  have hequiv : Equivalence (P.AssociatedRel F) :=
    { refl := fun x ↦ ⟨1, by rw [op_one, one_smul, inv_one, one_smul]⟩
      symm := by
        rintro x _ ⟨g, rfl⟩
        exact ⟨g⁻¹, Prod.ext (show x.1 = op g⁻¹ • op g • x.1 by
          rw [MulOpposite.op_inv, inv_smul_smul])
          (show x.2 = g⁻¹⁻¹ • g⁻¹ • x.2 by rw [inv_inv, smul_inv_smul])⟩
      trans := by
        rintro x _ _ ⟨g, rfl⟩ ⟨g', rfl⟩
        exact ⟨g * g', Prod.ext (show op g' • op g • x.1 = op (g * g') • x.1 by
          rw [op_mul, mul_smul])
          (show g'⁻¹ • g⁻¹ • x.2 = (g * g')⁻¹ • x.2 by rw [mul_inv_rev, mul_smul])⟩ }
  exact ⟨fun h ↦ hequiv.eqvGen_iff.1 (Quot.eqvGen_exact h), fun h ↦ Quot.sound h⟩

/-- May's form: the classes of `P ×_G F` are the orbits of the action of `G` on `P × F` by
`g(y, f) = (y g⁻¹, g f)`: `[x] = [y]` if and only if `y = (x₁ g⁻¹, g x₂)` for some `g`.
See more: may-concise, §8, unnumbered, prose (p. 201).
Catalogue: ht-con-associated-fiber-bundle. -/
theorem Associated.mk_eq_mk_iff_d9 (P : PrincipalBundle.{u} G B) (x y : P.E × F) :
    Associated.mk P x = Associated.mk P y ↔ ∃ g : G, y = (op g⁻¹ • x.1, g • x.2) := by
  rw [Associated.mk_eq_mk_iff_associatedRel]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g⁻¹, by rw [inv_inv]; exact hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨g⁻¹, by rw [inv_inv]; exact hg⟩

/-- For a left action of `G` on the total space with `g • p = p·g⁻¹` (a left torsor read with
`y·g := g⁻¹ y`), the Borel relation `(p, f) ∼ (p·g, g⁻¹ • f)` is the orbit relation of the
diagonal action `g(y, f) = (g y, g f)`; under this hypothesis it is May's action.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, Definition 4.6.
See more: Miller, Lectures on Algebraic Topology, Construction 55.4 (relation in Lecture 31); Guillou,
Equivariant homotopy and cohomology, Definition 2.1.40.
See more: antieau-elmanto-primer-unstable-motivic, Definition 2.20.
See more: may-concise, §8, unnumbered, prose (p. 201).
Catalogue: ht-con-associated-fiber-bundle. -/
theorem associatedRel_iff_mem_orbit_d9 (P : PrincipalBundle.{u} G B) [MulAction G P.E]
    (h : ∀ (g : G) (p : P.E), g • p = op g⁻¹ • p) (x y : P.E × F) :
    P.AssociatedRel F x y ↔ y ∈ MulAction.orbit G x := by
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g⁻¹, Prod.ext (show g⁻¹ • x.1 = op g • x.1 by rw [h, inv_inv]) rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g⁻¹, Prod.ext (show g • x.1 = op g⁻¹ • x.1 from h g x.1)
      (show g • x.2 = g⁻¹⁻¹ • x.2 by rw [inv_inv])⟩

/-- For a left action of `G` on the total space with `g • p = p·g⁻¹`, the classes of `P ×_G F`
are the orbits of the diagonal action `g(y, f) = (g y, g f)` on `P × F`.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, Definition 4.6.
See more: Miller, Lectures on Algebraic Topology, Construction 55.4 (relation in Lecture 31); Guillou,
Equivariant homotopy and cohomology, Definition 2.1.40.
See more: antieau-elmanto-primer-unstable-motivic, Definition 2.20.
See more: may-concise, §8, unnumbered, prose (p. 201).
Catalogue: ht-con-associated-fiber-bundle. -/
theorem Associated.mk_eq_mk_iff_mem_orbit (P : PrincipalBundle.{u} G B) [MulAction G P.E]
    (h : ∀ (g : G) (p : P.E), g • p = op g⁻¹ • p) (x y : P.E × F) :
    Associated.mk P x = Associated.mk P y ↔ y ∈ MulAction.orbit G x :=
  (Associated.mk_eq_mk_iff_associatedRel P x y).trans (associatedRel_iff_mem_orbit_d9 P h x y)

end Associated

section ExtendGroup

variable {G : Type*} [Group G] [TopologicalSpace G] {K : Type*} [Group K] [TopologicalSpace K]
  {B : Type*} [TopologicalSpace B]

/-- `extendGroup.homeomorphAssociated` commutes with the projections to the base:
`Associated.proj ∘ homeomorphAssociated = extendGroup.proj`.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, Definition 4.6.
See more: Miller, Lectures on Algebraic Topology, Construction 55.4 (relation in Lecture 31); Guillou,
Equivariant homotopy and cohomology, Definition 2.1.40.
See more: freed-hopkins-reflection-positivity-invertible-phases, §2.2, unnumbered
(paragraph before Definition 2.29).
Catalogue: ht-con-associated-fiber-bundle. -/
theorem extendGroup.proj_comp_homeomorphAssociated (ρ : G →ₜ* K) (P : PrincipalBundle.{u} G B) :
    letI := MulAction.compHom K ρ.toMonoidHom
    Associated.proj ∘ extendGroup.homeomorphAssociated ρ P = extendGroup.proj :=
  funext fun z ↦ Quot.inductionOn z fun _ ↦ rfl

/-- The mixing relation relates `(p·h, k)` to `(p, ρ(h) k)`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §2.2, unnumbered
(paragraph before Definition 2.29).
Catalogue: qt-con-frame-bundle-associated-bundle-construction. -/
theorem mixingRel_op_smul (ρ : G →ₜ* K) (P : PrincipalBundle.{u} G B) (h : G) (p : P.E)
    (k : K) : MixingRel ρ P (op h • p, k) (p, ρ h * k) :=
  ⟨h, Prod.ext (show p = op h⁻¹ • op h • p by rw [MulOpposite.op_inv, inv_smul_smul]) rfl⟩

/-- Every pair in the mixing relation has the shape `((p·h, k), (p, ρ(h) k))`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §2.2, unnumbered
(paragraph before Definition 2.29).
Catalogue: qt-con-frame-bundle-associated-bundle-construction. -/
theorem mixingRel_iff_exists (ρ : G →ₜ* K) (P : PrincipalBundle.{u} G B) (x y : P.E × K) :
    MixingRel ρ P x y ↔ ∃ (h : G) (p : P.E) (k : K), x = (op h • p, k) ∧ y = (p, ρ h * k) := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h, op h⁻¹ • x.1, x.2,
      Prod.ext (show x.1 = op h • op h⁻¹ • x.1 by rw [MulOpposite.op_inv, smul_inv_smul]) rfl,
      rfl⟩
  · rintro ⟨h, p, k, rfl, rfl⟩
    exact mixingRel_op_smul ρ P h p k

end ExtendGroup

end PrincipalBundle

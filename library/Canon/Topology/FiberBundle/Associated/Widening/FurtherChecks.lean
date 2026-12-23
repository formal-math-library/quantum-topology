import Canon.Topology.FiberBundle.Associated

open MulOpposite

universe u

namespace PrincipalBundle

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*} [TopologicalSpace B]
  {F : Type*} [MulAction G F]

/-- Where `G` also acts on the left of the total space by `g • p = p·g⁻¹`, the relation
`(p, f) ∼ (p·g, g⁻¹ • f)` is the orbit relation of the diagonal left action of `G` on `P × F`;
under the hypothesis `h` this is May's action.
Davis–Kirk 4.6 defines; Antieau–Elmanto 2.20 (left torsor, y·g := g⁻¹y) only for locally trivial
torsors.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, Definition 4.6.
See more: Tu, Computing the Gysin map using fixed points, arXiv:1507.00283; Miller, Lectures on
Algebraic Topology, Construction 55.4 (relation in Lecture 31).
See more: antieau-elmanto-primer-unstable-motivic, Definition 2.20.
See more: may-concise, §8, unnumbered, prose (p. 201).
Catalogue: ht-con-associated-fiber-bundle. -/
theorem associatedRel_iff_mem_orbit (P : PrincipalBundle.{u} G B) [MulAction G P.E]
    (h : ∀ (g : G) (p : P.E), g • p = op g⁻¹ • p) (x y : P.E × F) :
    P.AssociatedRel F x y ↔ y ∈ MulAction.orbit G x := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g⁻¹, Prod.ext ?_ rfl⟩
    show g⁻¹ • x.1 = op g • x.1
    rw [h, inv_inv]
  · rintro ⟨g, rfl⟩
    refine ⟨g⁻¹, Prod.ext ?_ ?_⟩
    · exact h g x.1
    · show g • x.2 = g⁻¹⁻¹ • x.2
      rw [inv_inv]

/-- Two classes of `P ×_G F` agree, `[x] = [y]`, exactly when `y = (x₁·g⁻¹, g • x₂)` for some
`g : G`: the relation `(p, f) ∼ (p·g, g⁻¹ • f)` is already an equivalence relation.
Davis–Kirk 4.6 is the defining passage; Antieau–Elmanto 2.20 is covered only for locally trivial
torsors, its left action read as y·g = g⁻¹y.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, Definition 4.6.
See more: Tu, Computing the Gysin map using fixed points, arXiv:1507.00283; Miller, Lectures on
Algebraic Topology, Construction 55.4 (relation in Lecture 31).
See more: antieau-elmanto-primer-unstable-motivic, Definition 2.20.
See more: may-concise, §8, unnumbered, prose (p. 201).
Catalogue: ht-con-associated-fiber-bundle. -/
theorem Associated.mk_eq_mk_iff (P : PrincipalBundle.{u} G B) (x y : P.E × F) :
    Associated.mk P x = Associated.mk P y ↔ ∃ g : G, y = (op g⁻¹ • x.1, g • x.2) := by
  have heqv : Equivalence (P.AssociatedRel F) :=
    { refl := fun z ↦ ⟨1, Prod.ext (one_smul _ z.1).symm (by rw [inv_one, one_smul])⟩
      symm := by
        rintro z _ ⟨g, rfl⟩
        refine ⟨g⁻¹, Prod.ext ?_ ?_⟩
        · show z.1 = op g⁻¹ • op g • z.1
          rw [smul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]
        · show z.2 = g⁻¹⁻¹ • g⁻¹ • z.2
          rw [inv_inv, smul_inv_smul]
      trans := by
        rintro z _ _ ⟨g, rfl⟩ ⟨k, rfl⟩
        refine ⟨g * k, Prod.ext ?_ ?_⟩
        · show op k • op g • z.1 = op (g * k) • z.1
          rw [smul_smul, ← op_mul]
        · show k⁻¹ • g⁻¹ • z.2 = (g * k)⁻¹ • z.2
          rw [smul_smul, mul_inv_rev] }
  constructor
  · intro hxy
    obtain ⟨g, hg⟩ := heqv.eqvGen_iff.1 (Quot.eqvGen_exact hxy)
    exact ⟨g⁻¹, by rw [inv_inv]; exact hg⟩
  · rintro ⟨g, hg⟩
    exact Quot.sound ⟨g⁻¹, by rw [inv_inv]; exact hg⟩

end PrincipalBundle

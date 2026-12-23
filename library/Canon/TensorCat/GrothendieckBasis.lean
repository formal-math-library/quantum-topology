/-
The Grothendieck ring of a fusion category as a based ring.
-/
import Canon.Lemmas.Grothendieck.BasedRing
import Canon.Lemmas.Grothendieck.SimpleClassBasis

/-!
# The based Grothendieck ring of a fusion category

For a fusion category `C` over an algebraically closed field the Grothendieck ring `K₀(C)` is a
based ring: its additive group is free on the classes of the simple objects, one for each
isomorphism class, and the product of two basis members is the class of the tensor product,
which is again a combination of basis members with non-negative integer coefficients, the
fusion multiplicities.

* `TensorCat.GrothendieckRing.basedRing k C`: the distinguished basis of
  `TensorCat.GrothendieckRing C` over `ℤ`, indexed by the isomorphism classes of simple objects,
  with the proofs that it is the basis of a based ring, that its members are the classes of the
  representatives, and that the fusion multiplicities are the structure constants; these three
  conditions on a basis are `TensorCat.GrothendieckRing.basedRing.IsDistinguished`.

The ring itself is `TensorCat.GrothendieckRing C`, which is defined for every monoidal category
with zero morphisms; the basis exists because a fusion category is semisimple with objects of
finite length.
-/

namespace TensorCat

namespace GrothendieckRing

open CategoryTheory MonoidalCategory Module

universe w v u

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

include k in
/-- In a fusion category the classes of the chosen representatives of the isomorphism classes
of simple objects span the Grothendieck ring over `ℤ`. -/
theorem top_le_span_range_mk_out :
    ⊤ ≤ Submodule.span ℤ (Set.range fun a : SimpleClass C => (mk a.out : GrothendieckRing C)) := by
  obtain ⟨b, hb⟩ := exists_basis_simpleClass k (C := C)
  have h : (fun a : SimpleClass C => (mk a.out : GrothendieckRing C)) = b := (funext hb).symm
  rw [h, b.span_eq]

/-- In a fusion category over an algebraically closed field, the product of the classes of the
representatives of two isomorphism classes of simple objects is the sum, over the isomorphism
classes of simple objects, of the classes of the representatives with the fusion multiplicities
as coefficients. -/
theorem mk_out_mul_mk_out_eq_finsum [IsAlgClosed k] (i j : SimpleClass C) :
    (mk i.out * mk j.out : GrothendieckRing C) =
      ∑ᶠ c : SimpleClass C, fusionCoeff k i.out j.out c.out • mk c.out := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, mk_out_mul_mk_out k i j]
  exact Finset.sum_congr rfl fun c _ => natCast_zsmul _ _

/-- The conditions on a basis `b` of the Grothendieck ring of `C` over `ℤ`, indexed by the
isomorphism classes of simple objects, that make the ring with this basis the based ring
`K₀(C)`: the basis is the basis of a based ring; its member at a class is the class `[V]` in
the ring of the representative `V` of that class; and the classes of the representatives
multiply with the fusion multiplicities as structure constants,
`[Vᵢ] * [Vⱼ] = ∑ N • [V]` with `N = dim Hom(V, Vᵢ ⊗ Vⱼ)`, the sum over the representatives `V`
of all classes. -/
def basedRing.IsDistinguished (b : Basis (SimpleClass C) ℤ (GrothendieckRing C)) : Prop :=
  IsBasedRing b ∧ (∀ a, b a = mk a.out) ∧
    ∀ i j : SimpleClass C, (mk i.out * mk j.out : GrothendieckRing C) =
      ∑ᶠ c : SimpleClass C, fusionCoeff k i.out j.out c.out • mk c.out

/-- The Grothendieck ring `K₀(C)` of a fusion category `C` over an algebraically closed field
`k`, as a based ring: the ring `TensorCat.GrothendieckRing C`, whose product comes from the
tensor product, with its distinguished basis over `ℤ`, indexed by the isomorphism classes of
simple objects. The member of the basis at a class is the class `[V]` in the ring of the
representative `V` of that class, so the additive group of `K₀(C)` is free on the classes of the
simple objects; the basis is the basis of a based ring; and the structure constants are the
fusion multiplicities: for the representatives `Vᵢ`, `Vⱼ` of two classes,
`[Vᵢ] * [Vⱼ] = ∑ N • [V]`, the sum over the representatives `V` of all classes, with
`N = dim Hom(V, Vᵢ ⊗ Vⱼ)` the number of summands isomorphic to `V` in a decomposition of
`Vᵢ ⊗ Vⱼ` into simple objects.

The value is the basis together with the proofs of these three properties.

Convention: the representative of a class `a` is `a.out`; isomorphic objects have one class in the ring, so the member at `a` is the class of every simple object of `a`. The multiplicity is `TensorCat.fusionCoeff`, a dimension over `k`; it counts the summands because `k` is algebraically closed.

See more: rowell-wang-math-tqc p.13 -/
noncomputable def basedRing [IsAlgClosed k] :
    {b : Basis (SimpleClass C) ℤ (GrothendieckRing C) // basedRing.IsDistinguished k C b} :=
  ⟨Basis.mk (v := fun a : SimpleClass C => mk a.out) (linearIndependent_mk_out k)
      (top_le_span_range_mk_out k C),
    isBasedRing_of_range_eq k _ (by rw [Basis.coe_mk, range_mk_out_eq_simpleClasses]),
    fun a => Basis.mk_apply _ _ a,
    mk_out_mul_mk_out_eq_finsum k C⟩

end GrothendieckRing

end TensorCat

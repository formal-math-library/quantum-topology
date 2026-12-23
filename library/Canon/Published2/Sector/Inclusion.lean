/-
The bimodule of an inclusion of algebras, from a finite basis.
-/
import Canon.Published2.Sector.Bimodule
import Canon.Subfactor.EvenPart

/-!
# The bimodule of an inclusion of algebras

For a subfactor `N ⊆ M` of finite index, `M` has a finite basis over `N`, and this basis presents
the bimodule `M` over `N` by an amplified endomorphism of `N`. The same holds for a subalgebra `N`
of an algebra `M` when `M` is a finitely generated projective right module over `N`.

## Main definition

* `Published2.AmplifiedEnd.inclusionIso`: the isomorphism with the bimodule `M` given by a basis.
-/

open CategoryTheory TensorProduct MulOpposite

universe w u

namespace Published2.AmplifiedEnd

variable {k : Type w} [CommRing k] {M : Type u} [Ring M] [Algebra k M]

/-- The map `x ↦ ∑ qᵢ xᵢ` from the columns of `ρ` to `M`. -/
private noncomputable def sumColumns (N : Subalgebra k M) (ρ : AmplifiedEnd k N) (q : ρ.index → M)
    (left : ∀ (a : N) (j : ρ.index), a * q j = ∑ i, q i * ρ a i j) :
    ModuleCat.of (N ⊗[k] Nᵐᵒᵖ) ρ.columns ⟶ Subfactor.algBimod N.val N.val :=
  Subfactor.bimodTensor.homOfPure (X := ModuleCat.of (N ⊗[k] Nᵐᵒᵖ) ρ.columns)
    (AddMonoidHom.mk' (fun x : ρ.columns => Subfactor.algBimod.equiv N.val N.val (∑ i, q i * x.1 i))
      fun x y => (congrArg _ (by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => mul_add _ _ _)).trans (map_add _ _ _))
    fun a b (x : ρ.columns) => by
      refine Eq.trans ?_ (Subfactor.algBimod.smul_equiv N.val N.val a b (∑ i, q i * x.1 i)).symm
      refine congrArg (Subfactor.algBimod.equiv N.val N.val) ?_
      rw [coe_smul_columns]
      have h (i : ρ.index) : (((ρ a).mulVec (b • x.1) i : N) : M) =
          ∑ j, (ρ a i j * x.1 j * b.unop : M) :=
        (map_sum N.val _ _).trans (Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm)
      simp only [h, Finset.mul_sum, Finset.sum_mul, ← mul_assoc, Subalgebra.coe_val, left]
      exact Finset.sum_comm

/-- The **isomorphism given by a finite basis of an inclusion**. Let `N` be a subalgebra of `M` and
`ρ` an amplified endomorphism of `N`. Let `q` be a family of elements of `M`, one for each index of
`ρ`, such that every element of `M` is `∑ qᵢ xᵢ` for exactly one column `x` over `N` with
`ρ(1) x = x`, and such that `a qⱼ = ∑ qᵢ ρ(a)ᵢⱼ` for `a` in `N`. Then `x ↦ ∑ qᵢ xᵢ` is an
isomorphism from the bimodule of `ρ` to the bimodule `M` over `N`.

See more: standard textbooks -/
noncomputable def inclusionIso (N : Subalgebra k M) (ρ : AmplifiedEnd k N) (q : ρ.index → M)
    (basis : ∀ m : M, ∃! x : ρ.index → N, (ρ 1).mulVec x = x ∧ ∑ i, q i * x i = m)
    (left : ∀ (a : N) (j : ρ.index), a * q j = ∑ i, q i * ρ a i j) :
    ρ.bimodule ≅ Subfactor.inclusionBimodule N :=
  (LinearEquiv.ofBijective (sumColumns N ρ q left).hom
    ⟨fun x y h => Subtype.ext ((basis _).unique ⟨x.2, rfl⟩ ⟨y.2, h.symm⟩),
      fun m => (basis m).exists.elim fun x hx => ⟨⟨x, hx.1⟩, hx.2⟩⟩).toModuleIso

end Published2.AmplifiedEnd

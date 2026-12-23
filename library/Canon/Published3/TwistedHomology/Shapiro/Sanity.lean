/-
Tests of Shapiro's lemma for chains with twisted coefficients.
-/
import Canon.Published3.TwistedHomology.Shapiro
import Canon.Published3.TwistedHomology.TrivialCoefficients

/-!
# Shapiro's lemma for chains with twisted coefficients, tested

* The values of both isomorphisms and of their inverses on the classes of simplices.
* For the trivial group: the chains with coefficients in `k[H] ⊗ V` are the ordinary chains of the
  simplicial set, for the singular simplices of the universal cover those of the universal cover.
* The coefficients `R[π/S][t^{±1}]` are induced from `R[t^{±1}]`, and the two isomorphisms agree.
-/

noncomputable section

namespace Published3.TwistedShapiroSanity

universe u

open CategoryTheory Opposite Simplicial Published3.TwistedHomology
open scoped LaurentPolynomial TensorProduct

section Induced

variable {k G H : Type u} [CommRing k] [Group G] [Group H] (e : G →* H) (A : Rep.{u} k G)
  (M : SimplicialObject (Action (Type u) H))

/-- The class of `x ⊗ a` goes to the class of `x ⊗ (1 ⊗ a)`. -/
theorem twistedChainsIndIso_twistedChain (n : ℕ) (x : (M.obj (op ⦋n⦌)).V) (a : A.V) :
    (twistedChainsIndIso e A M).hom.f n
        (twistedChain A (M ⋙ Action.res (Type u) e) n x a) =
      twistedChain (Rep.ind.{u, u, u, u} e A) M n x (Representation.IndV.mk e A.ρ 1 a) :=
  (twistedChainsMap_f_twistedChain (B := Rep.ind.{u, u, u, u} e A) (M := M) e
    (𝟙 (M ⋙ Action.res (Type u) e)) (indUnit e A) n x a).trans
    (congrArg (twistedChain (Rep.ind.{u, u, u, u} e A) M n x) (indUnit_apply e A a))

/-- The inverse sends the class of `x ⊗ (h ⊗ a)` to the class of `h x ⊗ a`. -/
theorem twistedChainsIndIso_inv_twistedChain (n : ℕ) (x : (M.obj (op ⦋n⦌)).V) (h : H) (a : A.V) :
    (twistedChainsIndIso e A M).inv.f n
        (twistedChain (Rep.ind.{u, u, u, u} e A) M n x (Representation.IndV.mk e A.ρ h a)) =
      twistedChain A (M ⋙ Action.res (Type u) e) n ((M.obj (op ⦋n⦌)).ρ h x) a := by
  have h1 : twistedChain (Rep.ind.{u, u, u, u} e A) M n x (Representation.IndV.mk e A.ρ h a) =
      twistedChain (Rep.ind.{u, u, u, u} e A) M n ((M.obj (op ⦋n⦌)).ρ h x)
        (Representation.IndV.mk e A.ρ 1 a) := by
    refine (twistedChain_smul (A := Rep.ind.{u, u, u, u} e A) h x _).symm.trans ?_
    refine congrArg (twistedChain (Rep.ind.{u, u, u, u} e A) M n ((M.obj (op ⦋n⦌)).ρ h x)) ?_
    exact (Representation.ind_mk e A.ρ h h a).trans (by rw [mul_inv_cancel])
  rw [h1]
  refine (congrArg ((twistedChainsIndIso e A M).inv.f n)
    (twistedChainsIndIso_twistedChain e A M n ((M.obj (op ⦋n⦌)).ρ h x) a)).symm.trans ?_
  exact ConcreteCategory.congr_hom
    (congrArg (fun f => f.f n) (twistedChainsIndIso e A M).hom_inv_id) _

/-- **The trivial group.**  The chains of `M` with coefficients in the module `k[H] ⊗ V` induced
from a module `V` are the ordinary chains of `M` with coefficients in `V`.  For the singular
simplices `M` of the universal cover of a space this says that its homology with coefficients in the
group ring is the homology of the universal cover. -/
theorem nonempty_ind_trivial_iso (V : Type u) [AddCommGroup V] [Module k V] :
    Nonempty (twistedChains (Rep.ind.{u, u, u, u} (1 : PUnit.{u + 1} →* H)
        (Rep.trivial k PUnit.{u + 1} V)) M ≅
      SSet.chainComplex (M ⋙ Action.forget (Type u) H) (ModuleCat.of k V)) := by
  let p : (M ⋙ Action.res (Type u) (1 : PUnit.{u + 1} →* H)) ⋙ Action.forget (Type u) PUnit ⟶
      M ⋙ Action.forget (Type u) H := 𝟙 (M ⋙ Action.forget (Type u) H)
  have ho (n : SimplexCategoryᵒᵖ) (x y : (M.obj n).V) :
      p.app n x = p.app n y ↔ ∃ _ : PUnit.{u + 1}, (M.obj n).ρ 1 x = y := by
    rw [map_one]
    exact ⟨fun h => ⟨PUnit.unit, h⟩, fun ⟨_, h⟩ => h⟩
  exact ⟨(twistedChainsIndIso (1 : PUnit.{u + 1} →* H) (Rep.trivial k PUnit.{u + 1} V) M).symm ≪≫
    trivialTwistedChainsIso (Rep.trivial k PUnit.{u + 1} V) p (fun _ => Function.surjective_id) ho⟩

end Induced

section Coset

variable {π : Type} [Group π] (S : Subgroup π) (φ : π →* Multiplicative ℤ) (R : Type) [CommRing R]
  (L : SimplicialObject (Action Type π))

/-- The class of `x ⊗ p` goes to the class of `x ⊗ (p ⊗ S)`. -/
theorem cosetTwistedChainsIso_twistedChain (n : ℕ) (x : (L.obj (op ⦋n⦌)).V) (p : R[T;T⁻¹]) :
    (cosetTwistedChainsIso S φ R L).hom.f n
        (twistedChain (subgroupCoefficients S φ R) (L ⋙ Action.res Type S.subtype) n x
          (p ⊗ₜ[R] (1 : R))) =
      twistedChain (cosetCoefficients S φ R) L n x
        (p ⊗ₜ[R] MonoidAlgebra.single ((1 : π) : π ⧸ S) (1 : R)) :=
  (twistedChainsMap_f_twistedChain (B := cosetCoefficients S φ R) (M := L) S.subtype
    (𝟙 (L ⋙ Action.res Type S.subtype)) (cosetInclusion S φ R) n x (p ⊗ₜ[R] (1 : R)))

/-- The inverse sends the class of `x ⊗ g S` to `t^{-φ(g)}` times the class of `g⁻¹ x ⊗ 1`. -/
theorem cosetTwistedChainsIso_inv_twistedChain (n : ℕ) (x : (L.obj (op ⦋n⦌)).V) (g : π) :
    (cosetTwistedChainsIso S φ R L).inv.f n
        (twistedChain (cosetCoefficients S φ R) L n x
          ((1 : R[T;T⁻¹]) ⊗ₜ[R] MonoidAlgebra.single (g : π ⧸ S) (1 : R))) =
      (LaurentPolynomial.T (-(φ g).toAdd) : R[T;T⁻¹]) •
        twistedChain (subgroupCoefficients S φ R) (L ⋙ Action.res Type S.subtype) n
          ((L.obj (op ⦋n⦌)).ρ g⁻¹ x) ((1 : R[T;T⁻¹]) ⊗ₜ[R] (1 : R)) := by
  rw [← twistedChain_coset_inv_smul, map_smul]
  refine congrArg (fun z => (LaurentPolynomial.T (-(φ g).toAdd) : R[T;T⁻¹]) • z) ?_
  refine (congrArg ((cosetTwistedChainsIso S φ R L).inv.f n)
    (cosetTwistedChainsIso_twistedChain S φ R L n ((L.obj (op ⦋n⦌)).ρ g⁻¹ x) 1)).symm.trans ?_
  exact ConcreteCategory.congr_hom
    (congrArg (fun f => f.f n) (cosetTwistedChainsIso S φ R L).hom_inv_id) _

/-- **The two isomorphisms agree.**  The inclusion of `R[t^{±1}]` into `R[π/S][t^{±1}]` as the
multiples of the coset `S` gives a map to the second module from the module that the first one
induces. Together with this map of coefficients the isomorphism for the induced module is the
isomorphism for the module on the cosets. -/
theorem twistedChainsIndIso_comp :
    (twistedChainsIndIso S.subtype (subgroupCoefficients S φ R) L).hom ≫
        twistedChainsMap (B := cosetCoefficients S φ R) (M := L) (MonoidHom.id π) (𝟙 L)
          ((Rep.indResHomEquiv S.subtype (subgroupCoefficients S φ R)
            (cosetCoefficients S φ R)).symm (cosetInclusion S φ R)) =
      (cosetTwistedChainsIso S φ R L).hom := by
  refine HomologicalComplex.hom_ext _ _ fun n => twistedChains_hom_ext fun x v => ?_
  refine (congrArg _ (twistedChainsIndIso_twistedChain S.subtype (subgroupCoefficients S φ R) L n x
    v)).trans ?_
  refine (twistedChainsMap_f_twistedChain (B := cosetCoefficients S φ R) (M := L) (MonoidHom.id π)
    (𝟙 L) _ n x _).trans ?_
  refine Eq.trans ?_ (twistedChainsMap_f_twistedChain (B := cosetCoefficients S φ R) (M := L)
    S.subtype (𝟙 (L ⋙ Action.res Type S.subtype)) (cosetInclusion S φ R) n x v).symm
  refine congrArg (twistedChain (cosetCoefficients S φ R) L n x) ?_
  exact congrArg (fun f => f.hom v) ((Rep.indResHomEquiv S.subtype (subgroupCoefficients S φ R)
    (cosetCoefficients S φ R)).apply_symm_apply (cosetInclusion S φ R))

end Coset

end Published3.TwistedShapiroSanity

end

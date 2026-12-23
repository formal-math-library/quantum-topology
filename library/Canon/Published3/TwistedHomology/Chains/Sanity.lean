/-
Tests of the chains with twisted coefficients.
-/
import Canon.AlgebraicTopology.LocalCoefficients.Homology
import Canon.Lemmas.Links3.TwistedHomology.Chain
import Canon.Lemmas.TwistedAlexander.Circle
import Canon.Lemmas.TwistedAlexander.CoveringChains
import Canon.Published3.TwistedHomology.Chains

/-!
# The chains with twisted coefficients, tested

* The case of the source: for the singular simplices of the universal cover of a space the homology
  of the complex is the homology of the space with local coefficients, in the form of path classes
  and in the form of a simply connected covering space.
* The generators and relations of the complex, with its boundary.
* Values: the point with an action of a group, and the circle with the sign action on the integers,
  whose homology differs from that with trivial coefficients.
-/

noncomputable section

namespace Published3.TwistedChainsSanity

universe u

open CategoryTheory Opposite Simplicial Published3.TwistedHomology

section General

variable {k : Type u} [CommRing k]

/-- **Local coefficients.**  For the singular simplices of the universal cover of a space `X`, given
as singular simplices of `X` with a class of paths from the base point, the homology of the twisted
chains is the homology of `X` with local coefficients. -/
theorem homology_liftedSimplices {X : Type u} [TopologicalSpace X] {x₀ : X}
    (A : Rep.{u} k (FundamentalGroup X x₀)) (n : ℕ) :
    (twistedChains A (AlgebraicTopology.liftedSimplicesAction X x₀)).homology n =
      AlgebraicTopology.localCoefficientHomology k X x₀ A n :=
  rfl

/-- **The form of the source.**  For a simply connected covering space `E` of `X`, with `X` the
quotient of `E` by a group `G` of deck transformations, the homology of the singular chains of `E`
twisted by `A` is the homology of `X` with local coefficients in `A`. -/
theorem nonempty_homology_singularSimplices_iso {E G X : Type u} [TopologicalSpace E]
    [TopologicalSpace X] [Group G] [MulAction G E] [ContinuousConstSMul G E]
    [SimplyConnectedSpace E] {p : E → X} (hq : IsQuotientCoveringMap p G) (e₀ : E)
    (A : Rep.{u} k (FundamentalGroup X (p e₀))) (n : ℕ) :
    Nonempty ((twistedChains (Rep.res (AlgebraicTopology.deckEquiv hq e₀).toMonoidHom A)
        (AlgebraicTopology.singularAction G E)).homology n ≅
      AlgebraicTopology.localCoefficientHomology k X (p e₀) A n) :=
  ⟨AlgebraicTopology.coveringTwistedHomologyIso k hq e₀ A n⟩

/-- **Generators, relations and boundary.**  The module of degree `n` has classes `c n x a` of
`x ⊗ a`, linear in `a`, for the `n`-simplices `x`.  The class of `g x ⊗ g a` is the class of
`x ⊗ a`, and the boundary of a class is the alternating sum of the classes of the faces.  These
classes and relations present the module: every family of linear maps with the same relations comes
from exactly one linear map. -/
theorem exists_classes {G : Type u} [Group G] (A : Rep.{u} k G)
    (L : SimplicialObject (Action (Type u) G)) :
    ∃ c : ∀ n : ℕ, (L.obj (op ⦋n⦌)).V → A.V →ₗ[k] (twistedChains A L).X n,
      (∀ n (g : G) x a, c n ((L.obj (op ⦋n⦌)).ρ g x) (A.ρ g a) = c n x a) ∧
      (∀ n x a, (twistedChains A L).d (n + 1) n (c (n + 1) x a) =
        ∑ i : Fin (n + 2), (-1 : k) ^ (i : ℕ) • c n ((L.δ i).hom x) a) ∧
      ∀ (n : ℕ) (M : Type u) [AddCommGroup M] [Module k M]
        (f : (L.obj (op ⦋n⦌)).V → A.V →ₗ[k] M),
        (∀ (g : G) x a, f ((L.obj (op ⦋n⦌)).ρ g x) (A.ρ g a) = f x a) →
          ∃! F : (twistedChains A L).X n →ₗ[k] M, ∀ x a, F (c n x a) = f x a :=
  ⟨twistedChain A L, fun _ g x a => twistedChain_smul g x a, d_twistedChain,
    fun _ _ _ _ f hf => ⟨twistedChainsLift f hf, twistedChainsLift_twistedChain f hf,
      fun _ hF => twistedChains_lhom_ext fun x a =>
        (hF x a).trans (twistedChainsLift_twistedChain f hf x a).symm⟩⟩

/-- **The point.**  For the simplicial set with one simplex in every degree the module of degree `n`
is the module of coinvariants of the coefficients. -/
theorem nonempty_point_linearEquiv {G : Type u} [Group G] (A : Rep.{u} k G) (n : ℕ) :
    Nonempty ((twistedChains A ((Functor.const _).obj (Action.trivial G PUnit))).X n ≃ₗ[k]
      A.ρ.Coinvariants) := by
  have hv := twistedChainsLift_twistedChain (A := A)
    (L := (Functor.const _).obj (Action.trivial G PUnit)) (n := n)
    (fun _ => Representation.Coinvariants.mk A.ρ)
    fun g _ a => Representation.Coinvariants.mk_self_apply A.ρ g a
  exact ⟨LinearEquiv.ofLinearMap
    (twistedChainsLift (fun _ => Representation.Coinvariants.mk A.ρ)
      fun g _ a => Representation.Coinvariants.mk_self_apply A.ρ g a)
    (Representation.Coinvariants.lift A.ρ (twistedChain A _ n PUnit.unit)
      fun g => LinearMap.ext fun a => twistedChain_smul
        (L := (Functor.const _).obj (Action.trivial G PUnit)) (n := n) g PUnit.unit a)
    (Representation.Coinvariants.hom_ext (LinearMap.ext fun a => hv PUnit.unit a))
    (twistedChains_lhom_ext fun x a => congrArg _ (hv x a))⟩

/-- **A free orbit.**  For the simplicial set with the elements of `G` as simplices in every degree,
on which `G` acts by multiplication, the module of degree `n` is the module of the coefficients. -/
theorem nonempty_freeOrbit_linearEquiv {G : Type u} [Group G] (A : Rep.{u} k G) (n : ℕ) :
    Nonempty ((twistedChains A ((Functor.const _).obj (Action.leftRegular G))).X n ≃ₗ[k] A.V) := by
  have hf (g x : G) (a : A.V) : A.ρ (g * x)⁻¹ (A.ρ g a) = A.ρ x⁻¹ a := by
    rw [mul_inv_rev, map_mul, Module.End.mul_apply, Representation.inv_self_apply]
  have hv := twistedChainsLift_twistedChain (A := A)
    (L := (Functor.const _).obj (Action.leftRegular G)) (n := n) (fun x : G => A.ρ x⁻¹)
    fun g x a => hf g x a
  have h1 (g : G) (a : A.V) :
      twistedChain A ((Functor.const _).obj (Action.leftRegular G)) n (1 : G) (A.ρ g⁻¹ a) =
        twistedChain A ((Functor.const _).obj (Action.leftRegular G)) n g a := by
    refine (twistedChain_smul (L := (Functor.const _).obj (Action.leftRegular G)) (n := n) g
      (1 : G) (A.ρ g⁻¹ a)).symm.trans ?_
    exact congrArg₂ (fun (x : G) b => twistedChain A
      ((Functor.const _).obj (Action.leftRegular G)) n x b) (mul_one g)
      (Representation.self_inv_apply A.ρ g a)
  exact ⟨LinearEquiv.ofLinearMap
    (twistedChainsLift (fun x : G => A.ρ x⁻¹) fun g x a => hf g x a)
    (twistedChain A ((Functor.const _).obj (Action.leftRegular G)) n (1 : G))
    (LinearMap.ext fun a => (hv (1 : G) a).trans (by
      rw [inv_one, map_one, Module.End.one_apply, LinearMap.id_apply]))
    (twistedChains_lhom_ext fun x a => (congrArg _ (hv x a)).trans (h1 x a))⟩

end General

section Circle

variable (z : Circle)

/-- **The circle with the sign action.**  For the coefficients `ℤ` on which the positive loop acts
as `-1`, the homology of degree zero of the twisted chains of the circle is `ℤ/2`. -/
theorem nonempty_quotient_two_linearEquiv_homology_circle_sign :
    Nonempty ((ℤ ⧸ Ideal.span {(2 : ℤ)}) ≃ₗ[ℤ]
      (twistedChains (Rep.of (Circle.unitRep z (-1 : ℤˣ)))
        (AlgebraicTopology.liftedSimplicesAction Circle z)).homology 0) := by
  have h : Ideal.span {(((-1 : ℤˣ) : ℤ)) - 1} = Ideal.span {(2 : ℤ)} := by
    rw [← Ideal.span_singleton_neg]
    norm_num
  exact ⟨(Submodule.quotEquivOfEq _ _ h.symm).trans
    (AlgebraicTopology.quotientSpanEquivCircleTwistedHomologyZero z
      (Rep.of (Circle.unitRep z (-1 : ℤˣ))) (LinearEquiv.refl ℤ ℤ) (-1)
      (fun x => Circle.unitRep_apply z (-1) (Circle.fundamentalGroupEquiv_positiveGenerator z) x))⟩

end Circle

end Published3.TwistedChainsSanity

end

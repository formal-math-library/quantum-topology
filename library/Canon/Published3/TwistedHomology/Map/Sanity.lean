/-
Tests of the maps of chains with twisted coefficients.
-/
import Canon.Lemmas.Links3.TwistedHomology.Lifted
import Canon.Published3.TwistedHomology.Map

/-!
# Maps of chains with twisted coefficients, tested

The value on the classes of simplices with coefficients, which determines the map; the map that a
continuous map of spaces induces on the chains with coefficients in representations of the
fundamental groups; identities and composites; multiplication of the coefficients by a scalar.
-/

noncomputable section

namespace Published3.TwistedChainsMapSanity

universe u

open CategoryTheory Opposite Simplicial AlgebraicTopology Published3.TwistedHomology

variable {k G H : Type u} [CommRing k] [Group G] [Group H] {A : Rep.{u} k G} {B : Rep.{u} k H}
  {L : SimplicialObject (Action (Type u) G)} {M : SimplicialObject (Action (Type u) H)}

/-- The class of `x ⊗ a` goes to the class of `θ x ⊗ φ a`. -/
theorem twistedChainsMap_twistedChain (e : G →* H) (θ : L ⟶ M ⋙ Action.res (Type u) e)
    (φ : A ⟶ Rep.res e B) (n : ℕ) (x : (L.obj (op ⦋n⦌)).V) (a : A.V) :
    (twistedChainsMap e θ φ).f n (twistedChain A L n x a) =
      twistedChain B M n ((θ.app (op ⦋n⦌)).hom x) (φ.hom a) :=
  twistedChainsDesc_f_twistedChain _ _ _ n x a

/-- The only map of complexes with these values is the map induced by `(e, θ, φ)`. -/
theorem eq_twistedChainsMap (e : G →* H) (θ : L ⟶ M ⋙ Action.res (Type u) e)
    (φ : A ⟶ Rep.res e B) (f : twistedChains A L ⟶ twistedChains B M)
    (hf : ∀ n x a, f.f n (twistedChain A L n x a) =
      twistedChain B M n ((θ.app (op ⦋n⦌)).hom x) (φ.hom a)) : f = twistedChainsMap e θ φ :=
  HomologicalComplex.hom_ext _ _ fun n => twistedChains_hom_ext fun x a =>
    (hf n x a).trans (twistedChainsMap_twistedChain e θ φ n x a).symm

/-- **Continuous maps.**  Let `f : X → Y` be a continuous map, and `φ : A → B` a linear map of
representations of the fundamental groups with `φ (g a) = f_*(g) φ(a)`.  The simplices of the
universal cover of `X` are the pairs `(σ, c)` of a singular simplex `σ` of `X` and a class `c` of
paths from the base point to its vertex `0`.  The map that `f` and `φ` induce sends the class of
`(σ, c) ⊗ a` to the class of `(f σ, f c) ⊗ φ(a)`. -/
theorem twistedChainsMap_continuousMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x₀ : X) {A : Rep.{u} k (FundamentalGroup X x₀)}
    {B : Rep.{u} k (FundamentalGroup Y (f x₀))} (φ : A ⟶ Rep.res (FundamentalGroup.map f x₀) B)
    (n : ℕ) (s : LiftedSimplex X x₀ (op ⦋n⦌)) (a : A.V) :
    (twistedChainsMap (M := liftedSimplicesAction Y (f x₀)) (FundamentalGroup.map f x₀)
        (liftedSimplicesMap f x₀) φ).f n (twistedChain A (liftedSimplicesAction X x₀) n s a) =
      twistedChain B (liftedSimplicesAction Y (f x₀)) n (liftedSimplexMap f x₀ s) (φ.hom a) :=
  twistedChainsMap_twistedChain (L := liftedSimplicesAction X x₀)
    (M := liftedSimplicesAction Y (f x₀)) (FundamentalGroup.map f x₀) (liftedSimplicesMap f x₀) φ n
    s a

/-- The identities induce the identity. -/
theorem twistedChainsMap_id :
    twistedChainsMap (A := A) (B := A) (L := L) (M := L) (MonoidHom.id G) (𝟙 L) (𝟙 A) =
      𝟙 (twistedChains A L) :=
  (eq_twistedChainsMap _ _ _ _ fun _ _ _ => rfl).symm

/-- Composites induce composites. -/
theorem twistedChainsMap_comp {K : Type u} [Group K] {C : Rep.{u} k K}
    {N : SimplicialObject (Action (Type u) K)} (e : G →* H) (θ : L ⟶ M ⋙ Action.res (Type u) e)
    (φ : A ⟶ Rep.res e B) (e' : H →* K) (θ' : M ⟶ N ⋙ Action.res (Type u) e')
    (φ' : B ⟶ Rep.res e' C) :
    twistedChainsMap e θ φ ≫ twistedChainsMap e' θ' φ' =
      twistedChainsMap (A := A) (B := C) (L := L) (M := N) (e'.comp e)
        (θ ≫ Functor.whiskerRight θ' (Action.res (Type u) e))
        (φ ≫ (Rep.resFunctor e).map φ') :=
  eq_twistedChainsMap _ _ _ _ fun n x a =>
    (congrArg _ (twistedChainsMap_twistedChain e θ φ n x a)).trans
      (twistedChainsMap_twistedChain e' θ' φ' n _ _)

/-- Multiplication of the coefficients by a scalar induces multiplication by that scalar. -/
theorem twistedChainsMap_smul (r : k) :
    twistedChainsMap (A := A) (B := A) (L := L) (M := L) (MonoidHom.id G) (𝟙 L) (r • 𝟙 A) =
      r • 𝟙 (twistedChains A L) := by
  refine (eq_twistedChainsMap _ _ _ _ fun n x a => ?_).symm
  exact ((twistedChain A L n x).map_smul r a).symm

end Published3.TwistedChainsMapSanity

end

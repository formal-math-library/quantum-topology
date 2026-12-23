/-
Tests of the change of coefficients for chains with twisted coefficients.
-/
import Canon.Lemmas.Links3.TwistedHomology.Lifted
import Canon.Lemmas.Links3.TwistedHomology.MapHomology
import Canon.Published3.TwistedHomology.Coefficients
import Canon.Published3.TwistedHomology.Map

/-!
# Change of coefficients, tested

The value on the classes of simplices with coefficients; the map that a continuous map of spaces
induces; composites; over one ring, the map is the one that a map of representations induces; the
class of a cycle goes to the class of its image.
-/

namespace Published3.TwistedCoefficientsSanity

universe u

open CategoryTheory Opposite Simplicial AlgebraicTopology Published3.TwistedHomology

variable {k k' G G' : Type u} [CommRing k] [CommRing k'] [Group G] [Group G']
  {A : Rep.{u} k G} {A' : Rep.{u} k' G'} {L : SimplicialObject (Action (Type u) G)}
  {L' : SimplicialObject (Action (Type u) G')}

/-- The class of `x ⊗ a` goes to the class of `θ x ⊗ φ a`. -/
theorem twistedCoefficientMap_twistedChain (σ : k →+* k') (e : G →* G')
    (θ : L ⟶ L' ⋙ Action.res (Type u) e) (φ : A.V →ₛₗ[σ] A'.V)
    (hφ : ∀ g a, φ (A.ρ g a) = A'.ρ (e g) (φ a)) (n : ℕ) (x : (L.obj (op ⦋n⦌)).V) (a : A.V) :
    (twistedCoefficientMap σ e θ φ hφ).f n (twistedChain A L n x a) =
      twistedChain A' L' n ((θ.app (op ⦋n⦌)).hom x) (φ a) :=
  twistedChainsDesc_f_twistedChain _ _ _ n x a

/-- **Continuous maps.**  Let `f : X → Y` be a continuous map, and `φ : A → A'` an additive map of
representations of the fundamental groups with `φ(c a) = σ(c) φ(a)` and `φ(g a) = f_*(g) φ(a)`.  The
simplices of the universal covering of `X` are the pairs `(s, c)` of a singular simplex `s` of `X`
and a class `c` of paths from the base point to its vertex `0`.  The map that `f` and `φ` induce
sends the class of `(s, c) ⊗ a` to the class of `(f s, f c) ⊗ φ(a)`. -/
theorem twistedCoefficientMap_continuousMap {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (x₀ : X) {A : Rep.{u} k (FundamentalGroup X x₀)}
    {A' : Rep.{u} k' (FundamentalGroup Y (f x₀))} (σ : k →+* k') (φ : A.V →ₛₗ[σ] A'.V)
    (hφ : ∀ g a, φ (A.ρ g a) = A'.ρ (FundamentalGroup.map f x₀ g) (φ a)) (n : ℕ)
    (s : LiftedSimplex X x₀ (op ⦋n⦌)) (a : A.V) :
    (twistedCoefficientMap (L' := liftedSimplicesAction Y (f x₀)) σ (FundamentalGroup.map f x₀)
        (liftedSimplicesMap f x₀) φ hφ).f n (twistedChain A (liftedSimplicesAction X x₀) n s a) =
      twistedChain A' (liftedSimplicesAction Y (f x₀)) n (liftedSimplexMap f x₀ s) (φ a) :=
  twistedCoefficientMap_twistedChain (L := liftedSimplicesAction X x₀)
    (L' := liftedSimplicesAction Y (f x₀)) σ (FundamentalGroup.map f x₀) (liftedSimplicesMap f x₀) φ
    hφ n s a

/-- Composites induce composites. -/
theorem twistedCoefficientMap_comp {k'' G'' : Type u} [CommRing k''] [Group G'']
    {A'' : Rep.{u} k'' G''} {L'' : SimplicialObject (Action (Type u) G'')} {σ : k →+* k'}
    {σ' : k' →+* k''} {σ'' : k →+* k''} [RingHomCompTriple σ σ' σ''] (e : G →* G')
    (θ : L ⟶ L' ⋙ Action.res (Type u) e) (φ : A.V →ₛₗ[σ] A'.V)
    (hφ : ∀ g a, φ (A.ρ g a) = A'.ρ (e g) (φ a)) (e' : G' →* G'')
    (θ' : L' ⟶ L'' ⋙ Action.res (Type u) e') (φ' : A'.V →ₛₗ[σ'] A''.V)
    (hφ' : ∀ g a, φ' (A'.ρ g a) = A''.ρ (e' g) (φ' a)) (n : ℕ) (y : (twistedChains A L).X n) :
    (twistedCoefficientMap σ' e' θ' φ' hφ').f n ((twistedCoefficientMap σ e θ φ hφ).f n y) =
      (twistedCoefficientMap (A' := A'') (L' := L'') σ'' (e'.comp e)
        (θ ≫ Functor.whiskerRight θ' (Action.res (Type u) e)) (φ'.comp φ)
        fun g a => (congrArg φ' (hφ g a)).trans (hφ' (e g) (φ a))).f n y := by
  let f : (twistedChains A L).X n →ₗ[k]
      (ModuleCat.restrictScalars.{u} σ'').obj ((twistedChains A'' L'').X n) :=
    { toFun := fun y =>
        (twistedCoefficientMap σ' e' θ' φ' hφ').f n ((twistedCoefficientMap σ e θ φ hφ).f n y)
      map_add' := fun x y => (congrArg _ (map_add _ x y)).trans (map_add _ _ _)
      map_smul' := fun c x => by
        refine (congrArg ((twistedCoefficientMap σ' e' θ' φ' hφ').f n)
          (map_smul ((twistedCoefficientMap σ e θ φ hφ).f n).hom c x)).trans
            ((map_smul ((twistedCoefficientMap σ' e' θ' φ' hφ').f n).hom (σ c) _).trans ?_)
        exact congrArg (fun r : k'' => r • (show (twistedChains A'' L'').X n from
          (twistedCoefficientMap σ' e' θ' φ' hφ').f n ((twistedCoefficientMap σ e θ φ hφ).f n x)))
            RingHomCompTriple.comp_apply }
  refine LinearMap.congr_fun (twistedChains_lhom_ext (f := f) (g := (ModuleCat.Hom.hom
    ((twistedCoefficientMap (A' := A'') (L' := L'') σ'' (e'.comp e)
      (θ ≫ Functor.whiskerRight θ' (Action.res (Type u) e)) (φ'.comp φ) _).f n))) fun x a => ?_) y
  exact ((congrArg _ (twistedCoefficientMap_twistedChain σ e θ φ hφ n x a)).trans
    (twistedCoefficientMap_twistedChain σ' e' θ' φ' hφ' n _ _)).trans
      (twistedCoefficientMap_twistedChain (A' := A'') (L' := L'') σ'' (e'.comp e)
        (θ ≫ Functor.whiskerRight θ' (Action.res (Type u) e)) (φ'.comp φ) _ n x a).symm

/-- Over one ring, the map is the map of chains that the map of representations induces. -/
theorem twistedCoefficientMap_id {B : Rep.{u} k G'} (e : G →* G')
    (θ : L ⟶ L' ⋙ Action.res (Type u) e) (φ : A ⟶ Rep.res e B)
    (hφ : ∀ g a, φ.hom.toLinearMap (A.ρ g a) = B.ρ (e g) (φ.hom.toLinearMap a)) (n : ℕ)
    (y : (twistedChains A L).X n) :
    (twistedCoefficientMap (A' := B) (RingHom.id k) e θ φ.hom.toLinearMap hφ).f n y =
      (twistedChainsMap e θ φ).f n y := by
  let f : (twistedChains A L).X n →ₗ[k] (twistedChains B L').X n :=
    { toFun := fun y =>
        (twistedCoefficientMap (A' := B) (RingHom.id k) e θ φ.hom.toLinearMap hφ).f n y
      map_add' := fun x y => map_add _ x y
      map_smul' := fun c x => map_smul _ c x }
  have h : f = ((twistedChainsMap e θ φ).f n).hom := twistedChains_lhom_ext fun x a => by
    have h' : (twistedChainsMap e θ φ).f n (twistedChain A L n x a) =
        twistedChain B L' n ((θ.app (op ⦋n⦌)).hom x) (φ.hom a) :=
      twistedChainsDesc_f_twistedChain _ _ _ n x a
    exact (twistedCoefficientMap_twistedChain (A' := B) (RingHom.id k) e θ φ.hom.toLinearMap hφ n x
      a).trans h'.symm
  exact LinearMap.congr_fun h y

/-- The class of a cycle `z` goes to the class of the cycle `w` that is the image of `z`. -/
theorem twistedHomologyCoefficientMap_homologyπ (σ : k →+* k') (e : G →* G')
    (θ : L ⟶ L' ⋙ Action.res (Type u) e) (φ : A.V →ₛₗ[σ] A'.V)
    (hφ : ∀ g a, φ (A.ρ g a) = A'.ρ (e g) (φ a)) (n : ℕ) (z : (twistedChains A L).cycles n)
    (w : (twistedChains A' L').cycles n)
    (h : (twistedChains A' L').iCycles n w =
      (twistedCoefficientMap σ e θ φ hφ).f n ((twistedChains A L).iCycles n z)) :
    twistedHomologyCoefficientMap σ e θ φ hφ n ((twistedChains A L).homologyπ n z) =
      (twistedChains A' L').homologyπ n w :=
  HomologicalComplex.homologyMap_restrictScalars_homologyπ σ
    (twistedCoefficientMap σ e θ φ hφ) n z w h

end Published3.TwistedCoefficientsSanity

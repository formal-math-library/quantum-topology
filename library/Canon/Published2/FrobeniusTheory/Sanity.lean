/-
Tests for the theory of a commutative Frobenius algebra on surfaces given by their components.
-/
import Canon.Bordism.TwoDim.FrobeniusTheory
import Canon.Lemmas.Links2.ArcAlgebra.Labels
import Canon.Published2.FrobeniusTheory

/-!
# Tests for the maps of surfaces

* The pair of pants, the disc and the reversed ones give the product, the unit, the coproduct and
  the trace; cylinders give the identity.
* The maps compose as surfaces are glued, and disjoint unions give tensor products.
* The same maps belong to the three generating surfaces in the theory `BordismB.TQFT.ofFrobenius`
  on manifolds.
* For Khovanov's algebra the maps are those of `KhovanovArc.surfaceMap`; the sphere and the torus
  have the values zero and two.
-/

namespace Published2.FrobeniusTheory.Sanity

open scoped TensorProduct DualNumber
open PiTensorProduct (tprod)

section General

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Coalgebra R A]
  [FrobeniusAlgebra R A]

/-- **The pair of pants** gives the product. -/
theorem surfaceMap_pants (a b : A) :
    surfaceMap R A (fun _ : Fin 2 => ()) (fun _ : Unit => ()) 0 (tprod R ![a, b]) =
      tprod R fun _ => a * b := by
  refine (FrobeniusAlgebra.stateSum_tprod_of_unique R A _ _ _ _).trans ?_
  simp

/-- **The disc** gives the unit. -/
theorem surfaceMap_disc :
    surfaceMap R A (Empty.elim : Empty → Unit) (fun _ : Unit => ()) 0 (tprod R Empty.elim) =
      tprod R fun _ => 1 := by
  refine (FrobeniusAlgebra.stateSum_tprod_of_unique R A _ _ _ _).trans ?_
  simp

/-- **The reversed disc** gives the trace. -/
theorem surfaceMap_reversedDisc (a : A) :
    PiTensorProduct.isEmptyEquiv Empty (surfaceMap R A (fun _ : Unit => ())
      (Empty.elim : Empty → Unit) 0 (tprod R fun _ => a)) = Coalgebra.counit a := by
  refine (FrobeniusAlgebra.stateSum_of_isEmpty R A _ _ _ _).trans ?_
  simp

/-- **The reversed pair of pants** gives the coproduct. -/
theorem surfaceMap_reversedPants (a : A) :
    (PiTensorProduct.tmulEquiv R A).symm (surfaceMap R A (fun _ : Unit => ())
        (fun _ : Unit ⊕ Unit => ()) 0 (tprod R fun _ => a)) =
      TensorProduct.map
        (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Unit => A) ()).symm.toLinearMap
        (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Unit => A) ()).symm.toLinearMap
        (Coalgebra.comul a) :=
  FrobeniusAlgebra.stateSum_comul R A _ _ _

/-- **A connected closed surface** of genus `g` has the value `ε (h ^ g)`, with `h` the handle
element. -/
theorem surfaceMap_closed (g : ℕ) :
    PiTensorProduct.isEmptyEquiv Empty (surfaceMap R A (Empty.elim : Empty → Unit)
      (Empty.elim : Empty → Unit) (fun _ => g) (tprod R Empty.elim)) =
        Coalgebra.counit (FrobeniusAlgebra.handleElement R A ^ g) := by
  refine (FrobeniusAlgebra.stateSum_of_isEmpty R A _ _ _ _).trans ?_
  simp

variable {C C' C'' K K' K'' : Type*} [Fintype C] [Fintype C'] [Fintype C''] [Fintype K]
  [Fintype K'] [Fintype K''] [DecidableEq C'] [DecidableEq C''] [DecidableEq K] [DecidableEq K']
  [DecidableEq K'']

/-- **Cylinders** give the identity. -/
theorem surfaceMap_cylinder [DecidableEq C] : surfaceMap R A (id : C → C) id 0 = LinearMap.id := by
  refine (FrobeniusAlgebra.stateSum_of_bijective R A (id : C → C) id (Equiv.refl C)
    Function.bijective_id fun _ => rfl).trans ?_
  ext
  simp

/-- **Gluing.** The composite of the maps of two surfaces with the components `K` and `K'` is the
map of the glued surface.  Its components `K''` are the classes of components that are joined by
seams, and the genus of a component is the sum of the genera of its parts and of the number of
independent loops in the graph of the parts and seams. -/
theorem surfaceMap_comp (ι : C → K) (ο : C' → K) (g : K → ℕ) (ι' : C' → K') (ο' : C'' → K')
    (g' : K' → ℕ) (κ : K ⊕ K' → K'') (g'' : K'' → ℕ)
    (hκ : ∀ e, κ (Sum.inl (ο e)) = κ (Sum.inr (ι' e))) (hsurj : Function.Surjective κ)
    (hconn : ∀ a b, κ a = κ b →
      Relation.EqvGen (fun a b => ∃ e, a = Sum.inl (ο e) ∧ b = Sum.inr (ι' e)) a b)
    (hg : ∀ c, g'' c + Fintype.card {v // κ v = c} =
      ∑ v with κ v = c, Sum.elim g g' v + Fintype.card {e // κ (Sum.inl (ο e)) = c} + 1) :
    surfaceMap R A ι' ο' g' ∘ₗ surfaceMap R A ι ο g =
      surfaceMap R A (fun i => κ (Sum.inl (ι i))) (fun o => κ (Sum.inr (ο' o))) g'' :=
  FrobeniusAlgebra.stateSum_comp R A ι ο g ι' ο' g' κ g'' hκ hsurj hconn hg

end General

/-- **The theory on manifolds.** The theory `F_A` on closed one-manifolds and bordisms gives the
same maps to the pair of pants, the disc and the reversed disc. -/
theorem exists_linearEquiv_ofFrobenius {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    [Coalgebra R A] [FrobeniusAlgebra R A] [Module.Finite R A] [Module.Projective R A]
    (h : Function.Bijective ((LinearMap.mul R A).compr₂ Coalgebra.counit)) :
    ∃ φ : (BordismB.TQFT.ofFrobenius R A Coalgebra.counit h).obj BordismB.circle ≃ₗ[R] A,
      (∀ x y, surfaceMap R A (fun _ : Fin 2 => ()) (fun _ : Unit => ()) 0 (tprod R ![φ x, φ y]) =
        tprod R fun _ => φ ((BordismB.TQFT.ofFrobenius R A Coalgebra.counit h).circleMul
          (x ⊗ₜ[R] y))) ∧
      (surfaceMap R A (Empty.elim : Empty → Unit) (fun _ : Unit => ()) 0 (tprod R Empty.elim) =
        tprod R fun _ => φ ((BordismB.TQFT.ofFrobenius R A Coalgebra.counit h).circleUnit 1)) ∧
      ∀ x, PiTensorProduct.isEmptyEquiv Empty (surfaceMap R A (fun _ : Unit => ())
        (Empty.elim : Empty → Unit) 0 (tprod R fun _ => φ x)) =
          (BordismB.TQFT.ofFrobenius R A Coalgebra.counit h).circleCounit x := by
  obtain ⟨φ, h1, h2, h3⟩ := (BordismB.TQFT.exists_hasCircleAlgebra R A Coalgebra.counit h).choose_spec
  refine ⟨φ, fun x y => ?_, ?_, fun x => ?_⟩
  · rw [surfaceMap_pants]
    exact congrArg (fun z => tprod R fun _ => z) (h1 x y).symm
  · rw [surfaceMap_disc]
    exact congrArg (fun z => tprod R fun _ => z) h2.symm
  · rw [surfaceMap_reversedDisc]
    exact (h3 x).symm

section Khovanov

attribute [local instance] KhovanovB.coalgebra KhovanovB.frobeniusAlgebra_coalgebra

/-- **Khovanov's theory.** For the Frobenius algebra `ℤ[X]/(X²)` the map of a surface is the one of
`KhovanovArc.surfaceMap`, in the basis of the labellings of circles by `1` and `X`. -/
theorem surfaceMap_labelling {C C' K : Type} [Fintype C] [Fintype C'] [Fintype K] [DecidableEq C]
    [DecidableEq C'] [DecidableEq K] (ι : C → K) (ο : C' → K) (g : K → ℕ) (ℓ : C → Bool) :
    surfaceMap ℤ ℤ[ε] ι ο g (tprod ℤ fun x => if ℓ x then ε else 1) =
      ∑ ℓ' : C' → Bool, KhovanovArc.surfaceMap ι ο g (Pi.single ℓ 1) ℓ' •
        tprod ℤ fun y => if ℓ' y then ε else 1 := by
  refine (ArcAlgebra.stateSum_pure ι ο g ℓ).trans (Finset.sum_congr rfl fun ℓ' _ =>
    congrArg (· • LabelTensor.pure ℓ') ?_)
  simp [KhovanovArc.surfaceMap, KhovanovArc.surfaceCoeff]

/-- **The torus** has the value two in Khovanov's theory. -/
theorem surfaceMap_torus :
    PiTensorProduct.isEmptyEquiv Empty (surfaceMap ℤ ℤ[ε] (Empty.elim : Empty → Unit)
      (Empty.elim : Empty → Unit) (fun _ => 1) (tprod ℤ Empty.elim)) = 2 := by
  rw [surfaceMap_closed, ArcAlgebra.handleElement_eq]
  simpa [KhovanovArc.pieceValue] using ArcAlgebra.counit_pow_mul_pow 1 0

/-- **The sphere** has the value zero in Khovanov's theory. -/
theorem surfaceMap_sphere :
    PiTensorProduct.isEmptyEquiv Empty (surfaceMap ℤ ℤ[ε] (Empty.elim : Empty → Unit)
      (Empty.elim : Empty → Unit) (fun _ => 0) (tprod ℤ Empty.elim)) = 0 := by
  rw [surfaceMap_closed, ArcAlgebra.handleElement_eq]
  simpa [KhovanovArc.pieceValue] using ArcAlgebra.counit_pow_mul_pow 0 0

end Khovanov

end Published2.FrobeniusTheory.Sanity

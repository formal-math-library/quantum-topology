import Canon.Lemmas.Links3.CharacterStack.RepresentationRings
import Canon.Published3.CharacterStack.UniversalRepresentation
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for the universal representation of a group

* Every homomorphism is the image of the universal representation under one map of algebras.
* For the points of an algebraic group of matrices the universal representation is the one by the
  matrices of coordinates.
* The universal representation of the infinite cyclic group is not trivial, although over the base
  ring there may be trivial representations only.
-/

namespace Published3.CharacterStack.UniversalRepresentationSanity

open AffineGroup RepAlgebra Matrix.GeneralLinearGroup

universe u v w

/-- Every homomorphism is the image of the universal representation under one map of algebras. -/
theorem existsUnique_map_universalRep {k : Type u} [CommRing k] {H : Type v} [CommRing H]
    [HopfAlgebra k H] {Γ : Type w} [Group Γ] {R : Type (max u v w)} [CommRing R] [Algebra k R]
    (ρ : Γ →* Points k H R) :
    ∃! f : RepAlgebra k H Γ →ₐ[k] R, ∀ γ, Points.map f (universalRep γ) = ρ γ :=
  ⟨eval ρ, map_eval_coordHom ρ, fun _ hf => algHom_ext fun γ h =>
    (congrArg (fun g => Points.hom g h) (hf γ)).trans (eval_coord ρ γ h).symm⟩

/-- The square root of one in characteristic two has a representation by a function that is not
constant. -/
theorem universalRep_ne_one : universalRep (k := ZMod 2)
    (H := MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) (Multiplicative.ofAdd (1 : ℤ)) ≠ 1 := by
  intro h
  obtain ⟨f, hf, -⟩ := existsUnique_map_universalRep
    (zpowersHom _ (Points.of (AlgHom.id (ZMod 2)
      (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))))))
  have h1 := hf (Multiplicative.ofAdd 1)
  rw [h, map_one, zpowersHom_apply, toAdd_ofAdd, zpow_one] at h1
  have h2 : algebraMap (ZMod 2) _ (Coalgebra.counit (R := ZMod 2)
      (MonoidAlgebra.of (ZMod 2) (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1))) =
        MonoidAlgebra.of (ZMod 2) (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1) :=
    congrArg (fun g => Points.hom g (MonoidAlgebra.of _ _ (Multiplicative.ofAdd 1))) h1
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.counit_single, CommSemiring.counit_apply, map_one] at h2
  exact absurd (MonoidAlgebra.of_injective ((map_one _).trans h2)) (by decide)

/-- For an algebraic group of matrices the representation algebra is that by the matrix entries, and
the universal representation is that by the matrices of coordinates. -/
theorem exists_algEquiv_representationAlgebra {n k Γ H : Type u} [Fintype n] [DecidableEq n]
    [Field k] [Group Γ] [CommRing H] [HopfAlgebra k H] (G : Subgroup (GL n k))
    (e : ∀ (A : Type u) [CommRing A] [Algebra k A], points G A ≃* Points k H A)
    (he : ∀ (A B : Type u) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
      (M : points G A) (N : points G B), (N : GL n B) = map (f : A →+* B) M →
        e B N = Points.map f (e A M)) :
    ∃ a : RepresentationAlgebra Γ G ≃ₐ[k] RepAlgebra k H Γ, ∀ γ,
      Points.map (a : RepresentationAlgebra Γ G →ₐ[k] RepAlgebra k H Γ)
        (e _ (RepresentationAlgebra.universalRep γ)) = universalRep γ :=
  CharacterStack.exists_algEquiv_representationAlgebra G e he

end Published3.CharacterStack.UniversalRepresentationSanity

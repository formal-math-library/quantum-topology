/-
Tests for the diffeomorphisms between disjoint unions of decorated surfaces.
-/
import Canon.CGP.DecoratedSurface.Sanity
import Canon.Published2.DecoratedSurface.DiffeoOperations.Sanity
import Canon.Published2.DecoratedSurface.Sum

/-!
# Tests of `Canon.Published2.DecoratedSurface.Sum`

The disjoint union is a functor, and the associativity, the exchange and the unit are natural and
coherent.  The two disjoint unions of a marked and an unmarked sphere are different, but the exchange
is a diffeomorphism between them.
-/

namespace Published2.DecoratedSurfaceSumSanity

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CGP Manifold QuantumGroup.UnrolledSl2
open DecoratedSurface DecoratedSurfaceDiffeoOperationsSanity CGP.DecoratedSurface.Sanity

variable {r : ℕ} {R S T U S' T' U' : CGP.DecoratedSurface r}

/-- Value.  The diffeomorphisms between disjoint unions on points. -/
theorem apply_eq (f : Diffeo S T) (g : Diffeo S' T') (x : S.surface.carrier)
    (y : S'.surface.carrier) (z : U.surface.carrier) :
    (f.sum g).toDiffeomorph (Sum.inl x) = Sum.inl (f.toDiffeomorph x) ∧
      (f.sum g).toDiffeomorph (Sum.inr y) = Sum.inr (g.toDiffeomorph y) ∧
      (sumComm S S').toDiffeomorph (Sum.inl x) = Sum.inr x ∧
      (sumComm S S').toDiffeomorph (Sum.inr y) = Sum.inl y ∧
      (sumAssoc S S' U).toDiffeomorph (Sum.inl (Sum.inl x)) = Sum.inl x ∧
      (sumAssoc S S' U).toDiffeomorph (Sum.inl (Sum.inr y)) = Sum.inr (Sum.inl y) ∧
      (sumAssoc S S' U).toDiffeomorph (Sum.inr z) = Sum.inr (Sum.inr z) ∧
      (sumEmpty S).toDiffeomorph (Sum.inl x) = x :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Two diffeomorphisms out of a disjoint union agree when they agree on both sides. -/
theorem sum_ext {f g : Diffeo (S.sum S') T}
    (h : ∀ x, f.toDiffeomorph (Sum.inl x) = g.toDiffeomorph (Sum.inl x))
    (h' : ∀ x, f.toDiffeomorph (Sum.inr x) = g.toDiffeomorph (Sum.inr x)) : f = g :=
  diffeo_ext (Sum.rec h h')

/-- Property.  The disjoint union is a functor. -/
theorem sum_functor (f : Diffeo R S) (g : Diffeo S T) (f' : Diffeo U S') (g' : Diffeo S' T') :
    (Diffeo.refl S).sum (Diffeo.refl T) = Diffeo.refl (S.sum T) ∧
      (f.sum f').trans (g.sum g') = (f.trans g).sum (f'.trans g') :=
  ⟨sum_ext (fun _ => rfl) fun _ => rfl, sum_ext (fun _ => rfl) fun _ => rfl⟩

/-- Property.  The exchange is natural and its own inverse. -/
theorem sumComm_natural (f : Diffeo S T) (g : Diffeo S' T') :
    (f.sum g).trans (sumComm T T') = (sumComm S S').trans (g.sum f) ∧
      (sumComm S T).trans (sumComm T S) = Diffeo.refl (S.sum T) :=
  ⟨sum_ext (fun _ => rfl) fun _ => rfl, sum_ext (fun _ => rfl) fun _ => rfl⟩

/-- Property.  The associativity and the right unit are natural. -/
theorem sumAssoc_natural (f : Diffeo S S') (g : Diffeo T T') (h : Diffeo U U') :
    ((f.sum g).sum h).trans (sumAssoc S' T' U') = (sumAssoc S T U).trans (f.sum (g.sum h)) ∧
      (f.sum (Diffeo.refl (.empty r))).trans (sumEmpty S') = (sumEmpty S).trans f :=
  ⟨sum_ext (Sum.rec (fun _ => rfl) fun _ => rfl) fun _ => rfl,
    sum_ext (fun _ => rfl) fun x => isEmptyElim x⟩

/-- Property.  The pentagon and the hexagon. -/
theorem coherence (R S T U : CGP.DecoratedSurface r) :
    ((sumAssoc R S T).sum (Diffeo.refl U)).trans ((sumAssoc R (S.sum T) U).trans
        ((Diffeo.refl R).sum (sumAssoc S T U))) =
      (sumAssoc (R.sum S) T U).trans (sumAssoc R S (T.sum U)) ∧
    (sumAssoc R S T).trans ((sumComm R (S.sum T)).trans (sumAssoc S T R)) =
      ((sumComm R S).sum (Diffeo.refl T)).trans ((sumAssoc S R T).trans
        ((Diffeo.refl S).sum (sumComm R T))) :=
  ⟨sum_ext (Sum.rec (Sum.rec (fun _ => rfl) fun _ => rfl) fun _ => rfl) fun _ => rfl,
    sum_ext (Sum.rec (fun _ => rfl) fun _ => rfl) fun _ => rfl⟩

/-- Example.  The sphere with two marked points and the sphere without marked points have two
disjoint unions, which are different decorated surfaces: in the first the first component is the one
with marked points.  The exchange is a diffeomorphism of decorated surfaces between them. -/
theorem sum_ne_sum_and_nonempty_diffeo (V : WeightModuleB r)
    (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (hV : WeightModuleB.hasDegree r d V) :
    (polarSphere V d hV).sum (sphereEmpty r) ≠ (sphereEmpty r).sum (polarSphere V d hV) ∧
      Nonempty (Diffeo ((polarSphere V d hV).sum (sphereEmpty r))
        ((sphereEmpty r).sum (polarSphere V d hV))) := by
  refine ⟨fun h => ?_, ⟨sumComm _ _⟩⟩
  have key : ∀ D : CGP.DecoratedSurface r, D = (sphereEmpty r).sum (polarSphere V d hV) →
      ∀ i : Fin D.numComponentsB, i.1 = 0 →
        ∀ p ∈ D.marks, p.pt ∉ connectedComponent (D.base i) := by
    rintro _ rfl i hi p (⟨q, hq, rfl⟩ | ⟨q, -, rfl⟩) hmem
    · exact hq
    · obtain rfl : i = Fin.castAdd _ (0 : Fin 1) := Fin.ext hi
      obtain ⟨_, -, h1⟩ :=
        ((sphereEmpty r).connectedComponent_inl (polarSphere V d hV) bottomPole).le hmem
      exact Sum.inl_ne_inr h1
  refine key _ h (Fin.castAdd _ (0 : Fin 1)) rfl _ (Or.inl ⟨_, Or.inl rfl, rfl⟩)
    (((polarSphere V d hV).connectedComponent_inl (sphereEmpty r) bottomPole).ge
      ⟨leftPole, ?_, rfl⟩)
  have h2 : leftPole ∈ connectedComponent bottomPole := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  exact h2

end Published2.DecoratedSurfaceSumSanity

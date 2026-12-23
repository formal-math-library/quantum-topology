import Canon.Other.Proofs.TQFT.FiniteGauge.BoundaryField

/-!
# The linear map of a bordism in Dijkgraaf–Witten theory

The linear map of a bordism between the state spaces of its boundaries is the matrix of sums over
fields with prescribed boundary values, contracted with a state by the groupoid measure of the
bundles on the incoming boundary.

## Main definitions

* `Canon.FiniteGauge.IsBordismMap`;
* `Canon.FiniteGauge.IsProductState`.
-/

noncomputable section

open scoped Manifold

namespace Canon.FiniteGauge

variable {G : Type} [Group G] [Finite G] {d : ℕ} {X Y : ClosedOrientedManifold d}

/-- For even `d`, a linear map between the state spaces of the boundary of a bordism is the map
of the bordism when its value at an outgoing bundle is the sum over the classes of incoming
bundles of the mass, times the matrix element, times the value of the state, in any
trivialisations of the lines.


-/
def IsBordismMap (f : CircleCochain G (d + 1)) (W : Bordism X Y) (_hd : Even d)
    (L : (twistedStateSpace X.orientation f).1 →ₗ[ℂ] (twistedStateSpace Y.orientation f).1) :
        Prop :=
  ∀ (rep : ∀ q : IsoClasses G X.carrier, {P : PrincipalBundle G X.carrier // P.isoClass = q})
    (t : ∀ q, (rep q).1.LineChoice d X.orientation) (v : (twistedStateSpace X.orientation f).1)
    (Qout : PrincipalBundle G Y.carrier) (tout : Qout.LineChoice d Y.orientation),
    ∃ z : IsoClasses G X.carrier → ℂ, (∀ q, IsMatrixElement W f (t q) tout (z q)) ∧
      (L v).1 Qout.isoClass ⟨Qout, rfl⟩ tout =
        ∑ᶠ q, (q.mass : ℂ) * z q * v.1 q (rep q) (t q)

/-- A state of a disjoint union is the product of states of the two parts if its value at a bundle,
in a trivialisation made of trivialisations at the two restrictions, is the product of their
values.


-/
def IsProductState (f : CircleCochain G (d + 1)) (v : (twistedStateSpace X.orientation f).1)
    (w : (twistedStateSpace Y.orientation f).1)
    (u : (twistedStateSpace (X.disjointUnion Y).orientation f).1) : Prop :=
  ∀ (P : PrincipalBundle G (X.disjointUnion Y).carrier) (Q : PrincipalBundle G X.carrier)
    (R : PrincipalBundle G Y.carrier) (iQ : Q.Map P Sum.inl) (iR : R.Map P Sum.inr)
    (t : P.LineChoice d (X.disjointUnion Y).orientation) (tQ : Q.LineChoice d X.orientation)
    (tR : R.LineChoice d Y.orientation),
    (∀ q, t.label (iQ q) = tQ.label q) → (∀ r, t.label (iR r) = tR.label r) →
    t.cycle = pushChain ⟨Sum.inl, continuous_inl⟩ d tQ.cycle +
      pushChain ⟨Sum.inr, continuous_inr⟩ d tR.cycle →
    u.1 P.isoClass ⟨P, rfl⟩ t =
      v.1 Q.isoClass ⟨Q, rfl⟩ tQ * w.1 R.isoClass ⟨R, rfl⟩ tR

end Canon.FiniteGauge

end

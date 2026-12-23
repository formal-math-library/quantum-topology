import Canon.Other.Proofs.TQFT.Extended.Arcs
import Canon.Other.Proofs.TQFT.Extended.TensorFunctor

/-!
# The definition of relabellings and markings of Moore bordisms

A relabelling of a Moore bordism is a diffeomorphism to one of the same length which keeps time
and which near the two ends moves points by fixed sign-preserving bijections. A marking of a Moore
bordism is a relabelling of a cylinder to it which is the identity at the source.

## Main definitions

* `MooreBordism.idOfLength X L hL`: the cylinder on `X` of length `L`.
* `MooreBordism.Relabelling M N`: relabellings, with the identity.
* `MooreBordism.Marking K`: markings of `K`.
* `MooreBordism.endMap K`: the map of the points of the source to those of the target.
-/

open Set

noncomputable section

namespace Canon

open SignedSubmanifold

variable {ε : Type*} [InvolutiveNeg ε] {X X' Y Y' : BordismPoints ε}

namespace MooreBordism

/-- The cylinder on `X` of length `L`. -/
abbrev idOfLength (X : BordismPoints ε) (L : ℝ) (hL : 0 ≤ L) : MooreBordism X X :=
  (MooreBordism.id X).withLength L hL

/-- A relabelling from `M` to `N`, of equal lengths: mutually inverse signed maps of the prolonged
curves which keep time, with bijections of the two pairs of ends, the first map being the product
with these near either end. It is an auxiliary device by which squares are compared and built; off
the curves and points the values of its maps are arbitrary. -/
def Relabelling (M : MooreBordism X Y) (N : MooreBordism X' Y') :=
  { φ : ((ℝ × BordismAmbient → ℝ × BordismAmbient) × (ℝ × BordismAmbient → ℝ × BordismAmbient)) ×
        X.DiffeoRep X' × Y.DiffeoRep Y' //
    IsSignedMap φ.1.1 M.toSubmanifold N.toSubmanifold ∧
      IsSignedMap φ.1.2 N.toSubmanifold M.toSubmanifold ∧
      LeftInvOn φ.1.2 φ.1.1 M.toSubmanifold.carrier ∧
      LeftInvOn φ.1.1 φ.1.2 N.toSubmanifold.carrier ∧
      (∀ p ∈ M.toSubmanifold.carrier, (φ.1.1 p).1 = p.1) ∧
      M.length = N.length ∧
      ∃ δ > 0, ∀ p ∈ M.toSubmanifold.carrier,
        (p.1 < δ → φ.1.1 p = (p.1, φ.2.1.toFun p.2)) ∧
          (M.length - δ < p.1 → φ.1.1 p = (p.1, φ.2.2.toFun p.2)) }

namespace Relabelling

variable {M : MooreBordism X Y} {N : MooreBordism X' Y'}

/-- The map. -/
def toFun (φ : M.Relabelling N) : ℝ × BordismAmbient → ℝ × BordismAmbient :=
  φ.val.1.1

/-- The inverse map. -/
def invFun (φ : M.Relabelling N) : ℝ × BordismAmbient → ℝ × BordismAmbient :=
  φ.val.1.2

/-- The bijection at the source. -/
def source (φ : M.Relabelling N) : X.DiffeoRep X' :=
  φ.val.2.1

/-- The bijection at the target. -/
def target (φ : M.Relabelling N) : Y.DiffeoRep Y' :=
  φ.val.2.2

theorem isSignedMap_toFun (φ : M.Relabelling N) :
    IsSignedMap φ.toFun M.toSubmanifold N.toSubmanifold :=
  φ.property.1

theorem isSignedMap_invFun (φ : M.Relabelling N) :
    IsSignedMap φ.invFun N.toSubmanifold M.toSubmanifold :=
  φ.property.2.1

theorem left_inv (φ : M.Relabelling N) : LeftInvOn φ.invFun φ.toFun M.toSubmanifold.carrier :=
  φ.property.2.2.1

theorem right_inv (φ : M.Relabelling N) : LeftInvOn φ.toFun φ.invFun N.toSubmanifold.carrier :=
  φ.property.2.2.2.1

theorem fst_toFun (φ : M.Relabelling N) : ∀ p ∈ M.toSubmanifold.carrier, (φ.toFun p).1 = p.1 :=
  φ.property.2.2.2.2.1

theorem length_eq (φ : M.Relabelling N) : M.length = N.length :=
  φ.property.2.2.2.2.2.1

theorem exists_collar (φ : M.Relabelling N) : ∃ δ > 0, ∀ p ∈ M.toSubmanifold.carrier,
    (p.1 < δ → φ.toFun p = (p.1, φ.source.toFun p.2)) ∧
      (M.length - δ < p.1 → φ.toFun p = (p.1, φ.target.toFun p.2)) :=
  φ.property.2.2.2.2.2.2

/-- The identity. -/
protected def refl (M : MooreBordism X Y) : M.Relabelling M :=
  ⟨((id, id), .refl X, .refl Y), isSignedMap_id _, isSignedMap_id _, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, rfl, 1, one_pos, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩

@[simp]
theorem refl_toFun (M : MooreBordism X Y) : (Relabelling.refl M).toFun = id :=
  rfl

@[simp]
theorem refl_invFun (M : MooreBordism X Y) : (Relabelling.refl M).invFun = id :=
  rfl

@[simp]
theorem refl_source (M : MooreBordism X Y) : (Relabelling.refl M).source = .refl X :=
  rfl

@[simp]
theorem refl_target (M : MooreBordism X Y) : (Relabelling.refl M).target = .refl Y :=
  rfl

end Relabelling

/-- A marking of `K`: a relabelling of the cylinder on its source to `K` which fixes the points
of the source, so an identification of `K` with that cylinder which keeps time.

-/
class Marking (K : MooreBordism X Y) where
  /-- The relabelling. -/
  toRelabelling : (idOfLength X K.length K.length_nonneg).Relabelling K
  source_eq : EqOn toRelabelling.source.toFun _root_.id X.toSubmanifold.carrier

/-- The map of the source to the target along the arcs of a marked bordism. -/
def endMap (K : MooreBordism X Y) [μ : Marking K] : BordismAmbient → BordismAmbient :=
  μ.toRelabelling.target.toFun

end MooreBordism

end Canon

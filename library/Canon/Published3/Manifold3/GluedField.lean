/-
Gluing of vector fields without zeros along tori.
-/
import Canon.Published3.Manifold3.OutwardField
import Canon.Published3.Manifold3.TorusSplitting

/-!
# Gluing of Euler structures along tori

If tori split a 3-manifold into pieces, then Euler structures of the pieces can be glued.  They are
represented by vector fields without zeros that run straight towards the tori, and between the two
sides of a torus one passes from the field of one piece to that of the other by turning through the
direction of a circle on the torus.

## Main definition

* `Published3.TorusEndedManifold.TorusSplitting.IsGluedField S u v`: the vector field `v` is a
  gluing of the vector fields `u b` on the pieces.
-/

namespace Published3.TorusEndedManifold

open scoped Manifold

universe u v w x y

/-- The coordinate direction along an end: the velocity of `t ↦ torusEnd i (q, t)`. -/
noncomputable def endDirection {ι : Type v} (M : TorusEndedManifold.{u} ι) (i : ι)
    (p : (Circle × Circle) × ℝ) : TangentSpace (𝓡 3) (M.torusEnd i p) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => M.torusEnd i (p.1, t)) p.2 (1 : ℝ)

/-- The direction of the first circle at a point of an end. -/
noncomputable def circleDirection {ι : Type v} (M : TorusEndedManifold.{u} ι) (i : ι)
    (p : (Circle × Circle) × ℝ) : TangentSpace (𝓡 3) (M.torusEnd i p) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => M.torusEnd i ((Circle.exp r * p.1.1, p.1.2), p.2)) 0 (1 : ℝ)

namespace TorusSplitting

variable {κ : Type v} {β : Type x} {ι : β → Type w} {M : TorusEndedManifold.{u} κ} {σ : Type y}
  {Q : ∀ b, TorusEndedManifold.{u} (ι b)}

/-- The differential of the embedding of the pieces. -/
noncomputable def push (S : TorusSplitting M σ Q) (x : Σ b, (Q b).carrier) :
    TangentSpace (𝓡 3) x.2 →L[ℝ] TangentSpace (𝓡 3) (S.incl x) :=
  mfderiv (𝓡 3) (𝓡 3) (fun z => S.incl ⟨x.1, z⟩) x.2

/-- The outward vector field `v` on `M` is a **gluing** of the outward vector fields `u b` on the
pieces of a splitting along tori.  The fields `u b` run straight towards the tori in the collars
`T² × [-1, 1]`.  Outside the collars `v` is the field of the piece.  In the collar of a torus `v`
turns from the field of the first side to that of the second through the direction `w` of a circle
on the torus: on each side `v` is a combination of the field of this side and `w` with coefficients
that are not negative.

See more: turaev-surgery-formula-torsions-sw p.6
Convention: the source takes the coefficients `cos (π t)` and `sin (π t)`, and here all coefficients with their signs are allowed, so that `v` can be smooth; the class of `v` is the same. The circle is the first one in the coordinates of the first side. -/
structure IsGluedField (S : TorusSplitting M σ Q)
    (u : ∀ (b : β) (x : (Q b).carrier), TangentSpace (𝓡 3) x)
    (v : ∀ x : M.carrier, TangentSpace (𝓡 3) x) : Prop where
  /-- The fields of the pieces are outward. -/
  isOutwardField_piece (b : β) : (Q b).IsOutwardField (u b)
  /-- In the collars they run straight towards the tori. -/
  piece_eq (s : σ) (ε : Bool) (p : (Circle × Circle) × ℝ) (hp : -1 ≤ p.2) :
    u (S.side (.inl (s, ε))).1 ((Q _).torusEnd (S.side (.inl (s, ε))).2 p) = endDirection _ _ p
  /-- The glued field is outward. -/
  isOutwardField : M.IsOutwardField v
  /-- Outside the collars it is the field of the piece. -/
  eq_push (x : Σ b, (Q b).carrier)
    (hx : ∀ s ε p, unionEnd Q (S.side (.inl (s, ε))) p = x → p.2 ≤ -1) :
    v (S.incl x) = S.push x (u x.1 x.2)
  /-- In the collars it turns through the direction of the circle. -/
  exists_eq_push (s : σ) (p : (Circle × Circle) × ℝ) (hp : |p.2| ≤ 1) :
    ∃ a b : ℝ, (p.2 ≤ 0 → 0 ≤ a) ∧ (0 ≤ p.2 → a ≤ 0) ∧ 0 ≤ b ∧
      v (S.incl (unionEnd Q (S.side (.inl (s, false))) p)) =
        S.push (unionEnd Q (S.side (.inl (s, false))) p)
          (a • endDirection (Q _) _ p + b • circleDirection (Q _) _ p)

end TorusSplitting

end Published3.TorusEndedManifold

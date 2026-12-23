import Canon.Other.Proofs.Lemmas.TQFT.Extended.TrackSurface
import Canon.Other.Proofs.TQFT.Extended.Bicategory

/-!
# Diffeomorphisms of 1-bordisms as 2-morphisms

A diffeomorphism between two Moore bordisms with the same ends which, far out in time, moves
points in time alone gives a 2-morphism: the one class of 2-bordisms to which the cylinder on the
first bordism is diffeomorphic along the identity and the diffeomorphism.

## Main definitions

* `TwoCell.ofDiffeo φ h`: the 2-morphism of a diffeomorphism of bordisms.
-/

open Set CategoryTheory

noncomputable section

namespace Canon.TwoCell

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X Y : BordismPoints ε} {M N : MooreBordism X Y}

/-- There is one class of 2-bordisms to which the cylinder on `M` is diffeomorphic along the
identity of `M` and a diffeomorphism to `N` which far out moves points in time alone. -/
theorem existsUnique_along (φ : M.Diffeo N)
    (h : ∃ R, ∀ p ∈ M.toSubmanifold.carrier, R < |p.1| → (φ.toFun p).2 = p.2) :
    ∃! θ : M ⟶ N, ∃ S : TwoBordism M N, TwoCell.mk S = θ ∧
      TwoBordism.IsDiffeomorphicAlong (MooreBordism.Diffeo.refl M) φ (TwoBordism.id M) S := by
  obtain ⟨S, hS⟩ := TwoBordism.exists_isDiffeomorphicAlong φ h
  refine ⟨TwoCell.mk S, ⟨S, rfl, hS⟩, ?_⟩
  rintro _ ⟨T, rfl, hT⟩
  exact TwoCell.mk_eq_mk_iff.2 ((hT.symm.trans hS).isEquivalent (fun _ _ => rfl)
    fun _ hq => φ.right_inv hq)

/-- An isomorphism of 1-bordisms turned into a 2-morphism: for a diffeomorphism `φ` from `M` to
`N` over the identities of their ends, the class of the 2-bordisms to which the cylinder on `M` is
diffeomorphic along the identity of `M` and `φ`.



-/
def ofDiffeo (φ : M.Diffeo N)
    (h : ∃ R, ∀ p ∈ M.toSubmanifold.carrier, R < |p.1| → (φ.toFun p).2 = p.2) : M ⟶ N :=
  (existsUnique_along φ h).choose

/-- The 2-morphism of a diffeomorphism is the class of such a 2-bordism. -/
theorem exists_rep_ofDiffeo (φ : M.Diffeo N)
    (h : ∃ R, ∀ p ∈ M.toSubmanifold.carrier, R < |p.1| → (φ.toFun p).2 = p.2) :
    ∃ S : TwoBordism M N, TwoCell.mk S = ofDiffeo φ h ∧
      TwoBordism.IsDiffeomorphicAlong (MooreBordism.Diffeo.refl M) φ (TwoBordism.id M) S :=
  (existsUnique_along φ h).choose_spec.1

end Canon.TwoCell

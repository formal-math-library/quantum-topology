import Canon.Other.Proofs.Lemmas.TQFT.Extended.SignedGlue
import Canon.Other.Proofs.TQFT.Extended.OneBordism

/-!
# Diffeomorphisms of Moore bordisms

Two signed submanifolds of a real vector space, running out to infinity in the directions `±e`,
are compared by signed diffeomorphisms which far enough out in either direction commute with
translation along `e`. For the prolonged curves of two Moore bordisms these are the diffeomorphisms
which induce bijections of the sources and of the targets and shift each end line by some time; the
ends of the two bordisms may differ.

## Main definitions

* `IsShiftAtEnds π e f S`: far out at both ends of `π`, the map `f` commutes with translation
  along `e` and stays far out.
* `SignedSubmanifold.EndShiftDiffeo π e M N`: diffeomorphisms from `M` to `N` which commute with
  translation along `e` far out at both ends of `π`.
* `MooreBordism.Diffeo M N`: these for the prolonged curves of two bordisms, with `refl`, `symm`
  and `trans`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon

/-- On `S`, far out at both ends of the function `π`, the map `f` goes far out at the same end and
commutes with translation along `e` outwards. -/
def IsShiftAtEnds {V : Type*} [AddCommGroup V] [Module ℝ V] (π : V → ℝ) (e : V) (f : V → V)
    (S : Set V) : Prop :=
  ∀ R', ∃ R, ∀ p ∈ S,
    (R < π p → R' < π (f p) ∧ ∀ a : ℝ, 0 ≤ a → f (p + a • e) = f p + a • e) ∧
      (π p < -R → π (f p) < -R' ∧ ∀ a : ℝ, a ≤ 0 → f (p + a • e) = f p + a • e)

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {π : V → ℝ} {e : V} {f g : V → V} {S T : Set V}

theorem isShiftAtEnds_id (π : V → ℝ) (e : V) (S : Set V) : IsShiftAtEnds π e id S :=
  fun R' => ⟨R', fun _ _ => ⟨fun h => ⟨h, fun _ _ => rfl⟩, fun h => ⟨h, fun _ _ => rfl⟩⟩⟩

theorem IsShiftAtEnds.comp (hg : IsShiftAtEnds π e g T) (hf : IsShiftAtEnds π e f S)
    (hST : MapsTo f S T) : IsShiftAtEnds π e (g ∘ f) S := by
  intro R''
  obtain ⟨R', hg'⟩ := hg R''
  obtain ⟨R, hf'⟩ := hf R'
  refine ⟨R, fun p hp => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := (hf' p hp).1 h
    obtain ⟨h3, h4⟩ := (hg' (f p) (hST hp)).1 h1
    exact ⟨h3, fun a ha => by simp [h2 a ha, h4 a ha]⟩
  · obtain ⟨h1, h2⟩ := (hf' p hp).2 h
    obtain ⟨h3, h4⟩ := (hg' (f p) (hST hp)).2 h1
    exact ⟨h3, fun a ha => by simp [h2 a ha, h4 a ha]⟩

end

/-- A diffeomorphism from the signed submanifold `M` to `N` commuting with translation along `e` far
out at both ends of the function `π`: mutually inverse signed maps, each shifting at both ends.
This does not make it one translation far out: it may carry one end line to another and shift each
by an amount of its own.

-/
structure SignedSubmanifold.EndShiftDiffeo {ε : Type*} [InvolutiveNeg ε] {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (π : V → ℝ) (e : V)
    (M N : SignedSubmanifold ε d V) where
  /-- The map. -/
  toFun : V → V
  /-- The inverse map. -/
  invFun : V → V
  isSignedMap_toFun : IsSignedMap toFun M N
  isSignedMap_invFun : IsSignedMap invFun N M
  left_inv : LeftInvOn invFun toFun M.carrier
  right_inv : LeftInvOn toFun invFun N.carrier
  shift_toFun : IsShiftAtEnds π e toFun M.carrier
  shift_invFun : IsShiftAtEnds π e invFun N.carrier

variable {ε : Type*} [InvolutiveNeg ε] {X Y X' Y' X'' Y'' : BordismPoints ε}

namespace MooreBordism

/-- The diffeomorphisms of the prolonged curves of `M` and `N`, bordisms with possibly different
ends, which far out at both ends commute with translation in time. -/
abbrev Diffeo (M : MooreBordism X Y) (N : MooreBordism X' Y') :=
  SignedSubmanifold.EndShiftDiffeo Prod.fst ((1, 0) : ℝ × BordismAmbient) M.toSubmanifold
    N.toSubmanifold

namespace Diffeo

variable {M : MooreBordism X Y} {N : MooreBordism X' Y'} {P : MooreBordism X'' Y''}

/-- The identity. -/
@[simps]
protected def refl (M : MooreBordism X Y) : M.Diffeo M where
  toFun := id
  invFun := id
  isSignedMap_toFun := SignedSubmanifold.isSignedMap_id _
  isSignedMap_invFun := SignedSubmanifold.isSignedMap_id _
  left_inv _ _ := rfl
  right_inv _ _ := rfl
  shift_toFun := isShiftAtEnds_id _ _ _
  shift_invFun := isShiftAtEnds_id _ _ _

/-- The inverse. -/
@[simps]
protected def symm (φ : M.Diffeo N) : N.Diffeo M where
  toFun := φ.invFun
  invFun := φ.toFun
  isSignedMap_toFun := φ.isSignedMap_invFun
  isSignedMap_invFun := φ.isSignedMap_toFun
  left_inv := φ.right_inv
  right_inv := φ.left_inv
  shift_toFun := φ.shift_invFun
  shift_invFun := φ.shift_toFun

/-- The composite: first `φ`, then `ψ`. -/
@[simps]
protected def trans (φ : M.Diffeo N) (ψ : N.Diffeo P) : M.Diffeo P where
  toFun := ψ.toFun ∘ φ.toFun
  invFun := φ.invFun ∘ ψ.invFun
  isSignedMap_toFun := ψ.isSignedMap_toFun.comp φ.isSignedMap_toFun
  isSignedMap_invFun := φ.isSignedMap_invFun.comp ψ.isSignedMap_invFun
  left_inv p hp := by simp [ψ.left_inv (φ.isSignedMap_toFun.1 hp), φ.left_inv hp]
  right_inv p hp := by simp [φ.right_inv (ψ.isSignedMap_invFun.1 hp), ψ.right_inv hp]
  shift_toFun := ψ.shift_toFun.comp φ.shift_toFun φ.isSignedMap_toFun.1
  shift_invFun := φ.shift_invFun.comp ψ.shift_invFun ψ.isSignedMap_invFun.1

/-- The inverses of two diffeomorphisms with the same values have the same values. -/
theorem eqOn_invFun {φ φ' : M.Diffeo N} (h : EqOn φ.toFun φ'.toFun M.toSubmanifold.carrier) :
    EqOn φ.invFun φ'.invFun N.toSubmanifold.carrier := fun q hq => by
  have h1 := h (φ'.isSignedMap_invFun.1 hq)
  rw [φ'.right_inv hq] at h1
  calc φ.invFun q = φ.invFun (φ.toFun (φ'.invFun q)) := by rw [h1]
    _ = φ'.invFun q := φ.left_inv (φ'.isSignedMap_invFun.1 hq)

/-- A diffeomorphism between identical curves given by the identity, whatever the lengths. -/
@[simps]
def ofEq {N : MooreBordism X Y} (h : M.toSubmanifold = N.toSubmanifold) : M.Diffeo N where
  toFun := id
  invFun := id
  isSignedMap_toFun := h ▸ SignedSubmanifold.isSignedMap_id _
  isSignedMap_invFun := h ▸ SignedSubmanifold.isSignedMap_id _
  left_inv _ _ := rfl
  right_inv _ _ := rfl
  shift_toFun := isShiftAtEnds_id _ _ _
  shift_invFun := isShiftAtEnds_id _ _ _

end Diffeo

end MooreBordism

end Canon

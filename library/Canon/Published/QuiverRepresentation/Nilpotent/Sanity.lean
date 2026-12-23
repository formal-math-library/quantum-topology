/-
Tests for nilpotent representations of a quiver.
-/
import Canon.Published.QuiverRepresentation.Nilpotent
import Canon.Lemmas.Links.QuiverRepresentation.LoopAndRay
import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Tests for `Published.QuiverRepresentation.IsNilpotent`

A representation of the quiver with one vertex and one loop is an endomorphism of a module; it is a
nilpotent representation exactly when the endomorphism is nilpotent. On a quiver without long paths
every representation is nilpotent; on an infinite ray the representation with the identity at every
arrow is not. If the paths of `N` arrows act by zero, so do all longer ones, and nilpotency passes
to isomorphic representations.
-/

namespace Published.QuiverRepresentation

open CategoryTheory

variable {k : Type*} [Ring k]

/-- The representation of one loop given by an endomorphism is nilpotent exactly when the
endomorphism is. -/
theorem isNilpotent_loopRep {V : Type*} [AddCommGroup V] [Module k V] (φ : V →ₗ[k] V) :
    IsNilpotent (loopRep V φ) ↔ _root_.IsNilpotent φ := by
  constructor
  · rintro ⟨N, hN⟩
    obtain ⟨p, hp⟩ := exists_loop_path N
    have h := (loopRep_map φ p).symm.trans (hN _ _ p hp)
    rw [hp] at h
    exact ⟨N, congrArg ModuleCat.Hom.hom h⟩
  · rintro ⟨N, hN⟩
    refine ⟨N, fun a b p hp => (loopRep_map φ p).trans ?_⟩
    rw [hp, hN]
    rfl

/-- The identity of the rational numbers is no nilpotent representation of the loop. -/
theorem not_isNilpotent_id : ¬ IsNilpotent (loopRep ℚ (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) := by
  rw [isNilpotent_loopRep]
  exact not_isNilpotent_one

/-- The endomorphism `(x, y) ↦ (0, x)` gives a nilpotent representation of the loop. -/
theorem isNilpotent_shift :
    IsNilpotent (loopRep (ℚ × ℚ) (LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ)) :=
  (isNilpotent_loopRep _).2 ⟨2, by ext <;> simp [pow_two]⟩

/-- If the paths of a quiver have fewer than `N` arrows, then all its representations are
nilpotent. -/
theorem isNilpotent_of_length_lt {Q : Type*} [Quiver Q] (N : ℕ)
    (h : ∀ (a b : Q) (p : Quiver.Path a b), p.length < N) (M : Paths Q ⥤ ModuleCat k) :
    IsNilpotent M :=
  ⟨N, fun a b p hp => absurd hp (h a b p).ne⟩

/-- The representation of the infinite ray with the identity at every arrow is not nilpotent,
although between two vertices there is at most one path. -/
theorem not_isNilpotent_rayRep : ¬ IsNilpotent rayRep := by
  rintro ⟨N, hN⟩
  obtain ⟨p, hp, h1⟩ := exists_ray_path N
  exact one_ne_zero (α := ℚ) (congrArg (fun f => f.hom (1 : ℚ)) (h1.symm.trans (hN _ _ p hp)))

/-- If the paths of `N` arrows act by zero, then so does every path of at least `N` arrows. -/
theorem map_eq_zero_of_le {Q : Type*} [Quiver Q] {M : Paths Q ⥤ ModuleCat k} {N : ℕ}
    (h : ∀ (a b : Paths Q) (p : a ⟶ b), Quiver.Path.length p = N → M.map p = 0) {a b : Paths Q}
    (p : a ⟶ b) (hp : N ≤ Quiver.Path.length p) : M.map p = 0 := by
  obtain ⟨v, p₁, p₂, rfl, h₁⟩ := Quiver.Path.exists_eq_comp_of_le_length (V := Q) (p := p) hp
  refine (M.map_comp (Y := v) p₁ p₂).trans ?_
  rw [h _ _ p₁ h₁, Limits.zero_comp]

/-- Nilpotency passes to isomorphic representations. -/
theorem IsNilpotent.of_iso {Q : Type*} [Quiver Q] {M M' : Paths Q ⥤ ModuleCat k} (e : M ≅ M')
    (h : IsNilpotent M) : IsNilpotent M' := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun a b p hp => ?_⟩
  rw [← cancel_epi (e.hom.app a), ← e.hom.naturality, hN a b p hp, Limits.zero_comp,
    Limits.comp_zero]

end Published.QuiverRepresentation

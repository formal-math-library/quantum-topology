/-
Tests for the push-forward of colourings.
-/
import Canon.Published2.InvolutionColouring.Class
import Canon.Published2.SymmetricQuandle.Map
import Canon.Skein.Quandle.Basic

/-!
# Tests for the push-forward of colourings

* The identity changes no colouring, and push-forward respects compositions.
* A homomorphism of groups that carries a class of involutions into another one pushes colourings by
  involutions forward.
* If the integers colour the two directions of an arc by a number and its negative, doubling carries
  the colour `1` of a circle to `2`.
-/

namespace Published2.SymmetricQuandle.MapSanity

open Quandles Diagram

variable {X Y Z : Type*} [Quandle X] [Quandle Y] [Quandle Z] {D : PD} {ρ : GoodInvolution X}
  {σ : GoodInvolution Y} {τ : GoodInvolution Z}

/-- The identity changes no colouring. -/
theorem map_id (C : Colouring D ρ) : C.map (σ := ρ) (ShelfHom.id X) (fun _ => rfl) = C := rfl

/-- The push-forward along a composition. -/
theorem map_comp (f : X →◃ Y) (hf : ∀ x, f (ρ x) = σ (f x)) (g : Y →◃ Z)
    (hg : ∀ y, g (σ y) = τ (g y)) (C : Colouring D ρ) :
    (C.map f hf).map g hg = C.map (g.comp f) fun x => (congrArg g (hf x)).trans (hg _) := rfl

open InvolutionColouring in
/-- A homomorphism of groups that carries a class of involutions into another one pushes forward the
colourings by involutions: every colour `s` is replaced by its image. -/
theorem exists_map_involutions {G H : Type*} [Group G] [Group H] (S : ClassUnion G)
    (hS : ∀ s ∈ S.carrier, orderOf s = 2) (T : ClassUnion H) (hT : ∀ s ∈ T.carrier, orderOf s = 2)
    (φ : G →* H) (hφ : ∀ s ∈ S.carrier, φ s ∈ T.carrier)
    (C : Colouring D (keiInvolution S.carrier (S.isInvolutory hS))) :
    ∃ C' : Colouring D (keiInvolution T.carrier (T.isInvolutory hT)),
      (∀ d, (C'.dart d : H) = φ (C.dart d)) ∧ ∀ i, (C'.loop i : H) = φ (C.loop i) := by
  let f : S.carrier →◃ T.carrier := ⟨fun s => ⟨φ s, hφ s s.2⟩, fun {x y} => Subtype.ext <| by
    change φ (x.1⁻¹ * y.1 * x.1) = (φ x)⁻¹ * φ y * φ x
    rw [map_mul, map_mul, map_inv]⟩
  exact ⟨C.map f fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Doubling carries the colour `1` of a circle to `2`, when the two directions of an arc have opposite
numbers as colours. -/
theorem map_loop : ∀ (D : PD) (i : Fin D.loops) (ρ : GoodInvolution (Quandle.Trivial ℤ))
    (C : Colouring D ρ) (f : Quandle.Trivial ℤ →◃ Quandle.Trivial ℤ) (hf : ∀ x, f (ρ x) = ρ (f x)),
    (∀ x : ℤ, ρ x = (-x : ℤ)) → (∀ x : ℤ, f x = (2 * x : ℤ)) → C.loop i = (1 : ℤ) →
      (C.map f hf).loop i = (2 : ℤ) := by
  intro D i ρ C f hf _ h2 hC
  exact (congrArg f hC).trans (h2 1)

end Published2.SymmetricQuandle.MapSanity

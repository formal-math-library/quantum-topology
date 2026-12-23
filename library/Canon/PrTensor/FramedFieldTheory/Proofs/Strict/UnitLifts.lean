import Canon.PrTensor.FramedFieldTheory.Proofs.Strict.PathModel

/-!
# Lifts of labels with one prescribed lift

A family of surjective maps has a family of lifts of given values with one of them prescribed, and
an arrow equivalent to an identity is one end of an arrow whose other end is an identity, also
between named ends. These are the lifts by which a presentation becomes strict at a unit.

## Main results

* `BraidedDualizability.FFT.exists_lifts`: lifts with one value prescribed.
* `BraidedDualizability.FFT.exists_arrow_of_eq`: lifts of identities between named ends.
-/

universe v

open CategoryTheory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace (objMap homSpaceMapOfEq)

namespace BraidedDualizability.FFT

/-- Values of surjective maps have lifts of which one is prescribed. -/
theorem exists_lifts {ι : Sort*} {X Y : ι → Type*} (f : ∀ i, X i → Y i)
    (hf : ∀ i, Function.Surjective (f i)) (y : ∀ i, Y i) (i₀ : ι) (x : X i₀)
    (hx : f i₀ x = y i₀) : ∃ l : ∀ i, X i, (∀ i, f i (l i) = y i) ∧ l i₀ = x := by
  classical
  refine ⟨Function.update (fun i => Function.surjInv (hf i) (y i)) i₀ x, fun i => ?_, ?_⟩
  · rcases eq_or_ne i i₀ with rfl | h
    · rw [Function.update_self, hx]
    · rw [Function.update_of_ne h, Function.surjInv_eq (hf i)]
  · rw [Function.update_self]

variable {n : ℕ} {X Y₁ Y₂ : NUpleSimplicialSpace.{v} (n + 1)} {f : X ⟶ Y₁} {g : X ⟶ Y₂}

/-- A pair that is a fibration induces one on spaces of arrows, with named ends on the first
side. -/
theorem isPairFibration_homSpaceMapOfEq (h : IsPairFibration f g) {x y : X.Obj} {x' y' : Y₁.Obj}
    (hx : objMap f x = x') (hy : objMap f y = y') :
    IsPairFibration (homSpaceMapOfEq f hx hy) (NUpleSimplicialSpace.homSpaceMap g x y) := by
  subst hx hy
  rw [NUpleSimplicialSpace.homSpaceMapOfEq_rfl]
  exact h.homSpaceMap x y

/-- An arrow equivalent to an identity, between named ends, is one end of an arrow whose other
end is an identity. -/
theorem exists_arrow_of_eq (h : IsPairFibration f g) (h₁ : IsCompleteNFoldSegal Y₁)
    (h₂ : IsCompleteNFoldSegal Y₂) (x : X.Obj) {x' : Y₁.Obj} (hx : objMap f x = x')
    {a : (Y₁.homSpace x' x').Obj} (ha : IsEquivalentObj _ a (Y₁.idHom x')) :
    ∃ L, objMap (homSpaceMapOfEq f hx hx) L = a ∧
      objMap (NUpleSimplicialSpace.homSpaceMap g x x) L = Y₂.idHom (objMap g x) := by
  subst hx
  rw [NUpleSimplicialSpace.homSpaceMapOfEq_rfl]
  exact h.exists_arrow h₁ h₂ x ha

end BraidedDualizability.FFT

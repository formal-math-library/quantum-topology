import Canon.Lemmas.Links2.BimoduleForm.Summand

/-!
# The inner product of a direct summand of a bimodule

## Main definition

* `Published2.BimoduleForm.summand φ hi hp`
-/

open CategoryTheory TensorProduct Subfactor

universe u

namespace Published2.BimoduleForm

/-- The **restriction** of an inner product `⟨·, ·⟩` on the bimodule `X` to a complemented direct
summand `Y`, given by maps `i : Y ⟶ X` and `p : X ⟶ Y` of bimodules with `p ∘ i = 1` for which the
projection `i ∘ p` of `X` onto the summand is self-adjoint: `⟨y, y'⟩ = ⟨i y, i y'⟩`.  The images
under `p` of a frame of `X` are a frame of `Y`.

See more: standard textbooks
Convention: the inner products have values in `A`, a complex algebra with an involution, and finite frames; over a C⋆-algebra they are the structures of a right Hilbert C⋆-module `Subfactor.BimodForm`. -/
def summand {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A] {X Y : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)}
    (φ : BimodPairing X) {i : Y ⟶ X} {p : X ⟶ Y} (hi : i ≫ p = 𝟙 Y)
    (hp : adjoint φ φ (p ≫ i) = p ≫ i) : BimodPairing Y :=
  ⟨fun y y' => φ (i.hom y) (i.hom y'), isBimodPairing_summand φ hi hp⟩

end Published2.BimoduleForm

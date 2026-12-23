/-
The right adjoint of a 1-morphism of the 2-category of Khovanov and Lauda.
-/
import Canon.KacMoody.KhovanovLaudaTwoCategory
import Canon.Published3.KacMoody.AdjointSequence

/-!
# Right adjoints in the 2-category of Khovanov and Lauda

In the Khovanov–Lauda 2-category a signed sequence `s` and an integer `t` give the composite
`E_s 1_λ{t}` of the generating 1-morphisms `E_i` and `F_i` with a grading shift.  These generators
are adjoint to each other on both sides up to a shift, so the right adjoint of `E_s 1_λ{t}` is again
given by a signed sequence, `Published3.adjointSequence s`, and an integer.

## Main definitions

* `Published3.rightAdjoint f`: the right adjoint of a 1-morphism `f = E_s 1_λ{t}`.
-/

universe u v w

open CategoryTheory Bicategory PresentedBicategory KacMoody QuantumGroup

namespace Published3

variable {I : Type u} {X : Type v} [AddCommGroup X] (α : I → X)

/-- If a sequence leads from one weight to another, then the sequence of the adjoint leads back. -/
theorem wordAct_adjointSequence (s : List (ℤˣ × I)) (lam : X) :
    wordAct (act α) (adjointSequence s) (wordAct (act α) s lam) = lam := by
  induction s generalizing lam with
  | nil => rfl
  | cons t s ih =>
    have h : adjointSequence (t :: s) = adjointSequence s ++ [(-t.1, t.2)] := by
      simp [adjointSequence]
    rw [h, wordAct_append, wordAct_cons, wordAct_cons, wordAct_nil]
    simpa [act] using ih lam

/-- The grading shift of the right adjoint of `E_s 1_λ`: a term `±i` with the region of weight `μ`
on its right contributes `-c_{±i,μ} = -d_i (1 ± ⟨h_i, μ⟩)`, where `d_i = (i · i) / 2`. -/
def adjointShift (C : CartanDatum I) (h : I → X →+ ℤ) : List (ℤˣ × I) → X → ℤ
  | [], _ => 0
  | t :: s, lam =>
    adjointShift C h s lam - C.d t.2 * (1 + (t.1 : ℤ) * h t.2 (wordAct (act α) s lam))

variable {α} {k : Type w} [CommRing k] {C : CartanDatum I} {h : I → X →+ ℤ}

/-- The **right adjoint** of a 1-morphism `1_μ E_{s₁} ⋯ E_{sₘ} 1_λ{t}` of the 2-category of Khovanov
and Lauda: it is `1_λ E_{-sₘ} ⋯ E_{-s₁} 1_μ{t' - t}`, where the shift `t'` makes the unit and the
counit of the adjunction preserve the degree.

See more: khovanov-lauda-iii p.38 ; khovanov-lauda-iii p.34 -/
def rightAdjoint {lam mu : Shifted (KhovanovLaudaTwoCategory.Diagrams k C α h)}
    (f : Shifted.Hom lam mu) : Shifted.Hom mu lam :=
  Shifted.Hom.mk (homMk (adjointSequence f.hom.1) ((congrArg _ f.hom.2.symm).trans
    (wordAct_adjointSequence α f.hom.1 _))) (adjointShift α C h f.hom.1 lam.as.as - f.shift)

end Published3

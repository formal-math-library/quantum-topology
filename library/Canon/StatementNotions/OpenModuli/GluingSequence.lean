/-
The exact cohomology sequence of a glued pair of spaces.
-/
import Canon.Lemmas.RelativeCohomology.Triple

/-!
# The exact cohomology sequence of a glued pair of spaces

A pair of spaces `(Z, C)` is glued from the pair `(T, B)` and the pair `(S, A)`, where `A` is what
`S` shares with `T` and `C`.  In the exact sequence of the triple of `Z`, the union of `C` with `T`,
and `C`, excision replaces the cohomology of the triple by that of the two pieces.  The result is
the Mayer–Vietoris sequence in relative form,
`0 → H⁰(S, A) → H⁰(Z, C) → H⁰(T, B) → H¹(S, A) → H¹(Z, C) → H¹(T, B) → 0`.

## Main definitions

* `StatementNotions.OpenModuli.IsAdapted`: bases that are adapted to this sequence.
-/

open AlgebraicTopology Module Set

universe u

namespace StatementNotions.OpenModuli

variable {S T Z : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Z]
  {A : Set S} {B : Set T} {C : Set Z}

/-- The class `z` of `(Z, C)` is the extension by zero of the class `x` of `(S, A)`: they are the
restrictions of one class that vanishes on `C` and the image of `T`. -/
def IsExtension (f : C(S, Z)) (g : C(T, Z)) {n : ℕ} (x : relativeCohomology ℤ S ℤ A n)
    (z : relativeCohomology ℤ Z ℤ C n) : Prop :=
  ∃ (h : MapsTo f A (C ∪ range g)) (w : relativeCohomology ℤ Z ℤ (C ∪ range g) n),
    relativeCohomology.map ℤ ℤ n f h w = x ∧
      relativeCohomology.map ℤ ℤ n (.id Z) (fun _ hz => .inl hz) w = z

/-- The class `y` of `(T, B)` is the restriction of the class `z` of `(Z, C)`. -/
def IsRestriction (g : C(T, Z)) {n : ℕ} (z : relativeCohomology ℤ Z ℤ C n)
    (y : relativeCohomology ℤ T ℤ B n) : Prop :=
  ∃ h : MapsTo g B C, relativeCohomology.map ℤ ℤ n g h z = y

/-- The connecting map takes the class `y` of `(T, B)` to the class `x` of `(S, A)`: they are the
restrictions of a class of the union of `C` and `T`, relative to `C`, and of its image under the
connecting map of the triple. -/
def IsConnecting (f : C(S, Z)) (g : C(T, Z)) (C : Set Z) (y : relativeCohomology ℤ T ℤ B 0)
    (x : relativeCohomology ℤ S ℤ A 1) : Prop :=
  ∃ (g' : C(T, ↥(C ∪ range g))) (h : MapsTo f A (C ∪ range g))
    (h' : MapsTo g' B (Subtype.val ⁻¹' C)) (w : relativeCohomology ℤ _ ℤ (Subtype.val ⁻¹' C) 0),
    (∀ y, g' y = g y) ∧ relativeCohomology.map ℤ ℤ 0 g' h' w = y ∧
      relativeCohomology.map ℤ ℤ 1 f h (relativeCohomology.connecting ℤ ℤ _ _ 0 w) = x

/-- The bases `x₀` and `x₁` of the cohomology of `(S, A)`, `y₀` and `y₁` of that of `(T, B)` and
`z₀` and `z₁` of that of `(Z, C)` are adapted to the exact sequence
`0 → H⁰(S, A) → H⁰(Z, C) → H⁰(T, B) → H¹(S, A) → H¹(Z, C) → H¹(T, B) → 0`: its maps take the members
of one basis that they do not annihilate to members of the next one. -/
def IsAdapted (f : C(S, Z)) (g : C(T, Z)) (p q r t e : ℕ)
    (x₀ : Basis (Fin p) ℤ (relativeCohomology ℤ S ℤ A 0))
    (x₁ : Basis (Fin (r + t)) ℤ (relativeCohomology ℤ S ℤ A 1))
    (y₀ : Basis (Fin (r + q)) ℤ (relativeCohomology ℤ T ℤ B 0))
    (y₁ : Basis (Fin e) ℤ (relativeCohomology ℤ T ℤ B 1))
    (z₀ : Basis (Fin (p + q)) ℤ (relativeCohomology ℤ Z ℤ C 0))
    (z₁ : Basis (Fin (t + e)) ℤ (relativeCohomology ℤ Z ℤ C 1)) : Prop :=
  (∀ k, IsExtension f g (x₀ k) (z₀ (k.castAdd q))) ∧
  (∀ k : Fin q, IsRestriction g (z₀ (k.natAdd p)) (y₀ (k.natAdd r))) ∧
  (∀ k : Fin r, IsConnecting f g C (y₀ (k.castAdd q)) (x₁ (k.castAdd t))) ∧
  (∀ k : Fin t, IsExtension f g (x₁ (k.natAdd r)) (z₁ (k.castAdd e))) ∧
  ∀ k, IsRestriction g (z₁ (k.natAdd t)) (y₁ k)

end StatementNotions.OpenModuli

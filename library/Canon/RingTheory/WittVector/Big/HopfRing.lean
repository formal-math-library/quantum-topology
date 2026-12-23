import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.Basic

noncomputable section

open CategoryTheory Coalgebra TensorProduct

universe u v

/-- A *Hopf ring* over `R`: a ring object in the category of cocommutative `R`-coalgebras, whose
categorical product is `⊗_R`. The commutative, cocommutative Hopf algebra `H` is its additive
group object (`*` is the addition, `1` the zero, the antipode the negation). The ring
multiplication `x ∘ y` is a coalgebra map `H ⊗ H → H` with a group-like unit `[1]`,
associative, unital, and distributive over `*`:
`x ∘ (y * z) = Σ (x' ∘ y) * (x'' ∘ z)`, `(x * y) ∘ z = Σ (x ∘ z') * (y ∘ z'')`.
See more: Hazewinkel, Formal Groups and Applications, (B.4.6), unnumbered, p. 529.
Catalogue: ht-def-hopf-ring. -/
structure HopfRing (R : Type u) (H : Type v) [CommRing R] [CommRing H] [HopfAlgebra R H]
    [IsCocomm R H] where
  /-- The ring multiplication `x ∘ y`, bilinear. -/
  circ : H →ₗ[R] H →ₗ[R] H
  /-- The unit `[1]` of `∘`. -/
  circOne : H
  /-- `∘` is comultiplicative: `Δ(x ∘ y) = Σ (x' ∘ y') ⊗ (x'' ∘ y'')`. -/
  comul_circ (x y : H) : comul (R := R) (circ x y) =
    map (lift circ) (lift circ) (tensorTensorTensorComm R H H H H (comul x ⊗ₜ comul y))
  /-- `∘` is counital: `ε(x ∘ y) = ε(x) ε(y)`. -/
  counit_circ (x y : H) : counit (R := R) (circ x y) = counit x * counit y
  /-- `[1]` is group-like: `Δ[1] = [1] ⊗ [1]`, `ε[1] = 1`. -/
  isGroupLikeElem_circOne : IsGroupLikeElem R circOne
  /-- `(x ∘ y) ∘ z = x ∘ (y ∘ z)`. -/
  circ_assoc (x y z : H) : circ (circ x y) z = circ x (circ y z)
  /-- `[1] ∘ x = x`. -/
  circOne_circ (x : H) : circ circOne x = x
  /-- `x ∘ [1] = x`. -/
  circ_circOne (x : H) : circ x circOne = x
  /-- Left distributivity: `x ∘ (y * z) = Σ (x' ∘ y) * (x'' ∘ z)`. -/
  circ_mul (x y z : H) :
    circ x (y * z) = LinearMap.mul' R H (map (circ.flip y) (circ.flip z) (comul x))
  /-- Right distributivity: `(x * y) ∘ z = Σ (x ∘ z') * (y ∘ z'')`. -/
  mul_circ (x y z : H) :
    circ (x * y) z = LinearMap.mul' R H (map (circ x) (circ y) (comul z))

namespace RamifiedWittVector

variable {A : Type u} [CommRing A]

/-- The functorial `A`-algebra homomorphism `W(w_i) : W(W(B)) → W(B)`: the functor `W` (in the
source `W^q_{π,∞}`) applied to the structure map `w_i : W(B) → B` (the ghost map
`w^q_{π,i}`). Its component at `B` is `W.map (w_{i,B})`, not `w_{i,W(B)}`. It is Mathlib's right
whiskering `Functor.whiskerRight (w i) W : W ⋙ W ⟶ 𝟭 _ ⋙ W` followed by the left unitor.
See more: Hazewinkel, Formal Groups and Applications, (25.7.6), unnumbered construction, p. 300.
Catalogue: ht-con-the-counit-type-homomorphisms-w-q-w-q-i-on-iterated-ramified. -/
def mapGhost (W : CommAlgCat.{v} A ⥤ CommAlgCat.{v} A) (w : ℕ → (W ⟶ 𝟭 _)) (i : ℕ) :
    W ⋙ W ⟶ W :=
  Functor.whiskerRight (w i) W ≫ W.leftUnitor.hom

/-- The component of `W(w_i)` at `B` is `W` applied to `w_{i,B}`.
See more: Hazewinkel, Formal Groups and Applications, (25.7.6), unnumbered construction, p. 300.
Catalogue: ht-con-the-counit-type-homomorphisms-w-q-w-q-i-on-iterated-ramified. -/
@[simp] lemma mapGhost_app (W : CommAlgCat.{v} A ⥤ CommAlgCat.{v} A) (w : ℕ → (W ⟶ 𝟭 _))
    (i : ℕ) (B : CommAlgCat.{v} A) : (mapGhost W w i).app B = W.map ((w i).app B) := rfl

end RamifiedWittVector

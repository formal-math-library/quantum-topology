import Canon.AlgebraicTopology.Quasicategory.Comma
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The comma cone and the maps into a comma object

The comma object `p ↓ q` of two maps `p : E ⟶ B` and `q : F ⟶ B` of simplicial sets comes with a
projection to `E`, a projection to `F`, and a homotopy from the first projection followed by `p`
to the second projection followed by `q`. A map into `p ↓ q` is given by two maps and a homotopy
of this kind.

## Main definitions

* `Published2.CommaObject.source`, `Published2.CommaObject.target`: the two projections.
* `Published2.CommaObject.cone`: the homotopy between their images in `B`.
* `Published2.CommaObject.lift`: the map into `p ↓ q` given by maps to `E` and to `F` and a
  homotopy between their images in `B`.
* `Published2.CommaObject.map`: the map of comma objects given by a map of diagrams `E ⟶ B ⟵ F`.
-/

namespace Published2.CommaObject

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed SimplicialCategory Simplicial SSet

noncomputable section

variable {E F B T : SSet.{u}} (p : E ⟶ B) (q : F ⟶ B)

/-- The projection of the comma object `p ↓ q` to `E`.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.91.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 3.3.15,
Lemma 3.3.17, Observation 3.3.20; Riehl–Verity, Recognizing quasi-categorical limits and colimits in
homotopy coherent nerves, arXiv:1808.09834, §3.1.2 -/
def source : comma p q ⟶ E :=
  comma.toProd p q ≫ fst E F

/-- The projection of the comma object `p ↓ q` to `F`.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.91.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 3.3.15,
Lemma 3.3.17, Observation 3.3.20; Riehl–Verity, Recognizing quasi-categorical limits and colimits in
homotopy coherent nerves, arXiv:1808.09834, §3.1.2 -/
def target : comma p q ⟶ F :=
  comma.toProd p q ≫ snd E F

/-- The comma cone: the arrows of `B` carried by the points of `p ↓ q`, as a homotopy from the image
of the first projection to the image of the second.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.91.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 3.3.15,
Lemma 3.3.17, Observation 3.3.20; Riehl–Verity, Recognizing quasi-categorical limits and colimits in
homotopy coherent nerves, arXiv:1808.09834, §3.1.2 -/
def cone : comma p q ⊗ Δ[1] ⟶ B :=
  (β_ _ _).hom ≫ uncurry (comma.toArrow p q)

/-- The ends of a homotopy, seen as a family of arrows of `B`. -/
private theorem curry_comp_evVertex (α : T ⊗ Δ[1] ⟶ B) (i : Fin 2) {g : T ⟶ B}
    (h : CartesianMonoidalCategory.lift (𝟙 T) (const (stdSimplex.obj₀Equiv.symm i)) ≫ α = g) :
    curry ((β_ _ _).hom ≫ α) ≫ B.evVertex i = g ≫ B.toEHomStdSimplexZero := by
  subst h
  ext n x
  refine Functor.functorHom_ext fun m f => ?_
  ext y
  exact NatTrans.naturality_apply
    (CartesianMonoidalCategory.lift (𝟙 T) (const (stdSimplex.obj₀Equiv.symm i)) ≫ α) f x

private theorem toEHomStdSimplexZero_comp {B' : SSet.{u}} (b : B ⟶ B') :
    B.toEHomStdSimplexZero ≫ eHomWhiskerLeft SSet Δ[0] b = b ≫ B'.toEHomStdSimplexZero := by
  ext n x
  refine Functor.functorHom_ext fun m f => ?_
  ext y
  exact NatTrans.naturality_apply b f x

variable {p q}

/-- The map into `p ↓ q` given by maps `e` and `f` to `E` and `F` and a homotopy from the image of
`e` in `B` to the image of `f`.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.92.
See more: Riehl–Verity, Infinity category theory from scratch, Definition 3.1.1, Observation 3.1.4(i);
Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, §5.1; Loregian–Riehl,
Categorical notions of fibration, arXiv:1806.06129 -/
def lift (e : T ⟶ E) (f : T ⟶ F) (α : T ⊗ Δ[1] ⟶ B) (h₀ : ι₀ ≫ α = e ≫ p) (h₁ : ι₁ ≫ α = f ≫ q) :
    T ⟶ comma p q :=
  pullback.lift (curry ((β_ _ _).hom ≫ α)) (CartesianMonoidalCategory.lift e f) <|
    (comp_lift _ _ _).trans <| (congrArg₂ CartesianMonoidalCategory.lift
      (curry_comp_evVertex α 0 h₀) (curry_comp_evVertex α 1 h₁)).trans (by simp)

/-- The map of comma objects induced by a map of diagrams.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.91.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 3.3.15,
Lemma 3.3.17, Observation 3.3.20; Riehl–Verity, Recognizing quasi-categorical limits and colimits in
homotopy coherent nerves, arXiv:1808.09834, §3.1.2 -/
def map {E' F' B' : SSet.{u}} {p' : E' ⟶ B'} {q' : F' ⟶ B'} (e : E ⟶ E') (f : F ⟶ F')
    (b : B ⟶ B') (he : e ≫ p' = p ≫ b) (hf : f ≫ q' = q ≫ b) : comma p q ⟶ comma p' q' :=
  pullback.map _ _ _ _ (eHomWhiskerLeft SSet Δ[1] b) (e ⊗ₘ f)
    (eHomWhiskerLeft SSet Δ[0] b ⊗ₘ eHomWhiskerLeft SSet Δ[0] b)
    (by ext1 <;> simp [evVertex, eHom_whisker_exchange])
    (by ext1 <;> simp [toEHomStdSimplexZero_comp, reassoc_of% he, reassoc_of% hf])

end

end Published2.CommaObject

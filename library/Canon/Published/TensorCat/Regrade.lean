/-
The functor between categories of graded vector spaces along a group homomorphism.
-/
import Canon.TensorCat.VecG

/-!
# Graded vector spaces along a group homomorphism

A group homomorphism `f : G₁ →* G₂` turns a `G₁`-graded vector space into a `G₂`-graded one. This
gives a functor between the categories of graded vector spaces, whatever 3-cocycles twist their
associators. For `f = id` it compares two twists on the same objects and morphisms.

* `Published.TensorCat.regrade ω₁ ω₂ f`: the functor `Vec_{G₁}^{ω₁} ⥤ Vec_{G₂}^{ω₂}` along `f`.

Its monoidal structures are in `Canon.Published.TensorCat.RegradeMonoidal`.
-/

universe u v w

open CategoryTheory groupCohomology

namespace Published.TensorCat

open _root_.TensorCat

variable {k : Type u} [CommRing k] {G₁ : Type v} {G₂ : Type w} [Group G₁] [Group G₂]

/-- A `G₁`-graded vector space regarded as `G₂`-graded along `f : G₁ →* G₂`. -/
abbrev regradeObj {ω₁ : mulCocycles₃ G₁ kˣ} (ω₂ : mulCocycles₃ G₂ kˣ) (f : G₁ →* G₂)
    (X : VecG k ω₁) : VecG k ω₂ :=
  VecG.Obj.of k ω₂ X.ι fun i => f (X.deg i)

/-- A degree-preserving map of `G₁`-graded vector spaces regarded as a map of `G₂`-graded ones. -/
def regradeHom {ω₁ : mulCocycles₃ G₁ kˣ} (ω₂ : mulCocycles₃ G₂ kˣ) (f : G₁ →* G₂)
    {X Y : VecG k ω₁} (φ : X ⟶ Y) : regradeObj ω₂ f X ⟶ regradeObj ω₂ f Y :=
  VecG.ofMat (X := regradeObj ω₂ f X) (Y := regradeObj ω₂ f Y) (VecG.mat (X := X) (Y := Y) φ)
    fun _ _ h => VecG.mat_eq_zero φ fun h' => h (congrArg f h')

/-- The functor from `G₁`-graded to `G₂`-graded vector spaces along a homomorphism `f : G₁ →* G₂`:
it keeps bases and matrices and replaces each degree `g` by `f g`, so `δ_g` goes to `δ_(f g)`.

See more: egno-tensor-categories p.50 -/
def regrade (ω₁ : mulCocycles₃ G₁ kˣ) (ω₂ : mulCocycles₃ G₂ kˣ) (f : G₁ →* G₂) :
    VecG k ω₁ ⥤ VecG k ω₂ where
  obj := regradeObj ω₂ f
  map := regradeHom ω₂ f
  map_id _ := rfl
  map_comp _ _ := rfl

end Published.TensorCat

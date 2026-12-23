import Canon.TensorCat.GlobalDim
import Canon.TensorCat.PivotalCover

/-!
# The sphericalization of a fusion category

The pivotal cover of a fusion category, with its canonical pivotal structure, is a spherical
fusion category of twice the global dimension.
-/

universe w v u

namespace StandardForms.PivotalCover

open CategoryTheory MonoidalCategory TensorCat

/-- **The sphericalization of a fusion category** (Etingof, Nikshych, Ostrik, Proposition 5.14).
Let `C` be a fusion category over an algebraically closed field `k` of characteristic different
from `2`, with nonzero global dimension, let `g` be its canonical isomorphism with the fourth
dual, and let `C^sph` be its pivotal cover, whose objects are the pairs `(X, f)` with
`fᘁᘁ ∘ f = g_X`. The parts of the statement are:

1. `C^sph` is a fusion category;
2. its canonical pivotal structure takes `(X, f)` to `f`;
3. this structure is spherical and every object has the dimension of its dual;
4. every simple `X` is isomorphic to `Xᘁᘁ`; over a simple `X` with that property there are exactly
   two such `f`, opposite to each other, and over one without it there would be none;
5. the global dimension of `C^sph` is twice that of `C`.

Catalogue: qt-thm-w-std-the-canonical-pivotal-structure-of-the-doubled-fusion-catego -/
theorem sphericalization_spherical (k : Type w) [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [RightRigidCategory C] [IsFusion k C] (hC : globalDim k C ≠ 0) :
    letI : PivotalCategoryB (TensorCat.PivotalCover k C).1 :=
      (TensorCat.PivotalCover k C).2.2.2.2.2.2
    IsFusion k (TensorCat.PivotalCover k C).1 ∧
      (∀ (X : C) (f : X ≅ ((Xᘁ : C)ᘁ : C))
          (hf : f.hom ≫ (f.homᘁ)ᘁ = (canonicalFourthDual k C X).hom),
        let Y : (TensorCat.PivotalCover k C).1 :=
          Sigma.mk (β := fun V : C => {ψ : V ≅ ((Vᘁ : C)ᘁ : C) //
            ψ.hom ≫ (ψ.homᘁ)ᘁ = (canonicalFourthDual k C V).hom}) X ⟨f, hf⟩
        (show {h : X ⟶ ((Xᘁ : C)ᘁ : C) // h ≫ (f.homᘁ)ᘁ = f.hom ≫ (hᘁ)ᘁ} from
          (PivotalCategoryB.pivotalIso Y).hom).1 = f.hom) ∧
      (IsSpherical (TensorCat.PivotalCover k C).1 ∧
        ∀ Y : (TensorCat.PivotalCover k C).1,
          PivotalCategoryB.dim Y = PivotalCategoryB.dim (Yᘁ)) ∧
      (∀ (X : C) [Simple X], Nonempty (X ≅ ((Xᘁ : C)ᘁ : C)) ∧
        (Nonempty (X ≅ ((Xᘁ : C)ᘁ : C)) →
          ∃ f f' : X ≅ ((Xᘁ : C)ᘁ : C), f'.hom = -f.hom ∧ f ≠ f' ∧
            ∀ φ : X ≅ ((Xᘁ : C)ᘁ : C),
              φ.hom ≫ (φ.homᘁ)ᘁ = (canonicalFourthDual k C X).hom ↔ φ = f ∨ φ = f') ∧
        (¬Nonempty (X ≅ ((Xᘁ : C)ᘁ : C)) →
          ¬∃ f : X ≅ ((Xᘁ : C)ᘁ : C),
            f.hom ≫ (f.homᘁ)ᘁ = (canonicalFourthDual k C X).hom)) ∧
      globalDim k (TensorCat.PivotalCover k C).1 = 2 * globalDim k C := sorry

end StandardForms.PivotalCover

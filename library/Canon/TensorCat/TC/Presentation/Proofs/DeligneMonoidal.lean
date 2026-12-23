/-
The Deligne tensor product on the 3-category of finite tensor categories: an example.
-/
import Canon.TensorCat.TC.Presentation.Proofs

/-!
# The Deligne tensor product on the 3-category of finite tensor categories

The example that `TensorCat.IsDeligneMonoidal` is made for: the 3-category of all finite tensor
categories over a perfect field, its cells labelled faithfully.
-/

namespace TensorCat

open CategoryTheory HigherCat

universe w

/-- Over every perfect field some symmetric monoidal complete 3-fold Segal space has cells
labelled by the finite tensor categories, the finite bimodule categories, their functors and
their transformations, such that the monoidal product is the Deligne tensor product with unit
`Vect`.  All its objects are labelled up to equivalence, and distinct transformations label
distinct classes of 3-morphisms. -/
theorem exists_isDeligneMonoidal (k : Type w) [Field k] [PerfectField k] :
    ∃ (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3)
      (obj : FinTensorCat.{w, w, w + 1} k → (A.obj (1 : ℕ)).Obj)
      (one : ∀ {C D : FinTensorCat.{w, w, w + 1} k}, FinBimodCat k C D →
        (oneHom (A.obj (1 : ℕ)) (obj C) (obj D)).Obj)
      (two : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D},
        (M ⟶ N) → (twoHom (A.obj (1 : ℕ)) (one M) (one N)).Obj)
      (three : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f g : M ⟶ N},
        (f ⟶ g) → ((twoHom (A.obj (1 : ℕ)) (one M) (one N)).homSpace (two f) (two g)).Obj),
      IsSymmetricMonoidalComplete A ∧ IsDeligneMonoidal A obj one two three ∧
        (∀ x : (A.obj (1 : ℕ)).Obj, ∃ C, IsEquivalentObj (A.obj (1 : ℕ)) (obj C) x) ∧
          ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f g : M ⟶ N}
            (η θ : f ⟶ g),
            IsEquivalentObj ((twoHom (A.obj (1 : ℕ)) (one M) (one N)).homSpace (two f) (two g))
              (three η) (three θ) → η = θ :=
  let ⟨A, _, _, ⟨P⟩⟩ := exists_tcPresentation_proved k
  ⟨A, P.obj, P.one, P.two, P.three, P.monoidal, P.product, P.obj_essSurj, P.three_injective⟩

end TensorCat

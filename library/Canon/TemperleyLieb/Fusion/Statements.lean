/-
Statement of the fusion rules of SU(2) at level `k` for the semisimple quotient of the
Temperley–Lieb category at the loop value `2 cos (π / (k + 2))`.
-/
import Canon.TemperleyLieb.Fusion
import Canon.TensorCat.Basic
import Canon.QuantumSl2.WeylObject
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.CategoryTheory.Simple
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Int.ModEq

namespace TemperleyLiebB

open CategoryTheory MonoidalCategory

/-- The fusion rules of SU(2) at level `k ≥ 1`. Let `δ = 2 cos (π / (k + 2))` and take the
idempotent completion of the Temperley–Lieb category over the complex numbers with loop value
`δ`, divided by its negligible morphisms. This category is semisimple; the objects `f_c` given by
the Jones–Wenzl idempotents on `c` strands, `0 ≤ c ≤ k`, are simple and pairwise not isomorphic,
and every simple object is isomorphic to one of them.

The object `f_a` corresponds to the object `V_a` of the Verlinde category of quantum `sl₂` at
`q = e ^ (π i / (k + 2))`, the tilting modules modulo their negligible morphisms: for each square
root `s` of `q` there is a full and faithful `ℂ`-linear functor from the quotient of the
Temperley–Lieb category to the Verlinde category that takes `f_a` to an object isomorphic to `V_a`
for `a ≤ k`, where the quantum integers `[1], …, [a]` at `q` do not vanish, so that `V_a` is
defined, and the tensor product of any two objects to an object isomorphic to the tensor
product of their images, so that `f_a ⊗ f_b` goes to `V_a ⊗ V_b`.

For `a, b ≤ k` the tensor product `f_a ⊗ f_b` is a direct sum of the `f_c`, each once, over the
`c` with `|a - b| ≤ c ≤ min (a + b, 2 k - a - b)` and `c ≡ a + b` modulo `2`; and for `c ≤ k` the
dimension of the space of morphisms from `f_c` to `f_a ⊗ f_b` is `1` for these `c` and `0`
for the others.

Catalogue: qt-thm-su2-level-k-fusion-rules-of-the-semisimple-quotient
First proved or stated (we believe): Reshetikhin–Turaev (1991), Invariants of 3-manifolds via link polynomials and quantum groups. -/
theorem su2_level_k_fusion_rules (k : ℕ) (hk : 1 ≤ k) (δ : ℂ)
    (hδ : δ = ((2 * Real.cos (Real.pi / ((k : ℝ) + 2)) : ℝ) : ℂ)) :
    TensorCat.IsSemisimple (Quotient (karoubiNegligibleRel ℂ δ)) ∧
    (∀ c : ℕ, c ≤ k →
      Simple ((Quotient.functor (karoubiNegligibleRel ℂ δ)).obj (jwKaroubi ℂ δ c))) ∧
    (∀ c d : ℕ, c ≤ k → d ≤ k →
      Nonempty ((Quotient.functor (karoubiNegligibleRel ℂ δ)).obj (jwKaroubi ℂ δ c) ≅
        (Quotient.functor (karoubiNegligibleRel ℂ δ)).obj (jwKaroubi ℂ δ d)) → c = d) ∧
    (∀ S : Quotient (karoubiNegligibleRel ℂ δ), Simple S →
      ∃ c : ℕ, c ≤ k ∧
        Nonempty (S ≅ (Quotient.functor (karoubiNegligibleRel ℂ δ)).obj (jwKaroubi ℂ δ c))) ∧
    (∀ s : ℂˣ, (s : ℂ) ^ 2 = Complex.exp (Real.pi * Complex.I / ((k : ℂ) + 2)) →
      ∃ (F : Quotient (karoubiNegligibleRel ℂ δ) ⥤ QuantumSl2.VerlindeCat s) (_ : F.Additive),
        F.Linear ℂ ∧ F.Full ∧ F.Faithful ∧
        (∀ a : ℕ, a ≤ k →
          ∃ h : ∀ j : ℕ, 1 ≤ j → j ≤ a → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0,
            Nonempty
              (F.obj ((Quotient.functor (karoubiNegligibleRel ℂ δ)).obj (jwKaroubi ℂ δ a)) ≅
                QuantumSl2.VerlindeCat.weyl s a h)) ∧
        ∀ P P' : Idempotents.Karoubi (TLCat ℂ δ),
          Nonempty (F.obj ((Quotient.functor (karoubiNegligibleRel ℂ δ)).obj (karoubiTensor P P')) ≅
            F.obj ((Quotient.functor (karoubiNegligibleRel ℂ δ)).obj P) ⊗
              F.obj ((Quotient.functor (karoubiNegligibleRel ℂ δ)).obj P'))) ∧
    ∀ a b : ℕ, a ≤ k → b ≤ k →
      (∃ B : Limits.Bicone
          (fun c : {c : ℕ // |(a : ℤ) - (b : ℤ)| ≤ (c : ℤ) ∧
              (c : ℤ) ≤ min ((a : ℤ) + (b : ℤ)) (2 * (k : ℤ) - (a : ℤ) - (b : ℤ)) ∧
              (c : ℤ) ≡ (a : ℤ) + (b : ℤ) [ZMOD 2]} =>
            (Quotient.functor (karoubiNegligibleRel ℂ δ)).obj (jwKaroubi ℂ δ c.1)),
        Nonempty B.IsBilimit ∧
          Nonempty ((Quotient.functor (karoubiNegligibleRel ℂ δ)).obj
            (karoubiTensor (jwKaroubi ℂ δ a) (jwKaroubi ℂ δ b)) ≅ B.pt)) ∧
      ∀ c : ℕ, c ≤ k →
        Module.rank ℂ
          ((Quotient.functor (karoubiNegligibleRel ℂ δ)).obj (jwKaroubi ℂ δ c) ⟶
            (Quotient.functor (karoubiNegligibleRel ℂ δ)).obj
              (karoubiTensor (jwKaroubi ℂ δ a) (jwKaroubi ℂ δ b))) =
          if |(a : ℤ) - (b : ℤ)| ≤ (c : ℤ) ∧
              (c : ℤ) ≤ min ((a : ℤ) + (b : ℤ)) (2 * (k : ℤ) - (a : ℤ) - (b : ℤ)) ∧
              (c : ℤ) ≡ (a : ℤ) + (b : ℤ) [ZMOD 2] then 1 else 0 := sorry

end TemperleyLiebB

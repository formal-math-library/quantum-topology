import Canon.VerlindeSL.Category
import Canon.TensorCat.Basic
import Canon.TensorCat.Categorification
import Canon.TensorCat.CocycleTwist
import Canon.TensorCat.Functor
import Mathlib.Analysis.Complex.Polynomial.Basic
import Canon.RingTheory.ZPlusRing

/-!
# Categorifications of the Verlinde ring of `SL_n`

The theorem of Kazhdan and Wenzl for the Verlinde fusion rings of `SL_n`: every categorification
is a Verlinde category with its associativity constraint twisted by a 3-cocycle on `ℤ/n`.
-/

open CategoryTheory TensorCat

universe v u

namespace VerlindeSL

/-- **Kazhdan–Wenzl theorem for the Verlinde ring of `SL_n`.** Let `n ≥ 2` and let `q` be a root
of unity such that the order of `q ^ 2` is at least `n`. Let `C` be a fusion category over `ℂ`
with an identification `i` of the Grothendieck ring of the Verlinde category `Ver q n`, based
by the classes of its simple objects, with the Grothendieck ring of `C`, such that `C` with `i`
is a categorification of this based ring. Then there are a root of unity `q'` with `q' ^ 2` of
order at least `n`, whose Verlinde category has the same based Grothendieck ring as that of `q`,
and a normalized 3-cocycle `ω` on `ℤ/n` with values in `ℂˣ`, such that `C` is tensor equivalent
to the Verlinde category `Ver q' n` with its associativity constraint twisted by `ω`.

Catalogue: qt-thm-kazhdan-wenzl-classification-of-categorifications-of-the-ver
First proved or stated (we believe): Kazhdan, Wenzl (1993), Reconstructing monoidal categories. -/
theorem kazhdan_wenzl_verlinde (n : ℕ) [NeZero n] (hn : 2 ≤ n) (q : ℂˣ) (hq : IsOfFinOrder q)
    (hℓ : n ≤ orderOf (q ^ 2)) (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [IsFusion ℂ C]
    (i : GrothendieckRing (Ver q n).1 ≃+* GrothendieckRing C)
    (hi : IsCategorification ℂ C (GrothendieckRing.simpleClasses (Ver q n).1) i) :
    ∃ q' : ℂˣ, IsOfFinOrder q' ∧ n ≤ orderOf (q' ^ 2) ∧
      (∃ e : GrothendieckRing (Ver q n).1 ≃+* GrothendieckRing (Ver q' n).1,
        IsBasedRingIso (GrothendieckRing.simpleClasses (Ver q n).1)
          (GrothendieckRing.simpleClasses (Ver q' n).1) e) ∧
      ∃ (ω : Multiplicative (ZMod n) → Multiplicative (ZMod n) → Multiplicative (ZMod n) → ℂˣ)
        (hω : groupCohomology.IsNormalizedMulCocycle₃ ω),
        IsTensorEquivalent ℂ C ((grading q' n).Twist ω hω.1).1 := sorry

end VerlindeSL

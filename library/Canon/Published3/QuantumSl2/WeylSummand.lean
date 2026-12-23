/-
The irreducible module `V_n` of quantum `sl₂` as a direct summand of `V ⊗ ⋯ ⊗ V`.
-/
import Canon.Lemmas.Links3.QuantumSl2.HighestSummand
import Canon.Lemmas.QuantumSl2.TiltingFundamental
import Mathlib.CategoryTheory.Retract

/-!
# The summand `V_n` of the tensor power `V^{⊗n}`

Let `V` be the two-dimensional module of quantum `sl₂`, with the basis `w₀`, `w₁`, and `V_n` the
module of highest weight `n`, with the basis `v₀, …, vₙ` and `F vₐ = vₐ₊₁`.  As long as the quantum
integers `[1], …, [n]` are not zero, `V_n` is a direct summand of `V^{⊗n}`, in one way only.  The
projection of `V^{⊗n}` onto this summand is the Jones–Wenzl idempotent, also called a clasp.

* `Published3.QuantumSl2.weylSummand q n h`: the inclusion of `V_n` into `V^{⊗n}` and the projection
  back.
-/

namespace Published3.QuantumSl2

open CategoryTheory MonoidalCategory _root_.QuantumSl2

universe u

variable {k : Type u} [Field k]

/-- The module `V_n` with its divided powers `E ^ r / [r]!` and `F ^ r / [r]!`, as a tilting
module. -/
noncomputable abbrev tiltingWeyl (q : kˣ) (n : ℕ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt q (j : ℤ) ≠ 0) : TiltingCat q :=
  ⟨LusztigModule.weyl q n, isTilting_weyl_of_qInt_ne_zero h⟩

/-- The module `V_0` is the unit object. -/
noncomputable def tiltingWeylZeroIso (q : kˣ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 0 → QuantumGroup.qInt q (j : ℤ) ≠ 0) :
    tiltingWeyl q 0 h ≅ 𝟙_ (TiltingCat q) where
  hom := ObjectProperty.homMk (LusztigModule.homOfIsSmall (LusztigModule.isSmall_weyl h)
    (LusztigModule.isSmall_unit q) (weylModuleZeroIso q).hom)
  inv := ObjectProperty.homMk (LusztigModule.homOfIsSmall (LusztigModule.isSmall_unit q)
    (LusztigModule.isSmall_weyl h) (weylModuleZeroIso q).inv)
  hom_inv_id := ObjectProperty.hom_ext _ (LusztigModule.hom_ext (weylModuleZeroIso q).hom_inv_id)
  inv_hom_id := ObjectProperty.hom_ext _ (LusztigModule.hom_ext (weylModuleZeroIso q).inv_hom_id)

/-- The module `V_{n+1}` as a summand of `V ⊗ V_n`, by the inclusion
`vₐ ↦ q ^ (-a) w₀ ⊗ vₐ + [a] w₁ ⊗ vₐ₋₁` and the projection `w₀ ⊗ vₐ ↦ [n + 1 - a] / [n + 1] vₐ`,
`w₁ ⊗ vₐ ↦ q ^ (n - a) / [n + 1] vₐ₊₁`. -/
noncomputable def highestSummand (q : kˣ) (n : ℕ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 → QuantumGroup.qInt q (j : ℤ) ≠ 0) :
    Retract (tiltingWeyl q (n + 1) h)
      (TiltingCat.fundamental q ⊗ tiltingWeyl q n fun j h1 hj => h j h1 (by omega)) where
  i := ObjectProperty.homMk (LusztigModule.homOfIsSmall (LusztigModule.isSmall_weyl h)
    (LusztigModule.isSmall_std_tensor_weyl h) (highestIncl q n))
  r := ObjectProperty.homMk (LusztigModule.homOfIsSmall (LusztigModule.isSmall_std_tensor_weyl h)
    (LusztigModule.isSmall_weyl h) (highestProj q n))
  retract := ObjectProperty.hom_ext _ (LusztigModule.hom_ext (highestIncl_comp_highestProj
    (by exact_mod_cast h (n + 1) (by omega) le_rfl)))

/-- The module `V_n` of quantum `sl₂` as **the highest summand of `V^{⊗n}`**: the equivariant maps
`V_n → V^{⊗n} → V_n` whose composite is the identity.  The first one, `i`, takes the highest weight
vector `v₀` to `w₀ ⊗ ⋯ ⊗ w₀`.  The second one, `r`, is the projection.  The composite
`V^{⊗n} → V_n → V^{⊗n}` of the two is the internal clasp of size `n`.

See more: kuperberg-spiders p.8
Convention: modules are tilting modules, with divided powers of `E` and `F`; the hypothesis that `[1], …, [n]` are not zero at `q` holds for all `n` when `q` is not a root of unity. -/
noncomputable def weylSummand (q : kˣ) : ∀ (n : ℕ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt q (j : ℤ) ≠ 0),
    Retract (tiltingWeyl q n h) (BraidRep.tensorPow (TiltingCat.fundamental q) n)
  | 0, h => Retract.ofIso (tiltingWeylZeroIso q h)
  | n + 1, h => (highestSummand q n h).trans
      ((weylSummand q n fun j h1 hj => h j h1 (by omega)).map
        (tensorLeft (TiltingCat.fundamental q)))

end Published3.QuantumSl2

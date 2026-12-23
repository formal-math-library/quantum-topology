import Canon.TensorCat.SixJSymbol
import Canon.Lemmas.TensorCat.MultiplicityDecomposition
import Canon.Lemmas.TensorCat.NonSplitLine
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.FusionSupport
import Canon.Lemmas.TensorCat.VecG.Recoupling
import Canon.Lemmas.TensorCat.VecG.Semion
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for the 6j-symbols

`TensorCat.sixJSymbol k C i₁ i₂ i₃ i₄ j l` is the block
`H^j_{i₁i₂} ⊗ H^{i₄}_{j i₃} ⟶ H^{i₄}_{i₁l} ⊗ H^l_{i₂i₃}` of the isomorphism `Φ^{i₄}_{i₁i₂i₃}`
that the associator induces on the multiplicity spaces of `X_{i₄}`.

* The two identifications of the sums of tensor products of fusion spaces with the morphisms
  from `X_{i₄}` to the two bracketings of `X_{i₁} ⊗ X_{i₂} ⊗ X_{i₃}` are bijective in a
  semisimple locally finite category over an algebraically closed field, `Φ` is the associator
  read through them, it is bijective, and it is the matrix of the 6j-symbols.
* The 6j-symbols are the unique linear maps with
  `g ≫ (f ▷ X_{i₃}) ≫ α = ∑_l ∑_r a_r ≫ (X_{i₁} ◁ b_r)`, where `∑_r a_r ⊗ b_r` is the value
  at `f ⊗ g` of the symbol with upper index `l`.
* A symbol one of whose first three indices is the class of the unit object is given by the
  unit constraints.
* In `Vec_G^ω` the 6j-symbols are the values of the 3-cocycle `ω`, and the symbol with lower
  indices `x`, `y`, `z`, `xyz` is zero unless its upper indices are `xy` and `yz`, in this
  order; in the semion category the symbol of the semion with the unit object in the two upper
  places is `-1`, its Frobenius–Schur indicator.
* Outside the setting of the source the symbols are zero as soon as the second identification
  fails to be bijective. This happens where a simple object has an endomorphism that is not a
  scalar, as for the complex lines over the real numbers: there the second identification is
  onto and not injective, and the symbols are zero.
-/

namespace TensorCat

namespace SixJSymbolSanity

universe w v u

open CategoryTheory MonoidalCategory TensorProduct DirectSum

/-! ### The two identifications and the blocks -/

section Formulas

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [DecidableEq (SimpleClass C)]

/-- The first identification sends `f ⊗ g`, in the summand of `j`, to `g ≫ (f ▷ X_{i₃})`. -/
theorem leftBracketing_lof_tmul (i₁ i₂ i₃ i₄ j : SimpleClass C) (f : j.out ⟶ i₁.out ⊗ i₂.out)
    (g : i₄.out ⟶ j.out ⊗ i₃.out) :
    leftBracketing k C i₁ i₂ i₃ i₄ (DirectSum.lof k (SimpleClass C)
      (fun j => fusionSpace k C i₁ i₂ j ⊗[k] fusionSpace k C j i₃ i₄) j (f ⊗ₜ[k] g)) =
      g ≫ f ▷ i₃.out := by
  rw [leftBracketing, DirectSum.toModule_lof]
  rfl

/-- The second identification sends `a ⊗ b`, in the summand of `l`, to `a ≫ (X_{i₁} ◁ b)`. -/
theorem rightBracketing_lof_tmul (i₁ i₂ i₃ i₄ l : SimpleClass C) (a : i₄.out ⟶ i₁.out ⊗ l.out)
    (b : l.out ⟶ i₂.out ⊗ i₃.out) :
    rightBracketing k C i₁ i₂ i₃ i₄ (DirectSum.lof k (SimpleClass C)
      (fun l => fusionSpace k C i₁ l i₄ ⊗[k] fusionSpace k C i₂ i₃ l) l (a ⊗ₜ[k] b)) =
      a ≫ i₁.out ◁ b := by
  rw [rightBracketing, DirectSum.toModule_lof]
  rfl

/-- The map `Φ^{i₄}_{i₁i₂i₃}` is the matrix of the 6j-symbols: the component with index `l` of
its value at `x` is the sum over `j` of the symbols with indices `j`, `l` at the components
of `x`. -/
theorem associatorOnMultiplicities_apply (i₁ i₂ i₃ i₄ l : SimpleClass C)
    (x : ⨁ j : SimpleClass C, fusionSpace k C i₁ i₂ j ⊗[k] fusionSpace k C j i₃ i₄) :
    associatorOnMultiplicities k C i₁ i₂ i₃ i₄ x l =
      ∑ᶠ j, sixJSymbol k C i₁ i₂ i₃ i₄ j l (x j) :=
  apply_eq_finsum_lof (DirectSum.component k (SimpleClass C)
    (fun l => fusionSpace k C i₁ l i₄ ⊗[k] fusionSpace k C i₂ i₃ l) l ∘ₗ
      associatorOnMultiplicities k C i₁ i₂ i₃ i₄) x

/-- The default: where the second identification is not bijective, the symbols are zero. -/
theorem sixJSymbol_eq_zero_of_not_bijective (i₁ i₂ i₃ i₄ j l : SimpleClass C)
    (h : ¬ Function.Bijective (rightBracketing k C i₁ i₂ i₃ i₄)) :
    sixJSymbol k C i₁ i₂ i₃ i₄ j l = 0 := by
  rw [sixJSymbol, associatorOnMultiplicities, dif_neg h, LinearMap.zero_comp, LinearMap.comp_zero]

/-- Where a simple object has an endomorphism that is not a scalar the symbols are zero: if an
endomorphism `t` of `X_l` moves a vector `a` of `H^{i₄}_{i₁l}` out of its line and `H^l_{i₂i₃}`
is not zero, then the second identification is not injective, since `(a ≫ (X_{i₁} ◁ t)) ⊗ b`
and `a ⊗ (t ≫ b)` have the same image, and every symbol with lower indices `i₁`, `i₂`, `i₃`,
`i₄` is zero. -/
theorem sixJSymbol_eq_zero_of_comp_whiskerLeft_notMem_span (i₁ i₂ i₃ i₄ j l l' : SimpleClass C)
    (a : i₄.out ⟶ i₁.out ⊗ l.out) (t : l.out ⟶ l.out) (b : l.out ⟶ i₂.out ⊗ i₃.out)
    (ha : a ≫ i₁.out ◁ t ∉ Submodule.span k {a}) (hb : b ≠ 0) :
    ¬ Function.Injective (rightBracketing k C i₁ i₂ i₃ i₄) ∧
      sixJSymbol k C i₁ i₂ i₃ i₄ j l' = 0 := by
  have h := not_injective_of_comp_whiskerLeft_notMem_span i₄.out i₁.out (i₂.out ⊗ i₃.out)
    (rightBracketing k C i₁ i₂ i₃ i₄)
    (fun l a b => rightBracketing_lof_tmul k i₁ i₂ i₃ i₄ l a b) l a t b ha hb
  exact ⟨h, sixJSymbol_eq_zero_of_not_bijective k i₁ i₂ i₃ i₄ j l' fun hbij => h hbij.1⟩

end Formulas

/-- The case of `sixJSymbol_eq_zero_of_comp_whiskerLeft_notMem_span` occurs: in the category of
the complex lines over the real numbers, with one simple object whose endomorphisms are the
complex numbers, the imaginary unit moves the identity out of its real line. There the second
identification is onto, so it has sections, and all the symbols are zero. -/
theorem exists_sixJSymbol_eq_zero_of_comp_whiskerLeft_notMem_span :
    ∃ (C : Type) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℝ C)
      (_ : MonoidalCategory C) (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℝ C)
      (_ : DecidableEq (SimpleClass C)) (i : SimpleClass C) (a : i.out ⟶ i.out ⊗ i.out)
      (t : i.out ⟶ i.out), a ≫ i.out ◁ t ∉ Submodule.span ℝ {a} ∧
        Function.Surjective (rightBracketing ℝ C i i i i) ∧
        ∀ j l : SimpleClass C, sixJSymbol ℝ C i i i i j l = 0 := by
  refine ⟨NonSplitLine, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, SimpleClass.mk ⟨⟩, (1 : ℂ), Complex.I,
    NonSplitLine.one_comp_whiskerLeft_I_notMem_span _ _ _,
    NonSplitLine.surjective_of_apply_lof_tmul _ _ _ _
      (fun l a b => rightBracketing_lof_tmul ℝ _ _ _ _ l a b), fun j l => ?_⟩
  exact (sixJSymbol_eq_zero_of_comp_whiskerLeft_notMem_span ℝ _ _ _ _ j (SimpleClass.mk ⟨⟩) l
    (1 : ℂ) Complex.I (1 : ℂ) (NonSplitLine.one_comp_whiskerLeft_I_notMem_span _ _ _)
    (one_ne_zero (α := ℂ))).2

/-! ### Semisimple categories over an algebraically closed field -/

section Semisimple

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsLocallyFinite k C] [IsSemisimple C] [DecidableEq (SimpleClass C)]

/-- The first identification of the source: every morphism from `X_{i₄}` to
`(X_{i₁} ⊗ X_{i₂}) ⊗ X_{i₃}` is in a unique way a sum of composites `g ≫ (f ▷ X_{i₃})` through
the simple objects `X_j`. -/
theorem bijective_leftBracketing (i₁ i₂ i₃ i₄ : SimpleClass C) :
    Function.Bijective (leftBracketing k C i₁ i₂ i₃ i₄) :=
  bijective_of_apply_lof_tmul_comp_whiskerRight i₄.out (i₁.out ⊗ i₂.out) i₃.out _
    (leftBracketing_lof_tmul k i₁ i₂ i₃ i₄)

/-- The second identification of the source: every morphism from `X_{i₄}` to
`X_{i₁} ⊗ (X_{i₂} ⊗ X_{i₃})` is in a unique way a sum of composites `a ≫ (X_{i₁} ◁ b)` through
the simple objects `X_l`. -/
theorem bijective_rightBracketing (i₁ i₂ i₃ i₄ : SimpleClass C) :
    Function.Bijective (rightBracketing k C i₁ i₂ i₃ i₄) :=
  bijective_of_apply_lof_tmul_comp_whiskerLeft i₄.out i₁.out (i₂.out ⊗ i₃.out) _
    (rightBracketing_lof_tmul k i₁ i₂ i₃ i₄)

/-- Under the two identifications the map `Φ^{i₄}_{i₁i₂i₃}` is the composition with the
associator. -/
theorem rightBracketing_associatorOnMultiplicities (i₁ i₂ i₃ i₄ : SimpleClass C)
    (x : ⨁ j : SimpleClass C, fusionSpace k C i₁ i₂ j ⊗[k] fusionSpace k C j i₃ i₄) :
    rightBracketing k C i₁ i₂ i₃ i₄ (associatorOnMultiplicities k C i₁ i₂ i₃ i₄ x) =
      leftBracketing k C i₁ i₂ i₃ i₄ x ≫ (α_ i₁.out i₂.out i₃.out).hom := by
  rw [associatorOnMultiplicities, dif_pos (bijective_rightBracketing k i₁ i₂ i₃ i₄)]
  exact (LinearEquiv.ofBijective (rightBracketing k C i₁ i₂ i₃ i₄)
    (bijective_rightBracketing k i₁ i₂ i₃ i₄)).apply_symm_apply _

/-- The map `Φ^{i₄}_{i₁i₂i₃}` is an isomorphism. -/
theorem bijective_associatorOnMultiplicities (i₁ i₂ i₃ i₄ : SimpleClass C) :
    Function.Bijective (associatorOnMultiplicities k C i₁ i₂ i₃ i₄) := by
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · have h := congrArg (rightBracketing k C i₁ i₂ i₃ i₄) hxy
    rw [rightBracketing_associatorOnMultiplicities, rightBracketing_associatorOnMultiplicities,
      cancel_mono] at h
    exact (bijective_leftBracketing k i₁ i₂ i₃ i₄).1 h
  · obtain ⟨x, hx⟩ := (bijective_leftBracketing k i₁ i₂ i₃ i₄).2
      (rightBracketing k C i₁ i₂ i₃ i₄ z ≫ (α_ i₁.out i₂.out i₃.out).inv)
    refine ⟨x, (bijective_rightBracketing k i₁ i₂ i₃ i₄).1 ?_⟩
    rw [rightBracketing_associatorOnMultiplicities, hx, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]

/-- The equation that defines the 6j-symbols: the associator turns the composite
`g ≫ (f ▷ X_{i₃})` through `X_j` into the sum over `l` of the composites through `X_l` given
by the values at `f ⊗ g` of the symbols with indices `j`, `l`. Here `c l` is the linear map
that sends `a ⊗ b` to `a ≫ (X_{i₁} ◁ b)`. -/
theorem comp_whiskerRight_comp_associator_hom (i₁ i₂ i₃ i₄ j : SimpleClass C)
    (c : ∀ l : SimpleClass C, fusionSpace k C i₁ l i₄ ⊗[k] fusionSpace k C i₂ i₃ l →ₗ[k]
      (i₄.out ⟶ i₁.out ⊗ (i₂.out ⊗ i₃.out)))
    (hc : ∀ (l : SimpleClass C) (a : fusionSpace k C i₁ l i₄) (b : fusionSpace k C i₂ i₃ l),
      c l (a ⊗ₜ[k] b) = a ≫ i₁.out ◁ b)
    (f : fusionSpace k C i₁ i₂ j) (g : fusionSpace k C j i₃ i₄) :
    g ≫ f ▷ i₃.out ≫ (α_ i₁.out i₂.out i₃.out).hom =
      ∑ᶠ l, c l (sixJSymbol k C i₁ i₂ i₃ i₄ j l (f ⊗ₜ[k] g)) := by
  have hR : ∀ l, rightBracketing k C i₁ i₂ i₃ i₄ ∘ₗ DirectSum.lof k (SimpleClass C)
      (fun l => fusionSpace k C i₁ l i₄ ⊗[k] fusionSpace k C i₂ i₃ l) l = c l := fun l =>
    TensorProduct.ext' fun a b => (rightBracketing_lof_tmul k i₁ i₂ i₃ i₄ l a b).trans
      (hc l a b).symm
  have key : ∀ (f' : j.out ⟶ i₁.out ⊗ i₂.out) (g' : i₄.out ⟶ j.out ⊗ i₃.out),
      g' ≫ f' ▷ i₃.out ≫ (α_ i₁.out i₂.out i₃.out).hom =
        ∑ᶠ l, c l (sixJSymbol k C i₁ i₂ i₃ i₄ j l (f' ⊗ₜ[k] g')) := fun f' g' => by
    rw [← Category.assoc, ← leftBracketing_lof_tmul k i₁ i₂ i₃ i₄ j f' g',
      ← rightBracketing_associatorOnMultiplicities, apply_eq_finsum_lof]
    exact finsum_congr fun l => LinearMap.congr_fun (hR l) _
  exact key f g

/-- The same equation in a category with finitely many classes of simple objects, such as a
fusion category, as a finite sum. -/
theorem comp_whiskerRight_comp_associator_hom_sum [Fintype (SimpleClass C)]
    (i₁ i₂ i₃ i₄ j : SimpleClass C)
    (c : ∀ l : SimpleClass C, fusionSpace k C i₁ l i₄ ⊗[k] fusionSpace k C i₂ i₃ l →ₗ[k]
      (i₄.out ⟶ i₁.out ⊗ (i₂.out ⊗ i₃.out)))
    (hc : ∀ (l : SimpleClass C) (a : fusionSpace k C i₁ l i₄) (b : fusionSpace k C i₂ i₃ l),
      c l (a ⊗ₜ[k] b) = a ≫ i₁.out ◁ b)
    (f : fusionSpace k C i₁ i₂ j) (g : fusionSpace k C j i₃ i₄) :
    g ≫ f ▷ i₃.out ≫ (α_ i₁.out i₂.out i₃.out).hom =
      ∑ l, c l (sixJSymbol k C i₁ i₂ i₃ i₄ j l (f ⊗ₜ[k] g)) := by
  exact (comp_whiskerRight_comp_associator_hom k i₁ i₂ i₃ i₄ j c hc f g).trans
    (finsum_eq_sum_of_fintype _)

/-- The equation `TensorCat.SixJSymbolSanity.comp_whiskerRight_comp_associator_hom` determines
the 6j-symbols: if the second identification sends `y` to `g ≫ (f ▷ X_{i₃}) ≫ α`, so that the
associator turns `g ≫ (f ▷ X_{i₃})` into the sum of the composites given by the components of
`y`, then the components of `y` are the values of the symbols at `f ⊗ g`. -/
theorem sixJSymbol_apply_eq_of_rightBracketing_eq (i₁ i₂ i₃ i₄ j : SimpleClass C)
    (f : fusionSpace k C i₁ i₂ j) (g : fusionSpace k C j i₃ i₄)
    (y : ⨁ l : SimpleClass C, fusionSpace k C i₁ l i₄ ⊗[k] fusionSpace k C i₂ i₃ l)
    (hy : rightBracketing k C i₁ i₂ i₃ i₄ y = g ≫ f ▷ i₃.out ≫ (α_ i₁.out i₂.out i₃.out).hom)
    (l : SimpleClass C) :
    sixJSymbol k C i₁ i₂ i₃ i₄ j l (f ⊗ₜ[k] g) = y l := by
  have key : ∀ (f' : j.out ⟶ i₁.out ⊗ i₂.out) (g' : i₄.out ⟶ j.out ⊗ i₃.out),
      rightBracketing k C i₁ i₂ i₃ i₄ y = g' ≫ f' ▷ i₃.out ≫ (α_ i₁.out i₂.out i₃.out).hom →
        associatorOnMultiplicities k C i₁ i₂ i₃ i₄ (DirectSum.lof k (SimpleClass C)
          (fun j => fusionSpace k C i₁ i₂ j ⊗[k] fusionSpace k C j i₃ i₄) j (f' ⊗ₜ[k] g')) =
            y := fun f' g' hy' => by
    apply (bijective_rightBracketing k i₁ i₂ i₃ i₄).1
    rw [rightBracketing_associatorOnMultiplicities, leftBracketing_lof_tmul, hy',
      Category.assoc]
  exact congrArg (fun z => z l) (key f g hy)

/-- If the associator turns `g ≫ (f ▷ X_{i₃})` into one composite `a ≫ (X_{i₁} ◁ b)` through
`X_l`, then the symbol with indices `j`, `l` sends `f ⊗ g` to `a ⊗ b`, and the symbols with the
other upper indices vanish on `f ⊗ g`. -/
theorem sixJSymbol_tmul_of_comp_eq (i₁ i₂ i₃ i₄ j l : SimpleClass C)
    (f : j.out ⟶ i₁.out ⊗ i₂.out) (g : i₄.out ⟶ j.out ⊗ i₃.out)
    (a : i₄.out ⟶ i₁.out ⊗ l.out) (b : l.out ⟶ i₂.out ⊗ i₃.out)
    (h : g ≫ f ▷ i₃.out ≫ (α_ i₁.out i₂.out i₃.out).hom = a ≫ i₁.out ◁ b) :
    sixJSymbol k C i₁ i₂ i₃ i₄ j l (f ⊗ₜ[k] g) = a ⊗ₜ[k] b ∧
      ∀ l' : SimpleClass C, l' ≠ l → sixJSymbol k C i₁ i₂ i₃ i₄ j l' (f ⊗ₜ[k] g) = 0 := by
  have h2 : associatorOnMultiplicities k C i₁ i₂ i₃ i₄ (DirectSum.lof k (SimpleClass C)
      (fun j => fusionSpace k C i₁ i₂ j ⊗[k] fusionSpace k C j i₃ i₄) j (f ⊗ₜ[k] g)) =
      DirectSum.lof k (SimpleClass C)
        (fun l => fusionSpace k C i₁ l i₄ ⊗[k] fusionSpace k C i₂ i₃ l) l (a ⊗ₜ[k] b) := by
    apply (bijective_rightBracketing k i₁ i₂ i₃ i₄).1
    rw [rightBracketing_associatorOnMultiplicities, leftBracketing_lof_tmul,
      rightBracketing_lof_tmul, Category.assoc, h]
  refine ⟨?_, fun l' hl' => ?_⟩
  · exact (congrArg (fun z => z l) h2).trans (DirectSum.lof_apply k l _)
  · exact (congrArg (fun z => z l') h2).trans (DFinsupp.single_eq_of_ne hl')

/-! ### Symbols with the class of the unit object among the indices -/

/-- Normalisation on the left: for a class `o` whose simple object is isomorphic to the unit
object, the symbol with `i₁ = o` and indices `j = i₂`, `l = i₄` sends `u_{i₂} ⊗ g` to
`u_{i₄} ⊗ g`, where `u_p = λ_p⁻¹ ≫ (e ▷ X_p)` is the vector of `H^p_{op}` given by the left
unit constraint; the symbols with another upper index vanish on `u_{i₂} ⊗ g`. -/
theorem sixJSymbol_unit_left (o i₂ i₃ i₄ : SimpleClass C) (e : 𝟙_ C ≅ o.out)
    (g : i₄.out ⟶ i₂.out ⊗ i₃.out) :
    sixJSymbol k C o i₂ i₃ i₄ i₂ i₄ (((λ_ i₂.out).inv ≫ e.hom ▷ i₂.out) ⊗ₜ[k] g) =
        ((λ_ i₄.out).inv ≫ e.hom ▷ i₄.out) ⊗ₜ[k] g ∧
      ∀ l : SimpleClass C, l ≠ i₄ →
        sixJSymbol k C o i₂ i₃ i₄ i₂ l (((λ_ i₂.out).inv ≫ e.hom ▷ i₂.out) ⊗ₜ[k] g) = 0 :=
  sixJSymbol_tmul_of_comp_eq k o i₂ i₃ i₄ i₂ i₄ _ g _ g (leftUnit_comp_associator_hom e.hom g)

/-- Normalisation in the middle, the triangle axiom: the symbol with `i₂ = o` and indices
`j = i₁`, `l = i₃` sends `r_{i₁} ⊗ g` to `g ⊗ u_{i₃}`, where `r_p = ρ_p⁻¹ ≫ (X_p ◁ e)` is the
vector of `H^p_{po}` given by the right unit constraint and `u_p = λ_p⁻¹ ≫ (e ▷ X_p)`. -/
theorem sixJSymbol_unit_middle (o i₁ i₃ i₄ : SimpleClass C) (e : 𝟙_ C ≅ o.out)
    (g : i₄.out ⟶ i₁.out ⊗ i₃.out) :
    sixJSymbol k C i₁ o i₃ i₄ i₁ i₃ (((ρ_ i₁.out).inv ≫ i₁.out ◁ e.hom) ⊗ₜ[k] g) =
      g ⊗ₜ[k] ((λ_ i₃.out).inv ≫ e.hom ▷ i₃.out) :=
  (sixJSymbol_tmul_of_comp_eq k i₁ o i₃ i₄ i₁ i₃ _ g g _
    (middleUnit_comp_associator_hom e.hom g)).1

/-- Normalisation on the right: the symbol with `i₃ = o`, `i₄ = j` and `l = i₂` sends
`f ⊗ r_j` to `f ⊗ r_{i₂}`, where `r_p = ρ_p⁻¹ ≫ (X_p ◁ e)`. -/
theorem sixJSymbol_unit_right (o i₁ i₂ j : SimpleClass C) (e : 𝟙_ C ≅ o.out)
    (f : j.out ⟶ i₁.out ⊗ i₂.out) :
    sixJSymbol k C i₁ i₂ o j j i₂ (f ⊗ₜ[k] ((ρ_ j.out).inv ≫ j.out ◁ e.hom)) =
      f ⊗ₜ[k] ((ρ_ i₂.out).inv ≫ i₂.out ◁ e.hom) :=
  (sixJSymbol_tmul_of_comp_eq k i₁ i₂ o j j i₂ f _ f _
    (rightUnit_comp_associator_hom e.hom f)).1

end Semisimple

/-! ### Graded vector spaces with a 3-cocycle -/

section VecG

open groupCohomology

universe u' v'

variable (k : Type u') [Field k] [IsAlgClosed k] {G : Type v'} [Group G] [Finite G]
  (ω : mulCocycles₃ G kˣ) [DecidableEq (SimpleClass (VecG k ω))]

/-- The 6j-symbols of `Vec_G^ω` are the values of the 3-cocycle: the fusion spaces
`H^{xy}_{x,y}` are lines, and they have non-zero vectors `φ_{x,y}` such that the symbol with
indices `x`, `y`, `z`, `xyz`, `xy`, `yz` sends `φ_{x,y} ⊗ φ_{xy,z}` to
`ω(x, y, z) • φ_{x,yz} ⊗ φ_{y,z}`, while the symbols with another upper index vanish on
`φ_{x,y} ⊗ φ_{xy,z}`. The vector `φ_{x,y}` is indexed by `w` and a proof of `w = x * y`. -/
theorem exists_sixJSymbol_vecG :
    ∃ φ : ∀ x y w : G, w = x * y → fusionSpace k (VecG k ω) (VecG.simpleClassEquiv k ω x)
        (VecG.simpleClassEquiv k ω y) (VecG.simpleClassEquiv k ω w),
      (∀ x y w h, φ x y w h ≠ 0) ∧
      (∀ x y z : G,
        sixJSymbol k (VecG k ω) (VecG.simpleClassEquiv k ω x) (VecG.simpleClassEquiv k ω y)
            (VecG.simpleClassEquiv k ω z) (VecG.simpleClassEquiv k ω (x * y * z))
            (VecG.simpleClassEquiv k ω (x * y)) (VecG.simpleClassEquiv k ω (y * z))
            (φ x y (x * y) rfl ⊗ₜ[k] φ (x * y) z (x * y * z) rfl) =
          ((ω.1 x y z : kˣ) : k) •
            (φ x (y * z) (x * y * z) (mul_assoc x y z) ⊗ₜ[k] φ y z (y * z) rfl)) ∧
      ∀ (x y z : G) (l : SimpleClass (VecG k ω)), l ≠ VecG.simpleClassEquiv k ω (y * z) →
        sixJSymbol k (VecG k ω) (VecG.simpleClassEquiv k ω x) (VecG.simpleClassEquiv k ω y)
            (VecG.simpleClassEquiv k ω z) (VecG.simpleClassEquiv k ω (x * y * z))
            (VecG.simpleClassEquiv k ω (x * y)) l
            (φ x y (x * y) rfl ⊗ₜ[k] φ (x * y) z (x * y * z) rfl) = 0 := by
  obtain ⟨φ, hφ0, hφ⟩ := VecG.exists_fusion_family
    (fun x => (VecG.simpleClassEquiv k ω x).out)
    (fun x => (VecG.nonempty_out_simpleClassEquiv_iso k ω x).some)
  have key := fun x y z : G => sixJSymbol_tmul_of_comp_eq k (VecG.simpleClassEquiv k ω x)
    (VecG.simpleClassEquiv k ω y) (VecG.simpleClassEquiv k ω z)
    (VecG.simpleClassEquiv k ω (x * y * z)) (VecG.simpleClassEquiv k ω (x * y))
    (VecG.simpleClassEquiv k ω (y * z)) (φ x y (x * y) rfl) (φ (x * y) z (x * y * z) rfl)
    (((ω.1 x y z : kˣ) : k) • φ x (y * z) (x * y * z) (mul_assoc x y z)) (φ y z (y * z) rfl)
    ((hφ x y z).trans (Linear.smul_comp _ _ _ _ _ _).symm)
  exact ⟨φ, hφ0, fun x y z => (key x y z).1.trans (TensorProduct.smul_tmul' _ _ _).symm,
    fun x y z l hl => (key x y z).2 l hl⟩

/-- The symbols of `Vec_G^ω` with lower indices `x`, `y`, `z`, `xyz` are zero except the one
with the upper indices `xy` and `yz`, in this order: the first upper index is the class of the
simple summand of `X_x ⊗ X_y`, the second that of `X_y ⊗ X_z`. -/
theorem sixJSymbol_vecG_ne_zero_iff (x y z : G) (j l : SimpleClass (VecG k ω)) :
    sixJSymbol k (VecG k ω) (VecG.simpleClassEquiv k ω x) (VecG.simpleClassEquiv k ω y)
        (VecG.simpleClassEquiv k ω z) (VecG.simpleClassEquiv k ω (x * y * z)) j l ≠ 0 ↔
      j = VecG.simpleClassEquiv k ω (x * y) ∧ l = VecG.simpleClassEquiv k ω (y * z) := by
  constructor
  · intro h
    by_contra hjl
    refine h (LinearMap.ext fun v => ?_)
    rw [LinearMap.zero_apply]
    by_cases hj : j = VecG.simpleClassEquiv k ω (x * y)
    · exact TensorProduct.induction_on (sixJSymbol k (VecG k ω) _ _ _ _ j l v) rfl
        (fun a b => (congrArg (fun t : fusionSpace k (VecG k ω) (VecG.simpleClassEquiv k ω y)
            (VecG.simpleClassEquiv k ω z) l => a ⊗ₜ[k] t)
          (VecG.eq_zero_of_ne_simpleClassEquiv_mul k ω y z l (fun hl => hjl ⟨hj, hl⟩) b)).trans
            (TensorProduct.tmul_zero _ a))
        (fun a b ha hb => by rw [ha, hb, add_zero])
    · exact TensorProduct.induction_on v (map_zero _)
        (fun f g => (congrArg (fun t : fusionSpace k (VecG k ω) (VecG.simpleClassEquiv k ω x)
            (VecG.simpleClassEquiv k ω y) j => sixJSymbol k (VecG k ω) _ _ _ _ j l (t ⊗ₜ[k] g))
          (VecG.eq_zero_of_ne_simpleClassEquiv_mul k ω x y j hj f)).trans
            ((congrArg _ (TensorProduct.zero_tmul _ g)).trans (map_zero _)))
        (fun a b ha hb => by rw [map_add, ha, hb, add_zero])
  · rintro ⟨rfl, rfl⟩ h
    obtain ⟨φ, hφ0, hφ, -⟩ := exists_sixJSymbol_vecG k ω
    have h1 := hφ x y z
    rw [h, LinearMap.zero_apply] at h1
    have h2 := (smul_eq_zero.1 h1.symm).resolve_left (Units.ne_zero _)
    exact hφ0 y z (y * z) rfl (eq_zero_of_tmul_eq_tmul_of_notMem_span (a := 0) (b' := 0)
      (fun hmem => hφ0 x (y * z) (x * y * z) (mul_assoc x y z)
        ((Submodule.mem_span_singleton.1 hmem).choose_spec.symm.trans (smul_zero _)))
      (h2.trans (TensorProduct.zero_tmul _ _).symm))

/-- A value that depends on no choice of vectors: for the class `s` of the one-dimensional
object of degree `x` and a class `o` of the unit object, the symbol with all four lower
indices `s` and both upper indices `o` sends `f ⊗ u` to
`ω(1, 1, x) ω(x, x, x) ω(x, 1, 1) • r ⊗ f`, for every `f : X_o ⟶ X_s ⊗ X_s` and the vectors
`u = λ⁻¹ ≫ (e ▷ X_s)` and `r = ρ⁻¹ ≫ (X_s ◁ e)` given by the unit constraints. -/
theorem sixJSymbol_vecG_self (x : G) (o : SimpleClass (VecG k ω)) (e : 𝟙_ (VecG k ω) ≅ o.out)
    (f : o.out ⟶ (VecG.simpleClassEquiv k ω x).out ⊗ (VecG.simpleClassEquiv k ω x).out) :
    sixJSymbol k (VecG k ω) (VecG.simpleClassEquiv k ω x) (VecG.simpleClassEquiv k ω x)
        (VecG.simpleClassEquiv k ω x) (VecG.simpleClassEquiv k ω x) o o
        (f ⊗ₜ[k] ((λ_ (VecG.simpleClassEquiv k ω x).out).inv ≫
          e.hom ▷ (VecG.simpleClassEquiv k ω x).out)) =
      ((ω.1 1 1 x * ω.1 x x x * ω.1 x 1 1 : kˣ) : k) •
        (((ρ_ (VecG.simpleClassEquiv k ω x).out).inv ≫
          (VecG.simpleClassEquiv k ω x).out ◁ e.hom) ⊗ₜ[k] f) := by
  have h := VecG.leftUnitor_inv_comp_whiskerRight_comp_associator_of_iso_single x
    (VecG.nonempty_out_simpleClassEquiv_iso k ω x).some (e.hom ≫ f)
  rw [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc] at h
  refine ((sixJSymbol_tmul_of_comp_eq k (VecG.simpleClassEquiv k ω x)
    (VecG.simpleClassEquiv k ω x) (VecG.simpleClassEquiv k ω x) (VecG.simpleClassEquiv k ω x)
    o o f _ (((ω.1 1 1 x * ω.1 x x x * ω.1 x 1 1 : kˣ) : k) •
      ((ρ_ (VecG.simpleClassEquiv k ω x).out).inv ≫
        (VecG.simpleClassEquiv k ω x).out ◁ e.hom)) f ?_).1).trans
    (TensorProduct.smul_tmul' _ _ _)
  rw [Category.assoc, h, Linear.smul_comp, Category.assoc]

end VecG

/-! ### The semion -/

section Semion

open VecG groupCohomology

/-- In the semion category, graded vector spaces of the group with two elements whose
associator is `-1` on the triple of generators, the symbol with all four lower indices the
semion `s` and both upper indices the class `1` of the unit object sends `f ⊗ u` to
`-(r ⊗ f)`: the sign is the Frobenius–Schur indicator of the semion. With the trivial
associator the sign would be `+1`. -/
theorem sixJSymbol_semion [DecidableEq SemionClass]
    (e : 𝟙_ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) ≅ (semionClass 1).out)
    (f : (semionClass 1).out ⟶ (semionClass genTwo).out ⊗ (semionClass genTwo).out) :
    sixJSymbol ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) (semionClass genTwo)
        (semionClass genTwo) (semionClass genTwo) (semionClass genTwo) (semionClass 1)
        (semionClass 1)
        (f ⊗ₜ[ℂ] ((λ_ (semionClass genTwo).out).inv ≫ e.hom ▷ (semionClass genTwo).out)) =
      -(((ρ_ (semionClass genTwo).out).inv ≫ (semionClass genTwo).out ◁ e.hom) ⊗ₜ[ℂ] f) := by
  have h := sixJSymbol_vecG_self ℂ (mulAbelianCocycles₃.toCocycle semion) genTwo
    (semionClass 1) e f
  have hc : (mulAbelianCocycles₃.toCocycle semion).1 1 1 genTwo *
      (mulAbelianCocycles₃.toCocycle semion).1 genTwo genTwo genTwo *
      (mulAbelianCocycles₃.toCocycle semion).1 genTwo 1 1 = -1 := by
    simp [mulAbelianCocycles₃.toCocycle_apply, semion, one_ne_genTwo]
  rw [hc, Units.val_neg, Units.val_one, neg_smul, one_smul] at h
  exact h

/-- The test `TensorCat.SixJSymbolSanity.sixJSymbol_semion` is not empty: the unit object is
the chosen simple object of its class up to isomorphism, and there is a non-zero morphism from
it to the tensor square of the semion. -/
theorem exists_semion_fusion_ne_zero :
    Nonempty (𝟙_ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) ≅ (semionClass 1).out) ∧
      ∃ f : (semionClass 1).out ⟶ (semionClass genTwo).out ⊗ (semionClass genTwo).out,
        f ≠ 0 := by
  obtain ⟨φ, hφ0, -⟩ := VecG.exists_fusion_family
    (fun x => (semionClass x).out)
    (fun x => (VecG.nonempty_out_simpleClassEquiv_iso ℂ
      (mulAbelianCocycles₃.toCocycle semion) x).some)
  obtain ⟨e₁⟩ := VecG.nonempty_unit_iso_single (k := ℂ)
    (ω := mulAbelianCocycles₃.toCocycle semion)
  obtain ⟨e₂⟩ := VecG.nonempty_out_simpleClassEquiv_iso ℂ
    (mulAbelianCocycles₃.toCocycle semion) 1
  exact ⟨⟨e₁ ≪≫ e₂.symm⟩, φ genTwo genTwo 1 genTwo_mul_genTwo.symm,
    hφ0 genTwo genTwo 1 genTwo_mul_genTwo.symm⟩

end Semion

end SixJSymbolSanity

end TensorCat

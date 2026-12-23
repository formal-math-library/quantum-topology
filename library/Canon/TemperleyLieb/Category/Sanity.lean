import Canon.TemperleyLieb.Category
import Canon.Lemmas.TemperleyLieb.ComposeLaws
import Canon.Lemmas.TemperleyLieb.Count
import Canon.Lemmas.TemperleyLieb.GeneratorDiagram
import Canon.Lemmas.TemperleyLieb.Monoidal
import Canon.Lemmas.TemperleyLieb.Presentation
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Tests for the Temperley–Lieb category and the Temperley–Lieb algebras

Values: a circle is worth the loop value, the morphism spaces are free with Catalan numbers as
ranks, the algebra on `n` strands has rank `catalan n`, the generators satisfy
`e * e = δ • e`, `u₁ * u₂ * u₁ = u₁` and commute when far apart; the source's compound web
`(2 e + 3)² = (12 + 4 δ) e + 9`; the zigzag of a cup and a cap is a straight strand.  Failures:
the algebra on three strands is not commutative, there is no nonzero morphism between an even
and an odd number of points, a circle that crosses the middle line four times is one circle and
two circles are not one.  Properties: composition is bilinear and compatible with
reflection; the diagrams with a pair of U-turns at neighbouring positions generate the algebra
on `n` strands, they satisfy `eᵢ² = δ eᵢ`, `eᵢ eᵢ±₁ eᵢ = eᵢ`, `eᵢ eⱼ = eⱼ eᵢ` for every `n`,
and these relations are complete: the algebra is the one presented by these generators and
relations.  Two values of this universal property: `eᵢ ↦ -eᵢ` is an isomorphism between the
algebras with loop values `δ` and `-δ`, and `eᵢ ↦ e_{n-i}` is an involutive automorphism.
Horizontal stacking is a monoidal structure (objects add, diagrams are placed side by side) in
which the strand is its own dual by the cup and the cap.  The source's case: over the Laurent
polynomials in Kauffman's variable `A` with loop value `-A² - A⁻²`, the crossing
`-A • 1 - A⁻¹ • e` satisfies the three Reidemeister moves, a kink being worth `A³`.
-/

namespace TemperleyLiebB.CategoryTest

open CategoryTheory

universe u

variable {k : Type u} [CommRing k] (δ : k) {l m n p : ℕ}

/-! ### Diagrams and elements used in the tests -/

/-- The generator on two strands: a cap below a cup. -/
def e : Diagram 2 2 :=
  Diagram.cupCap 0 (by decide)

/-- The first generator on three strands. -/
def u₁ : Diagram 3 3 :=
  Diagram.cupCap 0 (by decide)

/-- The second generator on three strands. -/
def u₂ : Diagram 3 3 :=
  Diagram.cupCap 1 (by decide)

/-- The first generator on four strands. -/
def w₁ : Diagram 4 4 :=
  Diagram.cupCap 0 (by decide)

/-- The second generator on four strands. -/
def w₂ : Diagram 4 4 :=
  Diagram.cupCap 1 (by decide)

/-- The third generator on four strands. -/
def w₃ : Diagram 4 4 :=
  Diagram.cupCap 2 (by decide)

/-- A combination of diagrams with `m` bottom and `n` top points, as a morphism from `m` to
`n` of the Temperley–Lieb category. -/
def hom (x : Diagram m n →₀ k) : TLCat.obj k δ m ⟶ TLCat.obj k δ n :=
  x

/-- A combination of diagrams with `n` bottom and `n` top points, as an element of the
Temperley–Lieb algebra on `n` strands. -/
def elt (x : Diagram n n →₀ k) : TL k δ n :=
  x

/-! ### The category -/

/-- The object `3` is the natural number `3`. -/
theorem obj_three : @Eq ℕ (TLCat.obj ℤ 0 3) 3 :=
  rfl

/-- The identity morphism of `n` is the identity diagram. -/
theorem id_eq (n : ℕ) : 𝟙 (TLCat.obj k δ n) = hom δ (Finsupp.single (Diagram.id n) 1) :=
  rfl

/-- On diagrams with coefficients, `f ≫ g` is the diagram of `g` stacked on that of `f`, and each
closed loop gives a factor `δ`. -/
theorem single_comp_single (a : Diagram l m) (b : Diagram m p) (r s : k) :
    hom δ (Finsupp.single a r) ≫ hom δ (Finsupp.single b s) =
      hom δ (Finsupp.single (a.comp b) (r * s * δ ^ a.loops b)) :=
  compose_single_single δ a b r s

/-- A circle is worth the loop value: a cup followed by a cap is `δ` times the identity of the
object `0`. -/
theorem cup_comp_cap (c : Diagram 0 2) (d : Diagram 2 0) :
    hom δ (Finsupp.single c 1) ≫ hom δ (Finsupp.single d 1) = δ • 𝟙 (TLCat.obj k δ 0) := by
  have h : ∀ (c : Diagram 0 2) (d : Diagram 2 0), c.comp d = Diagram.id 0 ∧ c.loops d = 1 := by
    decide
  rw [single_comp_single, (h c d).1, (h c d).2]
  show Finsupp.single (Diagram.id 0) (1 * 1 * δ ^ 1) = δ • Finsupp.single (Diagram.id 0) (1 : k)
  simp

/-- Over the integers with loop value `2`, a cup followed by a cap is twice the empty diagram. -/
theorem cup_comp_cap_two (c : Diagram 0 2) (d : Diagram 2 0) :
    hom (2 : ℤ) (Finsupp.single c 1) ≫ hom (2 : ℤ) (Finsupp.single d 1) =
      hom (2 : ℤ) (Finsupp.single (Diagram.id 0) 2) := by
  rw [cup_comp_cap]
  show (2 : ℤ) • Finsupp.single (Diagram.id 0) (1 : ℤ) = Finsupp.single (Diagram.id 0) 2
  simp

/-- Khovanov's linear Temperley–Lieb category is the case of Laurent polynomials over the
integers with loop value `q + q⁻¹`, on the objects with an even number of points: there a cup
followed by a cap is `q + q⁻¹` times the empty diagram. -/
theorem cup_comp_cap_laurent (c : Diagram 0 2) (d : Diagram 2 0) :
    hom (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ)
        (Finsupp.single c 1) ≫
      hom (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ)
        (Finsupp.single d 1) =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
        𝟙 (TLCat.obj (LaurentPolynomial ℤ) (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) 0) :=
  cup_comp_cap _ c d

/-- A cap followed by a cup is the generator on two strands, with no factor. -/
theorem cap_comp_cup (d : Diagram 2 0) (c : Diagram 0 2) :
    hom δ (Finsupp.single d 1) ≫ hom δ (Finsupp.single c 1) = hom δ (Finsupp.single e 1) := by
  have h : ∀ (d : Diagram 2 0) (c : Diagram 0 2), d.comp c = e ∧ d.loops c = 0 := by
    decide
  rw [single_comp_single, (h d c).1, (h d c).2]
  simp

/-- The morphisms from `m` to `n` form a free module whose rank is the number of diagrams: the
Catalan number `catalan ((m + n) / 2)` when `m + n` is even, and zero when it is odd. -/
theorem finrank_hom [Nontrivial k] (m n : ℕ) :
    Module.finrank k (TLCat.obj k δ m ⟶ TLCat.obj k δ n) =
      if Even (m + n) then catalan ((m + n) / 2) else 0 := by
  have key : Module.finrank k (Diagram m n →₀ k) = Fintype.card (Diagram m n) :=
    Module.finrank_finsupp_self k
  rw [← card_diagram]
  exact key

/-- Khovanov's count: between `2 * m` and `2 * n` points the morphisms have rank
`catalan (m + n)`, the number of crossingless matchings of `2 * (m + n)` points. -/
theorem finrank_hom_two_mul [Nontrivial k] (m n : ℕ) :
    Module.finrank k (TLCat.obj k δ (2 * m) ⟶ TLCat.obj k δ (2 * n)) = catalan (m + n) := by
  rw [finrank_hom, if_pos ⟨m + n, by ring⟩, ← mul_add, Nat.mul_div_cancel_left _ two_pos]

/-- The diagrams form a basis of the morphisms from `m` to `n`. -/
theorem exists_basis_hom (m n : ℕ) :
    ∃ b : Module.Basis (Diagram m n) k (TLCat.obj k δ m ⟶ TLCat.obj k δ n),
      ∀ a, b a = hom δ (Finsupp.single a 1) :=
  ⟨Finsupp.basisSingleOne, fun a => congrFun Finsupp.coe_basisSingleOne a⟩

/-- There is no nonzero morphism between an even and an odd number of points. -/
theorem hom_eq_zero_of_odd (h : Odd (m + n)) (f : TLCat.obj k δ m ⟶ TLCat.obj k δ n) : f = 0 := by
  have h0 : Fintype.card (Diagram m n) = 0 := by
    rw [card_diagram, if_neg (Nat.not_even_iff_odd.mpr h)]
  have : IsEmpty (Diagram m n) := Fintype.card_eq_zero_iff.mp h0
  have key : ∀ x : Diagram m n →₀ k, x = 0 := fun x => Finsupp.ext fun d => isEmptyElim d
  exact key f

/-- Over a nontrivial ring the objects `0` and `1` are not isomorphic. -/
theorem not_iso_zero_one [Nontrivial k] : IsEmpty (TLCat.obj k δ 0 ≅ TLCat.obj k δ 1) := by
  refine ⟨fun i => ?_⟩
  have h1 : i.hom = 0 := hom_eq_zero_of_odd δ (by decide) i.hom
  have h2 : 𝟙 (TLCat.obj k δ 0) = 0 := by rw [← i.hom_inv_id, h1, Limits.zero_comp]
  have h3 : (Finsupp.single (Diagram.id 0) 1 : Diagram 0 0 →₀ k) = 0 := h2
  have h4 := congrArg (fun f : Diagram 0 0 →₀ k => f (Diagram.id 0)) h3
  simp at h4

/-- Composition is linear in the first argument. -/
theorem smul_comp (r : k) (f : TLCat.obj k δ l ⟶ TLCat.obj k δ m)
    (g : TLCat.obj k δ m ⟶ TLCat.obj k δ p) : (r • f) ≫ g = r • (f ≫ g) :=
  Linear.smul_comp _ _ _ r f g

/-- Reflection in a horizontal line reverses composition. -/
theorem flipLin_comp (x : Diagram l m →₀ k) (y : Diagram m p →₀ k) :
    hom δ (flipLin y) ≫ hom δ (flipLin x) = hom δ (flipLin (hom δ x ≫ hom δ y)) :=
  (flipLin_compose δ x y).symm

/-! ### The algebras -/

/-- The unit of the algebra is the identity diagram. -/
theorem one_eq (n : ℕ) : (1 : TL k δ n) = elt δ (Finsupp.single (Diagram.id n) 1) :=
  rfl

/-- In a product the diagrams of the first factor are placed above those of the second. -/
theorem elt_mul_elt (x y : Diagram n n →₀ k) : elt δ x * elt δ y = elt δ (compose δ y x) :=
  rfl

/-- The product of the algebra is composition in the category in the opposite order: `x * y` is
`y` followed by `x`. -/
theorem elt_mul_elt_eq_comp (x y : Diagram n n →₀ k) :
    elt δ x * elt δ y = hom δ y ≫ hom δ x :=
  rfl

/-- The product of two diagrams with coefficients. -/
theorem single_mul_single (a b : Diagram n n) (r s : k) :
    elt δ (Finsupp.single a r) * elt δ (Finsupp.single b s) =
      elt δ (Finsupp.single (b.comp a) (s * r * δ ^ b.loops a)) :=
  compose_single_single δ b a s r

/-- The algebra on `n` strands is free of rank `catalan n`. -/
theorem finrank_TL [Nontrivial k] (n : ℕ) : Module.finrank k (TL k δ n) = catalan n := by
  have key : Module.finrank k (Diagram n n →₀ k) = Fintype.card (Diagram n n) :=
    Module.finrank_finsupp_self k
  rw [← card_diagram_self]
  exact key

/-- The algebra on three strands has rank five. -/
theorem finrank_TL_three [Nontrivial k] : Module.finrank k (TL k δ 3) = 5 := by
  rw [finrank_TL, catalan_three]

/-- The algebra on one strand consists of the multiples of the unit. -/
theorem TL_one (x : TL k δ 1) : ∃ r : k, x = r • 1 := by
  have key : ∀ y : Diagram 1 1 →₀ k, ∃ r : k, y = r • Finsupp.single (Diagram.id 1) 1 := by
    intro y
    refine ⟨y (Diagram.id 1), ?_⟩
    ext d
    have hd : ∀ d : Diagram 1 1, d = Diagram.id 1 := by decide
    rw [hd d]
    simp
  exact key x

/-- The generator on two strands squares to the loop value times itself. -/
theorem e_mul_e :
    elt δ (Finsupp.single e 1) * elt δ (Finsupp.single e 1) = δ • elt δ (Finsupp.single e 1) := by
  have h : e.comp e = e ∧ e.loops e = 1 := by decide
  rw [single_mul_single, h.1, h.2]
  show Finsupp.single e (1 * 1 * δ ^ 1) = δ • Finsupp.single e (1 : k)
  simp

/-- Over the complex numbers with loop value `β`, the setting of Ridout and Saint-Aubin, the
generator on two strands squares to `β` times itself. -/
theorem e_mul_e_complex (β : ℂ) :
    elt β (Finsupp.single e 1) * elt β (Finsupp.single e 1) = β • elt β (Finsupp.single e 1) :=
  e_mul_e β

/-- With loop value `0` over the integers the generator on two strands squares to zero. -/
theorem e_mul_e_zero :
    elt (0 : ℤ) (Finsupp.single e 1) * elt (0 : ℤ) (Finsupp.single e 1) = 0 := by
  rw [e_mul_e]
  exact zero_smul ℤ _

/-- With loop value `2` over the integers, `(3 e) * (5 e) = 30 e`. -/
theorem e_mul_e_two :
    elt (2 : ℤ) (Finsupp.single e 3) * elt (2 : ℤ) (Finsupp.single e 5) =
      elt (2 : ℤ) (Finsupp.single e 30) := by
  have h : e.comp e = e ∧ e.loops e = 1 := by decide
  rw [single_mul_single, h.1, h.2]
  norm_num

/-- On three strands `u₁ * u₂ * u₁ = u₁`, with no factor. -/
theorem u₁_mul_u₂_mul_u₁ :
    elt δ (Finsupp.single u₁ 1) * elt δ (Finsupp.single u₂ 1) * elt δ (Finsupp.single u₁ 1) =
      elt δ (Finsupp.single u₁ 1) := by
  have h : u₂.loops u₁ = 0 ∧ u₁.comp (u₂.comp u₁) = u₁ ∧ u₁.loops (u₂.comp u₁) = 0 := by
    decide
  rw [single_mul_single, single_mul_single, h.1, h.2.1, h.2.2]
  simp

/-- In the product `u₁ * u₂` on three strands the arc on the top edge is that of `u₁` and the
arc on the bottom edge is that of `u₂`: the first factor is on top. -/
theorem u₁_mul_u₂_top :
    ∃ D : Diagram 3 3, D.1 (Sum.inr 0) = Sum.inr 1 ∧ D.1 (Sum.inl 1) = Sum.inl 2 ∧
      elt δ (Finsupp.single u₁ 1) * elt δ (Finsupp.single u₂ 1) = elt δ (Finsupp.single D 1) := by
  refine ⟨u₂.comp u₁, by decide, by decide, ?_⟩
  have h : u₂.loops u₁ = 0 := by decide
  rw [single_mul_single, h]
  simp

/-- Generators that are far apart commute, here the first and the third on four strands. -/
theorem w₁_mul_w₃ :
    elt δ (Finsupp.single w₁ 1) * elt δ (Finsupp.single w₃ 1) =
      elt δ (Finsupp.single w₃ 1) * elt δ (Finsupp.single w₁ 1) := by
  have h : w₃.comp w₁ = w₁.comp w₃ ∧ w₃.loops w₁ = w₁.loops w₃ := by decide
  rw [single_mul_single, single_mul_single, h.1, h.2]

/-- The algebra on three strands is not commutative over a nontrivial ring. -/
theorem u₁_mul_u₂_ne [Nontrivial k] :
    elt δ (Finsupp.single u₁ 1) * elt δ (Finsupp.single u₂ 1) ≠
      elt δ (Finsupp.single u₂ 1) * elt δ (Finsupp.single u₁ 1) := by
  have h : u₂.loops u₁ = 0 ∧ u₁.loops u₂ = 0 ∧ u₂.comp u₁ ≠ u₁.comp u₂ := by decide
  rw [single_mul_single, single_mul_single, h.1, h.2.1]
  intro h'
  exact h.2.2 (Finsupp.single_left_injective (by simp : (1 : k) * 1 * δ ^ 0 ≠ 0) h')

/-- The scalars act through the identity diagram. -/
theorem algebraMap_eq (n : ℕ) (r : k) :
    algebraMap k (TL k δ n) r = elt δ (Finsupp.single (Diagram.id n) r) := by
  rw [Algebra.algebraMap_eq_smul_one]
  show r • Finsupp.single (Diagram.id n) (1 : k) = Finsupp.single (Diagram.id n) r
  simp

/-! ### Circles that cross the middle line more than twice -/

/-- Two nested U-turns on four top points. -/
def rainbow : Diagram 0 4 :=
  ⟨Sum.elim Fin.elim0 ![Sum.inr 3, Sum.inr 2, Sum.inr 1, Sum.inr 0], by decide⟩

/-- Two U-turns side by side on four bottom points. -/
def capPairs : Diagram 4 0 :=
  ⟨Sum.elim ![Sum.inl 1, Sum.inl 0, Sum.inl 3, Sum.inl 2] Fin.elim0, by decide⟩

/-- Nested cups closed by caps side by side form a single circle through the four middle points,
worth one factor `δ`. -/
theorem rainbow_comp_capPairs :
    hom δ (Finsupp.single rainbow 1) ≫ hom δ (Finsupp.single capPairs 1) =
      δ • 𝟙 (TLCat.obj k δ 0) := by
  have h : rainbow.comp capPairs = Diagram.id 0 ∧ rainbow.loops capPairs = 1 := by decide
  rw [single_comp_single, h.1, h.2]
  show Finsupp.single (Diagram.id 0) (1 * 1 * δ ^ 1) = δ • Finsupp.single (Diagram.id 0) (1 : k)
  simp

/-- Nested cups closed by their mirror image form two circles, worth `δ ^ 2`. -/
theorem rainbow_comp_flip :
    hom δ (Finsupp.single rainbow 1) ≫ hom δ (Finsupp.single rainbow.flip 1) =
      δ ^ 2 • 𝟙 (TLCat.obj k δ 0) := by
  have h : rainbow.comp rainbow.flip = Diagram.id 0 ∧ rainbow.loops rainbow.flip = 2 := by decide
  rw [single_comp_single, h.1, h.2]
  show Finsupp.single (Diagram.id 0) (1 * 1 * δ ^ 2) =
    δ ^ 2 • Finsupp.single (Diagram.id 0) (1 : k)
  simp

/-- At loop value `3` the two closures of the nested cups are worth `3` and `9`. -/
theorem rainbow_closures_three :
    hom (3 : ℤ) (Finsupp.single rainbow 1) ≫ hom (3 : ℤ) (Finsupp.single capPairs 1) =
        hom (3 : ℤ) (Finsupp.single (Diagram.id 0) 3) ∧
      hom (3 : ℤ) (Finsupp.single rainbow 1) ≫ hom (3 : ℤ) (Finsupp.single rainbow.flip 1) =
        hom (3 : ℤ) (Finsupp.single (Diagram.id 0) 9) := by
  rw [rainbow_comp_capPairs, rainbow_comp_flip]
  constructor
  · show (3 : ℤ) • Finsupp.single (Diagram.id 0) (1 : ℤ) = Finsupp.single (Diagram.id 0) 3
    simp
  · show (3 : ℤ) ^ 2 • Finsupp.single (Diagram.id 0) (1 : ℤ) = Finsupp.single (Diagram.id 0) 9
    simp

/-- In the algebra on four strands `(e₁ e₃) e₂ (e₁ e₃) = δ (e₁ e₃)`: the product closes one
circle, which goes through four points. -/
theorem w₁₃_mul_w₂_mul_w₁₃ :
    elt δ (Finsupp.single w₁ 1) * elt δ (Finsupp.single w₃ 1) * elt δ (Finsupp.single w₂ 1) *
        (elt δ (Finsupp.single w₁ 1) * elt δ (Finsupp.single w₃ 1)) =
      δ • (elt δ (Finsupp.single w₁ 1) * elt δ (Finsupp.single w₃ 1)) := by
  have h : w₃.loops w₁ = 0 ∧ w₂.loops (w₃.comp w₁) = 0 ∧
      (w₃.comp w₁).comp (w₂.comp (w₃.comp w₁)) = w₃.comp w₁ ∧
      (w₃.comp w₁).loops (w₂.comp (w₃.comp w₁)) = 1 := by decide
  rw [single_mul_single δ w₁ w₃, h.1, single_mul_single, h.2.1, single_mul_single, h.2.2.1,
    h.2.2.2]
  show Finsupp.single (w₃.comp w₁)
      (1 * 1 * δ ^ 0 * (1 * (1 * 1 * δ ^ 0) * δ ^ 0) * δ ^ 1) =
    δ • Finsupp.single (w₃.comp w₁) (1 * 1 * δ ^ 0)
  refine (congrArg (Finsupp.single (w₃.comp w₁)) ?_).trans (Finsupp.smul_single δ _ _).symm
  simp

/-! ### Generation -/

/-- Every element of the algebra is a combination of diagrams: an induction principle. -/
theorem elt_induction {P : TL k δ n → Prop} (x : TL k δ n) (zero : P 0)
    (single : ∀ (D : Diagram n n) (r : k), P (elt δ (Finsupp.single D r)))
    (add : ∀ x y, P x → P y → P (x + y)) : P x := by
  have key : ∀ y : Diagram n n →₀ k, P (elt δ y) := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => exact zero
    | add f g hf hg => exact add _ _ hf hg
    | single D r => exact single D r
  exact key x

/-- **The generators generate the Temperley–Lieb algebra** (Kuperberg: as a unital algebra the
endomorphisms of `n` points are generated by `e₁, …, e_{n-1}`): the subalgebra generated by the
diagrams with a pair of U-turns at two neighbouring positions is the whole algebra. -/
theorem adjoin_cupCap_eq_top (n : ℕ) :
    Algebra.adjoin k {x : TL k δ n | ∃ (i : ℕ) (hi : i + 1 < n),
      x = elt δ (Finsupp.single (Diagram.cupCap i hi) 1)} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hD : ∀ D : Diagram n n, elt δ (Finsupp.single D 1) ∈
      Algebra.adjoin k {x : TL k δ n | ∃ (i : ℕ) (hi : i + 1 < n),
        x = elt δ (Finsupp.single (Diagram.cupCap i hi) 1)} := by
    intro D
    induction D using Diagram.induction_cupCap with
    | hid => exact one_mem _
    | hstep d i hi ih hloop =>
      have h := single_mul_single δ (Diagram.cupCap i hi) d (1 : k) 1
      rw [hloop, pow_zero, mul_one, mul_one] at h
      rw [← h]
      exact mul_mem (Algebra.subset_adjoin ⟨i, hi, rfl⟩) ih
  refine elt_induction δ x (zero_mem _) (fun D r => ?_) (fun x y hx hy => add_mem hx hy)
  have h : elt δ (Finsupp.single D r) = r • elt δ (Finsupp.single D 1) := by
    show Finsupp.single D r = r • Finsupp.single D (1 : k)
    simp
  rw [h]
  exact Subalgebra.smul_mem _ (hD D) r

/-- Two algebra maps out of the Temperley–Lieb algebra that agree on the diagrams with a pair
of U-turns at neighbouring positions are equal. -/
theorem algHom_ext_cupCap {B : Type*} [Semiring B] [Algebra k B] {f g : TL k δ n →ₐ[k] B}
    (h : ∀ (i : ℕ) (hi : i + 1 < n), f (elt δ (Finsupp.single (Diagram.cupCap i hi) 1)) =
      g (elt δ (Finsupp.single (Diagram.cupCap i hi) 1))) : f = g := by
  refine AlgHom.ext_of_adjoin_eq_top (adjoin_cupCap_eq_top δ n) ?_
  rintro x ⟨i, hi, rfl⟩
  exact h i hi

/-- **The relations of the generators are complete** (Kuperberg: `eᵢ eⱼ = eⱼ eᵢ` for
`i ≠ j ± 1`, `eᵢ eᵢ±₁ eᵢ = eᵢ`, `eᵢ² = δ eᵢ` is a complete set of relations; Ridout and
Saint-Aubin: the diagram algebra is isomorphic to the algebra presented by generators `uᵢ` with
these relations). The Temperley–Lieb algebra on `n` strands, with the diagrams that have a pair
of U-turns at neighbouring positions, is the universal algebra with elements satisfying the
relations: for elements `b 0, …, b (n - 2)` of any algebra `B` that satisfy them there is exactly
one homomorphism of algebras sending the `i`-th of these diagrams to `b i`. -/
theorem existsUnique_algHom_of_relations {B : Type*} [Semiring B] [Algebra k B] (b : ℕ → B)
    (hsq : ∀ i, i + 1 < n → b i * b i = δ • b i)
    (hbraid : ∀ i j, i + 1 < n → j + 1 < n → (i = j + 1 ∨ j = i + 1) → b i * b j * b i = b i)
    (hcomm : ∀ i j, i + 1 < n → j + 1 < n → i + 1 < j → b i * b j = b j * b i) :
    ∃! f : TL k δ n →ₐ[k] B, ∀ (i : ℕ) (hi : i + 1 < n),
      f (elt δ (Finsupp.single (Diagram.cupCap i hi) 1)) = b i := by
  obtain ⟨f, hf⟩ := TL.exists_algHom_of_relations (k := k) (δ := δ) (n := n) b hsq hbraid hcomm
  have hf' : ∀ (i : ℕ) (hi : i + 1 < n),
      f (elt δ (Finsupp.single (Diagram.cupCap i hi) 1)) = b i := fun i hi => by
    have e : elt δ (Finsupp.single (Diagram.cupCap i hi) 1) = TL.gen k δ i hi :=
      (congrFun Finsupp.coe_basisSingleOne (Diagram.cupCap i hi)).symm
    rw [e]
    exact hf i hi
  exact ⟨f, hf', fun g hg => algHom_ext_cupCap δ fun i hi => (hg i hi).trans (hf' i hi).symm⟩

/-! ### The source's loop value: Kauffman's bracket -/

/-- The source's value of a closed loop, `-q ^ (1 / 2) - q ^ (-1 / 2)`, in Kauffman's variable
`A = q ^ (1 / 4)`: the Laurent polynomial `-A² - A⁻²` over the integers. -/
noncomputable def kauffmanLoop : LaurentPolynomial ℤ :=
  -LaurentPolynomial.T 2 - LaurentPolynomial.T (-2)

/-- The combination `a • 1 + b • e` of the two diagrams on two strands; the source's crossing is
the case `a = -A`, `b = -A⁻¹`, and the opposite crossing is the case `a = -A⁻¹`, `b = -A`. -/
noncomputable def crossing (a b : k) : Diagram 2 2 →₀ k :=
  Finsupp.single (Diagram.id 2) a + Finsupp.single e b

/-- The diagram from one point to three points with a strand from the bottom point to the first
top point and an arc joining the last two top points. -/
def cupRight : Diagram 1 3 :=
  ⟨Sum.elim ![Sum.inr 0] ![Sum.inl 0, Sum.inr 2, Sum.inr 1], by decide⟩

/-- The diagram from three points to one point with a strand from the first bottom point to the
top point and an arc joining the last two bottom points. -/
def capRight : Diagram 3 1 :=
  ⟨Sum.elim ![Sum.inr 0, Sum.inl 2, Sum.inl 1] ![Sum.inl 0], by decide⟩

/-- At the source's loop value a cup followed by a cap is `-A² - A⁻²` times the empty
diagram. -/
theorem cup_comp_cap_kauffman (c : Diagram 0 2) (d : Diagram 2 0) :
    hom kauffmanLoop (Finsupp.single c 1) ≫ hom kauffmanLoop (Finsupp.single d 1) =
      (-LaurentPolynomial.T 2 - LaurentPolynomial.T (-2) : LaurentPolynomial ℤ) •
        𝟙 (TLCat.obj (LaurentPolynomial ℤ) kauffmanLoop 0) :=
  cup_comp_cap _ c d

/-- The product of two combinations of the two diagrams on two strands. -/
theorem crossing_mul_crossing (a b a' b' : k) :
    elt δ (crossing a b) * elt δ (crossing a' b') =
      elt δ (crossing (a * a') (a * b' + b * a' + b * b' * δ)) := by
  have h : (Diagram.id 2).comp (Diagram.id 2) = Diagram.id 2 ∧
      (Diagram.id 2).loops (Diagram.id 2) = 0 ∧ e.comp (Diagram.id 2) = e ∧
      e.loops (Diagram.id 2) = 0 ∧ (Diagram.id 2).comp e = e ∧ (Diagram.id 2).loops e = 0 ∧
      e.comp e = e ∧ e.loops e = 1 := by decide
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have key : (elt δ (Finsupp.single (Diagram.id 2) a) + elt δ (Finsupp.single e b)) *
      (elt δ (Finsupp.single (Diagram.id 2) a') + elt δ (Finsupp.single e b')) =
      elt δ (crossing (a * a') (a * b' + b * a' + b * b' * δ)) := by
    rw [add_mul, mul_add, mul_add, single_mul_single, single_mul_single, single_mul_single,
      single_mul_single, h1, h2, h3, h4, h5, h6, h7, h8]
    show Finsupp.single (Diagram.id 2) (a' * a * δ ^ 0) + Finsupp.single e (b' * a * δ ^ 0) +
      (Finsupp.single e (a' * b * δ ^ 0) + Finsupp.single e (b' * b * δ ^ 1)) =
      Finsupp.single (Diagram.id 2) (a * a') + Finsupp.single e (a * b' + b * a' + b * b' * δ)
    rw [add_assoc, ← Finsupp.single_add, ← Finsupp.single_add]
    congr 2 <;> ring
  exact key

/-- **The second Reidemeister move** at the source's loop value: over the Laurent polynomials
in `A` with loop value `-A² - A⁻²`, the source's crossing `-A • 1 - A⁻¹ • e` times the opposite
crossing `-A⁻¹ • 1 - A • e` is the identity on two strands. -/
theorem crossing_mul_crossing_kauffman :
    elt kauffmanLoop (crossing (-LaurentPolynomial.T 1) (-LaurentPolynomial.T (-1))) *
      elt kauffmanLoop (crossing (-LaurentPolynomial.T (-1)) (-LaurentPolynomial.T 1)) = 1 := by
  rw [crossing_mul_crossing]
  have h1 : (-LaurentPolynomial.T 1 : LaurentPolynomial ℤ) * -LaurentPolynomial.T (-1) = 1 := by
    rw [neg_mul_neg, ← LaurentPolynomial.T_add]
    rfl
  have h2 : (-LaurentPolynomial.T 1 : LaurentPolynomial ℤ) * -LaurentPolynomial.T 1 +
      -LaurentPolynomial.T (-1) * -LaurentPolynomial.T (-1) +
      -LaurentPolynomial.T (-1) * -LaurentPolynomial.T 1 * kauffmanLoop = 0 := by
    rw [neg_mul_neg, neg_mul_neg, neg_mul_neg, ← LaurentPolynomial.T_add,
      ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, kauffmanLoop]
    norm_num
  rw [h1, h2]
  show Finsupp.single (Diagram.id 2) (1 : LaurentPolynomial ℤ) + Finsupp.single e 0 =
    Finsupp.single (Diagram.id 2) 1
  rw [Finsupp.single_zero, add_zero]

/-- **The first Reidemeister move** at the source's loop value: a kink, the source's crossing
`-A • 1 - A⁻¹ • e` on the first two of three strands between a cup and a cap on the last two,
is `A³ = q ^ (3 / 4)` times a straight strand. -/
theorem kink_kauffman :
    hom kauffmanLoop (Finsupp.single cupRight 1) ≫
        hom kauffmanLoop (Finsupp.single (Diagram.id 3) (-LaurentPolynomial.T 1) +
          Finsupp.single u₁ (-LaurentPolynomial.T (-1))) ≫
        hom kauffmanLoop (Finsupp.single capRight 1) =
      (LaurentPolynomial.T 3 : LaurentPolynomial ℤ) •
        𝟙 (TLCat.obj (LaurentPolynomial ℤ) kauffmanLoop 1) := by
  have h : (Diagram.id 3).comp capRight = capRight ∧ (Diagram.id 3).loops capRight = 0 ∧
      u₁.loops capRight = 0 ∧ cupRight.comp capRight = Diagram.id 1 ∧
      cupRight.loops capRight = 1 ∧ cupRight.comp (u₁.comp capRight) = Diagram.id 1 ∧
      cupRight.loops (u₁.comp capRight) = 0 := by decide
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have e1 : hom kauffmanLoop (Finsupp.single (Diagram.id 3) (-LaurentPolynomial.T 1) +
      Finsupp.single u₁ (-LaurentPolynomial.T (-1))) =
      hom kauffmanLoop (Finsupp.single (Diagram.id 3) (-LaurentPolynomial.T 1)) +
        hom kauffmanLoop (Finsupp.single u₁ (-LaurentPolynomial.T (-1))) := rfl
  rw [e1, Preadditive.add_comp, Preadditive.comp_add, single_comp_single, single_comp_single,
    single_comp_single, single_comp_single, h1, h2, h3, h4, h5, h6, h7]
  have key : (Finsupp.single (Diagram.id 1)
        (1 * (-LaurentPolynomial.T 1 * 1 * kauffmanLoop ^ 0) * kauffmanLoop ^ 1) +
      Finsupp.single (Diagram.id 1)
        (1 * (-LaurentPolynomial.T (-1) * 1 * kauffmanLoop ^ 0) * kauffmanLoop ^ 0) :
      Diagram 1 1 →₀ LaurentPolynomial ℤ) =
      (LaurentPolynomial.T 3 : LaurentPolynomial ℤ) • Finsupp.single (Diagram.id 1) 1 := by
    rw [← Finsupp.single_add, Finsupp.smul_single, smul_eq_mul, mul_one]
    congr 1
    rw [kauffmanLoop]
    simp only [pow_zero, pow_one, mul_one, one_mul, neg_mul, mul_neg, mul_sub, neg_neg,
      ← LaurentPolynomial.T_add]
    norm_num
  exact key

/-- On three strands `u₂ * u₁ * u₂ = u₂`, with no factor. -/
theorem u₂_mul_u₁_mul_u₂ :
    elt δ (Finsupp.single u₂ 1) * elt δ (Finsupp.single u₁ 1) * elt δ (Finsupp.single u₂ 1) =
      elt δ (Finsupp.single u₂ 1) := by
  have h : u₁.loops u₂ = 0 ∧ u₂.comp (u₁.comp u₂) = u₂ ∧ u₂.loops (u₁.comp u₂) = 0 := by
    decide
  rw [single_mul_single, single_mul_single, h.1, h.2.1, h.2.2]
  simp

/-- The generators on three strands square to the loop value times themselves. -/
theorem u_mul_u :
    elt δ (Finsupp.single u₁ 1) * elt δ (Finsupp.single u₁ 1) = δ • elt δ (Finsupp.single u₁ 1) ∧
      elt δ (Finsupp.single u₂ 1) * elt δ (Finsupp.single u₂ 1) =
        δ • elt δ (Finsupp.single u₂ 1) := by
  have h : u₁.comp u₁ = u₁ ∧ u₁.loops u₁ = 1 ∧ u₂.comp u₂ = u₂ ∧ u₂.loops u₂ = 1 := by decide
  rw [single_mul_single, single_mul_single, h.1, h.2.1, h.2.2.1, h.2.2.2]
  constructor
  · show Finsupp.single u₁ (1 * 1 * δ ^ 1) = δ • Finsupp.single u₁ (1 : k)
    simp
  · show Finsupp.single u₂ (1 * 1 * δ ^ 1) = δ • Finsupp.single u₂ (1 : k)
    simp

/-- **The third Reidemeister move**: when `a ^ 2 + a * b * δ + b ^ 2 = 0`, the crossings
`a • 1 + b • u₁` and `a • 1 + b • u₂` on three strands satisfy the braid relation. -/
theorem braid_of_loop (a b : k) (h : a ^ 2 + a * b * δ + b ^ 2 = 0) :
    elt δ (Finsupp.single (Diagram.id 3) a + Finsupp.single u₁ b) *
        elt δ (Finsupp.single (Diagram.id 3) a + Finsupp.single u₂ b) *
        elt δ (Finsupp.single (Diagram.id 3) a + Finsupp.single u₁ b) =
      elt δ (Finsupp.single (Diagram.id 3) a + Finsupp.single u₂ b) *
        elt δ (Finsupp.single (Diagram.id 3) a + Finsupp.single u₁ b) *
        elt δ (Finsupp.single (Diagram.id 3) a + Finsupp.single u₂ b) := by
  have e1 : elt δ (Finsupp.single (Diagram.id 3) a + Finsupp.single u₁ b) =
      a • (1 : TL k δ 3) + b • elt δ (Finsupp.single u₁ 1) := by
    show Finsupp.single (Diagram.id 3) a + Finsupp.single u₁ b =
      a • Finsupp.single (Diagram.id 3) (1 : k) + b • Finsupp.single u₁ (1 : k)
    simp
  have e2 : elt δ (Finsupp.single (Diagram.id 3) a + Finsupp.single u₂ b) =
      a • (1 : TL k δ 3) + b • elt δ (Finsupp.single u₂ 1) := by
    show Finsupp.single (Diagram.id 3) a + Finsupp.single u₂ b =
      a • Finsupp.single (Diagram.id 3) (1 : k) + b • Finsupp.single u₂ (1 : k)
    simp
  rw [e1, e2]
  have hU := (u_mul_u δ).1
  have hV := (u_mul_u δ).2
  have hUVU := u₁_mul_u₂_mul_u₁ δ
  have hVUV := u₂_mul_u₁_mul_u₂ δ
  generalize elt δ (Finsupp.single u₁ 1) = U at *
  generalize elt δ (Finsupp.single u₂ 1) = V at *
  have key : (a • 1 + b • U) * (a • 1 + b • V) * (a • 1 + b • U) -
      (a • 1 + b • V) * (a • 1 + b • U) * (a • 1 + b • V) =
      (b * (a ^ 2 + a * b * δ + b ^ 2)) • (U - V) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hU, hV, hUVU,
      hVUV]
    module
  rw [h, mul_zero, zero_smul] at key
  exact sub_eq_zero.mp key

/-- The source's crossing of the first two of three strands, `-A • 1 - A⁻¹ • u₁`, over the
Laurent polynomials in `A` with loop value `-A² - A⁻²`. -/
noncomputable abbrev kauffmanCrossing₁ : TL (LaurentPolynomial ℤ) kauffmanLoop 3 :=
  elt kauffmanLoop (Finsupp.single (Diagram.id 3) (-LaurentPolynomial.T 1) +
    Finsupp.single u₁ (-LaurentPolynomial.T (-1)))

/-- The source's crossing of the last two of three strands, `-A • 1 - A⁻¹ • u₂`, over the
Laurent polynomials in `A` with loop value `-A² - A⁻²`. -/
noncomputable abbrev kauffmanCrossing₂ : TL (LaurentPolynomial ℤ) kauffmanLoop 3 :=
  elt kauffmanLoop (Finsupp.single (Diagram.id 3) (-LaurentPolynomial.T 1) +
    Finsupp.single u₂ (-LaurentPolynomial.T (-1)))

/-- **The third Reidemeister move** at the source's loop value: over the Laurent polynomials in
`A` with loop value `-A² - A⁻²`, the source's crossings `-A • 1 - A⁻¹ • u₁` and
`-A • 1 - A⁻¹ • u₂` on three strands satisfy the braid relation. -/
theorem braid_kauffman :
    kauffmanCrossing₁ * kauffmanCrossing₂ * kauffmanCrossing₁ =
      kauffmanCrossing₂ * kauffmanCrossing₁ * kauffmanCrossing₂ := by
  refine braid_of_loop _ _ _ ?_
  rw [kauffmanLoop]
  simp only [sq, neg_mul_neg, ← LaurentPolynomial.T_add]
  norm_num
  ring

/-! ### The relations on every number of strands, and the universal property at work -/

/-- On every number of strands, the diagram with a pair of U-turns at the positions `i`, `i + 1`
squares to the loop value times itself: `eᵢ² = δ eᵢ`. -/
theorem cupCap_mul_cupCap (i : ℕ) (hi : i + 1 < n) :
    elt δ (Finsupp.single (Diagram.cupCap i hi) 1) *
        elt δ (Finsupp.single (Diagram.cupCap i hi) 1) =
      δ • elt δ (Finsupp.single (Diagram.cupCap i hi) 1) := by
  have e : elt δ (Finsupp.single (Diagram.cupCap i hi) 1) = TL.gen k δ i hi :=
    (congrFun Finsupp.coe_basisSingleOne (Diagram.cupCap i hi)).symm
  rw [e]
  exact TL.gen_mul_self i hi

/-- On every number of strands, two such diagrams at neighbouring positions satisfy
`eᵢ eⱼ eᵢ = eᵢ`, with no factor. -/
theorem cupCap_mul_cupCap_mul_cupCap (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n)
    (hij : i = j + 1 ∨ j = i + 1) :
    elt δ (Finsupp.single (Diagram.cupCap i hi) 1) *
          elt δ (Finsupp.single (Diagram.cupCap j hj) 1) *
        elt δ (Finsupp.single (Diagram.cupCap i hi) 1) =
      elt δ (Finsupp.single (Diagram.cupCap i hi) 1) := by
  have e : ∀ (i : ℕ) (hi : i + 1 < n),
      elt δ (Finsupp.single (Diagram.cupCap i hi) 1) = TL.gen k δ i hi := fun i hi =>
    (congrFun Finsupp.coe_basisSingleOne (Diagram.cupCap i hi)).symm
  rw [e i hi, e j hj]
  exact TL.gen_mul_gen_mul_gen i j hi hj hij.symm

/-- On every number of strands, two such diagrams at positions that are not neighbours
commute. -/
theorem cupCap_mul_cupCap_comm (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) (hij : i + 1 < j) :
    elt δ (Finsupp.single (Diagram.cupCap i hi) 1) *
        elt δ (Finsupp.single (Diagram.cupCap j hj) 1) =
      elt δ (Finsupp.single (Diagram.cupCap j hj) 1) *
        elt δ (Finsupp.single (Diagram.cupCap i hi) 1) := by
  have e : ∀ (i : ℕ) (hi : i + 1 < n),
      elt δ (Finsupp.single (Diagram.cupCap i hi) 1) = TL.gen k δ i hi := fun i hi =>
    (congrFun Finsupp.coe_basisSingleOne (Diagram.cupCap i hi)).symm
  rw [e i hi, e j hj]
  exact TL.gen_mul_gen_comm i j hj hij

/-- When `δ' = -δ`, the negatives of the generators for the loop value `δ'` satisfy the relations
for the loop value `δ`, so that `eᵢ ↦ -eᵢ` is a homomorphism of algebras. -/
theorem exists_algHom_neg (δ' : k) (h : δ' = -δ) (n : ℕ) :
    ∃ f : TL k δ n →ₐ[k] TL k δ' n, ∀ (i : ℕ) (hi : i + 1 < n),
      f (elt δ (Finsupp.single (Diagram.cupCap i hi) 1)) =
        -elt δ' (Finsupp.single (Diagram.cupCap i hi) 1) := by
  obtain ⟨f, hf, -⟩ := existsUnique_algHom_of_relations δ (n := n)
    (fun i => if hi : i + 1 < n then -elt δ' (Finsupp.single (Diagram.cupCap i hi) 1) else 0)
    (fun i hi => by
      rw [dif_pos hi, neg_mul_neg, cupCap_mul_cupCap, smul_neg, ← neg_smul, h])
    (fun i j hi hj hij => by
      rw [dif_pos hi, dif_pos hj, neg_mul_neg, mul_neg,
        cupCap_mul_cupCap_mul_cupCap δ' i j hi hj hij])
    (fun i j hi hj hij => by
      rw [dif_pos hi, dif_pos hj, neg_mul_neg, neg_mul_neg,
        cupCap_mul_cupCap_comm δ' i j hi hj hij])
  exact ⟨f, fun i hi => by rw [hf i hi, dif_pos hi]⟩

/-- The universal property at work (Ridout and Saint-Aubin): `uᵢ ↦ -uᵢ` defines an isomorphism
between the algebras on `n` strands with the loop values `δ` and `-δ`. -/
theorem exists_algEquiv_neg (n : ℕ) :
    ∃ φ : TL k δ n ≃ₐ[k] TL k (-δ) n, ∀ (i : ℕ) (hi : i + 1 < n),
      φ (elt δ (Finsupp.single (Diagram.cupCap i hi) 1)) =
        -elt (-δ) (Finsupp.single (Diagram.cupCap i hi) 1) := by
  obtain ⟨f, hf⟩ := exists_algHom_neg δ (-δ) rfl n
  obtain ⟨g, hg⟩ := exists_algHom_neg (-δ) δ (neg_neg δ).symm n
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, hf⟩
  · exact algHom_ext_cupCap (-δ) fun i hi => by
      rw [AlgHom.comp_apply, hg i hi, map_neg, hf i hi, neg_neg, AlgHom.id_apply]
  · exact algHom_ext_cupCap δ fun i hi => by
      rw [AlgHom.comp_apply, hf i hi, map_neg, hg i hi, neg_neg, AlgHom.id_apply]

/-- The universal property at work (Ridout and Saint-Aubin): the algebra on `n` strands has an
automorphism that exchanges the generators at the positions `i` and `n - 2 - i` (in the source's
numbering from `1`, `uᵢ ↦ u_{n-i}`), and it is an involution. -/
theorem exists_algEquiv_reflect (n : ℕ) :
    ∃ φ : TL k δ n ≃ₐ[k] TL k δ n,
      (∀ (i : ℕ) (hi : i + 1 < n), φ (elt δ (Finsupp.single (Diagram.cupCap i hi) 1)) =
        elt δ (Finsupp.single (Diagram.cupCap (n - 2 - i) (by omega)) 1)) ∧
      ∀ x, φ (φ x) = x := by
  have hcongr : ∀ (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n), i = j →
      elt δ (Finsupp.single (Diagram.cupCap i hi) 1) =
        elt δ (Finsupp.single (Diagram.cupCap j hj) 1) := by
    intro i j hi hj h
    subst h
    rfl
  obtain ⟨f, hf, -⟩ := existsUnique_algHom_of_relations δ (n := n) (B := TL k δ n)
    (fun i => if hi : i + 1 < n then
      elt δ (Finsupp.single (Diagram.cupCap (n := n) (n - 2 - i) (by omega)) 1) else 0)
    (fun i hi => by
      rw [dif_pos hi]
      exact cupCap_mul_cupCap δ _ _)
    (fun i j hi hj hij => by
      rw [dif_pos hi, dif_pos hj]
      exact cupCap_mul_cupCap_mul_cupCap δ _ _ _ _ (by omega))
    (fun i j hi hj hij => by
      rw [dif_pos hi, dif_pos hj]
      exact (cupCap_mul_cupCap_comm δ (n - 2 - j) (n - 2 - i) _ _ (by omega)).symm)
  have hf' : ∀ (i : ℕ) (hi : i + 1 < n), f (elt δ (Finsupp.single (Diagram.cupCap i hi) 1)) =
      elt δ (Finsupp.single (Diagram.cupCap (n - 2 - i) (by omega)) 1) := fun i hi => by
    rw [hf i hi, dif_pos hi]
  have hff : f.comp f = AlgHom.id k (TL k δ n) :=
    algHom_ext_cupCap δ fun i hi => by
      rw [AlgHom.comp_apply, hf' i hi, hf' (n - 2 - i) (by omega), AlgHom.id_apply]
      exact hcongr _ _ _ _ (by omega)
  exact ⟨AlgEquiv.ofAlgHom f f hff hff, hf', fun x => congrArg (fun g => g x) hff⟩

/-! ### Compound webs and rigidity -/

/-- The source's example of a compound web: for `w = 2 e + 3 • 1` on two strands, the stack of
`w` on itself is `4 (e e) + 6 e + 6 e + 9 • 1 = (12 + 4 δ) e + 9 • 1`. -/
theorem compound_web :
    elt δ (Finsupp.single e 2 + Finsupp.single (Diagram.id 2) 3) *
        elt δ (Finsupp.single e 2 + Finsupp.single (Diagram.id 2) 3) =
      elt δ (Finsupp.single e (12 + 4 * δ) + Finsupp.single (Diagram.id 2) 9) := by
  have e1 : ∀ a b : k, elt δ (Finsupp.single e a + Finsupp.single (Diagram.id 2) b) =
      a • elt δ (Finsupp.single e 1) + b • (1 : TL k δ 2) := by
    intro a b
    show Finsupp.single e a + Finsupp.single (Diagram.id 2) b =
      a • Finsupp.single e (1 : k) + b • Finsupp.single (Diagram.id 2) (1 : k)
    simp
  rw [e1, e1]
  have hE := e_mul_e δ
  generalize elt δ (Finsupp.single e 1) = E at *
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hE]
  module

/-- The printed total `21 + 4 a` of that example transposes the digits of `12 + 4 a`: at `a = 1`
the coefficients of `w w` add up to `(2 + 3) ^ 2 = 25`, as they do with `12` and not with `21`. -/
theorem compound_web_total :
    elt (1 : ℤ) (Finsupp.single e 2 + Finsupp.single (Diagram.id 2) 3) *
          elt (1 : ℤ) (Finsupp.single e 2 + Finsupp.single (Diagram.id 2) 3) =
        elt (1 : ℤ) (Finsupp.single e 16 + Finsupp.single (Diagram.id 2) 9) ∧
      (16 : ℤ) + 9 = (2 + 3) ^ 2 := by
  refine ⟨?_, by norm_num⟩
  rw [compound_web]
  norm_num

/-- The diagram from three points to one point with an arc joining the first two bottom points
and a strand from the last bottom point to the top point. -/
def capLeft : Diagram 3 1 :=
  ⟨Sum.elim ![Sum.inl 1, Sum.inl 0, Sum.inr 0] ![Sum.inl 2], by decide⟩

/-- Rigidity by the cup and the cap: a strand with a cup to its right, followed by a cap on the
first two points, is the straight strand, with no factor (the zigzag identity). -/
theorem zigzag :
    hom δ (Finsupp.single cupRight 1) ≫ hom δ (Finsupp.single capLeft 1) =
      𝟙 (TLCat.obj k δ 1) := by
  have h : cupRight.comp capLeft = Diagram.id 1 ∧ cupRight.loops capLeft = 0 := by decide
  rw [single_comp_single, h.1, h.2]
  show Finsupp.single (Diagram.id 1) (1 * 1 * δ ^ 0) = Finsupp.single (Diagram.id 1) (1 : k)
  simp

/-- The endomorphisms of the object `0` are the multiples of the empty diagram: the space in
which the value of a closed diagram lies has rank one. -/
theorem end_zero (f : TLCat.obj k δ 0 ⟶ TLCat.obj k δ 0) :
    ∃ r : k, f = r • 𝟙 (TLCat.obj k δ 0) := by
  have key : ∀ y : Diagram 0 0 →₀ k, ∃ r : k, y = r • Finsupp.single (Diagram.id 0) 1 := by
    intro y
    refine ⟨y (Diagram.id 0), ?_⟩
    ext d
    have hd : ∀ d : Diagram 0 0, d = Diagram.id 0 := by decide
    rw [hd d]
    simp
  exact key f

/-! ### Horizontal stacking -/

section Monoidal

open MonoidalCategory

/-- Horizontal stacking is a monoidal structure on the category: the tensor product of the
objects `a` and `b` is `a + b`, and the unit object is `0`. -/
theorem tensorObj_eq (a b : ℕ) :
    TLCat.obj k δ a ⊗ TLCat.obj k δ b = TLCat.obj k δ (a + b) ∧
      𝟙_ (TLCat k δ) = TLCat.obj k δ 0 :=
  ⟨rfl, rfl⟩

/-- The tensor product of two diagrams with coefficients is the second diagram placed to the
right of the first, with the product of the coefficients. -/
theorem tensorHom_single_single (a : Diagram l m) (b : Diagram n p) (r s : k) :
    hom δ (Finsupp.single a r) ⊗ₘ hom δ (Finsupp.single b s) =
      hom δ (Finsupp.single (a.tensor b) (r * s)) :=
  tensorLin_single_single a b r s

/-- A strand to the right of the generator on two strands is the first generator on three
strands, and a strand to its left is the second. -/
theorem e_tensor_id :
    hom δ (Finsupp.single e 1) ⊗ₘ 𝟙 (TLCat.obj k δ 1) = hom δ (Finsupp.single u₁ 1) ∧
      𝟙 (TLCat.obj k δ 1) ⊗ₘ hom δ (Finsupp.single e 1) = hom δ (Finsupp.single u₂ 1) := by
  have h : e.tensor (Diagram.id 1) = u₁ ∧ (Diagram.id 1).tensor e = u₂ := by decide
  rw [id_eq, tensorHom_single_single, tensorHom_single_single, h.1, h.2, mul_one]
  exact ⟨rfl, rfl⟩

/-- Rigidity by the cup and the cap in the monoidal category: the strand is its own dual, since
`(𝟙 ⊗ cup) ≫ (cap ⊗ 𝟙)` and `(cup ⊗ 𝟙) ≫ (𝟙 ⊗ cap)` are the identity of the object `1`. -/
theorem zigzag_tensor (c : Diagram 0 2) (d : Diagram 2 0) :
    (𝟙 (TLCat.obj k δ 1) ⊗ₘ hom δ (Finsupp.single c 1) : TLCat.obj k δ 1 ⟶ TLCat.obj k δ 3) ≫
        (hom δ (Finsupp.single d 1) ⊗ₘ 𝟙 (TLCat.obj k δ 1) :
          TLCat.obj k δ 3 ⟶ TLCat.obj k δ 1) = 𝟙 (TLCat.obj k δ 1) ∧
      (hom δ (Finsupp.single c 1) ⊗ₘ 𝟙 (TLCat.obj k δ 1) : TLCat.obj k δ 1 ⟶ TLCat.obj k δ 3) ≫
        (𝟙 (TLCat.obj k δ 1) ⊗ₘ hom δ (Finsupp.single d 1) :
          TLCat.obj k δ 3 ⟶ TLCat.obj k δ 1) = 𝟙 (TLCat.obj k δ 1) := by
  have h : ∀ (c : Diagram 0 2) (d : Diagram 2 0),
      (((Diagram.id 1).tensor c).comp (d.tensor (Diagram.id 1)) = Diagram.id 1 ∧
        ((Diagram.id 1).tensor c).loops (d.tensor (Diagram.id 1)) = 0) ∧
      ((c.tensor (Diagram.id 1)).comp ((Diagram.id 1).tensor d) = Diagram.id 1 ∧
        (c.tensor (Diagram.id 1)).loops ((Diagram.id 1).tensor d) = 0) := by decide
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h c d
  rw [id_eq, tensorHom_single_single, tensorHom_single_single, tensorHom_single_single,
    tensorHom_single_single]
  constructor
  · refine (single_comp_single δ ((Diagram.id 1).tensor c) (d.tensor (Diagram.id 1)) _ _).trans ?_
    rw [h1, h2]
    show Finsupp.single (Diagram.id 1) (1 * 1 * (1 * 1) * δ ^ 0) =
      Finsupp.single (Diagram.id 1) (1 : k)
    simp
  · refine (single_comp_single δ (c.tensor (Diagram.id 1)) ((Diagram.id 1).tensor d) _ _).trans ?_
    rw [h3, h4]
    show Finsupp.single (Diagram.id 1) (1 * 1 * (1 * 1) * δ ^ 0) =
      Finsupp.single (Diagram.id 1) (1 : k)
    simp

end Monoidal

end TemperleyLiebB.CategoryTest

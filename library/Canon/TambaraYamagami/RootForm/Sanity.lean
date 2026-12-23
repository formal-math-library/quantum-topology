/-
Tests for the Tambara–Yamagami categories `TY(G, q, r)`.
-/
import Canon.TambaraYamagami.RootForm
import Canon.TambaraYamagami.Basic.Sanity
import Mathlib.Analysis.Real.Sqrt

/-!
# Tests for the Tambara–Yamagami categories `TY(G, q, r)`

For a non-degenerate symmetric bicharacter `q` of a finite abelian group `G` and a square root
`r` of the order of `G`, the objects `g` and `X` of `TY(G, q, r)` are `RootCategory.obj … (some g)`
and `RootCategory.obj … none`.

* The two parametrisations: `TY(G, q, r)` is the category of `TambaraYamagami.TY` whose
  bicharacter is `q` and whose scalar is `r⁻¹`, and every category of `TambaraYamagami.TY` is
  of this form, with `r` the inverse of its scalar.
* Simple objects: the objects `g` and `X` are simple and pairwise non-isomorphic, every simple
  object is isomorphic to one of them, and every object is a finite direct sum of them.
* Fusion rules: `g ⊗ h ≅ gh`, `g ⊗ X ≅ X ≅ X ⊗ g`, and `X ⊗ X` is the direct sum of the
  objects `g`; the unit object is the object of the identity of `G`.
* Associativity constraints: `α_{g,X,h} = q(g, h)` for every choice of the isomorphisms
  `g ⊗ X ≅ X` and `X ⊗ h ≅ X`; in the standard bases of the fusion channels,
  `α_{X,g,X} = q(g, h)` on the summand `h` and `α_{X,X,X}` has the entries `r⁻¹ q(g, h)⁻¹`;
  and the zigzag of `X` through `α_{X,X,X}` is `r⁻¹` for every inclusion of the unit object
  in `X ⊗ X` with a retraction.
* Duality: `g⁻¹` is dual to `g` and `X` is dual to itself, with the evaluation after the
  coevaluation equal to `r` for every such duality; `TY(G, q, r)` is a fusion category.
* Dependence on the parameters: two of the categories are tensor equivalent exactly when the
  two square roots agree and the groups are isomorphic compatibly with the bicharacters; in
  particular `TY(G, q, r)` and `TY(G, q, -r)` are not tensor equivalent.
* The model: a `k`-linear monoidal category with finite direct sums is tensor equivalent to
  `TY(G, q, r)` exactly when it has the simple objects, the fusion rules and the
  associativity constraints above, in the sense of `TY.IsModel`.
* Examples: for the group of order two the category has the Ising fusion rules, the
  constraint `α_{g,X,g}` is `-1` and the evaluation after the coevaluation of `X` is a square
  root of two; over the complex numbers, for the bicharacter with `q(g, g) = -1` and
  `r = √2`, the category `TY(G, q, √2)` has the Ising fusion rules, the evaluation after the
  coevaluation of `X` is `√2`, and it is not tensor equivalent to `TY(G, q, -√2)`.
-/

namespace TambaraYamagami

universe u v u' u₁ v₁

open CategoryTheory MonoidalCategory Limits CategoryTheory.TambaraYamagami

namespace RootCategory

section General

variable {k : Type v} [Field k] [CharZero k] {G : Type u} [CommGroup G] [Fintype G]
  [DecidableEq G] (q : G →* G →* kˣ) (hsymm : ∀ g h, q g h = q h g)
  (hnd : ∀ g, (∀ h, q g h = 1) → g = 1) (r : k) (hr : r ^ 2 = (Fintype.card G : k))

/-- The object of `TY(G, q, r)` with a single summand, of label `s`: the object `g` for
`s = some g` and the object `X` for `s = none`. -/
def obj (s : Option G) : (rootCategory q hsymm hnd r hr).1 :=
  FusionMat.unitObj (k := k) s

/-- The standard inclusion of the summand `u` of `s ⊗ t`; it is zero unless `u` occurs in
`s ⊗ t`. -/
noncomputable def vec (s t u : Option G) :
    obj q hsymm hnd r hr u ⟶ obj q hsymm hnd r hr s ⊗ obj q hsymm hnd r hr t :=
  (realization (Datum.ofRoot q hsymm hnd r hr)).v s t u

/-- The standard projection of `s ⊗ t` onto its summand `u`; it is zero unless `u` occurs in
`s ⊗ t`. -/
noncomputable def covec (s t u : Option G) :
    obj q hsymm hnd r hr s ⊗ obj q hsymm hnd r hr t ⟶ obj q hsymm hnd r hr u :=
  (realization (Datum.ofRoot q hsymm hnd r hr)).w s t u

/-! ### The two parametrisations -/

/-- `TY(G, q, r)` is the category of `TambaraYamagami.TY` for the parameters with bicharacter
`q` and scalar `r⁻¹`. -/
theorem eq_TY (d : Datum k G) (hχ : d.χ = q) (hτ : d.τ = r⁻¹) :
    rootCategory q hsymm hnd r hr = TY d := by
  have hd : d = Datum.ofRoot q hsymm hnd r hr := d.eq_of_chi_eq_of_tau_eq _ hχ hτ
  subst hd
  rfl

/-- Every category of `TambaraYamagami.TY` is a category `TY(G, q, r)`: its bicharacter is `q`
and the inverse of its scalar is `r`. -/
theorem TY_eq (d : Datum k G) :
    ∃ hd : d.τ⁻¹ ^ 2 = (Fintype.card G : k),
      TY d = rootCategory d.χ d.symm d.nondegenerate d.τ⁻¹ hd := by
  have hd : d.τ⁻¹ ^ 2 = (Fintype.card G : k) := by
    rw [inv_pow, d.tau_sq_eq_inv, inv_inv]
  exact ⟨hd, (eq_TY d.χ d.symm d.nondegenerate d.τ⁻¹ hd d rfl (inv_inv _).symm).symm⟩

/-- The unit object of `TY(G, q, r)` is the object of the identity of `G`. -/
theorem tensorUnit_eq :
    𝟙_ (rootCategory q hsymm hnd r hr).1 = obj q hsymm hnd r hr (some 1) :=
  rfl

/-! ### Simple objects -/

/-- The objects `g` and `X` are simple. -/
theorem simple_obj (s : Option G) : Simple (obj q hsymm hnd r hr s) :=
  TY.simple_obj (Datum.ofRoot q hsymm hnd r hr) s

/-- The objects `g` and `X` are pairwise non-isomorphic. -/
theorem eq_of_iso_obj {s t : Option G}
    (h : Nonempty (obj q hsymm hnd r hr s ≅ obj q hsymm hnd r hr t)) : s = t :=
  TY.eq_of_iso_obj (Datum.ofRoot q hsymm hnd r hr) h

/-- Every simple object of `TY(G, q, r)` is isomorphic to one of the objects `g` or to `X`. -/
theorem exists_iso_obj_of_simple (Y : (rootCategory q hsymm hnd r hr).1) [hY : Simple Y] :
    ∃ s, Nonempty (obj q hsymm hnd r hr s ≅ Y) :=
  @TY.exists_iso_obj_of_simple k _ G _ _ _ (Datum.ofRoot q hsymm hnd r hr) Y hY

/-- Every object of `TY(G, q, r)` is a finite direct sum of objects among the `g` and `X`. -/
theorem exists_decomposition (Y : (rootCategory q hsymm hnd r hr).1) :
    ∃ (n : ℕ) (l : Fin n → Option G) (ι : ∀ i, obj q hsymm hnd r hr (l i) ⟶ Y)
      (π : ∀ i, Y ⟶ obj q hsymm hnd r hr (l i)),
      (∀ i, ι i ≫ π i = 𝟙 (obj q hsymm hnd r hr (l i))) ∧ (∀ i j, i ≠ j → ι i ≫ π j = 0) ∧
        ∑ i, π i ≫ ι i = 𝟙 Y :=
  TY.exists_decomposition (Datum.ofRoot q hsymm hnd r hr) Y

/-! ### Fusion rules -/

/-- `g ⊗ h ≅ gh`. -/
theorem tensor_some_some (g h : G) :
    Nonempty (obj q hsymm hnd r hr (some g) ⊗ obj q hsymm hnd r hr (some h) ≅
      obj q hsymm hnd r hr (some (g * h))) :=
  TY.tensor_some_some (Datum.ofRoot q hsymm hnd r hr) g h

/-- `g ⊗ X ≅ X`. -/
theorem tensor_some_none (g : G) :
    Nonempty (obj q hsymm hnd r hr (some g) ⊗ obj q hsymm hnd r hr none ≅
      obj q hsymm hnd r hr none) :=
  TY.tensor_some_none (Datum.ofRoot q hsymm hnd r hr) g

/-- `X ⊗ g ≅ X`. -/
theorem tensor_none_some (g : G) :
    Nonempty (obj q hsymm hnd r hr none ⊗ obj q hsymm hnd r hr (some g) ≅
      obj q hsymm hnd r hr none) :=
  TY.tensor_none_some (Datum.ofRoot q hsymm hnd r hr) g

/-- `X ⊗ X` is the direct sum of the objects `g`: there are inclusions and projections of
every `g` that are orthonormal and complete. -/
theorem tensor_none_none :
    ∃ (ι : ∀ g : G, obj q hsymm hnd r hr (some g) ⟶
        obj q hsymm hnd r hr none ⊗ obj q hsymm hnd r hr none)
      (π : ∀ g : G, obj q hsymm hnd r hr none ⊗ obj q hsymm hnd r hr none ⟶
        obj q hsymm hnd r hr (some g)),
      (∀ g, ι g ≫ π g = 𝟙 (obj q hsymm hnd r hr (some g))) ∧
        (∀ g h, g ≠ h → ι g ≫ π h = 0) ∧
          ∑ g, π g ≫ ι g = 𝟙 (obj q hsymm hnd r hr none ⊗ obj q hsymm hnd r hr none) :=
  TY.tensor_none_none (Datum.ofRoot q hsymm hnd r hr)

/-- The object `X` of a non-trivial group is not invertible: `X ⊗ X` is not the unit
object. -/
theorem not_iso_tensor_none_none [Nontrivial G] :
    ¬Nonempty (obj q hsymm hnd r hr none ⊗ obj q hsymm hnd r hr none ≅
      𝟙_ (rootCategory q hsymm hnd r hr).1) :=
  TY.not_iso_tensor_none_none (Datum.ofRoot q hsymm hnd r hr)

/-! ### Associativity constraints -/

/-- The standard projection onto a summand that occurs is a retraction of the standard
inclusion. -/
theorem vec_covec {s t u : Option G} (h : fusion s t u) :
    vec q hsymm hnd r hr s t u ≫ covec q hsymm hnd r hr s t u = 𝟙 (obj q hsymm hnd r hr u) :=
  TY.vec_covec (Datum.ofRoot q hsymm hnd r hr) h

/-- The standard inclusions and projections decompose `s ⊗ t` into its summands. -/
theorem sum_covec_vec (s t : Option G) :
    ∑ u, covec q hsymm hnd r hr s t u ≫ vec q hsymm hnd r hr s t u =
      𝟙 (obj q hsymm hnd r hr s ⊗ obj q hsymm hnd r hr t) :=
  TY.sum_covec_vec (Datum.ofRoot q hsymm hnd r hr) s t

/-- `α_{g,X,h} = q(g, h)`, for every choice of the isomorphisms `g ⊗ X ≅ X` and
`X ⊗ h ≅ X`. -/
theorem sandwich_eq (g h : G)
    (l : obj q hsymm hnd r hr (some g) ⊗ obj q hsymm hnd r hr none ≅ obj q hsymm hnd r hr none)
    (ρ : obj q hsymm hnd r hr none ⊗ obj q hsymm hnd r hr (some h) ≅
      obj q hsymm hnd r hr none) :
    ρ.inv ≫ l.inv ▷ obj q hsymm hnd r hr (some h) ≫
        (α_ (obj q hsymm hnd r hr (some g)) (obj q hsymm hnd r hr none)
          (obj q hsymm hnd r hr (some h))).hom ≫
          obj q hsymm hnd r hr (some g) ◁ ρ.hom ≫ l.hom =
      (q g h : k) • 𝟙 (obj q hsymm hnd r hr none) :=
  TY.sandwich_eq (Datum.ofRoot q hsymm hnd r hr) g h l ρ

/-- `α_{X,g,X} = q(g, h)` on the summand `h` of `X ⊗ X`. -/
theorem assoc_none_some_none (g h : G) :
    vec q hsymm hnd r hr none none (some h) ≫
        vec q hsymm hnd r hr none (some g) none ▷ obj q hsymm hnd r hr none ≫
          (α_ (obj q hsymm hnd r hr none) (obj q hsymm hnd r hr (some g))
            (obj q hsymm hnd r hr none)).hom ≫
            obj q hsymm hnd r hr none ◁ covec q hsymm hnd r hr (some g) none none ≫
              covec q hsymm hnd r hr none none (some h) =
      (q g h : k) • 𝟙 (obj q hsymm hnd r hr (some h)) :=
  TY.assoc_none_some_none (Datum.ofRoot q hsymm hnd r hr) g h

/-- `α_{X,X,X}` has the entries `r⁻¹ q(g, h)⁻¹`, from the summand `g` of the first two
factors to the summand `h` of the last two. -/
theorem assoc_none_none_none (g h : G) :
    vec q hsymm hnd r hr (some g) none none ≫
        vec q hsymm hnd r hr none none (some g) ▷ obj q hsymm hnd r hr none ≫
          (α_ (obj q hsymm hnd r hr none) (obj q hsymm hnd r hr none)
            (obj q hsymm hnd r hr none)).hom ≫
            obj q hsymm hnd r hr none ◁ covec q hsymm hnd r hr none none (some h) ≫
              covec q hsymm hnd r hr none (some h) none =
      (r⁻¹ * (((q g h)⁻¹ : kˣ) : k)) • 𝟙 (obj q hsymm hnd r hr none) :=
  TY.assoc_none_none_none (Datum.ofRoot q hsymm hnd r hr) g h

/-- The associativity constraints are trivial on all other summands that occur. -/
theorem assoc_eq_id {s t u v x y : Option G}
    (h : fusion s t x ∧ fusion x u v ∧ fusion t u y ∧ fusion s y v)
    (h1 : ¬(s ≠ none ∧ t = none ∧ u ≠ none)) (h2 : ¬(s = none ∧ u = none)) :
    vec q hsymm hnd r hr x u v ≫ vec q hsymm hnd r hr s t x ▷ obj q hsymm hnd r hr u ≫
        (α_ (obj q hsymm hnd r hr s) (obj q hsymm hnd r hr t) (obj q hsymm hnd r hr u)).hom ≫
          obj q hsymm hnd r hr s ◁ covec q hsymm hnd r hr t u y ≫
            covec q hsymm hnd r hr s y v =
      𝟙 (obj q hsymm hnd r hr v) :=
  TY.assoc_eq_id (Datum.ofRoot q hsymm hnd r hr) h h1 h2

/-- The zigzag of `X` through `α_{X,X,X}` is `r⁻¹`, for every inclusion of the unit object in
`X ⊗ X` and every retraction of it. -/
theorem zigzag_eq
    {ι : 𝟙_ (rootCategory q hsymm hnd r hr).1 ⟶
      obj q hsymm hnd r hr none ⊗ obj q hsymm hnd r hr none}
    {π : obj q hsymm hnd r hr none ⊗ obj q hsymm hnd r hr none ⟶
      𝟙_ (rootCategory q hsymm hnd r hr).1}
    (h : ι ≫ π = 𝟙 _) :
    (λ_ (obj q hsymm hnd r hr none)).inv ≫ ι ▷ obj q hsymm hnd r hr none ≫
        (α_ (obj q hsymm hnd r hr none) (obj q hsymm hnd r hr none)
          (obj q hsymm hnd r hr none)).hom ≫
          obj q hsymm hnd r hr none ◁ π ≫ (ρ_ (obj q hsymm hnd r hr none)).hom =
      r⁻¹ • 𝟙 (obj q hsymm hnd r hr none) :=
  TY.zigzag_eq (Datum.ofRoot q hsymm hnd r hr) h

/-! ### Duality -/

/-- `g⁻¹` is dual to `g`. -/
theorem exactPairing_some (g : G) :
    Nonempty (ExactPairing (obj q hsymm hnd r hr (some g)) (obj q hsymm hnd r hr (some g⁻¹))) :=
  TY.exactPairing_some (Datum.ofRoot q hsymm hnd r hr) g

/-- `X` is dual to itself. -/
theorem exactPairing_none :
    Nonempty (ExactPairing (obj q hsymm hnd r hr none) (obj q hsymm hnd r hr none)) :=
  TY.exactPairing_none (Datum.ofRoot q hsymm hnd r hr)

/-- For every duality of `X` with itself, the evaluation after the coevaluation is `r`. -/
theorem coevaluation_evaluation_none
    (p : ExactPairing (obj q hsymm hnd r hr none) (obj q hsymm hnd r hr none)) :
    p.coevaluation' ≫ p.evaluation' = r • 𝟙 (𝟙_ (rootCategory q hsymm hnd r hr).1) :=
  (TY.coevaluation_evaluation_none (Datum.ofRoot q hsymm hnd r hr) p).trans
    (congrArg (· • 𝟙 (𝟙_ (rootCategory q hsymm hnd r hr).1)) (inv_inv r))

/-- `TY(G, q, r)` is a fusion category. -/
theorem isFusion : TensorCat.IsFusion k (rootCategory q hsymm hnd r hr).1 :=
  TY.isFusion (Datum.ofRoot q hsymm hnd r hr)

/-! ### Dependence on the parameters -/

section Parameters

variable {G' : Type u'} [CommGroup G'] [Fintype G'] [DecidableEq G'] (q' : G' →* G' →* kˣ)
  (hsymm' : ∀ g h, q' g h = q' h g) (hnd' : ∀ g, (∀ h, q' g h = 1) → g = 1) (r' : k)
  (hr' : r' ^ 2 = (Fintype.card G' : k))

/-- Two of the categories are tensor equivalent exactly when the two square roots agree and
the two groups are isomorphic by an isomorphism that intertwines the two bicharacters. -/
theorem isTensorEquivalent_iff :
    TensorCat.IsTensorEquivalent k (rootCategory q hsymm hnd r hr).1
        (rootCategory q' hsymm' hnd' r' hr').1 ↔
      r' = r ∧ ∃ f : G ≃* G', ∀ a b, q' (f a) (f b) = q a b := by
  refine (TambaraYamagami.isTensorEquivalent_iff (Datum.ofRoot q hsymm hnd r hr)
    (Datum.ofRoot q' hsymm' hnd' r' hr')).trans (and_congr_left fun _ => ?_)
  exact inv_inj

end Parameters

/-- The categories `TY(G, q, r)` and `TY(G, q, -r)` are not tensor equivalent. -/
theorem not_isTensorEquivalent_neg (hr' : (-r) ^ 2 = (Fintype.card G : k)) :
    ¬TensorCat.IsTensorEquivalent k (rootCategory q hsymm hnd r hr).1
      (rootCategory q hsymm hnd (-r) hr').1 := by
  intro h
  have h1 := ((isTensorEquivalent_iff q hsymm hnd r hr q hsymm hnd (-r) hr').1 h).1
  have h2 : r = 0 := by
    have h3 : (2 : k) * r = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h3).resolve_left two_ne_zero
  rw [h2, zero_pow two_ne_zero] at hr
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero hr.symm

/-- The model is immaterial: a `k`-linear monoidal category with finite direct sums is tensor
equivalent to `TY(G, q, r)` exactly when it has simple objects `g` and `X` with the fusion
rules and the associativity constraints of the parameters `χ = q` and `τ = r⁻¹`, in the sense
of `TY.IsModel`. -/
theorem isTensorEquivalent_iff_isModel (d : Datum k G) (hχ : d.χ = q) (hτ : d.τ = r⁻¹)
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C] :
    TensorCat.IsTensorEquivalent k (rootCategory q hsymm hnd r hr).1 C ↔ TY.IsModel d C := by
  have hd : d = Datum.ofRoot q hsymm hnd r hr := d.eq_of_chi_eq_of_tau_eq _ hχ hτ
  subst hd
  exact ⟨TY.isModel_of_isTensorEquivalent (Datum.ofRoot q hsymm hnd r hr),
    TY.isTensorEquivalent_of_isModel (Datum.ofRoot q hsymm hnd r hr)⟩

end General

/-! ### Examples -/

section Examples

variable {k : Type v} [Field k] [CharZero k]
  (q : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2) →* kˣ)
  (hsymm : ∀ g h, q g h = q h g) (hnd : ∀ g, (∀ h, q g h = 1) → g = 1) (r : k)
  (hr : r ^ 2 = (Fintype.card (Multiplicative (ZMod 2)) : k))

/-- For the group of order two, the associativity constraint of `g`, `X`, `g`, for the
generator `g`, is `-1`. -/
theorem sandwich_zmod_two
    (l : obj q hsymm hnd r hr (some (Multiplicative.ofAdd 1)) ⊗ obj q hsymm hnd r hr none ≅
      obj q hsymm hnd r hr none)
    (ρ : obj q hsymm hnd r hr none ⊗ obj q hsymm hnd r hr (some (Multiplicative.ofAdd 1)) ≅
      obj q hsymm hnd r hr none) :
    ρ.inv ≫ l.inv ▷ obj q hsymm hnd r hr (some (Multiplicative.ofAdd 1)) ≫
        (α_ (obj q hsymm hnd r hr (some (Multiplicative.ofAdd 1))) (obj q hsymm hnd r hr none)
          (obj q hsymm hnd r hr (some (Multiplicative.ofAdd 1)))).hom ≫
          obj q hsymm hnd r hr (some (Multiplicative.ofAdd 1)) ◁ ρ.hom ≫ l.hom =
      -𝟙 (obj q hsymm hnd r hr none) :=
  TY.sandwich_zmod_two (Datum.ofRoot q hsymm hnd r hr) l ρ

/-- For the group of order two, `TY(G, q, r)` has the Ising fusion rules. -/
theorem isIsing_zmod_two : TensorCat.IsIsing (rootCategory q hsymm hnd r hr).1 :=
  TY.isIsing_zmod_two (Datum.ofRoot q hsymm hnd r hr)

/-- For the group of order two, the evaluation after the coevaluation of every duality of `X`
with itself is a square root of two. -/
theorem coevaluation_evaluation_zmod_two
    (p : ExactPairing (obj q hsymm hnd r hr none) (obj q hsymm hnd r hr none)) :
    ∃ c : k, c ^ 2 = 2 ∧
      p.coevaluation' ≫ p.evaluation' = c • 𝟙 (𝟙_ (rootCategory q hsymm hnd r hr).1) := by
  refine ⟨r, ?_, coevaluation_evaluation_none q hsymm hnd r hr p⟩
  rw [hr, Fintype.card_multiplicative, ZMod.card]
  norm_num

/-- The complex number `-1` is a primitive square root of unity. -/
theorem isPrimitiveRoot_neg_one : IsPrimitiveRoot (-1 : ℂˣ) 2 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by simp) fun l h0 h2 h => ?_
  interval_cases l
  rw [pow_one] at h
  exact absurd (congrArg Units.val h) (by norm_num)

/-- The square of `√2` is the order of the group of order two. -/
theorem sqrt_two_sq :
    ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (Fintype.card (Multiplicative (ZMod 2)) : ℂ) := by
  rw [Fintype.card_multiplicative, ZMod.card, ← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The parameters of `TambaraYamagami.TY` for the group of order two over the complex
numbers, with `χ(g, g) = -1` and `τ = 1 / √2`. -/
noncomputable def signDatum : Datum ℂ (Multiplicative (ZMod 2)) :=
  Datum.cyclic 2 (-1) isPrimitiveRoot_neg_one ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ (by
    have h := sqrt_two_sq
    rw [Fintype.card_multiplicative, ZMod.card] at h
    rw [inv_pow, h]
    norm_num)

/-- The bicharacter `q` of the group of order two over the complex numbers. -/
noncomputable def signForm : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2) →* ℂˣ :=
  signDatum.χ

/-- The bicharacter `q` is symmetric. -/
theorem signForm_symm (g h : Multiplicative (ZMod 2)) : signForm g h = signForm h g :=
  signDatum.symm g h

/-- The bicharacter `q` is non-degenerate. -/
theorem signForm_nondegenerate (g : Multiplicative (ZMod 2)) (hg : ∀ h, signForm g h = 1) :
    g = 1 :=
  signDatum.nondegenerate g hg

/-- `q(g, g) = -1` for the generator `g` of the group of order two. -/
theorem signForm_generator :
    ((signForm (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) : ℂˣ) : ℂ) = -1 :=
  Datum.chi_zmod_two signDatum

/-- `TY(G, q, √2)` has the Ising fusion rules. -/
theorem isIsing_sqrt_two :
    TensorCat.IsIsing (rootCategory signForm signForm_symm signForm_nondegenerate
      ((Real.sqrt 2 : ℝ) : ℂ) sqrt_two_sq).1 :=
  isIsing_zmod_two signForm signForm_symm signForm_nondegenerate _ sqrt_two_sq

/-- In `TY(G, q, √2)` the evaluation after the coevaluation of every duality of `X` with
itself is `√2`. -/
theorem coevaluation_evaluation_sqrt_two
    (p : ExactPairing
      (obj signForm signForm_symm signForm_nondegenerate ((Real.sqrt 2 : ℝ) : ℂ) sqrt_two_sq
        none)
      (obj signForm signForm_symm signForm_nondegenerate ((Real.sqrt 2 : ℝ) : ℂ) sqrt_two_sq
        none)) :
    p.coevaluation' ≫ p.evaluation' =
      ((Real.sqrt 2 : ℝ) : ℂ) •
        𝟙 (𝟙_ (rootCategory signForm signForm_symm signForm_nondegenerate
          ((Real.sqrt 2 : ℝ) : ℂ) sqrt_two_sq).1) :=
  coevaluation_evaluation_none signForm signForm_symm signForm_nondegenerate _ sqrt_two_sq p

/-- `TY(G, q, √2)` and `TY(G, q, -√2)` are not tensor equivalent. -/
theorem not_isTensorEquivalent_neg_sqrt_two
    (hr' : (-((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = (Fintype.card (Multiplicative (ZMod 2)) : ℂ)) :
    ¬TensorCat.IsTensorEquivalent ℂ
      (rootCategory signForm signForm_symm signForm_nondegenerate ((Real.sqrt 2 : ℝ) : ℂ)
        sqrt_two_sq).1
      (rootCategory signForm signForm_symm signForm_nondegenerate (-((Real.sqrt 2 : ℝ) : ℂ))
        hr').1 :=
  not_isTensorEquivalent_neg signForm signForm_symm signForm_nondegenerate _ sqrt_two_sq hr'

end Examples

end RootCategory

end TambaraYamagami

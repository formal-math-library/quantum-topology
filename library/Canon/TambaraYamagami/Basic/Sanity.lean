/-
Tests for the Tambara–Yamagami categories `TY(A, χ, τ)`.
-/
import Canon.TambaraYamagami.Basic
import Canon.TambaraYamagami.Datum.Sanity
import Canon.TensorCat.Ising
import Canon.Lemmas.TambaraYamagami.ModelGrading
import Canon.Lemmas.FSymbol.FPdim

/-!
# Tests for the Tambara–Yamagami categories

For a datum `d = (χ, τ)` on a finite abelian group `A`, the objects `a` and `m` of `TY d` are
`TY.obj d (some a)` and `TY.obj d none`.

* Simple objects: the objects `a` and `m` are simple and pairwise non-isomorphic, their
  endomorphisms are scalars, every simple object is isomorphic to one of them, and every
  object is a finite direct sum of them.
* Fusion rules: `a ⊗ b ≅ ab`, `a ⊗ m ≅ m ≅ m ⊗ a`, and `m ⊗ m` is the direct sum of the
  objects `a`; the unit object is the object `1`; the object `m` is not invertible unless the
  group is trivial.
* Associativity constraints, in bases: `TY.vec d s t u` and `TY.covec d s t u` are dual bases
  of the fusion channels, normalised by the unit constraints, and the matrix entries of the
  associativity constraints in them are the Tambara–Yamagami F-symbols: trivial except
  `α_{a,m,b} = χ(a, b)`, `α_{m,a,m} = χ(a, b)` on the summand `b`, and
  `α_{m,m,m} = (τ χ(a, b)⁻¹)`.
* Associativity constraints, without bases: the constraint `α_{a,m,b}` is `χ(a, b)` for every
  choice of isomorphisms `a ⊗ m ≅ m` and `m ⊗ b ≅ m`, and the zigzag of `m` through
  `α_{m,m,m}` is `τ` for every inclusion of the unit object in `m ⊗ m` with a retraction.
* Duality: `a⁻¹` is dual to `a`, `m` is dual to itself, with the evaluation after the
  coevaluation equal to `τ⁻¹` for every such duality, and `TY d` is a rigid category and a
  fusion category, which is not pointed unless the group is trivial. It has a spherical
  structure, and for every square root `δ` of `|A|` one in which the objects `a` have
  dimension `1` and `m` has dimension `δ`.
* Invertible objects: the objects `a` are invertible, and when the group is not trivial `m` is
  not; so all simple objects but one, up to isomorphism, are invertible.
* Squared norms: for all dualities the two loops of `a` compose to `1` and those of `m` to
  `|A|`, and `m` has dualities whose two loops are both a given square root of `|A|`.
* Frobenius–Perron dimensions: the objects `a` have dimension `1`, the object `m` has
  dimension `√|A|`, and `TY d` has dimension `2 |A|`; these are the square roots of the
  squared norms and their sum, and over the complex numbers `m` has dualities whose two loops
  are both its Frobenius–Perron dimension, and `TY d` has a spherical structure in which the
  dimensions of the simple objects are their Frobenius–Perron dimensions.
* Grading: `TY d` is graded by the group of order two, with the objects `a` in degree one, a
  pointed part of degree one, and `m` the only simple object of the other degree.
* Dependence on the parameters: isomorphic data give tensor equivalent categories; a tensor
  equivalence forces the scalars to agree and the groups to be isomorphic compatibly with the
  bicharacters; in particular `TY(A, χ, τ)` and `TY(A, χ', -τ)` are not tensor equivalent in
  characteristic other than two, and neither are categories of groups of different orders.
* The model: a `k`-linear monoidal category with finite direct sums is tensor equivalent to
  `TY d` exactly when it has the simple objects, the fusion rules and the associativity
  constraints of `TY(A, χ, τ)`, in the sense of `TY.IsModel`.
* Examples: for every datum of the group of order two the constraint `α_{g,m,g}` is `-1` and
  the category has the Ising fusion rules, such data exist over algebraically closed fields
  of characteristic zero, and two of these categories are tensor equivalent exactly when their
  scalars agree; for the datum of the cyclic group of order four over the complex numbers
  with `χ(g, g) = i` and `τ = 1 / 2`, the constraint `α_{g,m,g}` is `i` and the zigzag of `m`
  is `1 / 2`.
-/

namespace TambaraYamagami

universe u v u' u₁ v₁

open CategoryTheory MonoidalCategory Limits

namespace TY

section General

variable {k : Type v} [Field k] {A : Type u} [CommGroup A] [Fintype A] [DecidableEq A]

/-- The object of `TY d` with a single summand, of label `s`: the object `a` for `s = some a`
and the object `m` for `s = none`. -/
def obj (d : Datum k A) (s : Option A) : (TY d).1 :=
  FusionMat.unitObj (k := k) s

/-- The standard inclusion of the summand `u` of `s ⊗ t`; it is zero unless `u` occurs in
`s ⊗ t`. -/
noncomputable def vec (d : Datum k A) (s t u : Option A) : obj d u ⟶ obj d s ⊗ obj d t :=
  (realization d).v s t u

/-- The standard projection of `s ⊗ t` onto its summand `u`; it is zero unless `u` occurs in
`s ⊗ t`. -/
noncomputable def covec (d : Datum k A) (s t u : Option A) : obj d s ⊗ obj d t ⟶ obj d u :=
  (realization d).w s t u

/-- The standard projection onto a summand that occurs is a retraction of the standard
inclusion. -/
theorem vec_covec (d : Datum k A) {s t u : Option A} (h : fusion s t u) :
    vec d s t u ≫ covec d s t u = 𝟙 (obj d u) :=
  (realization d).v_w s t u h

/-- The standard inclusions and projections decompose `s ⊗ t` into its summands. -/
theorem sum_covec_vec (d : Datum k A) (s t : Option A) :
    ∑ u, covec d s t u ≫ vec d s t u = 𝟙 (obj d s ⊗ obj d t) :=
  (realization d).sum_w_v s t

/-- The unit object of `TY d` is the object `1`. -/
theorem tensorUnit_eq (d : Datum k A) : 𝟙_ (TY d).1 = obj d (some 1) :=
  rfl

/-- `TY d` has finite direct sums. -/
theorem hasFiniteBiproducts (d : Datum k A) : HasFiniteBiproducts (TY d).1 :=
  FusionMat.hasFiniteBiproducts

/-! ### Simple objects -/

/-- Every endomorphism of `a` or of `m` is a scalar. -/
theorem end_obj_eq_smul (d : Datum k A) (s : Option A) (f : obj d s ⟶ obj d s) :
    ∃ c : k, f = c • 𝟙 (obj d s) :=
  ⟨(realization d).coeff s f, (realization d).eq_coeff_smul s f⟩

/-- There is no non-zero morphism between two different objects among the `a` and `m`. -/
theorem hom_obj_eq_zero (d : Datum k A) {s t : Option A} (h : s ≠ t) (f : obj d s ⟶ obj d t) :
    f = 0 :=
  (realization d).hom_eq_zero s t h f

/-- The objects `a` and `m` are not zero. -/
theorem id_obj_ne_zero (d : Datum k A) (s : Option A) : 𝟙 (obj d s) ≠ 0 :=
  (realization d).id_ne_zero s

/-- Every object of `TY d` is a finite direct sum of objects among the `a` and `m`. -/
theorem exists_decomposition (d : Datum k A) (Y : (TY d).1) :
    ∃ (n : ℕ) (l : Fin n → Option A) (ι : ∀ i, obj d (l i) ⟶ Y) (π : ∀ i, Y ⟶ obj d (l i)),
      (∀ i, ι i ≫ π i = 𝟙 (obj d (l i))) ∧ (∀ i j, i ≠ j → ι i ≫ π j = 0) ∧
        ∑ i, π i ≫ ι i = 𝟙 Y :=
  realization_generates d Y

/-- The objects `a` and `m` are simple. -/
theorem simple_obj (d : Datum k A) (s : Option A) : Simple (obj d s) :=
  simple_X d s

/-- The objects `a` and `m` are pairwise non-isomorphic. -/
theorem eq_of_iso_obj (d : Datum k A) {s t : Option A} (h : Nonempty (obj d s ≅ obj d t)) :
    s = t :=
  (realization d).eq_of_iso s t h

/-- Every simple object of `TY d` is isomorphic to one of the objects `a` or to `m`. -/
theorem exists_iso_obj_of_simple (d : Datum k A) (Y : (TY d).1) [Simple Y] :
    ∃ s, Nonempty (obj d s ≅ Y) :=
  exists_iso_X_of_simple d Y

/-! ### Fusion rules -/

/-- `a ⊗ b ≅ ab`. -/
theorem tensor_some_some (d : Datum k A) (a b : A) :
    Nonempty (obj d (some a) ⊗ obj d (some b) ≅ obj d (some (a * b))) :=
  ⟨(realization d).isoOfUnique (s := some a) (t := some b) (u := some (a * b)) rfl
    (fun _ h => h)⟩

/-- `a ⊗ m ≅ m`. -/
theorem tensor_some_none (d : Datum k A) (a : A) :
    Nonempty (obj d (some a) ⊗ obj d none ≅ obj d none) :=
  ⟨(realization d).isoOfUnique (s := some a) (t := none) (u := none) rfl (fun _ h => h)⟩

/-- `m ⊗ a ≅ m`. -/
theorem tensor_none_some (d : Datum k A) (a : A) :
    Nonempty (obj d none ⊗ obj d (some a) ≅ obj d none) :=
  ⟨(realization d).isoOfUnique (s := none) (t := some a) (u := none) rfl (fun _ h => h)⟩

/-- `m ⊗ m` is the direct sum of the objects `a`: there are inclusions and projections of
every `a` that are orthonormal and complete. -/
theorem tensor_none_none (d : Datum k A) :
    ∃ (ι : ∀ a : A, obj d (some a) ⟶ obj d none ⊗ obj d none)
      (π : ∀ a : A, obj d none ⊗ obj d none ⟶ obj d (some a)),
      (∀ a, ι a ≫ π a = 𝟙 (obj d (some a))) ∧ (∀ a b, a ≠ b → ι a ≫ π b = 0) ∧
        ∑ a, π a ≫ ι a = 𝟙 (obj d none ⊗ obj d none) := by
  refine ⟨fun a => vec d none none (some a), fun a => covec d none none (some a),
    fun a => vec_covec d (Option.some_ne_none a), fun a b hab => ?_, ?_⟩
  · exact (realization d).v_w_of_ne (fun h => hab (Option.some_injective _ h))
  · have h := (realization d).sum_w_v none none
    rw [Fintype.sum_option, (realization d).v_eq_zero none none none (fun h => h rfl),
      comp_zero, zero_add] at h
    exact h

/-- `m ⊗ m ≅ ⨁ a`. -/
theorem tensor_none_none_iso (d : Datum k A) :
    Nonempty (obj d none ⊗ obj d none ≅ ⨁ fun a : A => obj d (some a)) := by
  obtain ⟨ι, π, h1, h2, h3⟩ := tensor_none_none d
  let b : Bicone fun a : A => obj d (some a) :=
    { pt := obj d none ⊗ obj d none
      π := π
      ι := ι
      ι_π := fun a a' => by
        by_cases h : a = a'
        · subst h
          rw [dif_pos rfl, eqToHom_refl]
          exact h1 a
        · rw [dif_neg h]
          exact h2 a a' h }
  exact ⟨biproduct.uniqueUpToIso _ (isBilimitOfTotal b h3)⟩

/-- The object `m` of a non-trivial group is not invertible: `m ⊗ m` is not the unit
object. -/
theorem not_iso_tensor_none_none [Nontrivial A] (d : Datum k A) :
    ¬Nonempty (obj d none ⊗ obj d none ≅ 𝟙_ (TY d).1) := by
  rintro ⟨e⟩
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  obtain ⟨ι, π, h1, -, -⟩ := tensor_none_none d
  have h0 : ι a ≫ e.hom = 0 :=
    hom_obj_eq_zero d (fun h => ha (Option.some_injective _ h)) (ι a ≫ e.hom)
  apply id_obj_ne_zero d (some a)
  rw [← h1 a, ← Category.comp_id (ι a), ← e.hom_inv_id, ← Category.assoc, h0, zero_comp,
    zero_comp]

/-! ### Associativity and unit constraints in the standard bases -/

/-- The standard inclusion of `s` in `1 ⊗ s` is the left unit constraint. -/
theorem vec_unit_left (d : Datum k A) (s : Option A) :
    vec d (some 1) s s = (λ_ (obj d s)).inv :=
  FusionMat.vec_left fusion (some 1) s

/-- The standard inclusion of `s` in `s ⊗ 1` is the right unit constraint. -/
theorem vec_unit_right (d : Datum k A) (s : Option A) :
    vec d s (some 1) s = (ρ_ (obj d s)).inv :=
  FusionMat.vec_right fusion (some 1) s

/-- The standard projection of `1 ⊗ s` onto `s` is the left unit constraint. -/
theorem covec_unit_left (d : Datum k A) (s : Option A) :
    covec d (some 1) s s = (λ_ (obj d s)).hom := by
  have h := vec_covec d (s := some 1) (t := s) (u := s) (by cases s <;> simp [fusion])
  rw [vec_unit_left] at h
  exact ((Iso.inv_comp_eq (λ_ (obj d s))).1 h).trans (Category.comp_id _)

/-- The standard projection of `s ⊗ 1` onto `s` is the right unit constraint. -/
theorem covec_unit_right (d : Datum k A) (s : Option A) :
    covec d s (some 1) s = (ρ_ (obj d s)).hom := by
  have h := vec_covec d (s := s) (t := some 1) (u := s) (by cases s <;> simp [fusion])
  rw [vec_unit_right] at h
  exact ((Iso.inv_comp_eq (ρ_ (obj d s))).1 h).trans (Category.comp_id _)

/-- The matrix entries of the associativity constraints in the standard bases: from the
summand `v` through the summand `x` of `s ⊗ t` to the summand `v` through the summand `y` of
`t ⊗ u`, the entry is the Tambara–Yamagami F-symbol of `(χ, τ)`. -/
theorem assoc_vec_covec (d : Datum k A) (s t u v x y : Option A) :
    vec d x u v ≫ vec d s t x ▷ obj d u ≫ (α_ (obj d s) (obj d t) (obj d u)).hom ≫
        obj d s ◁ covec d t u y ≫ covec d s y v =
      fSymbol (fun a b => d.χ a b) d.τ s t u v x y • 𝟙 (obj d v) := by
  rw [← realization_fSymbol]
  exact (realization d).eq_coeff_smul v _

/-- `α_{a,m,b} = χ(a, b)`. -/
theorem assoc_some_none_some (d : Datum k A) (a b : A) :
    vec d none (some b) none ≫ vec d (some a) none none ▷ obj d (some b) ≫
        (α_ (obj d (some a)) (obj d none) (obj d (some b))).hom ≫
          obj d (some a) ◁ covec d none (some b) none ≫ covec d (some a) none none =
      (d.χ a b : k) • 𝟙 (obj d none) :=
  assoc_vec_covec d (some a) none (some b) none none none

/-- `α_{m,a,m} = χ(a, b)` on the summand `b` of `m ⊗ m`. -/
theorem assoc_none_some_none (d : Datum k A) (a b : A) :
    vec d none none (some b) ≫ vec d none (some a) none ▷ obj d none ≫
        (α_ (obj d none) (obj d (some a)) (obj d none)).hom ≫
          obj d none ◁ covec d (some a) none none ≫ covec d none none (some b) =
      (d.χ a b : k) • 𝟙 (obj d (some b)) :=
  assoc_vec_covec d none (some a) none (some b) none none

/-- `α_{m,m,m} = (τ χ(a, b)⁻¹)`, from the summand `a` of the first two factors to the summand
`b` of the last two. -/
theorem assoc_none_none_none (d : Datum k A) (a b : A) :
    vec d (some a) none none ≫ vec d none none (some a) ▷ obj d none ≫
        (α_ (obj d none) (obj d none) (obj d none)).hom ≫
          obj d none ◁ covec d none none (some b) ≫ covec d none (some b) none =
      (d.τ * (((d.χ a b)⁻¹ : kˣ) : k)) • 𝟙 (obj d none) :=
  assoc_vec_covec d none none none none (some a) (some b)

/-- The associativity constraints are trivial on all other summands that occur. -/
theorem assoc_eq_id (d : Datum k A) {s t u v x y : Option A}
    (h : fusion s t x ∧ fusion x u v ∧ fusion t u y ∧ fusion s y v)
    (h1 : ¬(s ≠ none ∧ t = none ∧ u ≠ none)) (h2 : ¬(s = none ∧ u = none)) :
    vec d x u v ≫ vec d s t x ▷ obj d u ≫ (α_ (obj d s) (obj d t) (obj d u)).hom ≫
        obj d s ◁ covec d t u y ≫ covec d s y v = 𝟙 (obj d v) := by
  have hF : fSymbol (fun a b => d.χ a b) d.τ s t u v x y = 1 := by
    obtain ⟨hx, hv, hy, hv'⟩ := h
    rcases s with _ | a <;> rcases t with _ | b <;> rcases u with _ | c <;>
      rcases v with _ | e <;> rcases x with _ | x <;> rcases y with _ | y <;>
      simp_all [fusion, fSymbol]
  rw [assoc_vec_covec, hF, one_smul]

/-! ### Associativity constraints without bases -/

/-- The associativity constraint of `a`, `m`, `b` is `χ(a, b)`, for every choice of the
isomorphisms `a ⊗ m ≅ m` and `m ⊗ b ≅ m`. -/
theorem sandwich_eq (d : Datum k A) (a b : A)
    (l : obj d (some a) ⊗ obj d none ≅ obj d none)
    (r : obj d none ⊗ obj d (some b) ≅ obj d none) :
    r.inv ≫ l.inv ▷ obj d (some b) ≫ (α_ (obj d (some a)) (obj d none) (obj d (some b))).hom ≫
        obj d (some a) ◁ r.hom ≫ l.hom =
      (d.χ a b : k) • 𝟙 (obj d none) :=
  sandwichEnd_eq d a b l r

/-- The unit object is a direct summand of `m ⊗ m`. -/
theorem exists_unit_retract (d : Datum k A) :
    ∃ (ι : 𝟙_ (TY d).1 ⟶ obj d none ⊗ obj d none) (π : obj d none ⊗ obj d none ⟶ 𝟙_ (TY d).1),
      ι ≫ π = 𝟙 _ :=
  ⟨(realization d).v none none (some 1), (realization d).w none none (some 1),
    (realization d).v_w none none (some 1) (Option.some_ne_none 1)⟩

/-- The zigzag of `m` through the associativity constraint of `m`, `m`, `m` is `τ`, for every
inclusion of the unit object in `m ⊗ m` and every retraction of it. -/
theorem zigzag_eq (d : Datum k A) {ι : 𝟙_ (TY d).1 ⟶ obj d none ⊗ obj d none}
    {π : obj d none ⊗ obj d none ⟶ 𝟙_ (TY d).1} (h : ι ≫ π = 𝟙 _) :
    (λ_ (obj d none)).inv ≫ ι ▷ obj d none ≫ (α_ (obj d none) (obj d none) (obj d none)).hom ≫
        obj d none ◁ π ≫ (ρ_ (obj d none)).hom =
      d.τ • 𝟙 (obj d none) :=
  zigzagEnd_eq d h

/-! ### Duality -/

/-- `a⁻¹` is dual to `a`. -/
theorem exactPairing_some (d : Datum k A) (a : A) :
    Nonempty (ExactPairing (obj d (some a)) (obj d (some a⁻¹))) :=
  nonempty_exactPairing_X_some d a

/-- `m` is dual to itself. -/
theorem exactPairing_none (d : Datum k A) :
    Nonempty (ExactPairing (obj d none) (obj d none)) :=
  nonempty_exactPairing_X_none d

/-- For every duality of `m` with itself, the evaluation after the coevaluation is `τ⁻¹`: the
dimension of `m`, up to the sign of `τ`. -/
theorem coevaluation_evaluation_none (d : Datum k A)
    (p : ExactPairing (obj d none) (obj d none)) :
    p.coevaluation' ≫ p.evaluation' = d.τ⁻¹ • 𝟙 (𝟙_ (TY d).1) := by
  have h := (realization d).fSymbol_smul_coevaluation_comp_evaluation (realization_isUnital d)
    none (Option.some_ne_none 1) p
  have hF : (realization d).fSymbol none none none none (some 1) (some 1) = d.τ := by
    rw [realization_fSymbol]
    simp [fSymbol]
  rw [hF] at h
  have h' := congrArg (d.τ⁻¹ • ·) h
  simp only [smul_smul, inv_mul_cancel₀ d.tau_ne_zero, one_smul] at h'
  exact h'

/-- The loop of a duality `p` of the object `s` with the object `t` and a duality `q` of `t`
with `s`: the coevaluation `𝟙 ⟶ s ⊗ t` of `p` followed by the evaluation `s ⊗ t ⟶ 𝟙` of `q`.
The loops `loop d p q` and `loop d q p` are the two dimensions of `s` for the identification
of `s` with its double dual that `q` gives. -/
noncomputable def loop (d : Datum k A) {s t : Option A}
    (p : ExactPairing (obj d s) (obj d t))
    (q : ExactPairing (obj d t) (obj d s)) : 𝟙_ (TY d).1 ⟶ 𝟙_ (TY d).1 :=
  p.coevaluation' ≫ q.evaluation'

/-- The squared norm of `a` is `1`, the square of its Frobenius–Perron dimension: for every
duality `p` of `a` with `a⁻¹` and every duality `q` of `a⁻¹` with `a`, the two loops compose
to the identity. -/
theorem loop_comp_loop_some (d : Datum k A) (a : A)
    (p : ExactPairing (obj d (some a)) (obj d (some a⁻¹)))
    (q : ExactPairing (obj d (some a⁻¹)) (obj d (some a))) :
    loop d p q ≫ loop d q p = 𝟙 (𝟙_ (TY d).1) := by
  have h := (realization d).fSymbol_mul_fSymbol_smul_loop_comp_loop (realization_isUnital d)
    (some a) (some a⁻¹) (by simp [fusion]) (by simp [fusion]) p q
  have hF : ∀ b c : A, b * c = 1 → (realization d).fSymbol (some b) (some c) (some b) (some b)
      (some 1) (some 1) = 1 := by
    intro b c hbc
    rw [realization_fSymbol]
    simp [fSymbol, hbc, mul_comm c b]
  rw [hF a a⁻¹ (mul_inv_cancel a), hF a⁻¹ a (inv_mul_cancel a), one_mul, one_smul] at h
  exact h

/-- The squared norm of `m` is `|A|`, the square of its Frobenius–Perron dimension: for every
two dualities `p` and `q` of `m` with itself, the two loops compose to `|A|`. -/
theorem loop_comp_loop_none (d : Datum k A) (p q : ExactPairing (obj d none) (obj d none)) :
    loop d p q ≫ loop d q p = (Fintype.card A : k) • 𝟙 (𝟙_ (TY d).1) := by
  have h := (realization d).fSymbol_mul_fSymbol_smul_loop_comp_loop (realization_isUnital d)
    none none (Option.some_ne_none 1) (Option.some_ne_none 1) p q
  have hF : (realization d).fSymbol none none none none (some 1) (some 1) = d.τ := by
    rw [realization_fSymbol]
    simp [fSymbol]
  rw [hF] at h
  have h' := congrArg ((Fintype.card A : k) • ·) h
  simp only [smul_smul] at h'
  rw [show (Fintype.card A : k) * (d.τ * d.τ) = 1 by
    have := d.card_mul_tau_sq
    linear_combination this, one_smul] at h'
  exact h'

/-- For each square root `δ` of `|A|`, the object `m` has dualities `p` and `q` with itself
whose two loops are both `δ`: the two dimensions of `m` can be made equal, and their common
value is then either square root of `|A|`. -/
theorem exists_loop_eq (d : Datum k A) (δ : k) (hδ : δ ^ 2 = Fintype.card A) :
    ∃ p q : ExactPairing (obj d none) (obj d none),
      loop d p q = δ • 𝟙 (𝟙_ (TY d).1) ∧ loop d q p = δ • 𝟙 (𝟙_ (TY d).1) := by
  obtain ⟨p⟩ := exactPairing_none d
  have hp := coevaluation_evaluation_none d p
  have h2 : (δ - d.τ⁻¹) * (δ + d.τ⁻¹) = 0 := by
    have h3 : d.τ⁻¹ ^ 2 = Fintype.card A := by
      rw [inv_pow, eq_comm]
      exact eq_inv_of_mul_eq_one_left d.card_mul_tau_sq
    linear_combination hδ - h3
  rcases mul_eq_zero.1 h2 with h | h
  · refine ⟨p, p, ?_, ?_⟩ <;> exact hp.trans (by rw [sub_eq_zero.1 h])
  · have hl : obj d none ◁ (-p.coevaluation') = -(obj d none ◁ p.coevaluation') :=
      (tensorLeft (obj d none)).map_neg
    have hr : (-p.evaluation') ▷ obj d none = -(p.evaluation' ▷ obj d none) :=
      (tensorRight (obj d none)).map_neg
    have hl' : obj d none ◁ (-p.evaluation') = -(obj d none ◁ p.evaluation') :=
      (tensorLeft (obj d none)).map_neg
    have hr' : (-p.coevaluation') ▷ obj d none = -(p.coevaluation' ▷ obj d none) :=
      (tensorRight (obj d none)).map_neg
    let q : ExactPairing (obj d none) (obj d none) :=
      { coevaluation' := -p.coevaluation'
        evaluation' := -p.evaluation'
        coevaluation_evaluation' := by
          rw [hl, hr]
          simpa using p.coevaluation_evaluation'
        evaluation_coevaluation' := by
          rw [hl', hr']
          simpa using p.evaluation_coevaluation' }
    have hq1 : loop d p q = -(p.coevaluation' ≫ p.evaluation') := Preadditive.comp_neg _ _
    have hq2 : loop d q p = -(p.coevaluation' ≫ p.evaluation') := Preadditive.neg_comp _ _
    refine ⟨p, q, ?_, ?_⟩
    · rw [hq1, hp, eq_neg_of_add_eq_zero_left h, neg_smul]
    · rw [hq2, hp, eq_neg_of_add_eq_zero_left h, neg_smul]

/-- `TY d` is a rigid category. -/
theorem nonempty_rigidCategory (d : Datum k A) : Nonempty (RigidCategory (TY d).1) :=
  TambaraYamagami.nonempty_rigidCategory d.χ d.τ d.symm d.injective d.card_mul_tau_sq
    (realization d) (realization_isUnital d) (realization_generates d) (realization_fSymbol d)

/-- `TY d` is a fusion category. -/
theorem isFusion (d : Datum k A) : TensorCat.IsFusion k (TY d).1 :=
  TambaraYamagami.isFusion d

/-- `TY d` has a spherical structure: right duals of all its objects with a pivotal structure
whose left and right traces agree. -/
theorem exists_isSpherical (d : Datum k A) :
    ∃ (_ : RightRigidCategory (TY d).1) (_ : PivotalCategoryB (TY d).1), IsSpherical (TY d).1 :=
  exists_isSpherical_TY d

/-- For every square root `δ` of `|A|`, `TY d` has a spherical structure in which the objects
`a` have dimension `1` and the object `m` has dimension `δ`. -/
theorem exists_isSpherical_dim (d : Datum k A) (δ : k) (hδ : δ ^ 2 = (Fintype.card A : k)) :
    ∃ (_ : RightRigidCategory (TY d).1) (_ : PivotalCategoryB (TY d).1), IsSpherical (TY d).1 ∧
      (∀ a, PivotalCategoryB.dim (obj d (some a)) = 𝟙 (𝟙_ (TY d).1)) ∧
        PivotalCategoryB.dim (obj d none) = δ • 𝟙 (𝟙_ (TY d).1) :=
  exists_isSpherical_dim_TY d δ hδ

/-- `TY d` is not pointed when the group is non-trivial: the simple object `m` is not
invertible. -/
theorem not_isPointed [Nontrivial A] (d : Datum k A) : ¬TensorCat.IsPointed (TY d).1 := by
  intro h
  obtain ⟨Y, p, -, hη⟩ := h (obj d none) (simple_obj d none)
  obtain ⟨q⟩ := exactPairing_none d
  exact not_iso_tensor_none_none d
    ⟨whiskerLeftIso (obj d none) (@rightDualIso _ _ _ _ _ _ q p) ≪≫
      (@asIso _ _ _ _ _ hη).symm⟩

/-! ### Invertible objects -/

/-- The objects `a` are invertible: `a⁻¹` is a dual of `a` whose evaluation and coevaluation
are isomorphisms. -/
theorem isInvertible_obj_some (d : Datum k A) (a : A) :
    TensorCat.IsInvertible (obj d (some a)) := by
  obtain ⟨e₁⟩ := tensor_some_some d a a⁻¹
  obtain ⟨e₂⟩ := tensor_some_some d a⁻¹ a
  exact (exists_exactPairing_isIso_iff (obj d (some a))).2
    ⟨obj d (some a⁻¹), ⟨e₁ ≪≫ eqToIso (by rw [mul_inv_cancel, tensorUnit_eq])⟩,
      ⟨e₂ ≪≫ eqToIso (by rw [inv_mul_cancel, tensorUnit_eq])⟩⟩

/-- The object `m` of a non-trivial group is not invertible. -/
theorem not_isInvertible_obj_none [Nontrivial A] (d : Datum k A) :
    ¬TensorCat.IsInvertible (obj d none) := by
  rintro ⟨Y, p, -, hη⟩
  obtain ⟨q⟩ := exactPairing_none d
  exact not_iso_tensor_none_none d
    ⟨whiskerLeftIso (obj d none) (@rightDualIso _ _ _ _ _ _ q p) ≪≫
      (@asIso _ _ _ _ _ hη).symm⟩

/-- When the group is not trivial, all simple objects of `TY d` but one are invertible: a
simple object is invertible exactly when it is not isomorphic to `m`. -/
theorem isInvertible_iff_not_iso_obj_none [Nontrivial A] (d : Datum k A) (Y : (TY d).1)
    [Simple Y] : TensorCat.IsInvertible Y ↔ ¬Nonempty (Y ≅ obj d none) := by
  have transfer : ∀ {X X' : (TY d).1}, (X ≅ X') → TensorCat.IsInvertible X →
      TensorCat.IsInvertible X' := by
    intro X X' i h
    obtain ⟨Z, ⟨e₁⟩, ⟨e₂⟩⟩ := (exists_exactPairing_isIso_iff X).1 h
    exact (exists_exactPairing_isIso_iff X').2
      ⟨Z, ⟨tensorIso i.symm (Iso.refl Z) ≪≫ e₁⟩, ⟨tensorIso (Iso.refl Z) i.symm ≪≫ e₂⟩⟩
  obtain ⟨s, ⟨φ⟩⟩ := exists_iso_obj_of_simple d Y
  rcases s with _ | a
  · exact ⟨fun h => absurd (transfer φ.symm h) (not_isInvertible_obj_none d),
      fun h => absurd ⟨φ.symm⟩ h⟩
  · exact ⟨fun _ ⟨ψ⟩ => Option.some_ne_none a (eq_of_iso_obj d ⟨φ ≪≫ ψ⟩),
      fun _ => transfer φ (isInvertible_obj_some d a)⟩

/-! ### Frobenius–Perron dimensions -/

/-- The objects `a` have Frobenius–Perron dimension `1`. -/
theorem FPdim_obj_some (d : Datum k A) (a : A) : TensorCat.FPdim (obj d (some a)) = 1 :=
  FPdim_X_some d a

/-- The object `m` has Frobenius–Perron dimension `√|A|`. -/
theorem FPdim_obj_none (d : Datum k A) :
    TensorCat.FPdim (obj d none) = Real.sqrt (Fintype.card A) :=
  FPdim_X_none d

attribute [local instance] isFusion in
/-- Over an algebraically closed field the Frobenius–Perron dimension of `TY d` is `2 |A|`. -/
theorem FPdimCat_eq [IsAlgClosed k] (d : Datum k A) :
    TensorCat.FPdimCat k (TY d).1 = 2 * Fintype.card A :=
  FPdimCat_TY d

/-- Over the complex numbers the object `m` has dualities with itself whose two loops are both
its Frobenius–Perron dimension: the two dimensions of `m` can be made equal to its
Frobenius–Perron dimension. -/
theorem exists_loop_eq_FPdim {A : Type u} [CommGroup A] [Fintype A] [DecidableEq A]
    (d : Datum ℂ A) :
    ∃ p q : ExactPairing (obj d none) (obj d none),
      loop d p q = (TensorCat.FPdim (obj d none) : ℂ) • 𝟙 (𝟙_ (TY d).1) ∧
        loop d q p = (TensorCat.FPdim (obj d none) : ℂ) • 𝟙 (𝟙_ (TY d).1) := by
  rw [FPdim_obj_none]
  apply exists_loop_eq
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-- Over the complex numbers `TY d` has a spherical structure in which the dimension of each
of the simple objects `a` and `m` is its Frobenius–Perron dimension: on the simple objects the
categorical and the Frobenius–Perron dimensions coincide. -/
theorem exists_isSpherical_dim_eq_FPdim {A : Type u} [CommGroup A] [Fintype A] [DecidableEq A]
    (d : Datum ℂ A) :
    ∃ (_ : RightRigidCategory (TY d).1) (_ : PivotalCategoryB (TY d).1), IsSpherical (TY d).1 ∧
      ∀ s, PivotalCategoryB.dim (obj d s) =
        (TensorCat.FPdim (obj d s) : ℂ) • 𝟙 (𝟙_ (TY d).1) := by
  obtain ⟨r, p, hs, ha, hm⟩ := exists_isSpherical_dim d ((Real.sqrt (Fintype.card A) : ℝ) : ℂ)
    (by rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast])
  refine ⟨r, p, hs, fun s => ?_⟩
  rcases s with _ | a
  · rw [FPdim_obj_none, hm]
  · rw [FPdim_obj_some, ha, Complex.ofReal_one, one_smul]

/-! ### The grading -/

/-- `TY d` is graded by the group of order two: the objects `a` have degree one, the part of
degree one is pointed, and `m` has the other degree and is the only simple object of that
degree. These are the hypotheses of the classification of such categories. -/
theorem exists_grading (d : Datum k A) :
    ∃ γ : TensorCat.Grading (Multiplicative (ZMod 2)) (TY d).1,
      (∀ a, γ.component 1 (obj d (some a))) ∧
        γ.component (Multiplicative.ofAdd 1) (obj d none) ∧
          TensorCat.IsPointed (γ.component 1).FullSubcategory ∧
            ∀ N : (TY d).1, γ.component (Multiplicative.ofAdd 1) N → Simple N →
              Nonempty (N ≅ obj d none) := by
  refine ⟨grading d, grading_component_one_X d, grading_component_X_none d,
    isPointed_grading_one d, fun N hN hs => ?_⟩
  obtain ⟨s, hdeg, ⟨φ⟩⟩ := exists_iso_X_of_simple_of_component d N hN
  rcases s with _ | a
  · exact ⟨φ.symm⟩
  · exact absurd hdeg.symm ofAdd_one_ne_one

/-! ### Dependence on the parameters -/

section Parameters

variable {A' : Type u'} [CommGroup A'] [Fintype A'] [DecidableEq A']

/-- Isomorphic data give tensor equivalent categories. -/
theorem isTensorEquivalent_of_mulEquiv (d : Datum k A) (d' : Datum k A') (f : A ≃* A')
    (hf : ∀ a b, d'.χ (f a) (f b) = d.χ a b) (hτ : d'.τ = d.τ) :
    TensorCat.IsTensorEquivalent k (TY d).1 (TY d').1 :=
  (isTensorEquivalent_iff d d').2 ⟨hτ, f, hf⟩

/-- A tensor equivalence between two of the categories forces the scalars to agree and the
groups to be isomorphic by an isomorphism that intertwines the bicharacters. -/
theorem exists_mulEquiv_of_isTensorEquivalent (d : Datum k A) (d' : Datum k A')
    (h : TensorCat.IsTensorEquivalent k (TY d).1 (TY d').1) :
    d'.τ = d.τ ∧ ∃ f : A ≃* A', ∀ a b, d'.χ (f a) (f b) = d.χ a b :=
  (isTensorEquivalent_iff d d').1 h

/-- In characteristic other than two, two of the categories with opposite scalars are not
tensor equivalent. -/
theorem not_isTensorEquivalent_of_tau_eq_neg (d : Datum k A) (d' : Datum k A')
    (h2 : (2 : k) ≠ 0) (hτ : d'.τ = -d.τ) :
    ¬TensorCat.IsTensorEquivalent k (TY d).1 (TY d').1 := by
  intro h
  have h1 := (exists_mulEquiv_of_isTensorEquivalent d d' h).1
  rw [hτ, neg_eq_iff_add_eq_zero, ← two_mul] at h1
  exact d.tau_ne_zero ((mul_eq_zero.mp h1).resolve_left h2)

/-- Two of the categories on groups of different orders are not tensor equivalent. -/
theorem not_isTensorEquivalent_of_card_ne (d : Datum k A) (d' : Datum k A')
    (h : Fintype.card A ≠ Fintype.card A') :
    ¬TensorCat.IsTensorEquivalent k (TY d).1 (TY d').1 := by
  intro he
  obtain ⟨-, f, -⟩ := exists_mulEquiv_of_isTensorEquivalent d d' he
  exact h (Fintype.card_congr f.toEquiv)

end Parameters

/-! ### The model -/

/-- A `k`-linear monoidal category `C` has the simple objects, the fusion rules and the
associativity constraints of `TY(A, χ, τ)`: each of its objects is a finite direct sum of
objects `X s`, for `s` an element of the group or `m`, which have scalar endomorphisms and no
non-zero morphisms between different ones; the tensor products `X s ⊗ X t` have dual bases `v`
and `w` of inclusions and projections of summands along the Tambara–Yamagami fusion rules; the
inclusions of `s` in `1 ⊗ s` and in `s ⊗ 1` are the unit constraints; and the matrix entries of
the associativity constraints in these bases are the Tambara–Yamagami F-symbols of `(χ, τ)`. -/
def IsModel (d : Datum k A) (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] : Prop :=
  ∃ (X : Option A → C) (v : ∀ s t u, X u ⟶ X s ⊗ X t) (w : ∀ s t u, X s ⊗ X t ⟶ X u)
    (ε : 𝟙_ C ≅ X (some 1)),
    (∀ s (f : X s ⟶ X s), ∃ c : k, f = c • 𝟙 (X s)) ∧ (∀ s, 𝟙 (X s) ≠ 0) ∧
      (∀ s t, s ≠ t → ∀ f : X s ⟶ X t, f = 0) ∧
      (∀ Y : C, ∃ (n : ℕ) (l : Fin n → Option A) (ι : ∀ i, X (l i) ⟶ Y)
        (π : ∀ i, Y ⟶ X (l i)), (∀ i, ι i ≫ π i = 𝟙 (X (l i))) ∧
          (∀ i j, i ≠ j → ι i ≫ π j = 0) ∧ ∑ i, π i ≫ ι i = 𝟙 Y) ∧
      (∀ s t u, ¬fusion s t u → v s t u = 0 ∧ w s t u = 0) ∧
      (∀ s t u, fusion s t u → v s t u ≫ w s t u = 𝟙 (X u)) ∧
      (∀ s t, ∑ u, w s t u ≫ v s t u = 𝟙 (X s ⊗ X t)) ∧
      (∀ s, v (some 1) s s = (λ_ (X s)).inv ≫ ε.hom ▷ X s) ∧
      (∀ s, v s (some 1) s = (ρ_ (X s)).inv ≫ X s ◁ ε.hom) ∧
      ∀ s t u z x y,
        v x u z ≫ v s t x ▷ X u ≫ (α_ (X s) (X t) (X u)).hom ≫ X s ◁ w t u y ≫ w s y z =
          fSymbol (fun a b => d.χ a b) d.τ s t u z x y • 𝟙 (X z)

/-- `TY d` has the simple objects, the fusion rules and the associativity constraints of
`TY(A, χ, τ)`, on the objects `a` and `m` with their standard bases. -/
theorem isModel (d : Datum k A) : IsModel d (TY d).1 :=
  ⟨obj d, vec d, covec d, Iso.refl _, end_obj_eq_smul d, id_obj_ne_zero d,
    fun _ _ h => hom_obj_eq_zero d h, exists_decomposition d,
    fun s t u h => ⟨(realization d).v_eq_zero s t u h, (realization d).w_eq_zero s t u h⟩,
    fun _ _ _ h => vec_covec d h, sum_covec_vec d, (realization_isUnital d).v_left,
    (realization_isUnital d).v_right, fun s t u z x y => assoc_vec_covec d s t u z x y⟩

/-- The simple objects, the fusion rules and the associativity constraints determine the
category: every `k`-linear monoidal category with finite direct sums that has those of
`TY(A, χ, τ)` is tensor equivalent to `TY d`. -/
theorem isTensorEquivalent_of_isModel (d : Datum k A) {C : Type u₁} [Category.{v₁} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [HasFiniteBiproducts C] (h : IsModel d C) :
    TensorCat.IsTensorEquivalent k (TY d).1 C := by
  obtain ⟨X, v, w, ε, hend, hne, hzero, hgen, hvw0, hvw, hsum, hl, hr, hF⟩ := h
  let R : FSymbol.Realization k C (fusion (A := A)) :=
    { X := X
      v := v
      w := w
      coeff := fun s f => (hend s f).choose
      v_eq_zero := fun s t u h => (hvw0 s t u h).1
      w_eq_zero := fun s t u h => (hvw0 s t u h).2
      v_w := hvw
      sum_w_v := hsum
      hom_eq_zero := hzero
      eq_coeff_smul := fun s f => (hend s f).choose_spec
      coeff_smul_id := fun s c =>
        (eq_of_smul_id_eq (hne s) (hend s (c • 𝟙 (X s))).choose_spec).symm }
  have hRF : R.fSymbol = fSymbol (fun a b => d.χ a b) d.τ := by
    funext s t u z x y
    exact (congrArg (R.coeff z) (hF s t u z x y)).trans (R.coeff_smul_id z _)
  have hu : R.IsUnital (some 1) ε :=
    { fusion_left := (realization_isUnital d).fusion_left
      fusion_right := (realization_isUnital d).fusion_right
      v_left := hl
      v_right := hr }
  obtain ⟨F, hM, hA, hL, hE, -⟩ := FSymbol.exists_monoidal_equivalence (realization d) R
    ((realization_fSymbol d).trans hRF.symm) (realization_isUnital d) hu
    (realization_generates d) hgen
  exact ⟨F, hM, TensorCat.IsTensorFunctor.of_isEquivalence F, hE⟩

/-- Conversely, every `k`-linear monoidal category that is tensor equivalent to `TY d` has the
simple objects, the fusion rules and the associativity constraints of `TY(A, χ, τ)`. -/
theorem isModel_of_isTensorEquivalent (d : Datum k A) {C : Type u₁} [Category.{v₁} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C]
    (h : TensorCat.IsTensorEquivalent k (TY d).1 C) : IsModel d C := by
  obtain ⟨F, hM, hT, hE⟩ := h
  have := hT.additive
  have := hT.linear
  have hu := (realization_isUnital d).map (realization d) F
  have hF : ((realization d).map F).fSymbol = fSymbol (fun a b => d.χ a b) d.τ :=
    ((realization d).map_fSymbol F).trans (realization_fSymbol d)
  exact ⟨((realization d).map F).X, ((realization d).map F).v, ((realization d).map F).w, _,
    fun s f => ⟨_, ((realization d).map F).eq_coeff_smul s f⟩,
    ((realization d).map F).id_ne_zero, ((realization d).map F).hom_eq_zero,
    (realization_generates d).map (realization d) F,
    fun s t u h => ⟨((realization d).map F).v_eq_zero s t u h,
      ((realization d).map F).w_eq_zero s t u h⟩,
    ((realization d).map F).v_w, ((realization d).map F).sum_w_v, hu.v_left, hu.v_right,
    fun s t u z x y => hF ▸ ((realization d).map F).eq_coeff_smul z _⟩

end General

/-! ### Examples -/

section Examples

/-- For every datum of the group of order two, the associativity constraint of `g`, `m`, `g`,
for the generator `g`, is `-1`. -/
theorem sandwich_zmod_two {k : Type v} [Field k] (d : Datum k (Multiplicative (ZMod 2)))
    (l : obj d (some (Multiplicative.ofAdd 1)) ⊗ obj d none ≅ obj d none)
    (r : obj d none ⊗ obj d (some (Multiplicative.ofAdd 1)) ≅ obj d none) :
    r.inv ≫ l.inv ▷ obj d (some (Multiplicative.ofAdd 1)) ≫
        (α_ (obj d (some (Multiplicative.ofAdd 1))) (obj d none)
          (obj d (some (Multiplicative.ofAdd 1)))).hom ≫
          obj d (some (Multiplicative.ofAdd 1)) ◁ r.hom ≫ l.hom =
      -𝟙 (obj d none) := by
  rw [sandwich_eq, Datum.chi_zmod_two, neg_smul, one_smul]

/-- For every datum of the group of order two, `TY d` has the Ising fusion rules, with `δ` the
object of the generator and `X` the object `m`. -/
theorem isIsing_zmod_two {k : Type v} [Field k] (d : Datum k (Multiplicative (ZMod 2))) :
    TensorCat.IsIsing (TY d).1 := by
  have hall : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 := by decide
  have hg : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
  have hgg : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) * Multiplicative.ofAdd 1 =
      1 := by
    decide
  refine ⟨simple_obj d (some 1), obj d (some (Multiplicative.ofAdd 1)), obj d none,
    simple_obj d _, simple_obj d none,
    ⟨fun e => hg (Option.some_injective _ (eq_of_iso_obj d ⟨e⟩))⟩, fun Y hY => ?_, ?_,
    tensor_some_none d _, tensor_none_some d _, ?_⟩
  · obtain ⟨s, ⟨e⟩⟩ := exists_iso_obj_of_simple d Y
    rcases s with _ | a
    · exact Or.inr (Or.inr ⟨e.symm⟩)
    · rcases hall a with rfl | rfl
      · exact Or.inl ⟨e.symm⟩
      · exact Or.inr (Or.inl ⟨e.symm⟩)
  · obtain ⟨e⟩ := tensor_some_some d (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
    rw [hgg] at e
    exact ⟨e⟩
  · obtain ⟨ι, π, h1, h2, h3⟩ := tensor_none_none d
    have huniv : (Finset.univ : Finset (Multiplicative (ZMod 2))) =
        {1, Multiplicative.ofAdd 1} := by decide
    rw [huniv, Finset.sum_pair hg.symm] at h3
    exact ⟨{ pt := obj d none ⊗ obj d none
             fst := π 1
             snd := π (Multiplicative.ofAdd 1)
             inl := ι 1
             inr := ι (Multiplicative.ofAdd 1)
             inl_fst := h1 1
             inl_snd := h2 _ _ hg.symm
             inr_fst := h2 _ _ hg
             inr_snd := h1 _ }, ⟨isBinaryBilimitOfTotal _ h3⟩, ⟨Iso.refl _⟩⟩

/-- Over an algebraically closed field of characteristic zero there is a Tambara–Yamagami
category with the Ising fusion rules. -/
theorem exists_isIsing (k : Type v) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ d : Datum k (Multiplicative (ZMod 2)), TensorCat.IsIsing (TY d).1 :=
  (Datum.nonempty_datum k (Multiplicative (ZMod 2))).elim fun d => ⟨d, isIsing_zmod_two d⟩

/-- Two Tambara–Yamagami categories of the group of order two are tensor equivalent exactly
when their scalars agree. -/
theorem isTensorEquivalent_zmod_two_iff {k : Type v} [Field k]
    (d d' : Datum k (Multiplicative (ZMod 2))) :
    TensorCat.IsTensorEquivalent k (TY d).1 (TY d').1 ↔ d'.τ = d.τ := by
  refine ⟨fun h => (exists_mulEquiv_of_isTensorEquivalent d d' h).1, fun h =>
    isTensorEquivalent_of_mulEquiv d d' (MulEquiv.refl _) (fun a b => ?_) h⟩
  have hg : d'.χ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      d.χ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) :=
    Units.ext ((Datum.chi_zmod_two d').trans (Datum.chi_zmod_two d).symm)
  have hall : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 := by decide
  rcases hall a with rfl | rfl
  · simp
  · rcases hall b with rfl | rfl
    · simp
    · exact hg

/-- In the category of the cyclic group of order four over the complex numbers with
`χ(g, g) = i` and `τ = 1 / 2`, the associativity constraint of `g`, `m`, `g` is `i`. -/
theorem sandwich_complexFour (d : Datum ℂ (Multiplicative (ZMod 4)))
    (hd : d = Datum.complexFour)
    (l : obj d (some (Multiplicative.ofAdd 1)) ⊗ obj d none ≅ obj d none)
    (r : obj d none ⊗ obj d (some (Multiplicative.ofAdd 1)) ≅ obj d none) :
    r.inv ≫ l.inv ▷ obj d (some (Multiplicative.ofAdd 1)) ≫
        (α_ (obj d (some (Multiplicative.ofAdd 1))) (obj d none)
          (obj d (some (Multiplicative.ofAdd 1)))).hom ≫
          obj d (some (Multiplicative.ofAdd 1)) ◁ r.hom ≫ l.hom =
      Complex.I • 𝟙 (obj d none) := by
  rw [sandwich_eq, Datum.complexFour_chi d hd]

/-- In the category of the cyclic group of order four over the complex numbers with
`χ(g, g) = i` and `τ = 1 / 2`, the zigzag of `m` is `1 / 2`. -/
theorem zigzag_complexFour (d : Datum ℂ (Multiplicative (ZMod 4)))
    (hd : d = Datum.complexFour)
    {ι : 𝟙_ (TY d).1 ⟶ obj d none ⊗ obj d none} {π : obj d none ⊗ obj d none ⟶ 𝟙_ (TY d).1}
    (h : ι ≫ π = 𝟙 _) :
    (λ_ (obj d none)).inv ≫ ι ▷ obj d none ≫ (α_ (obj d none) (obj d none) (obj d none)).hom ≫
        obj d none ◁ π ≫ (ρ_ (obj d none)).hom =
      (1 / 2 : ℂ) • 𝟙 (obj d none) := by
  rw [zigzag_eq d h, hd]
  rfl

end Examples

end TY

end TambaraYamagami

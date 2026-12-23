import Canon.TemperleyLieb.Linear
import Canon.TemperleyLieb.Algebra
import Canon.Lemmas.TemperleyLieb.Count
import Canon.Lemmas.TemperleyLieb.Bend
import Canon.Lemmas.TemperleyLieb.FusionStep
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Tests for the linear Temperley–Lieb category

The morphisms from `n` to `m` form a free module on the crossingless diagrams with `2 n` bottom
and `2 m` top points, of rank the Catalan number `catalan (n + m)`: rank `1` from `0` to `0`,
where the multiples of the identity are all the morphisms, rank `1` from `0` to `1`, rank `2`
from `1` to `1`, rank `5` from `1` to `2`. The identity is the diagram of vertical strands, and
two diagrams compose to their stack times a power of `q + q⁻¹`. The cup followed by the cap is
the circle, `q + q⁻¹` times the identity of `0`: not the identity, and not `q - q⁻¹` times it.
The cap followed by the cup is a diagram `e` from `1` to `1` with `e ≫ e = (q + q⁻¹) • e`,
neither `0` nor the identity. The objects `0` and `1` are not isomorphic, because `q + q⁻¹` is
not invertible. Reflection of diagrams reverses composition. The category is the full
subcategory of the Temperley–Lieb category over `ℤ[q, q⁻¹]` with loop value `q + q⁻¹` on the
even objects, and its endomorphism algebras are the Temperley–Lieb algebras on an even number
of strands.
-/

namespace TemperleyLiebB.LTLSanity

open CategoryTheory TemperleyLiebB

open scoped LaurentPolynomial

/-! ### Morphisms -/

/-- The morphisms from `n` to `m` form a free module. -/
theorem free_hom (n m : ℕ) : Module.Free ℤ[T;T⁻¹] (LTL.obj n ⟶ LTL.obj m) :=
  Module.Free.of_basis (LTL.basis n m)

/-- The rank of the morphisms from `n` to `m` is the Catalan number `catalan (n + m)`, the
number of crossingless diagrams with `2 n` bottom and `2 m` top points. -/
theorem finrank_hom (n m : ℕ) :
    Module.finrank ℤ[T;T⁻¹] (LTL.obj n ⟶ LTL.obj m) = catalan (n + m) := by
  rw [Module.finrank_eq_card_basis (LTL.basis n m), card_diagram, if_pos ⟨n + m, by ring⟩]
  congr 1
  omega

/-- The endomorphisms of `0` form a module of rank one. -/
theorem finrank_hom_zero_zero :
    Module.finrank ℤ[T;T⁻¹] (LTL.obj 0 ⟶ LTL.obj 0) = 1 := by
  rw [finrank_hom, catalan_zero]

/-- The morphisms from `0` to `1` form a module of rank one. -/
theorem finrank_hom_zero_one :
    Module.finrank ℤ[T;T⁻¹] (LTL.obj 0 ⟶ LTL.obj 1) = 1 := by
  rw [finrank_hom, catalan_one]

/-- The endomorphisms of `1` form a module of rank two. -/
theorem finrank_hom_one_one :
    Module.finrank ℤ[T;T⁻¹] (LTL.obj 1 ⟶ LTL.obj 1) = 2 := by
  rw [finrank_hom, catalan_two]

/-- The morphisms from `1` to `2` form a module of rank five. -/
theorem finrank_hom_one_two :
    Module.finrank ℤ[T;T⁻¹] (LTL.obj 1 ⟶ LTL.obj 2) = 5 := by
  rw [finrank_hom, catalan_three]

/-- The identity of `n` is the diagram of `2 n` vertical strands. -/
theorem id_eq_basis (n : ℕ) : 𝟙 (LTL.obj n) = LTL.basis n n (Diagram.id (2 * n)) :=
  rfl

/-- Two diagrams compose to the diagram of their stack, times `q + q⁻¹` to the number of circles
that the stack contains. -/
theorem basis_comp_basis {n m p : ℕ} (a : Diagram (2 * n) (2 * m)) (b : Diagram (2 * m) (2 * p)) :
    LTL.basis n m a ≫ LTL.basis m p b =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) ^ a.loops b •
        LTL.basis n p (a.comp b) := by
  have h := compose_single_single (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹])
    a b 1 1
  have h' : (Finsupp.single (a.comp b)
      (1 * 1 * (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) ^ a.loops b) :
        Diagram (2 * n) (2 * p) →₀ ℤ[T;T⁻¹]) =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) ^ a.loops b •
        Finsupp.single (a.comp b) 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, one_mul, one_mul, mul_one]
  exact h.trans h'

/-- A morphism between two objects with a single diagram between them is a multiple of that
diagram. -/
theorem eq_smul_basis {n m : ℕ} (a₀ : Diagram (2 * n) (2 * m)) (h : ∀ a, a = a₀)
    (f : LTL.obj n ⟶ LTL.obj m) :
    f = (LTL.basis n m).repr f a₀ • LTL.basis n m a₀ := by
  apply (LTL.basis n m).repr.injective
  ext a
  rw [h a, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]

/-- The endomorphisms of `0` are free on the identity: every endomorphism of `0` is a multiple
of the identity by exactly one Laurent polynomial. -/
theorem bijective_smul_id :
    Function.Bijective fun r : ℤ[T;T⁻¹] => r • 𝟙 (LTL.obj 0) := by
  constructor
  · intro r s h
    have h' := congrArg (fun f => (LTL.basis 0 0).repr f (Diagram.id (2 * 0))) h
    simpa [id_eq_basis] using h'
  · intro f
    refine ⟨(LTL.basis 0 0).repr f (Diagram.id (2 * 0)), ?_⟩
    have hd : ∀ d : Diagram (2 * 0) (2 * 0), d = Diagram.id (2 * 0) := by decide
    show _ • 𝟙 (LTL.obj 0) = f
    rw [id_eq_basis]
    exact (eq_smul_basis _ hd f).symm

/-! ### The circle -/

/-- The value of `q + q⁻¹` at `q = 1` is `2`. -/
theorem eval_loopValue :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) = 2 := by
  rw [map_add, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T]
  simp

/-- The Laurent polynomial `q + q⁻¹` is not invertible. -/
theorem not_isUnit_loopValue :
    ¬ IsUnit (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) := by
  intro h
  have h2 := h.map (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ))
  rw [eval_loopValue] at h2
  rcases Int.isUnit_iff.mp h2 with h3 | h3 <;> omega

/-- The cup followed by the cap is the circle: `q + q⁻¹` times the identity of `0`. -/
theorem cup_comp_cap :
    LTL.basis 0 1 Diagram.cup ≫ LTL.basis 1 0 Diagram.cap =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) • 𝟙 (LTL.obj 0) := by
  have h1 : Diagram.cup.comp Diagram.cap = Diagram.id 0 := by decide
  have h2 : Diagram.cup.loops Diagram.cap = 1 := by decide
  have h := basis_comp_basis (n := 0) (m := 1) (p := 0) Diagram.cup Diagram.cap
  rw [h2, pow_one, h1] at h
  rw [h, id_eq_basis]

/-- A circle is not worth `1`: the cup followed by the cap is not the identity of `0`. -/
theorem cup_comp_cap_ne_id :
    LTL.basis 0 1 Diagram.cup ≫ LTL.basis 1 0 Diagram.cap ≠ 𝟙 (LTL.obj 0) := by
  rw [cup_comp_cap]
  intro h
  have h1 : (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) = 1 :=
    bijective_smul_id.1 (h.trans (one_smul _ _).symm)
  have h2 := eval_loopValue
  rw [h1, map_one] at h2
  omega

/-- A circle is not worth `q - q⁻¹`. -/
theorem cup_comp_cap_ne_sub :
    LTL.basis 0 1 Diagram.cup ≫ LTL.basis 1 0 Diagram.cap ≠
      (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) • 𝟙 (LTL.obj 0) := by
  rw [cup_comp_cap]
  intro h
  have h1 : (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) =
      LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) := bijective_smul_id.1 h
  have h2 := eval_loopValue
  rw [h1, map_sub, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T] at h2
  simp at h2

/-- The cap followed by the cup is the diagram from `1` to `1` that joins the two bottom points
and the two top points; no circle appears. -/
theorem cap_comp_cup :
    LTL.basis 1 0 Diagram.cap ≫ LTL.basis 0 1 Diagram.cup =
      LTL.basis 1 1 (Diagram.cupCap 0 one_lt_two) := by
  have h1 : Diagram.cap.comp Diagram.cup = Diagram.cupCap 0 one_lt_two := by decide
  have h2 : Diagram.cap.loops Diagram.cup = 0 := by decide
  have h := basis_comp_basis (n := 1) (m := 0) (p := 1) Diagram.cap Diagram.cup
  rw [h2, pow_zero, one_smul, h1] at h
  exact h

/-- The square of the cap followed by the cup is `q + q⁻¹` times itself. -/
theorem cupCap_comp_cupCap :
    LTL.basis 1 1 (Diagram.cupCap 0 one_lt_two) ≫ LTL.basis 1 1 (Diagram.cupCap 0 one_lt_two) =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) •
        LTL.basis 1 1 (Diagram.cupCap 0 one_lt_two) := by
  have h1 : (Diagram.cupCap (n := 2 * 1) 0 one_lt_two).comp (Diagram.cupCap 0 one_lt_two) =
      Diagram.cupCap 0 one_lt_two := by decide
  have h2 : (Diagram.cupCap (n := 2 * 1) 0 one_lt_two).loops (Diagram.cupCap 0 one_lt_two) = 1 := by
    decide
  have h := basis_comp_basis (n := 1) (m := 1) (p := 1) (Diagram.cupCap 0 one_lt_two)
    (Diagram.cupCap 0 one_lt_two)
  rw [h2, pow_one, h1] at h
  exact h

/-- The cap followed by the cup is not zero. -/
theorem cap_comp_cup_ne_zero :
    LTL.basis 1 0 Diagram.cap ≫ LTL.basis 0 1 Diagram.cup ≠ 0 := by
  rw [cap_comp_cup]
  exact (LTL.basis 1 1).ne_zero _

/-- The cap followed by the cup is not the identity of `1`. -/
theorem cap_comp_cup_ne_id :
    LTL.basis 1 0 Diagram.cap ≫ LTL.basis 0 1 Diagram.cup ≠ 𝟙 (LTL.obj 1) := by
  rw [cap_comp_cup, id_eq_basis]
  intro h
  have h1 := (LTL.basis 1 1).injective h
  revert h1
  decide

/-- The objects `0` and `1` are not isomorphic: a morphism from `0` to `1` followed by one from
`1` to `0` is a multiple of `q + q⁻¹`, which is not invertible. -/
theorem isEmpty_iso_zero_one : IsEmpty (LTL.obj 0 ≅ LTL.obj 1) := by
  refine ⟨fun e => not_isUnit_loopValue ?_⟩
  have hcup : ∀ a : Diagram (2 * 0) (2 * 1), a = Diagram.cup := by decide
  have hcap : ∀ a : Diagram (2 * 1) (2 * 0), a = Diagram.cap := by decide
  have h := e.hom_inv_id
  rw [eq_smul_basis _ hcup e.hom, eq_smul_basis _ hcap e.inv, Linear.smul_comp, Linear.comp_smul,
    cup_comp_cap, smul_smul, smul_smul] at h
  have h1 := bijective_smul_id.1 (h.trans (one_smul _ _).symm)
  exact IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans h1)

/-! ### Reflection -/

/-- Reflection in a horizontal line is a bijection from the diagrams from `n` to `m` to the
diagrams from `m` to `n`. -/
theorem bijective_flip (n m : ℕ) :
    Function.Bijective (Diagram.flip : Diagram (2 * n) (2 * m) → Diagram (2 * m) (2 * n)) :=
  ⟨fun a b h => by rw [← Diagram.flip_flip a, h, Diagram.flip_flip],
    fun b => ⟨b.flip, Diagram.flip_flip b⟩⟩

/-- Reflection reverses composition. -/
theorem flip_comp_flip {n m p : ℕ} (a : Diagram (2 * n) (2 * m)) (b : Diagram (2 * m) (2 * p)) :
    LTL.basis p m b.flip ≫ LTL.basis m n a.flip =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) ^ a.loops b •
        LTL.basis p n (a.comp b).flip := by
  rw [basis_comp_basis, Diagram.loops_flip, Diagram.flip_comp]

/-! ### The Temperley–Lieb category -/

/-- The linear Temperley–Lieb category inside the Temperley–Lieb category over `ℤ[q, q⁻¹]` with
loop value `q + q⁻¹`: the object `n` goes to the row of `2 n` points. -/
noncomputable def toTLCat :
    LTL ⥤ TLCat ℤ[T;T⁻¹] (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) where
  obj n := TLCat.obj ℤ[T;T⁻¹] (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))
    (2 * (show ℕ from n))
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The object `n` goes to the row of `2 n` points. -/
theorem toTLCat_obj (n : ℕ) :
    toTLCat.obj (LTL.obj n) =
      TLCat.obj ℤ[T;T⁻¹] (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) (2 * n) :=
  rfl

/-- Every morphism of the Temperley–Lieb category between rows of evenly many points comes from
the linear Temperley–Lieb category. -/
theorem toTLCat_full : toTLCat.Full :=
  ⟨fun f => ⟨f, rfl⟩⟩

/-- Distinct morphisms stay distinct in the Temperley–Lieb category. -/
theorem toTLCat_faithful : toTLCat.Faithful :=
  ⟨fun h => h⟩

/-- The passage to the Temperley–Lieb category is additive. -/
theorem toTLCat_map_add {n m : ℕ} (f g : LTL.obj n ⟶ LTL.obj m) :
    toTLCat.map (f + g) = toTLCat.map f + toTLCat.map g :=
  rfl

/-- The passage to the Temperley–Lieb category is linear over the Laurent polynomials. -/
theorem toTLCat_map_smul {n m : ℕ} (r : ℤ[T;T⁻¹]) (f : LTL.obj n ⟶ LTL.obj m) :
    toTLCat.map (r • f) = r • toTLCat.map f :=
  rfl

/-- The endomorphism algebra of `n` is the Temperley–Lieb algebra on `2 n` strands over
`ℤ[q, q⁻¹]` with loop value `q + q⁻¹`, diagram by diagram. -/
theorem exists_algEquiv_TL (n : ℕ) :
    ∃ e : End (LTL.obj n) ≃ₐ[ℤ[T;T⁻¹]]
        TL ℤ[T;T⁻¹] (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) (2 * n),
      ∀ a : Diagram (2 * n) (2 * n), e (LTL.basis n n a) = TL.basis _ _ (2 * n) a :=
  ⟨AlgEquiv.refl, fun _ => rfl⟩

end TemperleyLiebB.LTLSanity

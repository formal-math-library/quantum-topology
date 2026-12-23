/-
Tests for the Frobenius–Perron dimension of a finite tensor category.
-/
import Canon.TensorCat.FiniteFPdim
import Canon.TensorCat.FiniteTensorCategory
import Canon.Lemmas.FusionMat.FibonacciComplex
import Canon.Lemmas.Grothendieck.FusionRuleValues
import Canon.Lemmas.TensorCat.CoverFPdim
import Canon.Lemmas.TensorCat.FDRepDim
import Canon.Lemmas.TensorCat.FiniteLength

/-!
# Tests for `TensorCat.finiteFPdim`

* Projective covers: any projective cover of an object computes `coverFPdim`
  (`coverFPdim_eq`), which is the same for isomorphic objects (`coverFPdim_eq_of_iso`) and is
  the Frobenius–Perron dimension of the object itself when it is projective
  (`coverFPdim_of_projective`).
* The formula of the source: for any system of representatives `X_i` of the simple objects
  and any projective covers `P_i` of them, `FPdim(C) = ∑ FPdim(X_i) FPdim(P_i)`
  (`finiteFPdim_eq_sum`), the value on the regular object of the linear extension of `FPdim`
  (`linearCombination_regular_eq`); in a finite tensor category the covers exist
  (`exists_cover_and_finiteFPdim_eq_sum`).
* Semisimple categories: in a multifusion category the number is `∑ FPdim(X)²` over the
  classes of simple objects (`finiteFPdim_of_isMultifusion`), the Frobenius–Perron dimension
  of a fusion category (`finiteFPdim_eq_FPdimCat`).
* Values: the order of the group for the representations of a finite group, both when the
  order is invertible (`finiteFPdim_fdRep`) and for the group of order two in characteristic
  two (`finiteFPdim_fdRep_cyclicTwo`), where the trivial representation is not projective
  (`not_projective_unit_fdRep_cyclicTwo`), its projective cover is the regular
  representation (`coverFPdim_unit_fdRep_cyclicTwo`) and `∑ FPdim(X)²` over the simple
  objects is `1` (`finsum_sq_fdRep_cyclicTwo`); `(5 + √5) / 2` for a Fibonacci
  category (`finiteFPdim_fibonacci`).
-/

namespace TensorCat

namespace FiniteFPdimSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The choice in `coverFPdim` is harmless: in a linear category with finite-dimensional
morphism spaces, `coverFPdim X` is the Frobenius–Perron dimension of every projective cover
of `X`. -/
theorem coverFPdim_eq (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) {X P : C} (p : P ⟶ X)
    [Projective P] [Epi p] (hp : ∀ (Q : C) (q : Q ⟶ P), Epi (q ≫ p) → Epi q) :
    coverFPdim X = FPdim P :=
  dite_FPdim_choose_eq k hfin (Iso.refl X) p hp

/-- Isomorphic objects have the same `coverFPdim`. -/
theorem coverFPdim_eq_of_iso (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) {X Y : C}
    (e : X ≅ Y) : coverFPdim X = coverFPdim Y := by
  classical
  by_cases h : ∃ (P : C) (p : P ⟶ Y), Projective P ∧ Epi p ∧
      ∀ (Q : C) (q : Q ⟶ P), Epi (q ≫ p) → Epi q
  · obtain ⟨P, p, hP, hp, hess⟩ := h
    rw [coverFPdim_eq k hfin p hess]
    exact dite_FPdim_choose_eq k hfin e p hess
  · have h' : ¬ ∃ (P : C) (p : P ⟶ X), Projective P ∧ Epi p ∧
        ∀ (Q : C) (q : Q ⟶ P), Epi (q ≫ p) → Epi q := by
      rintro ⟨P, p, hP, hp, hess⟩
      refine h ⟨P, p ≫ e.hom, hP, inferInstance, fun Q q hq => hess Q q ?_⟩
      have h1 : q ≫ p = (q ≫ p ≫ e.hom) ≫ e.inv := by simp
      rw [h1]
      infer_instance
    rw [coverFPdim, coverFPdim, dif_neg h, dif_neg h']

/-- A projective object is its own projective cover. -/
theorem coverFPdim_of_projective (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) (X : C)
    [Projective X] : coverFPdim X = FPdim X :=
  coverFPdim_eq k hfin (𝟙 X) (essential_id X)

/-- The formula of the source. For simple objects `X_i`, one from each isomorphism class, and
projective covers `P_i` of them, `FPdim(C) = ∑ FPdim(X_i) FPdim(P_i)`: the number does not
depend on the representatives or on the covers. -/
theorem finiteFPdim_eq_sum (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) {ι : Type*} [Fintype ι]
    (X P : ι → C) [∀ i, Simple (X i)] (hinj : ∀ i j, Nonempty (X i ≅ X j) → i = j)
    (hsurj : ∀ Y : C, Simple Y → ∃ i, Nonempty (Y ≅ X i)) (p : ∀ i, P i ⟶ X i)
    [∀ i, Projective (P i)] [∀ i, Epi (p i)]
    (hp : ∀ i (Q : C) (q : Q ⟶ P i), Epi (q ≫ p i) → Epi q) :
    finiteFPdim C = ∑ i, FPdim (X i) * FPdim (P i) := by
  rw [finiteFPdim, SimpleClass.finsum_out_eq_sum_of_complete X hinj hsurj
    (fun Y => FPdim Y * coverFPdim Y) fun Y Z _ _ ⟨e⟩ => by
      rw [FrobeniusPerron.FPdim_eq_of_iso e, coverFPdim_eq_of_iso k hfin e]]
  exact Finset.sum_congr rfl fun i _ => by rw [coverFPdim_eq k hfin (p i) (hp i)]

/-- `FPdim(C)` is the value of the linear extension of `FPdim` to formal real combinations of
objects on the regular object `∑ FPdim(X_i) P_i`. -/
theorem linearCombination_regular_eq (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) {ι : Type*}
    [Fintype ι] (X P : ι → C) [∀ i, Simple (X i)] (hinj : ∀ i j, Nonempty (X i ≅ X j) → i = j)
    (hsurj : ∀ Y : C, Simple Y → ∃ i, Nonempty (Y ≅ X i)) (p : ∀ i, P i ⟶ X i)
    [∀ i, Projective (P i)] [∀ i, Epi (p i)]
    (hp : ∀ i (Q : C) (q : Q ⟶ P i), Epi (q ≫ p i) → Epi q) :
    Finsupp.linearCombination ℝ (fun Y : C => FPdim Y)
      (∑ i, Finsupp.single (P i) (FPdim (X i))) = finiteFPdim C := by
  rw [finiteFPdim_eq_sum k hfin X P hinj hsurj p hp, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finsupp.linearCombination_single, smul_eq_mul]

/-- In a finite tensor category no default value is reached: the simple objects of a system
of representatives have projective covers, and `FPdim(C)` is the sum of the source. -/
theorem exists_cover_and_finiteFPdim_eq_sum (h : IsFiniteTensorCategory k C) {ι : Type*}
    [Fintype ι] (X : ι → C) [∀ i, Simple (X i)] (hinj : ∀ i j, Nonempty (X i ≅ X j) → i = j)
    (hsurj : ∀ Y : C, Simple Y → ∃ i, Nonempty (Y ≅ X i)) :
    ∃ (P : ι → C) (p : ∀ i, P i ⟶ X i),
      (∀ i, Projective (P i) ∧ Epi (p i) ∧ ∀ (Q : C) (q : Q ⟶ P i), Epi (q ≫ p i) → Epi q) ∧
        finiteFPdim C = ∑ i, FPdim (X i) * FPdim (P i) := by
  have := h.2
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom (k := k)
  choose P p hP hp hess using fun i => IsFiniteAbelian.exists_projectiveCover k (X i)
  exact ⟨P, p, fun i => ⟨hP i, hp i, hess i⟩, finiteFPdim_eq_sum k hfin X P hinj hsurj p hess⟩

omit [Preadditive C] [Linear k C] in
/-- `FPdim(C)` is not negative. -/
theorem finiteFPdim_nonneg [HasZeroMorphisms C] : 0 ≤ finiteFPdim C :=
  finsum_nonneg fun a => mul_nonneg (FrobeniusPerron.FPdim_nonneg _) (by
    rw [coverFPdim]
    split_ifs
    · exact FrobeniusPerron.FPdim_nonneg _
    · exact le_rfl)

end General

section Semisimple

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- In a multifusion category every simple object is its own projective cover, and `FPdim(C)`
is `∑ FPdim(X)²`, with one term for each class of simple objects `X`. -/
theorem finiteFPdim_of_isMultifusion [IsMultifusion k C] :
    finiteFPdim C = ∑ᶠ a : SimpleClass C, FPdim a.out ^ 2 :=
  finsum_congr fun a => by
    rw [sq, coverFPdim, dite_FPdim_choose_eq_of_isMultifusion k a.out]

/-- For a fusion category `FPdim(C)` is the Frobenius–Perron dimension of the fusion
category, that of its Grothendieck ring. -/
theorem finiteFPdim_eq_FPdimCat [IsAlgClosed k] [IsFusion k C] :
    finiteFPdim C = FPdimCat k C :=
  finiteFPdim_of_isMultifusion k

end Semisimple

section Rep

/-- The representations of a finite group whose order is invertible in the algebraically
closed field `k` have for Frobenius–Perron dimension the order of the group, the dimension of
the group algebra. -/
theorem finiteFPdim_fdRep {k : Type u} [Field k] [IsAlgClosed k] {G : Type u} [Group G]
    [Finite G] [NeZero (Nat.card G : k)] : finiteFPdim (FDRep k G) = Nat.card G := by
  have hF : IsFusion k (FDRep k G) := fdRep_isFusion k G
  have hfin : Finite (SimpleClass (FDRep k G)) := SimpleClass.finite_of_isFiniteAbelian k _
  have := Fintype.ofFinite (SimpleClass (FDRep k G))
  rw [finiteFPdim_of_isMultifusion k, finsum_eq_sum_of_fintype, ← fdRep_sum_sq_finrank k G,
    Nat.cast_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [FrobeniusPerron.FPdim_fdRep, Nat.cast_pow]

variable (k : Type u) [Field k] [CharP k 2]

/-- In characteristic two the trivial representation of the group of order two is not
projective, so it is not its own projective cover. -/
theorem not_projective_unit_fdRep_cyclicTwo :
    ¬ Projective (𝟙_ (FDRep k (Multiplicative (ZMod 2)))) := fun h => by
  have := swapAugmentation_epi k
  exact swapAugmentation_not_section k (Projective.factorThru (𝟙 _) (swapAugmentation k))
    (Projective.factorThru_comp _ _)

/-- In characteristic two the projective cover of a simple representation of the group of
order two is the regular representation, of Frobenius–Perron dimension `2`. -/
theorem coverFPdim_fdRep_cyclicTwo (X : FDRep k (Multiplicative (ZMod 2))) [Simple X] :
    coverFPdim X = 2 :=
  fdRep_cyclicTwo_dite_FPdim_choose_eq k X

/-- In characteristic two the projective cover of the trivial representation of the group of
order two has Frobenius–Perron dimension `2`, and the trivial representation has `1`. -/
theorem coverFPdim_unit_fdRep_cyclicTwo :
    coverFPdim (𝟙_ (FDRep k (Multiplicative (ZMod 2)))) = 2 ∧
      FPdim (𝟙_ (FDRep k (Multiplicative (ZMod 2)))) = 1 := by
  have := fdRep_simple_unit k (Multiplicative (ZMod 2))
  exact ⟨coverFPdim_fdRep_cyclicTwo k _, fdRep_cyclicTwo_FPdim_unit k⟩

/-- The representations of the group of order two in characteristic two, a finite tensor
category that is not semisimple, have Frobenius–Perron dimension `2`, the order of the
group. -/
theorem finiteFPdim_fdRep_cyclicTwo :
    finiteFPdim (FDRep k (Multiplicative (ZMod 2))) = 2 := by
  have := fdRep_simple_unit k (Multiplicative (ZMod 2))
  rw [finiteFPdim, fdRep_cyclicTwo_finsum_simpleClass k (fun X => FPdim X * coverFPdim X)
    fun X hX => by
      obtain ⟨e⟩ := fdRep_cyclicTwo_simple_iso_unit X
      rw [coverFPdim_fdRep_cyclicTwo k X, coverFPdim_fdRep_cyclicTwo k _,
        FrobeniusPerron.FPdim_eq_of_iso e]]
  rw [(coverFPdim_unit_fdRep_cyclicTwo k).1, (coverFPdim_unit_fdRep_cyclicTwo k).2]
  norm_num

/-- In characteristic two, adding `FPdim(X)²` over the classes of simple representations `X`
of the group of order two gives `1`: the formula for fusion categories does not give the
Frobenius–Perron dimension of this category. -/
theorem finsum_sq_fdRep_cyclicTwo :
    ∑ᶠ a : SimpleClass (FDRep k (Multiplicative (ZMod 2))), FPdim a.out ^ 2 = 1 := by
  rw [fdRep_cyclicTwo_finsum_simpleClass k (fun X => FPdim X ^ 2) fun X hX => by
      obtain ⟨e⟩ := fdRep_cyclicTwo_simple_iso_unit X
      rw [FrobeniusPerron.FPdim_eq_of_iso e]]
  rw [(coverFPdim_unit_fdRep_cyclicTwo k).2]
  norm_num

end Rep

section Fibonacci

open FSymbol.Fibonacci

attribute [local instance] Fib.isFusion in
/-- A Fibonacci category has Frobenius–Perron dimension `(5 + √5) / 2`. -/
theorem finiteFPdim_fibonacci {k : Type} [Field k] (d : Datum k) :
    finiteFPdim (Fib d) = (5 + √5) / 2 := by
  rw [finiteFPdim_of_isMultifusion k]
  refine (GrothendieckRing.finsum_simpleClass_fib_sq d).trans ?_
  rw [Real.goldenRatio]
  ring

end Fibonacci

end FiniteFPdimSanity

end TensorCat

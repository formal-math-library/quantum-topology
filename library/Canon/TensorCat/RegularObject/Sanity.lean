/-
Tests for the regular object of a finite tensor category.
-/
import Canon.TensorCat.RegularObject
import Canon.TensorCat.FiniteFPdim.Sanity
import Canon.Lemmas.TensorCat.ProjectiveCoverClass

/-!
# Tests for `TensorCat.regularObject`

* Classes: two indecomposable projective objects have the same class exactly when they are
  isomorphic (`mk_eq_mk_iff`), and every class is one of these (`exists_mk_eq`).
* Projective covers: any indecomposable projective cover of an object computes `coverClass`
  (`coverClass_eq`), which is the same for isomorphic objects (`coverClass_eq_of_iso`) and is
  `0` for a zero object (`coverClass_of_isZero`).
* The formula of the source: for any system of representatives `X_i` of the simple objects
  and any projective covers `P_i` of them, `R_C = ∑ FPdim(X_i) [P_i]`
  (`regularObject_eq_sum`); in a finite tensor category the covers exist and are
  indecomposable (`exists_cover_and_regularObject_eq_sum`), and the linear extension of
  `FPdim` takes `R_C` to the Frobenius–Perron dimension of the category
  (`lift_regularObject_eq_finiteFPdim`).
* Semisimple categories: in a multifusion category `R_C = ∑ FPdim(X) [X]` over the classes of
  simple objects (`regularObject_of_isMultifusion`); for the representations of a finite
  group whose order is invertible the coefficients are the dimensions, those of the regular
  representation (`regularObject_fdRep`).
* Values: for the group of order two in characteristic two, `R_C` is the class of the regular
  representation (`regularObject_fdRep_cyclicTwo`), the cover of the trivial representation
  (`coverClass_unit_fdRep_cyclicTwo`), with coefficient `1` and not the dimension `2` of this
  cover (`regularObject_fdRep_cyclicTwo_ne_two`); in a Fibonacci category `R_C = [𝟙] + φ [τ]`
  (`regularObject_fibonacci`), which is no integral combination of classes
  (`regularObject_fibonacci_ne_tmul_one`).
-/

namespace TensorCat

namespace RegularObjectSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module TensorProduct

universe w v u

section Classes

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]

/-- Two indecomposable projective objects have the same class exactly when they are
isomorphic. -/
theorem mk_eq_mk_iff {P P' : C} (h : Projective P ∧ Indecomposable P)
    (h' : Projective P' ∧ Indecomposable P') :
    IndecProjectiveClass.mk P h = IndecProjectiveClass.mk P' h' ↔ Nonempty (P ≅ P') :=
  ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩

/-- Every class is the class of an indecomposable projective object. -/
theorem exists_mk_eq (c : IndecProjectiveClass C) :
    ∃ (P : C) (h : Projective P ∧ Indecomposable P), IndecProjectiveClass.mk P h = c :=
  Quotient.inductionOn c fun P => ⟨P.1, P.2, rfl⟩

end Classes

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasBinaryBiproducts C]

/-- The choice in `coverClass` is harmless: in a linear category with finite-dimensional
morphism spaces, `coverClass X` is the class of every indecomposable projective cover of
`X`. -/
theorem coverClass_eq (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) {X P : C} (p : P ⟶ X)
    (hP : Projective P ∧ Indecomposable P) [Epi p]
    (hp : ∀ (Q : C) (q : Q ⟶ P), Epi (q ≫ p) → Epi q) :
    coverClass X = Finsupp.single (IndecProjectiveClass.mk P hP) 1 :=
  dite_choose_eq_of_projectiveCover k IndecProjectiveClass.mk
    (fun _ _ _ _ e => Quotient.sound e) (fun c => Finsupp.single c (1 : ℤ)) hfin (Iso.refl X)
    p hP hp

/-- Isomorphic objects have the same `coverClass`. -/
theorem coverClass_eq_of_iso (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) {X Y : C}
    (e : X ≅ Y) : coverClass X = coverClass Y := by
  classical
  by_cases h : ∃ (P : C) (p : P ⟶ Y), (Projective P ∧ Indecomposable P) ∧ Epi p ∧
      ∀ (Q : C) (q : Q ⟶ P), Epi (q ≫ p) → Epi q
  · obtain ⟨P, p, hP, hp, hess⟩ := h
    rw [coverClass_eq k hfin p hP hess]
    exact dite_choose_eq_of_projectiveCover k IndecProjectiveClass.mk
      (fun _ _ _ _ e => Quotient.sound e) (fun c => Finsupp.single c (1 : ℤ)) hfin e p hP hess
  · have h' : ¬ ∃ (P : C) (p : P ⟶ X), (Projective P ∧ Indecomposable P) ∧ Epi p ∧
        ∀ (Q : C) (q : Q ⟶ P), Epi (q ≫ p) → Epi q := by
      rintro ⟨P, p, hP, hp, hess⟩
      refine h ⟨P, p ≫ e.hom, hP, inferInstance, fun Q q hq => hess Q q ?_⟩
      have h1 : q ≫ p = (q ≫ p ≫ e.hom) ≫ e.inv := by simp
      rw [h1]
      infer_instance
    rw [coverClass, coverClass, dif_neg h, dif_neg h']

omit [Linear k C] in
/-- A zero object has no indecomposable projective cover: its `coverClass` is `0`. -/
theorem coverClass_of_isZero {X : C} (hX : IsZero X) : coverClass X = 0 :=
  dite_choose_eq_zero_of_isZero IndecProjectiveClass.mk (fun c => Finsupp.single c (1 : ℤ)) hX

variable [MonoidalCategory C]

/-- The formula of the source. For simple objects `X_i`, one from each isomorphism class, and
indecomposable projective covers `P_i` of them, `R_C = ∑ FPdim(X_i) [P_i]`: the regular
object does not depend on the representatives or on the covers. -/
theorem regularObject_eq_sum (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) {ι : Type*}
    [Fintype ι] (X P : ι → C) [∀ i, Simple (X i)] (hinj : ∀ i j, Nonempty (X i ≅ X j) → i = j)
    (hsurj : ∀ Y : C, Simple Y → ∃ i, Nonempty (Y ≅ X i)) (p : ∀ i, P i ⟶ X i)
    (hP : ∀ i, Projective (P i) ∧ Indecomposable (P i)) [∀ i, Epi (p i)]
    (hp : ∀ i (Q : C) (q : Q ⟶ P i), Epi (q ≫ p i) → Epi q) :
    regularObject C = ∑ i, Finsupp.single (IndecProjectiveClass.mk (P i) (hP i)) 1 ⊗ₜ[ℤ]
      ((FPdim (X i) : ℝ) : ℂ) := by
  rw [regularObject, SimpleClass.finsum_out_eq_sum_of_complete X hinj hsurj
    (fun Y => coverClass Y ⊗ₜ[ℤ] ((FPdim Y : ℝ) : ℂ)) fun Y Z _ _ ⟨e⟩ => by
      rw [FrobeniusPerron.FPdim_eq_of_iso e, coverClass_eq_of_iso k hfin e]]
  exact Finset.sum_congr rfl fun i _ => by rw [coverClass_eq k hfin (p i) (hP i) (hp i)]

/-- In a finite tensor category no default value is reached: the simple objects of a system
of representatives have projective covers, these are indecomposable, and `R_C` is the sum of
the source. -/
theorem exists_cover_and_regularObject_eq_sum (h : IsFiniteTensorCategory k C) {ι : Type*}
    [Fintype ι] (X : ι → C) [∀ i, Simple (X i)] (hinj : ∀ i j, Nonempty (X i ≅ X j) → i = j)
    (hsurj : ∀ Y : C, Simple Y → ∃ i, Nonempty (Y ≅ X i)) :
    ∃ (P : ι → C) (p : ∀ i, P i ⟶ X i) (hP : ∀ i, Projective (P i) ∧ Indecomposable (P i)),
      (∀ i, Epi (p i) ∧ ∀ (Q : C) (q : Q ⟶ P i), Epi (q ≫ p i) → Epi q) ∧
        regularObject C = ∑ i, Finsupp.single (IndecProjectiveClass.mk (P i) (hP i)) 1 ⊗ₜ[ℤ]
          ((FPdim (X i) : ℝ) : ℂ) := by
  have := h.2
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom (k := k)
  choose P p hP hp hess using fun i => IsFiniteAbelian.exists_projectiveCover k (X i)
  have hI : ∀ i, Indecomposable (P i) := fun i => by
    obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    subst ha
    exact indecomposable_of_essential_epi_simple (p i) (hess i)
  exact ⟨P, p, fun i => ⟨hP i, hI i⟩, fun i => ⟨hp i, hess i⟩,
    regularObject_eq_sum k hfin X P hinj hsurj p (fun i => ⟨hP i, hI i⟩) hess⟩

/-- `FPdim(R_C) = FPdim(C)`: the linear extension of the Frobenius–Perron dimension to the
virtual projective objects, which takes `[P] ⊗ z` to `FPdim(P) z`, takes the regular object
of a finite tensor category to the Frobenius–Perron dimension of the category. -/
theorem lift_regularObject_eq_finiteFPdim (h : IsFiniteTensorCategory k C) :
    TensorProduct.lift ((LinearMap.mul ℤ ℂ).comp (Finsupp.linearCombination ℤ
      fun c : IndecProjectiveClass C => ((FPdim (Quotient.out c).1 : ℝ) : ℂ)))
      (regularObject C) = ((finiteFPdim C : ℝ) : ℂ) := by
  have := h.2
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom (k := k)
  have hF : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  obtain ⟨P, p, hP, hp, hR⟩ := exists_cover_and_regularObject_eq_sum k h
    (fun a : SimpleClass C => a.out) (fun _ _ e => SimpleClass.eq_of_nonempty_out_iso e)
    SimpleClass.exists_nonempty_iso_out
  have := fun i => (hP i).1
  have := fun i => (hp i).1
  rw [hR, FiniteFPdimSanity.finiteFPdim_eq_sum k hfin (fun a : SimpleClass C => a.out) P
    (fun _ _ e => SimpleClass.eq_of_nonempty_out_iso e) SimpleClass.exists_nonempty_iso_out p
    fun i => (hp i).2, map_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lift_mul_linearCombination_single_tmul]
  obtain ⟨e⟩ : Nonempty ((Quotient.out (IndecProjectiveClass.mk (P i) (hP i))).1 ≅ P i) :=
    Quotient.exact (Quotient.out_eq (IndecProjectiveClass.mk (P i) (hP i)))
  rw [FrobeniusPerron.FPdim_eq_of_iso e]
  push_cast
  ring

end General

section Semisimple

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [HasBinaryBiproducts C]

/-- In a multifusion category every simple object is an indecomposable projective object and
its own projective cover, and `R_C = ∑ FPdim(X) [X]`, with one term for each class of simple
objects `X`. -/
theorem regularObject_of_isMultifusion [IsMultifusion k C] :
    ∃ h : ∀ a : SimpleClass C, Projective a.out ∧ Indecomposable a.out,
      regularObject C = ∑ᶠ a : SimpleClass C,
        Finsupp.single (IndecProjectiveClass.mk a.out (h a)) 1 ⊗ₜ[ℤ] ((FPdim a.out : ℝ) : ℂ) := by
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom (k := k)
  refine ⟨fun a => projective_and_indecomposable_of_isMultifusion k a.out, ?_⟩
  exact finsum_congr fun a => by
    rw [coverClass_eq k hfin (𝟙 a.out) (projective_and_indecomposable_of_isMultifusion k a.out)
      (essential_id a.out)]

end Semisimple

section Rep

/-- For the representations of a finite group whose order is invertible in the algebraically
closed field `k`, the coefficient in `R_C` of the class of a simple representation is its
dimension, its multiplicity in the regular representation. -/
theorem regularObject_fdRep {k : Type u} [Field k] [IsAlgClosed k] {G : Type u} [Group G]
    [Finite G] [NeZero (Nat.card G : k)] :
    ∃ h : ∀ a : SimpleClass (FDRep k G), Projective a.out ∧ Indecomposable a.out,
      regularObject (FDRep k G) = ∑ᶠ a : SimpleClass (FDRep k G),
        Finsupp.single (IndecProjectiveClass.mk a.out (h a)) 1 ⊗ₜ[ℤ] (finrank k a.out : ℂ) := by
  have hF : IsFusion k (FDRep k G) := fdRep_isFusion k G
  obtain ⟨h, hR⟩ := regularObject_of_isMultifusion k (C := FDRep k G)
  refine ⟨h, hR.trans (finsum_congr fun a => ?_)⟩
  rw [FrobeniusPerron.FPdim_fdRep]
  norm_cast

variable (k : Type u) [Field k] [CharP k 2]

/-- In characteristic two the projective cover of the trivial representation of the group of
order two is the regular representation. -/
theorem coverClass_unit_fdRep_cyclicTwo :
    coverClass (𝟙_ (FDRep k (Multiplicative (ZMod 2)))) = Finsupp.single
      (IndecProjectiveClass.mk (swapPlane k) ⟨swapPlane_projective, swapPlane_indecomposable k⟩)
      1 :=
  have := swapAugmentation_epi k
  coverClass_eq k (fun _ _ => inferInstance) (swapAugmentation k) _
    (swapAugmentation_essential k)

/-- The regular object of the representations of the group of order two in characteristic
two, a finite tensor category that is not semisimple, is the class of the regular
representation, with coefficient `1`: the dimension of the trivial representation, not that
of its cover. -/
theorem regularObject_fdRep_cyclicTwo :
    regularObject (FDRep k (Multiplicative (ZMod 2))) = Finsupp.single
      (IndecProjectiveClass.mk (swapPlane k) ⟨swapPlane_projective, swapPlane_indecomposable k⟩)
      1 ⊗ₜ[ℤ] 1 := by
  have hfin : ∀ X Y : FDRep k (Multiplicative (ZMod 2)), Module.Finite k (X ⟶ Y) :=
    fun _ _ => inferInstance
  rw [regularObject, fdRep_cyclicTwo_finsum_simpleClass k
    (fun X => coverClass X ⊗ₜ[ℤ] ((FPdim X : ℝ) : ℂ)) fun X hX => by
      obtain ⟨e⟩ := fdRep_cyclicTwo_simple_iso_unit X
      rw [coverClass_eq_of_iso k hfin e, FrobeniusPerron.FPdim_eq_of_iso e]]
  rw [coverClass_unit_fdRep_cyclicTwo, fdRep_cyclicTwo_FPdim_unit, Complex.ofReal_one]

/-- In characteristic two the coefficient of the class of the regular representation of the
group of order two in `R_C` is not `2`, the Frobenius–Perron dimension of this projective
cover: the coefficients are the dimensions of the simple objects, not those of their
covers. -/
theorem regularObject_fdRep_cyclicTwo_ne_two :
    regularObject (FDRep k (Multiplicative (ZMod 2))) ≠ Finsupp.single
      (IndecProjectiveClass.mk (swapPlane k) ⟨swapPlane_projective, swapPlane_indecomposable k⟩)
      1 ⊗ₜ[ℤ] 2 := fun h => by
  have h1 := congrArg (TensorProduct.lift ((LinearMap.mul ℤ ℂ).comp (Finsupp.linearCombination ℤ
    fun _ : IndecProjectiveClass (FDRep k (Multiplicative (ZMod 2))) => (1 : ℂ))))
    ((regularObject_fdRep_cyclicTwo k).symm.trans h)
  rw [lift_mul_linearCombination_single_tmul, lift_mul_linearCombination_single_tmul] at h1
  norm_num at h1

end Rep

section Fibonacci

open FSymbol.Fibonacci

attribute [local instance] Fib.isFusion hasBinaryBiproducts_of_finite_biproducts in
/-- In a Fibonacci category `R_C = [𝟙] + φ [τ]`, for the golden ratio `φ`. -/
theorem regularObject_fibonacci {k : Type} [Field k] (d : Datum k) :
    ∃ h : ∀ s : Fin 2, Projective (Fib.obj d s) ∧ Indecomposable (Fib.obj d s),
      regularObject (Fib d) =
        Finsupp.single (IndecProjectiveClass.mk (Fib.obj d 0) (h 0)) 1 ⊗ₜ[ℤ] 1 +
          Finsupp.single (IndecProjectiveClass.mk (Fib.obj d 1) (h 1)) 1 ⊗ₜ[ℤ]
            (Real.goldenRatio : ℂ) := by
  have hfin : ∀ X Y : Fib d, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom (k := k)
  have hs : ∀ s, Simple ((Fib.realization d).X s) :=
    (Fib.realization d).simple (Fib.realization_generates d)
  have h : ∀ s : Fin 2, Projective (Fib.obj d s) ∧ Indecomposable (Fib.obj d s) := fun s =>
    have := hs s
    projective_and_indecomposable_of_isMultifusion k ((Fib.realization d).X s)
  refine ⟨h, ?_⟩
  rw [regularObject, GrothendieckRing.finsum_simpleClass_eq_sum_X (Fib.realization d)
    (Fib.realization_generates d) (fun X => coverClass X ⊗ₜ[ℤ] ((FPdim X : ℝ) : ℂ))
    fun X Y _ _ ⟨e⟩ => by
      rw [coverClass_eq_of_iso k hfin e, FrobeniusPerron.FPdim_eq_of_iso e],
    Fin.sum_univ_two]
  simp only [Fib.realization_X]
  rw [coverClass_eq k hfin (𝟙 (Fib.obj d 0)) (h 0) (essential_id _),
    coverClass_eq k hfin (𝟙 (Fib.obj d 1)) (h 1) (essential_id _)]
  have h0 : FPdim (Fib.obj d 0) = 1 := GrothendieckRing.perronEigenvalue_mk_fib_zero d
  have h1 : FPdim (Fib.obj d 1) = Real.goldenRatio :=
    GrothendieckRing.perronEigenvalue_mk_fib_one d
  rw [h0, h1, Complex.ofReal_one]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts in
/-- The regular object of a Fibonacci category is not an integral combination of classes of
projective objects: the coefficients of a regular object are real numbers, here `1` and the
golden ratio, which is irrational. -/
theorem regularObject_fibonacci_ne_tmul_one {k : Type} [Field k] (d : Datum k)
    (x : IndecProjectiveClass (Fib d) →₀ ℤ) : regularObject (Fib d) ≠ x ⊗ₜ[ℤ] 1 := fun hx => by
  obtain ⟨h, hR⟩ := regularObject_fibonacci d
  have h1 := congrArg (TensorProduct.lift ((LinearMap.mul ℤ ℂ).comp
    (Finsupp.linearCombination ℤ fun _ : IndecProjectiveClass (Fib d) => (1 : ℂ))))
    (hR.symm.trans hx)
  rw [map_add, lift_mul_linearCombination_single_tmul, lift_mul_linearCombination_single_tmul,
    lift_mul_linearCombination_one_tmul_one] at h1
  have h2 : ((1 + Real.goldenRatio : ℝ) : ℂ) = (((x.sum fun _ n => n : ℤ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_intCast, ← h1]
    push_cast
    ring
  have h3 : Real.goldenRatio = (((x.sum fun _ n => n) - 1 : ℤ) : ℝ) := by
    rw [Int.cast_sub, Int.cast_one, ← Complex.ofReal_injective h2]
    ring
  exact Real.goldenRatio_irrational.ne_int _ h3

end Fibonacci

end RegularObjectSanity

end TensorCat

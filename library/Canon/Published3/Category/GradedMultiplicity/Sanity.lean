import Canon.Lemmas.KTheory.GradedVectorSpace
import Canon.Lemmas.KTheory.Shift
import Canon.Published3.Category.GradedMultiplicity

/-!
# Graded multiplicities: tests

* A shift of one of the objects has the multiplicity `T ^ a` at this object, and `0` at the others.
* The class of an object in the split Grothendieck group is the combination of the classes of the
  given objects with the multiplicities as coefficients.
* For graded vector spaces and the space of dimension one in degree `0` the multiplicity is the
  graded dimension.
-/

namespace Published3.IsGradedMultiplicity

universe u v w

open CategoryTheory Limits KTheory GradedModule GradedModuleCatB

section General

variable {C : Type u} [Category.{v} C] {ι : Type w}

/-- A shift of one of the objects contains this object once. -/
theorem of_shift [HasZeroMorphisms C] [HasFiniteBiproducts C] [HasShift C ℤ] [DecidableEq ι]
    (P : ι → C) (i : ι) (a : ℤ) :
    IsGradedMultiplicity P ((P i)⟦a⟧) (Pi.single i (LaurentPolynomial.T a)) := by
  refine ⟨1, fun _ => (i, a), ⟨(biproductUniqueIso fun _ : Fin 1 => (P i)⟦a⟧).symm⟩, fun k b => ?_⟩
  by_cases hk : k = i
  · subst hk
    rw [Pi.single_eq_same, LaurentPolynomial.T_apply]
    by_cases hb : a = b
    · subst hb
      simp
    · simp [hb]
  · have h : IsEmpty {j : Fin 1 // (i, a) = (k, b)} :=
      ⟨fun j => hk (congrArg Prod.fst j.2).symm⟩
    rw [Pi.single_eq_of_ne hk, Nat.card_of_isEmpty]
    simp

variable [Preadditive C] [HasFiniteBiproducts C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- The multiplicities are the coefficients of the class of the object in the split Grothendieck
group. -/
theorem class_eq [Fintype ι] {P : ι → C} {X : C} {m : ι → LaurentPolynomial ℤ}
    (h : IsGradedMultiplicity P X m) : SplitK0.of X = ∑ i, m i • SplitK0.of (P i) := by
  classical
  obtain ⟨n, s, ⟨e⟩, hm⟩ := h
  have hm' : ∀ i, m i = ∑ j, if (s j).1 = i then LaurentPolynomial.T (s j).2 else 0 := by
    intro i
    refine LaurentPolynomial.ext fun a => ?_
    rw [hm, Nat.card_eq_fintype_card, Fintype.card_subtype, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : (s j).1 = i <;> by_cases h2 : (s j).2 = a <;> simp [Prod.ext_iff, h1, h2]
  rw [SplitK0.of_iso e, SplitK0.of_biproduct]
  simp_rw [hm', Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [ite_smul, SplitK0.T_smul_of]

end General

/-- The multiplicity of the field in degree `0` in a graded vector space is the graded dimension. -/
theorem coeff_eq_finrank {k : Type u} [Field k]
    {X : (isFGProjective (trivialGrading k)).FullSubcategory} {m : LaurentPolynomial ℤ}
    (h : IsGradedMultiplicity (fun _ : Unit =>
      (⟨concentrated (K := k) k 0, isFGProjective_concentrated k 0⟩ :
        (isFGProjective (trivialGrading k)).FullSubcategory)) X fun _ => m) (n : ℤ) :
    m.coeff n = degFinrank X.obj n := by
  obtain ⟨r, s, ⟨e⟩, hm⟩ := h
  rw [hm () n, ← SplitK0.degRank_of, SplitK0.of_iso e, SplitK0.of_biproduct, map_sum]
  simp_rw [SplitK0.degRank_of_shift, SplitK0.degRank_of]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : (s j).2 = n
  · have h2 : n - (s j).2 = 0 := by omega
    have h3 : s j = ((), n) := Prod.ext rfl h1
    rw [h2, degFinrank_concentrated_self, if_pos h3, Module.finrank_self]
  · have h2 : n - (s j).2 ≠ 0 := by omega
    rw [degFinrank_concentrated_of_ne _ h2, if_neg fun h => h1 (congrArg Prod.snd h)]

end Published3.IsGradedMultiplicity

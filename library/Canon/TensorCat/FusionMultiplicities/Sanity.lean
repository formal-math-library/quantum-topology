/-
Tests for the fusion rules of a fusion category.
-/
import Canon.TensorCat.FusionMultiplicities
import Canon.TensorCat.FusionRules.Sanity
import Canon.TensorCat.Grothendieck
import Canon.TensorCat.Simples.Sanity
import Canon.Lemmas.Grothendieck.Fusion
import Canon.Lemmas.Grothendieck.SimpleClassBasis
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.HasFusionRules
import Canon.Lemmas.TensorCat.PointedSkelHom
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.VecFusion
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for the fusion rules

* The choice of the simple objects `V_a` is harmless: `N^c_{a,b}` is the dimension of the space
  of morphisms from `Z` to `X ⊗ Y` for any simple objects `X`, `Y`, `Z` of the classes `a`, `b`,
  `c`.
* The link with `TensorCat.HasFusionRules`: a fusion category has the fusion rules `N` on a set
  of labels exactly when the labelling identifies the labels with the classes of simple objects
  and carries `N` to the family defined here.
* In a fusion category over an algebraically closed field: the tensor product of `V_a` and
  `V_b` is a direct sum of objects `V_c` in which `V_c` occurs `N^c_{a,b}` times; the
  multiplicities are the structure constants of the Grothendieck ring in the basis of the
  classes of the simple objects; the class of the unit object is a unit, the rules are
  associative and satisfy Frobenius reciprocity, and they may also be computed from the
  morphisms out of `V_a ⊗ V_b`. In a braided category they are symmetric in `a` and `b`.
* Values: vector spaces, the pointed category of a monoid (where the order of the two factors
  and the place of the third index matter) and the Fibonacci category.
-/

namespace TensorCat

namespace FusionMultiplicitiesSanity

universe w v u t

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

/-! ### The guarded notion, and the choice of the simple objects -/

section Choice

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The multiplicity `N^c_{a,b}` is the fusion multiplicity `TensorCat.fusionCoeff` of the
chosen simple objects of the three classes. -/
theorem fusionRules_eq_fusionCoeff (a b c : SimpleClass C) :
    fusionRules k C a b c = fusionCoeff k a.out b.out c.out :=
  rfl

/-- The choice of the simple objects does not matter: for simple objects `X`, `Y`, `Z`, the
multiplicity of the class of `Z` in the product of the classes of `X` and `Y` is the dimension
of the space of morphisms from `Z` to `X ⊗ Y`. -/
theorem fusionRules_mk (X Y Z : C) [Simple X] [Simple Y] [Simple Z] :
    fusionRules k C (SimpleClass.mk X) (SimpleClass.mk Y) (SimpleClass.mk Z) =
      finrank k (Z ⟶ X ⊗ Y) := by
  obtain ⟨eX⟩ := SimpleClass.nonempty_out_mk_iso X
  obtain ⟨eY⟩ := SimpleClass.nonempty_out_mk_iso Y
  obtain ⟨eZ⟩ := SimpleClass.nonempty_out_mk_iso Z
  exact TensorCat.fusionCoeff_congr k eX eY eZ

/-- The same for any objects isomorphic to the chosen ones. -/
theorem fusionRules_eq_finrank_of_iso (a b c : SimpleClass C) {X Y Z : C} (eX : a.out ≅ X)
    (eY : b.out ≅ Y) (eZ : c.out ≅ Z) : fusionRules k C a b c = finrank k (Z ⟶ X ⊗ Y) :=
  TensorCat.fusionCoeff_congr k eX eY eZ

/-- Convention. The multiplicity is `0` when the space of morphisms is not
finite-dimensional. -/
theorem fusionRules_eq_zero_of_not_finite (a b c : SimpleClass C)
    (h : ¬ Module.Finite k (c.out ⟶ a.out ⊗ b.out)) : fusionRules k C a b c = 0 :=
  Module.finrank_of_not_finite h

/-- In a braided category the fusion rules are symmetric in the two factors. -/
theorem fusionRules_comm [BraidedCategory C] (a b c : SimpleClass C) :
    fusionRules k C a b c = fusionRules k C b a c :=
  TensorCat.fusionCoeff_comm k a.out b.out c.out

end Choice

/-! ### Fusion categories with given fusion rules -/

section Labels

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] {ι : Type t} [Zero ι] {N : ι → ι → ι → ℕ}
  {L : ι → C}

/-- If the fusion category `C` has the fusion rules `N` on the labels `ι`, for the labelling
`L` of its simple objects, then the labels are identified with the classes of simple objects,
each label with the class of its object, and `N` becomes the family of the fusion rules of
`C`. -/
theorem exists_equiv_of_hasFusionRules (h : HasFusionRules k N L) :
    ∃ e : ι ≃ SimpleClass C, (∀ i, Nonempty ((e i).out ≅ L i)) ∧
      ∀ i j l, fusionRules k C (e i) (e j) (e l) = N i j l := by
  have h' : RealisesFusionRules k N L := h
  have hout : ∀ i, Nonempty ((h'.simpleClassEquiv i).out ≅ L i) := fun i =>
    @SimpleClass.nonempty_out_mk_iso C _ _ (L i) (h'.simple i)
  refine ⟨h'.simpleClassEquiv, hout, fun i j l => ?_⟩
  obtain ⟨ei⟩ := hout i
  obtain ⟨ej⟩ := hout j
  obtain ⟨el⟩ := hout l
  exact (TensorCat.fusionCoeff_congr k ei ej el).trans (h'.fusionCoeff_eq i j l)

/-- Conversely a labelling of the classes of simple objects of a fusion category, with the
label `0` on the class of the unit object, gives it the fusion rules read off from the family
defined here. -/
theorem hasFusionRules_of_equiv (e : ι ≃ SimpleClass C) (h0 : e 0 = SimpleClass.unit k C) :
    HasFusionRules k (fun i j l => fusionRules k C (e i) (e j) (e l)) (fun i => (e i).out) := by
  refine ⟨?_, fun i => SimpleClass.simple_out _, fun i j hij => ?_, fun X hX => ?_,
    fun i j l => rfl⟩
  · change Nonempty ((e 0).out ≅ 𝟙_ C)
    rw [h0]
    exact SimpleClass.nonempty_unit_out_iso k
  · exact e.injective (SimpleClass.eq_of_nonempty_out_iso hij)
  · obtain ⟨a, ha⟩ := SimpleClass.exists_nonempty_iso_out X hX
    refine ⟨e.symm a, ?_⟩
    change Nonempty (X ≅ (e (e.symm a)).out)
    rwa [e.apply_symm_apply]

end Labels

/-! ### The laws in a fusion category -/

/-- The index set of the fusion rules of a fusion category is finite. -/
theorem finite_simpleClass (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [IsFusion k C] : Finite (SimpleClass C) :=
  SimplesSanity.finite_simpleClass k

section Laws

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

open Classical in
/-- The product `V_a ⊗ V_b` is a direct sum of simple objects `V_c`, in which every class `c`
occurs exactly `N^c_{a,b}` times. -/
theorem exists_iso_biproduct (a b : SimpleClass C) :
    ∃ (n : ℕ) (c : Fin n → SimpleClass C) (s : Bicone fun j => (c j).out),
      Nonempty s.IsBilimit ∧ Nonempty (a.out ⊗ b.out ≅ s.pt) ∧
        ∀ d : SimpleClass C, fusionRules k C a b d = (Finset.univ.filter fun j => c j = d).card :=
  SimplesSanity.exists_iso_biproduct_out k a.out b.out

/-- The fusion rules are the structure constants of the Grothendieck ring in the basis of the
classes of the simple objects: `[V_a] · [V_b] = ∑ N^c_{a,b} [V_c]`. -/
theorem mk_out_mul_mk_out [Fintype (SimpleClass C)] (a b : SimpleClass C) :
    (GrothendieckRing.mk a.out * GrothendieckRing.mk b.out : GrothendieckRing C) =
      ∑ c : SimpleClass C, (fusionRules k C a b c : ℤ) • GrothendieckRing.mk c.out :=
  GrothendieckRing.mk_out_mul_mk_out k a b

/-- The classes of the simple objects do form a basis of the Grothendieck ring, in which the
coordinates of the product of two members are the fusion rules. -/
theorem exists_basis_repr_mul [Fintype (SimpleClass C)] :
    ∃ β : Basis (SimpleClass C) ℤ (GrothendieckRing C),
      (∀ a, β a = GrothendieckRing.mk a.out) ∧
        ∀ a b c, β.repr (β a * β b) c = fusionRules k C a b c := by
  classical
  obtain ⟨β, hβ⟩ := GrothendieckRing.exists_basis_simpleClass k (C := C)
  refine ⟨β, hβ, fun a b c => ?_⟩
  rw [hβ a, hβ b, mk_out_mul_mk_out k a b, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finset.sum_eq_single c]
  · rw [map_zsmul, ← hβ c, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  · intro d _ hd
    rw [map_zsmul, ← hβ d, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne hd.symm,
      smul_zero]
  · intro h
    exact absurd (Finset.mem_univ c) h

open Classical in
/-- The class of the unit object is a unit on the left. -/
theorem fusionRules_unit_left (b c : SimpleClass C) :
    fusionRules k C (SimpleClass.unit k C) b c = if b = c then 1 else 0 :=
  SimplesSanity.fusionCoeff_unit_left k b c

open Classical in
/-- The class of the unit object is a unit on the right. -/
theorem fusionRules_unit_right (b c : SimpleClass C) :
    fusionRules k C b (SimpleClass.unit k C) c = if b = c then 1 else 0 :=
  SimplesSanity.fusionCoeff_unit_right k b c

open Classical in
/-- The unit object occurs in `V_a ⊗ V_b` exactly when `b` is the dual class of `a`, and then
once. -/
theorem fusionRules_unit (a b : SimpleClass C) :
    fusionRules k C a b (SimpleClass.unit k C) = if b = SimpleClass.dual k a then 1 else 0 :=
  SimplesSanity.fusionCoeff_unit_eq_ite k a b

/-- Frobenius reciprocity: `N^b_{a*,c} = N^c_{a,b}`. -/
theorem fusionRules_frobenius (a b c : SimpleClass C) :
    fusionRules k C (SimpleClass.dual k a) c b = fusionRules k C a b c :=
  SimplesSanity.fusionCoeff_frobenius k a b c

/-- Associativity: both sides count the occurrences of `V_d` in `V_a ⊗ V_b ⊗ V_c`. -/
theorem fusionRules_assoc [Fintype (SimpleClass C)] (a b c d : SimpleClass C) :
    ∑ e : SimpleClass C, fusionRules k C a b e * fusionRules k C e c d =
      ∑ e : SimpleClass C, fusionRules k C b c e * fusionRules k C a e d :=
  SimplesSanity.fusionCoeff_assoc k a b c d

/-- In a fusion category the multiplicity is also the dimension of the space of morphisms from
`V_a ⊗ V_b` to `V_c`. -/
theorem fusionRules_eq_finrank_hom (a b c : SimpleClass C) :
    fusionRules k C a b c = finrank k (a.out ⊗ b.out ⟶ c.out) :=
  SimplesSanity.fusionCoeff_eq_finrank_hom k a.out b.out c.out

end Laws

/-! ### Values -/

section Values

/-- Finite-dimensional vector spaces: the only multiplicity is `1`. -/
theorem fusionRules_fgModuleCat (k : Type u) [Field k] (a b c : SimpleClass (FGModuleCat.{u} k)) :
    fusionRules k (FGModuleCat.{u} k) a b c = 1 := by
  obtain ⟨ea⟩ := fgModuleCat_simple_iso a.out
  obtain ⟨eb⟩ := fgModuleCat_simple_iso b.out
  obtain ⟨ec⟩ := fgModuleCat_simple_iso c.out
  rw [fusionRules_eq_finrank_of_iso k a b c ea eb ec]
  have h := SimplesSanity.fusionCoeff_fgModuleCat k (FGModuleCat.of k k) (FGModuleCat.of k k)
    (FGModuleCat.of k k)
  rw [fusionCoeff] at h
  rw [h]
  have h1 : finrank k (FGModuleCat.of k k) = 1 := finrank_self k
  rw [h1]

/-- The skeletal pointed category of a monoid `A`: the class of `c` occurs in the product of
the classes of `a` and `b` once if `c = a * b`, and not otherwise. -/
theorem fusionRules_pointedSkel (k : Type w) [Field k] {A : Type u} [Monoid A] [DecidableEq A]
    (a b c : A) :
    fusionRules k (PointedSkel k A) (SimpleClass.mk ⟨a⟩) (SimpleClass.mk ⟨b⟩)
      (SimpleClass.mk ⟨c⟩) = if c = a * b then 1 else 0 := by
  rw [fusionRules_mk]
  exact PointedSkel.finrank_hom_tensor _ _ _

/-- The order of the two factors matters: for the transpositions `s = (0 1)` and `t = (1 2)`
of three points, the class of `s * t` occurs in the product of the classes of `s` and `t`. -/
theorem fusionRules_pointedSkel_swap_mul :
    fusionRules ℚ (PointedSkel ℚ (Equiv.Perm (Fin 3))) (SimpleClass.mk ⟨Equiv.swap 0 1⟩)
      (SimpleClass.mk ⟨Equiv.swap 1 2⟩) (SimpleClass.mk ⟨Equiv.swap 0 1 * Equiv.swap 1 2⟩) = 1 := by
  rw [fusionRules_pointedSkel, if_pos rfl]

/-- It does not occur in the product taken in the other order. -/
theorem fusionRules_pointedSkel_swap_mul_rev :
    fusionRules ℚ (PointedSkel ℚ (Equiv.Perm (Fin 3))) (SimpleClass.mk ⟨Equiv.swap 1 2⟩)
      (SimpleClass.mk ⟨Equiv.swap 0 1⟩) (SimpleClass.mk ⟨Equiv.swap 0 1 * Equiv.swap 1 2⟩) = 0 := by
  rw [fusionRules_pointedSkel, if_neg (by decide)]

/-- The third index is the summand: for the rotation `r` of three points, the class of `r * r`
occurs in the square of the class of `r`. -/
theorem fusionRules_pointedSkel_rotate_sq :
    fusionRules ℚ (PointedSkel ℚ (Equiv.Perm (Fin 3))) (SimpleClass.mk ⟨finRotate 3⟩)
      (SimpleClass.mk ⟨finRotate 3⟩) (SimpleClass.mk ⟨finRotate 3 * finRotate 3⟩) = 1 := by
  rw [fusionRules_pointedSkel, if_pos rfl]

/-- The class of `r` does not occur in the product of the classes of `r` and `r * r`, which is
the class of the unit object. -/
theorem fusionRules_pointedSkel_rotate_cube :
    fusionRules ℚ (PointedSkel ℚ (Equiv.Perm (Fin 3))) (SimpleClass.mk ⟨finRotate 3⟩)
      (SimpleClass.mk ⟨finRotate 3 * finRotate 3⟩) (SimpleClass.mk ⟨finRotate 3⟩) = 0 := by
  rw [fusionRules_pointedSkel, if_neg (by decide)]

open FSymbol.Fibonacci in
/-- The Fibonacci category over the complex numbers has two classes of simple objects, that of
the unit object and that of `τ`, and its fusion rules are `τ ⊗ τ = 1 ⊕ τ`: the table
`FusionRules.fibonacci`. -/
theorem exists_equiv_fib :
    ∃ e : Fin 2 ≃ SimpleClass (Fib complexDatum),
      (∀ i, Nonempty ((e i).out ≅ Fib.obj complexDatum i)) ∧
        fusionRules ℂ (Fib complexDatum) (e 1) (e 1) (e 0) = 1 ∧
        fusionRules ℂ (Fib complexDatum) (e 1) (e 1) (e 1) = 1 ∧
        fusionRules ℂ (Fib complexDatum) (e 0) (e 1) (e 0) = 0 ∧
        fusionRules ℂ (Fib complexDatum) (e 0) (e 1) (e 1) = 1 := by
  have : IsFusion ℂ (Fib complexDatum) := Fib.isFusion complexDatum
  obtain ⟨e, he, hN⟩ := exists_equiv_of_hasFusionRules (Fib.hasFusionRules complexDatum)
  exact ⟨e, he, hN 1 1 0, hN 1 1 1, hN 0 1 0, hN 0 1 1⟩

end Values

end FusionMultiplicitiesSanity

end TensorCat

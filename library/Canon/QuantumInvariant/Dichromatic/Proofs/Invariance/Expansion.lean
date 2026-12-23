/-
The Kirby evaluation of a dotted link expanded in simple colours.
-/
import Canon.Lemmas.Dichromatic.CutTrace
import Canon.Lemmas.HandleCalculus.Dichromatic.Dimensions
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.WeightedSum

/-!
# The Kirby evaluation in simple colours

The colours `FX` are decomposed into simple objects: the evaluation of a dotted link in `Ω_D` and
`FΩ_C` is then the sum over the colourings of the components by simple objects of the coloured
invariants, a dotted component weighing `dim a` and another the coefficient of `a` in `FΩ_C`.

## Main results

* `HandleCalculus.colouredTrace_eq_sum_of_decomposition`: coloured invariants are additive.
* `HandleCalculus.kirbyEvaluation_eq_sum`: the expansion of the Kirby evaluation.
-/

noncomputable section

open CategoryTheory MonoidalCategory CategoryTheory.Limits CategoryTheory.Semisimple TensorCat
open ReshetikhinTuraev ReshetikhinTuraev.braidClosureValue
open Dichromatic (imageKirbyColour kirbyEvaluation colourEvaluation colour weight)

namespace HandleCalculus

universe w v v' u u'

section Decomposition

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [MonoidalCategory D]
  [MonoidalPreadditive D] [BraidedCategory D] [RightRigidCategory D] (θ : 𝟭 D ≅ 𝟭 D)

/-- The coloured invariant of a closed braid is additive in every colour. -/
theorem colouredTrace_eq_sum_of_decomposition {I J : Type*} (V : I → D) [HasBiproduct V]
    [Fintype J] [DecidableEq J] (S : J → D) [HasBiproduct S]
    (dec : ∀ i, Decomposition S (V i)) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (col : Component w → I) :
    colouredTrace θ V w col = ∑ f : Component w → J,
      (∏ c, Fintype.card {j : Fin (dec (col c)).n // (dec (col c)).idx j = f c}) •
        colouredTrace θ S w f := by
  rw [colouredTrace_eq_cutTrace]
  refine cutTrace_eq_sum_colouredTrace θ S w (fun c => (dec (col c)).idx) _
    (fun c j => (dec (col c)).ι j ≫ biproduct.ι V (col c))
    (fun c j => biproduct.π V (col c) ≫ (dec (col c)).π j) (fun c j => ?_) (fun c i j hij => ?_)
    fun c => ?_
  · rw [Category.assoc, biproduct.ι_π_self_assoc]
    exact (dec (col c)).ι_π j
  · rw [Category.assoc, biproduct.ι_π_self_assoc]
    exact (dec (col c)).ι_π_ne i j hij
  · have h : ∀ j, (biproduct.π V (col c) ≫ (dec (col c)).π j) ≫
        (dec (col c)).ι j ≫ biproduct.ι V (col c) =
          biproduct.π V (col c) ≫ ((dec (col c)).π j ≫ (dec (col c)).ι j) ≫
            biproduct.ι V (col c) := fun j => by simp
    simp only [h]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, (dec (col c)).total, Category.id_comp]

end Decomposition

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Fintype (SimpleClass C)]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] [IsFusion k D] [Fintype (SimpleClass D)]

open Classical in
/-- **The Kirby evaluation in simple colours.**  A dotted component carries `∑ dim a • a`, every
other one `∑ u a • a`, where `u` are the coefficients of `FΩ_C`. -/
theorem kirbyEvaluation_eq_sum (θ : 𝟭 D ≅ 𝟭 D) (F : C ⥤ D) [HasBiproduct (colour F)]
    [HasBiproduct fun a : SimpleClass D => a.out] {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (d : Set (Component w)) :
    kirbyEvaluation k θ F w d = ∑ f : Component w → SimpleClass D,
      (∏ x, dotWeights d (fun a : SimpleClass D => ribbonScalarDim k θ a.out)
          (imageKirbyColour k F) x (f x)) *
        endScalar k (colouredTrace θ (fun a : SimpleClass D => a.out) w f) := by
  let := IsLocallyFinite.hasKernels k D
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have hu : Function.Bijective (algebraMap k (End (𝟙_ D))) := IsTensor.unit_end
  have hs : ∀ (a : SimpleClass D) (f : a.out ⟶ a.out), ∃ c : k, f = c • 𝟙 a.out := fun a =>
    exists_eq_smul_id_of_surjective_algebraMap
      (IsLocallyFinite.bijective_algebraMap_end k a.out).2
  have dec : ∀ i, Decomposition (fun a : SimpleClass D => a.out) (colour F i) := fun i =>
    (nonempty_decomposition_out k (colour F i)).some
  set S : SimpleClass D → D := fun a => a.out
  set μ : SimpleClass D ⊕ SimpleClass C → SimpleClass D → k := fun i a =>
    (Module.finrank k (a.out ⟶ colour F i) : k)
  have hμ : ∀ i a, (Fintype.card {j : Fin (dec i).n // (dec i).idx j = a} : k) = μ i a :=
    fun i a => congrArg (Nat.cast (R := k))
      ((dec i).finrank_hom SimpleClass.homOrthogonal_out hs SimpleClass.id_out_ne_zero a).symm
  -- the coefficient of a simple object in the colour of a component
  set g : Component w → SimpleClass D ⊕ SimpleClass C → k := fun x i =>
    if (i.isLeft = true ↔ x ∈ d) then weight k θ i else 0
  have hg : ∀ x a, ∑ i, g x i * μ i a =
      dotWeights d (fun a : SimpleClass D => ribbonScalarDim k θ a.out)
        (imageKirbyColour k F) x a := by
    intro x a
    rw [Fintype.sum_sum_type]
    by_cases hx : x ∈ d
    · rw [dotWeights_of_mem _ _ hx]
      have hr : ∀ b : SimpleClass C, g x (.inr b) = 0 := fun b => if_neg (by simp [hx])
      have hl : ∀ b : SimpleClass D, g x (.inl b) = ribbonScalarDim k θ b.out := fun b =>
        if_pos (by simp [hx])
      have hδ : ∀ b : SimpleClass D, μ (.inl b) a = if a = b then 1 else 0 := fun b => by
        show (Module.finrank k (a.out ⟶ b.out) : k) = _
        split_ifs with h
        · subst h
          show (Module.finrank k (End a.out) : k) = 1
          rw [← (LinearEquiv.ofBijective (Algebra.linearMap k (End a.out))
            (IsLocallyFinite.bijective_algebraMap_end k a.out)).finrank_eq, Module.finrank_self,
            Nat.cast_one]
        · have : Subsingleton (a.out ⟶ b.out) := ⟨fun p q =>
            (SimpleClass.homOrthogonal_out.eq_zero h p).trans
              (SimpleClass.homOrthogonal_out.eq_zero h q).symm⟩
          rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]
      simp [hr, hl, hδ]
    · rw [dotWeights_of_not_mem _ _ hx]
      have hr : ∀ b : SimpleClass C, g x (.inr b) = PivotalCategoryB.scalarDim k b.out := fun b =>
        if_pos (by simp [hx])
      have hl : ∀ b : SimpleClass D, g x (.inl b) = 0 := fun b => if_neg (by simp [hx])
      simp only [hl, hr, zero_mul, Finset.sum_const_zero, zero_add]
      rw [imageKirbyColour, finsum_eq_sum_of_fintype]
      rfl
  calc kirbyEvaluation k θ F w d
      = ∑ col : Component w → SimpleClass D ⊕ SimpleClass C,
          (∏ x, g x (col x)) * endScalar k (colouredTrace θ (colour F) w col) := by
        rw [kirbyEvaluation, colourEvaluation]
        refine Finset.sum_congr rfl fun col _ => ?_
        by_cases h : ∀ x, ((col x).isLeft = true ↔ x ∈ d)
        · rw [if_pos h]
          exact congrArg (· * _) (Finset.prod_congr rfl fun x _ => (if_pos (h x)).symm)
        · rw [if_neg h]
          obtain ⟨x, hx⟩ := not_forall.1 h
          rw [Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx), zero_mul]
    _ = ∑ col : Component w → SimpleClass D ⊕ SimpleClass C, ∑ f : Component w → SimpleClass D,
          (∏ x, g x (col x) * μ (col x) (f x)) * endScalar k (colouredTrace θ S w f) := by
        refine Finset.sum_congr rfl fun col _ => ?_
        rw [colouredTrace_eq_sum_of_decomposition θ (colour F) S dec w col,
          endScalar_sum hu, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [← Nat.cast_smul_eq_nsmul k, endScalar_smul hu, Nat.cast_prod, Finset.prod_mul_distrib]
        simp only [hμ]
        ring
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [← Finset.sum_mul, ← Fintype.prod_sum fun x i => g x i * μ i (f x)]
        simp only [hg]
        rfl

end HandleCalculus

end

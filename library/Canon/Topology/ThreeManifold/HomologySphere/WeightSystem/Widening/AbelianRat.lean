import Canon.Topology.ThreeManifold.HomologySphere.WeightSystem
import Mathlib.Algebra.Lie.Semisimple.Defs


open TensorProduct CompletedTensorProduct

noncomputable section

namespace WeightSystemWidening

open JacobiDiagram

section Weights

variable {ι R : Type*} [Fintype ι] [CommRing R]

theorem tensorWeight_of_ends_eq_empty (f : ι → ι → ι → R) (Ω : ι → ι → R)
    (D : JacobiDiagram (.twist 0) Empty) (hD : D.ends = ∅) : tensorWeight f Ω D = 1 := by
  classical
  have : IsEmpty D.ends := ⟨fun e => by simpa [hD] using e.2⟩
  unfold tensorWeight
  rw [Fintype.sum_unique]
  dsimp only
  exact Finset.prod_eq_one fun e he => absurd he (by simp [hD])

theorem tensorWeight_zero_left (Ω : ι → ι → R) (D : JacobiDiagram (.twist 0) Empty)
    (hD : D.ends.Nonempty) : tensorWeight (fun _ _ _ => 0) Ω D = 0 := by
  classical
  obtain ⟨e, he⟩ := hD
  obtain ⟨v, hv⟩ : ∃ v, HalfEdge.inner v 0 ∈ D.ends := by
    cases e with
    | inner v k => exact ⟨v, D.inner_mem v k 0 he⟩
    | leg y n => exact y.elim
    | foot j t => rcases j with i | i <;> exact absurd i.2 (by simp [TangleSkeleton.twist])
  unfold tensorWeight
  refine Finset.sum_eq_zero fun c _ => ?_
  dsimp only
  refine Finset.prod_eq_zero hv (mul_eq_zero_of_left ?_ _)
  dsimp only
  rw [if_pos rfl]
  split <;> rfl

end Weights

section Augmentation

variable {X : TangleSkeleton} {Y : Type*}

theorem ends_eq_empty_iff_of_isRelabel {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') : D'.ends = ∅ ↔ D.ends = ∅ := by
  have hmem : ∀ e, σ e ∈ D'.ends ↔ e ∈ D.ends := fun e => by
    rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h, σ.apply_eq_iff_eq]
  constructor
  · intro hD'
    refine Finset.eq_empty_of_forall_notMem fun e he => ?_
    have := (hmem e).2 he
    rw [hD'] at this
    exact Finset.notMem_empty _ this
  · intro hD
    refine Finset.eq_empty_of_forall_notMem fun e he => ?_
    have := (hmem (σ.symm e)).1 (by rwa [Equiv.apply_symm_apply])
    rw [hD] at this
    exact Finset.notMem_empty _ this

variable (R : Type*) [CommRing R] (L : Type*)

open Classical in
def augmentation : JacobiAlgebra R L →ₐ[R] R :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun D : JacobiDiagram (.twist 0) L =>
    if D.ends = ∅ then (1 : R) else 0, by
    intro x y h
    cases h with
    | @union D E F hu =>
      obtain ⟨-, hF, -, -⟩ := hu
      rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      have hiff : F.ends = ∅ ↔ D.ends = ∅ ∧ E.ends = ∅ := by
        simp only [Finset.eq_empty_iff_forall_notMem, hF, not_or, forall_and]
      by_cases hD : D.ends = ∅
      · by_cases hE : E.ends = ∅
        · rw [if_pos hD, if_pos hE, if_pos (hiff.2 ⟨hD, hE⟩), one_mul]
        · rw [if_neg hE, mul_zero, if_neg fun h => hE (hiff.1 h).2]
      · rw [if_neg hD, zero_mul, if_neg fun h => hD (hiff.1 h).1]
    | @empty D hD => rw [FreeAlgebra.lift_ι_apply, map_one, if_pos hD]
    | @relator r hr =>
      rw [map_zero, ← AlgHom.toLinearMap_apply, Finsupp.apply_linearCombination]
      cases hr with
      | @iso D D' hiso =>
        obtain ⟨σ, hσ, -⟩ := hiso
        simp only [map_sub, Finsupp.linearCombination_single, one_smul, Function.comp_apply,
          AlgHom.toLinearMap_apply, FreeAlgebra.lift_ι_apply]
        by_cases hD : D.ends = ∅
        · rw [if_pos hD, if_pos ((ends_eq_empty_iff_of_isRelabel hσ).2 hD), sub_self]
        · rw [if_neg hD, if_neg fun h => hD ((ends_eq_empty_iff_of_isRelabel hσ).1 h), sub_self]
      | @as D D' _ has =>
        obtain ⟨v, hv, hσ⟩ := has
        have hD : D.ends ≠ ∅ := Finset.ne_empty_of_mem hv
        simp only [map_add, Finsupp.linearCombination_single, one_smul, Function.comp_apply,
          AlgHom.toLinearMap_apply, FreeAlgebra.lift_ι_apply]
        rw [if_neg hD, if_neg fun h => hD ((ends_eq_empty_iff_of_isRelabel hσ).1 h), add_zero]
      | @ihx D₁ D₂ D₃ _ hihx =>
        obtain ⟨u, w, huw, h1, hσ₂, hσ₃⟩ := hihx
        have hmem : HalfEdge.inner u 0 ∈ D₁.ends := by
          by_contra hn
          have := (D₁.pair_eq_self _).2 hn
          rw [h1] at this
          exact huw (HalfEdge.inner.inj this).1.symm
        have hD₁ : D₁.ends ≠ ∅ := Finset.ne_empty_of_mem hmem
        have hD₂ : D₂.ends ≠ ∅ := fun h => hD₁ ((ends_eq_empty_iff_of_isRelabel hσ₂).1 h)
        have hD₃ : D₃.ends ≠ ∅ := fun h => hD₂ ((ends_eq_empty_iff_of_isRelabel hσ₃).1 h)
        simp only [map_add, Finsupp.linearCombination_single, one_smul, Function.comp_apply,
          AlgHom.toLinearMap_apply, FreeAlgebra.lift_ι_apply]
        rw [if_neg hD₁, if_neg hD₂, if_neg hD₃, add_zero, add_zero]
      | @stu S T U hstu =>
        obtain ⟨-, j, -⟩ := hstu
        exact (j.elim (fun i => i.elim0) fun i => i.elim0 : False).elim⟩

open Classical in
theorem augmentation_mkAlgHom_ι (D : JacobiDiagram (.twist 0) L) :
    augmentation R L (RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D)) =
      if D.ends = ∅ then 1 else 0 := by
  rw [augmentation, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

theorem degreeIdeal_one_le_ker_augmentation :
    JacobiAlgebra.degreeIdeal R L 1 ≤ RingHom.ker (augmentation R L) := by
  rw [JacobiAlgebra.degreeIdeal, Ideal.span_le]
  rintro _ ⟨D, hD, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, augmentation_mkAlgHom_ι, if_neg]
  intro h
  have : D.degree = 0 := by simp [JacobiDiagram.degree, h]
  have hD' : 1 ≤ D.degree := hD
  omega

def completionAugmentation : JacobiAlgebra.Completion R L →ₐ[R] R :=
  (Ideal.Quotient.liftₐ (JacobiAlgebra.degreeIdeal R L 1) (augmentation R L) fun _ ha =>
      RingHom.mem_ker.1 (degreeIdeal_one_le_ker_augmentation R L ha)).comp
    ((Pi.evalAlgHom R (fun n => JacobiAlgebra R L ⧸ JacobiAlgebra.degreeIdeal R L n) 1).comp
      (JacobiAlgebra.completionSubalgebra R L).val)

theorem completionAugmentation_apply (x : JacobiAlgebra.Completion R L) :
    completionAugmentation R L x = Ideal.Quotient.liftₐ (JacobiAlgebra.degreeIdeal R L 1)
      (augmentation R L)
      (fun _ ha => RingHom.mem_ker.1 (degreeIdeal_one_le_ker_augmentation R L ha))
      ((x : ∀ n, JacobiAlgebra R L ⧸ JacobiAlgebra.degreeIdeal R L n) 1) := rfl

theorem completionAugmentation_toCompletion (a : JacobiAlgebra R L) :
    completionAugmentation R L (JacobiAlgebra.toCompletion R L a) = augmentation R L a := by
  have h1 : ((JacobiAlgebra.toCompletion R L a : JacobiAlgebra.Completion R L) :
      ∀ n, JacobiAlgebra R L ⧸ JacobiAlgebra.degreeIdeal R L n) 1 =
      Ideal.Quotient.mk (JacobiAlgebra.degreeIdeal R L 1) a := rfl
  rw [completionAugmentation_apply, h1, Ideal.Quotient.liftₐ_apply]
  rfl

theorem apply_one_eq_of_apply_succ_eq {x y : JacobiAlgebra.Completion R L} {n : ℕ}
    (h : (x : ∀ n, JacobiAlgebra R L ⧸ JacobiAlgebra.degreeIdeal R L n) (n + 1) =
      (y : ∀ n, JacobiAlgebra R L ⧸ JacobiAlgebra.degreeIdeal R L n) (n + 1)) :
    (x : ∀ n, JacobiAlgebra R L ⧸ JacobiAlgebra.degreeIdeal R L n) 1 =
      (y : ∀ n, JacobiAlgebra R L ⧸ JacobiAlgebra.degreeIdeal R L n) 1 := by
  have hx := x.2 1 (n + 1) (Nat.le_add_left 1 n)
  have hy := y.2 1 (n + 1) (Nat.le_add_left 1 n)
  rw [← hx, ← hy, h]

end Augmentation

theorem tensorWeight_of_abelian {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Fintype ι] (b : ι → L) (B : LinearMap.BilinForm K L) (hL : ∀ x y : L, ⁅x, y⁆ = 0)
    (Ω : ι → ι → K) (D : JacobiDiagram (.twist 0) Empty) :
    tensorWeight (fun i j l => B ⁅b i, b j⁆ (b l)) Ω D = if D.ends = ∅ then 1 else 0 := by
  have hf : (fun i j l => B ⁅b i, b j⁆ (b l)) = fun _ _ _ => (0 : K) := by
    funext i j l
    simp [hL]
  rw [hf]
  split_ifs with hD
  · exact tensorWeight_of_ends_eq_empty _ _ D hD
  · exact tensorWeight_zero_left _ D (Finset.nonempty_iff_ne_empty.2 hD)

theorem nondegenerate_mul_rat : (LinearMap.mul ℚ ℚ : LinearMap.BilinForm ℚ ℚ).Nondegenerate :=
  ⟨fun x hx => by simpa using hx 1, fun y hy => by simpa using hy 1⟩

attribute [local instance 100] LieRing.ofAssociativeRing

def abelianRat :
    LieAlgebra.WeightMap ℚ ℚ (Module.Basis.singleton Unit ℚ) (LinearMap.mul ℚ ℚ) where
  nondegenerate := nondegenerate_mul_rat
  toAlgHom := (Algebra.ofId ℚ (PowerSeries ℚ)).comp (completionAugmentation ℚ Empty)
  map_diagram D := by
    rw [AlgHom.comp_apply, completionAugmentation_toCompletion, augmentation_mkAlgHom_ι,
      Algebra.ofId_apply, ← PowerSeries.C_eq_algebraMap,
      tensorWeight_of_abelian (K := ℚ) (L := ℚ) _ _ fun x y =>
        show x * y - y * x = 0 by rw [mul_comm, sub_self]]
    by_cases hD : D.ends = ∅
    · have hdeg : D.degree = 0 := by simp [JacobiDiagram.degree, hD]
      simp only [if_pos hD, hdeg, pow_zero, mul_one]
    · simp only [if_neg hD, map_zero, zero_mul]
  coeff_congr x y n h := by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, completionAugmentation_apply,
      completionAugmentation_apply, apply_one_eq_of_apply_succ_eq ℚ Empty h]

theorem not_isSimple_rat : ¬ LieAlgebra.IsSimple ℚ ℚ := fun h =>
  h.non_abelian ⟨fun x y => show x * y - y * x = 0 by rw [mul_comm, sub_self]⟩

theorem weightMap_of_not_isSimple :
    Nonempty (LieAlgebra.WeightMap ℚ ℚ (Module.Basis.singleton Unit ℚ) (LinearMap.mul ℚ ℚ)) ∧
      ¬ LieAlgebra.IsSimple ℚ ℚ :=
  ⟨⟨abelianRat⟩, not_isSimple_rat⟩

end WeightSystemWidening

end

import Canon.Algebra.Module.GradedModule.FilteredVectorSpace
import Canon.WFoam.AlgStructure
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.Ideal.IsAugmentation

/-!
# Tests for algebraic structures, powers of the augmentation ideal and expansions

The running example of Section 2 of Bar-Natan and Dancso, *Finite type invariants of
w-knotted objects II*: the infinite cyclic group with generator `b`, whose powers `c^m` of one
variable `c` span a candidate associated graded structure, `c^m` projecting to the class of
`(b - 1)^m`, and whose expansions send `b` to a series `1 + c + …`, such as `e^c` (Examples 2.1
and 2.8), so that their values are no finite sums; an expansion of a set of two points; group
homomorphisms and the fibres of a map to a group, as structures with several kinds of objects;
and general properties of the powers of the augmentation ideal and of expansions: expansions
with values in a candidate are the expansions transported by an isomorphism (Proposition 2.7),
an expansion detects the next power of the augmentation ideal, and the projection of the
candidate commutes with the operations as soon as the expansion does and the operations of the
candidate are multilinear and graded (the clause of Definition 2.6 that the projection is
homomorphic). An expansion with values in a candidate determines the operations of the candidate,
so that Definition 2.6 is given back as it is printed, with these operations.
-/

namespace AlgStructureSanity

open AlgStructure

universe u w x y

section General

variable {S : AlgSignature.{u}} (O : AlgStructure.{u, w} S) (k : Type x) [CommRing k]

/-- The linear map on formal combinations of objects given by a map `φ` from objects to a
module. -/
noncomputable def lin {V : Type y} [AddCommGroup V] [Module k V] (α : S.Kind)
    (φ : O.Obj α → V) : (O.Obj α →₀ k) →ₗ[k] V :=
  Finsupp.lsum k fun a => (LinearMap.id : k →ₗ[k] k).smulRight (φ a)

theorem lin_apply {V : Type y} [AddCommGroup V] [Module k V] (α : S.Kind)
    (φ : O.Obj α → V) (f : O.Obj α →₀ k) : lin O k α φ f = f.sum fun a c => c • φ a := by
  simp [lin, Finsupp.lsum_apply]

theorem lin_single {V : Type y} [AddCommGroup V] [Module k V] (α : S.Kind)
    (φ : O.Obj α → V) (a : O.Obj α) (c : k) : lin O k α φ (Finsupp.single a c) = c • φ a := by
  simp [lin_apply]

theorem lin_opLin {V : Type y} [AddCommGroup V] [Module k V] (β : S.Op)
    (φ : O.Obj (S.cod β) → V)
    (f : ∀ i : Fin (S.dom β).length, O.Obj ((S.dom β).get i) →₀ k) :
    lin O k (S.cod β) φ (O.opLin k β f) =
      ∑ a ∈ Fintype.piFinset (fun i => (f i).support), (∏ i, f i (a i)) • φ (O.op β a) := by
  rw [opLin, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, lin_single, one_smul]

theorem lin_opLin_mul {R : Type y} [CommRing R] [Algebra k R] {V : Type y} [AddCommGroup V]
    [Module k V] (β : S.Op) (φ : ∀ α, O.Obj α → R) (ψ : O.Obj (S.cod β) → V) (T : R →ₗ[k] V)
    (h : ∀ a, ψ (O.op β a) = T (∏ i, φ _ (a i)))
    (f : ∀ i : Fin (S.dom β).length, O.Obj ((S.dom β).get i) →₀ k) :
    lin O k (S.cod β) ψ (O.opLin k β f) = T (∏ i, lin O k _ (φ _) (f i)) := by
  rw [lin_opLin]
  simp only [lin_apply, Finsupp.sum]
  rw [Finset.prod_univ_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h, Finset.prod_smul, map_smul]

/-- The sum of the coefficients of the linear extension of an operation is the product of the
sums of the coefficients of the inputs. -/
theorem coeffSum_opLin (β : S.Op)
    (f : ∀ i : Fin (S.dom β).length, O.Obj ((S.dom β).get i) →₀ k) :
    ((O.opLin k β f).sum fun _ c => c) = ∏ i, (f i).sum fun _ c => c := by
  have := lin_opLin_mul O k β (fun _ _ => (1 : k)) (fun _ => (1 : k)) LinearMap.id
    (fun a => by simp) f
  simpa [lin_apply] using this

/-- Every positive power of the augmentation ideal lies in the augmentation ideal: the
coefficients of its members add up to zero. -/
theorem coeffSum_eq_zero_of_augPow {m : ℕ} {α : S.Kind} {f : O.Obj α →₀ k}
    (h : AugPow O k m α f) (hm : 1 ≤ m) : (f.sum fun _ c => c) = 0 := by
  induction h with
  | zero m α => simp
  | all α f => omega
  | aug α f h => exact h
  | op β m f _ ih =>
    rw [coeffSum_opLin]
    obtain ⟨i, hi⟩ : ∃ i, 1 ≤ m i := by
      by_contra hcon
      have : ∑ i, m i = 0 :=
        Finset.sum_eq_zero fun i _ => Nat.lt_one_iff.1 (not_le.1 fun hi => hcon ⟨i, hi⟩)
      omega
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ih i hi)
  | add m α f g _ _ ihf ihg =>
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ihf hm, ihg hm, add_zero]
  | smul m α c f _ ih =>
    rw [Finsupp.sum_smul_index' (fun _ => rfl)]
    have : (f.sum fun _ a => c • a) = c • f.sum fun _ a => a := by
      rw [Finsupp.smul_sum]
    rw [this, ih hm, smul_zero]
  | anti m α f _ ih => exact ih (by omega)

/-- The first power of the augmentation ideal is the augmentation ideal. -/
theorem augPow_one_iff {α : S.Kind} {f : O.Obj α →₀ k} :
    AugPow O k 1 α f ↔ (f.sum fun _ c => c) = 0 :=
  ⟨fun h => coeffSum_eq_zero_of_augPow O k h le_rfl, AugPow.aug α f⟩

/-- A single object is not in the augmentation ideal, unless the ring of coefficients is
trivial. -/
theorem not_augPow_one_single [Nontrivial k] {α : S.Kind} (a : O.Obj α) :
    ¬ AugPow O k 1 α (Finsupp.single a 1) := by
  rw [augPow_one_iff]
  simp

/-- The powers of the augmentation ideal decrease. -/
theorem augPow_of_le {m n : ℕ} (hmn : m ≤ n) {α : S.Kind} {f : O.Obj α →₀ k}
    (h : AugPow O k n α f) : AugPow O k m α f := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih (AugPow.anti n α f h)

/-- Without operations, the powers of the augmentation ideal from the second on are zero. -/
theorem eq_zero_of_augPow_two [IsEmpty S.Op] {m : ℕ} {α : S.Kind} {f : O.Obj α →₀ k}
    (h : AugPow O k m α f) (hm : 2 ≤ m) : f = 0 := by
  induction h with
  | zero m α => rfl
  | all α f => omega
  | aug α f h => omega
  | op β m f _ ih => exact (IsEmpty.false β).elim
  | add m α f g _ _ ihf ihg => rw [ihf hm, ihg hm, add_zero]
  | smul m α c f _ ih => rw [ih hm, smul_zero]
  | anti m α f _ ih => exact ih (by omega)

end General

section Expansion

variable {S : AlgSignature.{u}} (O : AlgStructure.{u, w} S) (k : Type x) [CommRing k]
  {A : ℕ → S.Kind → Type y} [∀ m α, AddCommGroup (A m α)] [∀ m α, Module k (A m α)]

theorem extend_eq_lin (Z : ∀ α, O.Obj α → ∀ m, A m α) (α : S.Kind) (f : O.Obj α →₀ k)
    (m : ℕ) : extend O k Z α f m = lin O k α (fun a => Z α a m) f :=
  (lin_apply O k α (fun a => Z α a m) f).symm

/-- The degree `m` piece of the associated graded structure is a quotient of `I^m`. -/
theorem gradMk_surjective (m : ℕ) (α : S.Kind) : Function.Surjective (O.gradMk k m α) :=
  Submodule.mkQ_surjective _

/-- The class of a member of `I^m` vanishes exactly when it lies in `I^(m+1)`. -/
theorem gradMk_eq_zero_iff (m : ℕ) (α : S.Kind) (f : O.augSubmodule k m α) :
    O.gradMk k m α f = 0 ↔ AugPow O k (m + 1) α f :=
  Submodule.Quotient.mk_eq_zero _

/-- Two members of `I^m` have the same class exactly when they differ by a member of
`I^(m+1)`. -/
theorem gradMk_eq_iff (m : ℕ) (α : S.Kind) (f g : O.augSubmodule k m α) :
    O.gradMk k m α f = O.gradMk k m α g ↔ AugPow O k (m + 1) α (f.1 - g.1) := by
  rw [← sub_eq_zero, ← map_sub, gradMk_eq_zero_iff]
  rfl

/-- The linear extension of the composite with linear maps is the composite with the linear
extension. -/
theorem extend_map {B : ℕ → S.Kind → Type*} [∀ m α, AddCommGroup (B m α)]
    [∀ m α, Module k (B m α)] (T : ∀ m α, A m α →ₗ[k] B m α) (Z : ∀ α, O.Obj α → ∀ m, A m α)
    (α : S.Kind) (f : O.Obj α →₀ k) (m : ℕ) :
    extend O k (fun α a m => T m α (Z α a m)) α f m = T m α (extend O k Z α f m) := by
  simp only [extend, Finsupp.sum, map_sum, map_smul]

variable {π : ∀ m α, A m α →ₗ[k] O.GradPiece k m α} {Z : ∀ α, O.Obj α → ∀ m, A m α}

/-- Proposition 2.7: the projection of a candidate that has an expansion is an isomorphism. -/
theorem pi_bijective (h : IsAExpansion O k π Z) (m : ℕ) (α : S.Kind) :
    Function.Bijective (π m α) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, h.1 m α⟩
  have h1 := (h.2 m α 0).2 a (ha.trans (map_zero _).symm)
  exact h1.symm.trans Finsupp.sum_zero_index

/-- The projection sends the part of degree `m` of an expansion on a member of `I^m` to its
class. -/
theorem pi_extend (h : IsAExpansion O k π Z) (m : ℕ) (α : S.Kind)
    (f : O.augSubmodule k m α) : π m α (extend O k Z α f m) = O.gradMk k m α f := by
  obtain ⟨a, ha⟩ := h.1 m α (O.gradMk k m α f)
  rw [(h.2 m α f).2 a ha, ha]

/-- Proposition 2.7 and its converse: a family of maps is an expansion with values in a
candidate exactly when the projection is an isomorphism and carries the family to an
expansion. -/
theorem isAExpansion_iff :
    IsAExpansion O k π Z ↔
      (∀ m α, Function.Bijective (π m α)) ∧
        IsExpansion O k (fun α a m => π m α (Z α a m)) := by
  constructor
  · intro h
    refine ⟨pi_bijective O k h, fun m α f => ⟨fun j hj => ?_, ?_⟩⟩
    · rw [extend_map, (h.2 m α f).1 j hj, map_zero]
    · rw [extend_map, pi_extend O k h]
  · rintro ⟨hb, h⟩
    refine ⟨fun m α => (hb m α).2, fun m α f => ⟨fun j hj => (hb j α).1 ?_, fun a ha => ?_⟩⟩
    · rw [map_zero, ← extend_map, (h m α f).1 j hj]
    · refine (hb m α).1 ?_
      rw [ha, ← extend_map, (h m α f).2]

/-- An expansion with values in a candidate gives an expansion, by the projection. -/
theorem isExpansion_of_isAExpansion (h : IsAExpansion O k π Z) :
    IsExpansion O k (fun α a m => π m α (Z α a m)) :=
  ((isAExpansion_iff O k).1 h).2

/-- An expansion is the same as an expansion with values in the associated graded structure as
its own candidate. -/
theorem isExpansion_iff_isAExpansion_id (Z : ∀ α, O.Obj α → ∀ m, O.GradPiece k m α) :
    IsExpansion O k Z ↔ IsAExpansion O k (fun _ _ => LinearMap.id) Z := by
  rw [isAExpansion_iff]
  exact ⟨fun h => ⟨fun _ _ => Function.bijective_id, h⟩, fun h => h.2⟩

/-- An expansion is a universal finite type invariant: a member of `I^m` on which the part of
degree `m` of the expansion vanishes lies in `I^(m+1)`. -/
theorem augPow_succ_of_extend_eq_zero (h : IsAExpansion O k π Z) (m : ℕ) (α : S.Kind)
    (f : O.Obj α →₀ k) (hf : AugPow O k m α f) (h0 : extend O k Z α f m = 0) :
    AugPow O k (m + 1) α f := by
  have h1 := pi_extend O k h m α ⟨f, hf⟩
  rw [h0, map_zero] at h1
  exact (gradMk_eq_zero_iff O k m α ⟨f, hf⟩).1 h1.symm

/-- An expansion detects the next power of the augmentation ideal, also with values in the
associated graded structure itself: on `I^m` its part of degree `m` vanishes exactly on
`I^(m+1)`. -/
theorem extend_eq_zero_iff (Z : ∀ α, O.Obj α → ∀ m, O.GradPiece k m α)
    (h : IsExpansion O k Z) (m : ℕ) (α : S.Kind) (f : O.Obj α →₀ k) (hf : AugPow O k m α f) :
    extend O k Z α f m = 0 ↔ AugPow O k (m + 1) α f := by
  rw [(h m α ⟨f, hf⟩).2, gradMk_eq_zero_iff]

/-- The projection of a candidate is determined by an expansion with values in it. -/
theorem pi_unique (h : IsAExpansion O k π Z) {π' : ∀ m α, A m α →ₗ[k] O.GradPiece k m α}
    (h' : IsAExpansion O k π' Z) (m : ℕ) (α : S.Kind) (a : A m α) : π m α a = π' m α a := by
  obtain ⟨f, hf⟩ := gradMk_surjective O k m α (π m α a)
  rw [← hf, ← pi_extend O k h' m α f, (h.2 m α f).2 a hf.symm]

section Generators

variable {G : ℕ → S.Kind → Type*} {sym : ∀ m α, G m α → A m α}
  {rep : ∀ m α, G m α → (O.Obj α →₀ k)}

/-- If the projection sends generators of a candidate to the classes of representatives, the
part of degree `m` of an expansion on a representative is the generator. -/
theorem extend_rep (h : IsAExpansion O k π Z)
    (hg : ∀ m α g, ∃ hr, π m α (sym m α g) = O.gradMk k m α ⟨rep m α g, hr⟩)
    (m : ℕ) (α : S.Kind) (g : G m α) : extend O k Z α (rep m α g) m = sym m α g := by
  obtain ⟨hr, e⟩ := hg m α g
  exact (h.2 m α ⟨_, hr⟩).2 _ e

/-- The part of degree `m` of an expansion on a combination of representatives of generators
of degree `m` is the same combination of the generators. -/
theorem extend_sum_rep (h : IsAExpansion O k π Z)
    (hg : ∀ m α g, ∃ hr, π m α (sym m α g) = O.gradMk k m α ⟨rep m α g, hr⟩)
    (m : ℕ) (α : S.Kind) (c : G m α →₀ k) :
    extend O k Z α (c.sum fun g x => x • rep m α g) m = c.sum fun g x => x • sym m α g := by
  rw [extend_eq_lin, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul, ← extend_eq_lin, extend_rep O k h hg]

/-- The projection is injective on combinations of generators, as in Proposition 2.7. -/
theorem sum_sym_eq_zero (h : IsAExpansion O k π Z)
    (hg : ∀ m α g, ∃ hr, π m α (sym m α g) = O.gradMk k m α ⟨rep m α g, hr⟩)
    (m : ℕ) (α : S.Kind) (c : G m α →₀ k)
    (hc : AugPow O k (m + 1) α (c.sum fun g x => x • rep m α g)) :
    (c.sum fun g x => x • sym m α g) = 0 := by
  rw [← extend_sum_rep O k h hg]
  exact (h.2 (m + 1) α ⟨_, hc⟩).1 m (Nat.lt_succ_self m)

/-- The part of degree `m` of an expansion on `I^m`, read in generators (Definition 2.4). -/
theorem extend_eq_sum_sym (h : IsAExpansion O k π Z)
    (hg : ∀ m α g, ∃ hr, π m α (sym m α g) = O.gradMk k m α ⟨rep m α g, hr⟩)
    (m : ℕ) (α : S.Kind) (f : O.Obj α →₀ k) (c : G m α →₀ k)
    (hf : AugPow O k (m + 1) α (f - c.sum fun g x => x • rep m α g)) :
    extend O k Z α f m = c.sum fun g x => x • sym m α g := by
  have h0 := (h.2 (m + 1) α ⟨_, hf⟩).1 m (Nat.lt_succ_self m)
  rw [extend_eq_lin, map_sub, sub_eq_zero, ← extend_eq_lin, ← extend_eq_lin,
    extend_sum_rep O k h hg] at h0
  exact h0

/-- A combination of representatives of generators of degree `m` lies in `I^m`. -/
theorem augPow_sum_rep
    (hg : ∀ m α g, ∃ hr, π m α (sym m α g) = O.gradMk k m α ⟨rep m α g, hr⟩)
    (m : ℕ) (α : S.Kind) (c : G m α →₀ k) :
    AugPow O k m α (c.sum fun g x => x • rep m α g) :=
  (O.augSubmodule k m α).sum_mem fun g _ =>
    (O.augSubmodule k m α).smul_mem _ (hg m α g).choose

/-- The projection of the candidate respects an operation on the generators as soon as the
expansion does: if the part of degree `∑ mᵢ` of the expansion on the operation applied to the
representatives of generators `gᵢ` of degrees `mᵢ` is a combination of generators, then the
operation applied to the representatives is the same combination of representatives modulo
the next power of the augmentation ideal. -/
theorem augPow_opLin_rep_sub (h : IsAExpansion O k π Z)
    (hg : ∀ m α g, ∃ hr, π m α (sym m α g) = O.gradMk k m α ⟨rep m α g, hr⟩) (β : S.Op)
    (m : Fin (S.dom β).length → ℕ) (g : ∀ i, G (m i) ((S.dom β).get i))
    (c : G (∑ i, m i) (S.cod β) →₀ k)
    (hc : extend O k Z (S.cod β) (O.opLin k β fun i => rep (m i) _ (g i)) (∑ i, m i) =
      c.sum fun g x => x • sym _ _ g) :
    AugPow O k (∑ i, m i + 1) (S.cod β)
      (O.opLin k β (fun i => rep (m i) _ (g i)) - c.sum fun g x => x • rep _ _ g) := by
  have e1 := pi_extend O k h _ _ ⟨O.opLin k β (fun i => rep (m i) _ (g i)),
    AugPow.op β m _ (fun i => (hg _ _ (g i)).choose)⟩
  have e2 := pi_extend O k h _ _
    ⟨c.sum fun g x => x • rep _ _ g, augPow_sum_rep O k hg (∑ i, m i) (S.cod β) c⟩
  rw [extend_sum_rep O k h hg, ← hc, e1] at e2
  exact (gradMk_eq_iff O k _ _ _ _).1 e2

end Generators

/-- The linear extension of a family of maps that commutes with the operations commutes with
their extensions to combinations, when the operations of the target are multilinear in each
degree. -/
theorem extend_opLin_of_multilinear
    (op' : ∀ β : S.Op, (∀ i : Fin (S.dom β).length, ∀ j, A j ((S.dom β).get i)) →
      ∀ j, A j (S.cod β))
    (hZ : IsHom O ⟨fun α => ∀ j, A j α, op'⟩ Z)
    (hml : ∀ β M, ∃ φ : MultilinearMap k
      (fun i : Fin (S.dom β).length => ∀ j, A j ((S.dom β).get i)) (A M (S.cod β)),
        ∀ x, op' β x M = φ x)
    (β : S.Op) (f : ∀ i : Fin (S.dom β).length, O.Obj ((S.dom β).get i) →₀ k) (M : ℕ) :
    extend O k Z (S.cod β) (O.opLin k β f) M =
      op' β (fun i j => extend O k Z _ (f i) j) M := by
  classical
  obtain ⟨φ, hφ⟩ := hml β M
  rw [extend_eq_lin, lin_opLin, hφ]
  have h1 : (fun (i : Fin (S.dom β).length) j => extend O k Z _ (f i) j) =
      fun i => ∑ b ∈ (f i).support, f i b • Z _ b := by
    funext i j
    rw [Finset.sum_apply]
    rfl
  rw [h1, MultilinearMap.map_sum_finset]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MultilinearMap.map_smul_univ, ← hφ]
  exact congrArg (fun z => (∏ i, f i (a i)) • z) (congrFun (hZ β a) M)

/-- **The projection of the candidate is homomorphic** when the expansion is (the clause of
Definition 2.6 on the candidate follows for homomorphic expansions): if the operations of the
candidate are multilinear and graded and `Z` is an `A`-expansion that commutes with the
operations, then for elements `aᵢ` of degrees `mᵢ` that project to the classes of `fᵢ`, the
operation applied to the `aᵢ` projects, in degree `∑ mᵢ`, to the class of the operation applied
to the `fᵢ`. -/
theorem pi_op_of_isHom (h : IsAExpansion O k π Z)
    (op' : ∀ β : S.Op, (∀ i : Fin (S.dom β).length, ∀ j, A j ((S.dom β).get i)) →
      ∀ j, A j (S.cod β))
    (hZ : IsHom O ⟨fun α => ∀ j, A j α, op'⟩ Z)
    (hml : ∀ β M, ∃ φ : MultilinearMap k
      (fun i : Fin (S.dom β).length => ∀ j, A j ((S.dom β).get i)) (A M (S.cod β)),
        ∀ x, op' β x M = φ x)
    (hgr : ∀ β x (m : Fin (S.dom β).length → ℕ), (∀ i, ∀ j < m i, x i j = 0) →
      op' β x (∑ i, m i) = op' β (fun i => Pi.single (m i) (x i (m i))) (∑ i, m i))
    (β : S.Op) (m : Fin (S.dom β).length → ℕ) (a : ∀ i, A (m i) ((S.dom β).get i))
    (f : ∀ i, O.augSubmodule k (m i) ((S.dom β).get i))
    (hf : ∀ i, π _ _ (a i) = O.gradMk k _ _ (f i)) :
    π _ _ (op' β (fun i => Pi.single (m i) (a i)) (∑ i, m i)) =
      O.gradMk k _ _
        ⟨O.opLin k β (fun i => (f i).1), AugPow.op β m _ (fun i => (f i).2)⟩ := by
  rw [← pi_extend O k h, extend_opLin_of_multilinear O k op' hZ hml,
    hgr β _ m (fun i j hj => (h.2 (m i) _ (f i)).1 j hj)]
  congr 3
  funext i
  rw [(h.2 (m i) _ (f i)).2 (a i) (hf i)]

/-- The operation applied to representatives is, modulo the next power of the augmentation
ideal, a combination of representatives whose generators sum to the operation applied to the
generators, for a homomorphic expansion. -/
theorem augPow_opLin_rep_sub_of_isHom {G : ℕ → S.Kind → Type*} {sym : ∀ m α, G m α → A m α}
    {rep : ∀ m α, G m α → (O.Obj α →₀ k)} (h : IsAExpansion O k π Z)
    (hg : ∀ m α g, ∃ hr, π m α (sym m α g) = O.gradMk k m α ⟨rep m α g, hr⟩)
    (op' : ∀ β : S.Op, (∀ i : Fin (S.dom β).length, ∀ j, A j ((S.dom β).get i)) →
      ∀ j, A j (S.cod β))
    (hZ : IsHom O ⟨fun α => ∀ j, A j α, op'⟩ Z)
    (hml : ∀ β M, ∃ φ : MultilinearMap k
      (fun i : Fin (S.dom β).length => ∀ j, A j ((S.dom β).get i)) (A M (S.cod β)),
        ∀ x, op' β x M = φ x)
    (hgr : ∀ β x (m : Fin (S.dom β).length → ℕ), (∀ i, ∀ j < m i, x i j = 0) →
      op' β x (∑ i, m i) = op' β (fun i => Pi.single (m i) (x i (m i))) (∑ i, m i))
    (β : S.Op) (m : Fin (S.dom β).length → ℕ) (g : ∀ i, G (m i) ((S.dom β).get i))
    (c : G (∑ i, m i) (S.cod β) →₀ k)
    (hc : (c.sum fun g x => x • sym _ _ g) =
      op' β (fun i => Pi.single (m i) (sym _ _ (g i))) (∑ i, m i)) :
    AugPow O k (∑ i, m i + 1) (S.cod β)
      (O.opLin k β (fun i => rep (m i) _ (g i)) - c.sum fun g x => x • rep _ _ g) := by
  refine augPow_opLin_rep_sub O k h hg β m g c (Eq.trans ?_ hc.symm)
  rw [extend_opLin_of_multilinear O k op' hZ hml,
    hgr β _ m (fun i j hj => (h.2 (m i) _ ⟨_, (hg _ _ (g i)).choose⟩).1 j hj)]
  congr 2
  funext i
  rw [extend_rep O k h hg]

end Expansion

/-- The signature of groups: one kind; a product with two inputs, an inverse with one input
and a unit with no input. -/
def groupSig : AlgSignature :=
  AlgSignature.mk Unit (Unit ⊕ Unit ⊕ Unit)
    (fun
      | Sum.inl _ => [(), ()]
      | Sum.inr (Sum.inl _) => [()]
      | Sum.inr (Sum.inr _) => [])
    (fun _ => ())

/-- A group as an algebraic structure with one kind of objects. -/
def ofGroup (G : Type) [Group G] : AlgStructure groupSig where
  Obj _ := G
  op
    | Sum.inl _ => fun a => a ⟨0, Nat.zero_lt_two⟩ * a ⟨1, Nat.one_lt_two⟩
    | Sum.inr (Sum.inl _) => fun a => (a ⟨0, Nat.zero_lt_one⟩)⁻¹
    | Sum.inr (Sum.inr _) => fun _ => 1

/-- A morphism between the algebraic structures of two groups is a map that respects
products, inverses and the unit. -/
theorem isHom_ofGroup_iff (G H : Type) [Group G] [Group H] (f : G → H) :
    IsHom (ofGroup G) (ofGroup H) (fun _ => f) ↔
      (∀ a b, f (a * b) = f a * f b) ∧ (∀ a, f a⁻¹ = (f a)⁻¹) ∧ f 1 = 1 := by
  constructor
  · intro h
    refine ⟨fun a b => ?_, fun a => ?_, ?_⟩
    · exact h (Sum.inl ()) (fun i => if i.1 = 0 then a else b)
    · exact h (Sum.inr (Sum.inl ())) (fun _ => a)
    · exact h (Sum.inr (Sum.inr ())) (fun i => i.elim0)
  · rintro ⟨h1, h2, h3⟩ (_ | _ | _) a
    · exact h1 _ _
    · exact h2 _
    · exact h3

/-- A group homomorphism is a morphism of algebraic structures. -/
theorem isHom_monoidHom (G H : Type) [Group G] [Group H] (f : G →* H) :
    IsHom (ofGroup G) (ofGroup H) (fun _ => f) :=
  (isHom_ofGroup_iff G H f).2 ⟨map_mul f, map_inv f, map_one f⟩

/-- The map `n ↦ n + 1` of the integers is not a morphism. -/
theorem not_isHom_succ :
    ¬ IsHom (ofGroup (Multiplicative ℤ)) (ofGroup (Multiplicative ℤ))
      (fun _ => fun n : Multiplicative ℤ => Multiplicative.ofAdd (Multiplicative.toAdd n + 1)) := by
  intro h
  have := ((isHom_ofGroup_iff (Multiplicative ℤ) (Multiplicative ℤ)
    (fun n : Multiplicative ℤ => Multiplicative.ofAdd (Multiplicative.toAdd n + 1))).1 h).2.2
  revert this
  decide

/-- The signature of monoids: one kind; a product with two inputs and a unit with no input. -/
def monoidSig : AlgSignature :=
  AlgSignature.mk Unit (Unit ⊕ Unit)
    (fun
      | Sum.inl _ => [(), ()]
      | Sum.inr _ => [])
    (fun _ => ())

/-- A monoid as an algebraic structure with one kind of objects. -/
def ofMonoid (M : Type) [Monoid M] : AlgStructure monoidSig where
  Obj _ := M
  op
    | Sum.inl _ => fun a => a ⟨0, Nat.zero_lt_two⟩ * a ⟨1, Nat.one_lt_two⟩
    | Sum.inr _ => fun _ => 1

/-- A morphism between the algebraic structures of two monoids is a map that respects products
and the unit: an operation with no input is an operation like the others. -/
theorem isHom_ofMonoid_iff (M N : Type) [Monoid M] [Monoid N] (f : M → N) :
    IsHom (ofMonoid M) (ofMonoid N) (fun _ => f) ↔
      (∀ a b, f (a * b) = f a * f b) ∧ f 1 = 1 := by
  constructor
  · intro h
    refine ⟨fun a b => ?_, ?_⟩
    · exact h (Sum.inl ()) (fun i => if i.1 = 0 then a else b)
    · exact h (Sum.inr ()) (fun i => i.elim0)
  · rintro ⟨h1, h2⟩ (_ | _) a
    · exact h1 _ _
    · exact h2

/-- The zero map of the natural numbers under multiplication respects products, and it is not
a morphism, since it does not respect the unit. -/
theorem not_isHom_zero :
    ¬ IsHom (ofMonoid ℕ) (ofMonoid ℕ) (fun _ => fun _ : ℕ => (0 : ℕ)) := by
  intro h
  have := ((isHom_ofMonoid_iff ℕ ℕ (fun _ => 0)).1 h).2
  revert this
  decide


/-- A single object with coefficient one is never in the augmentation ideal. -/
theorem single_not_augPow_one (S : AlgSignature.{0}) (O : AlgStructure.{0, 0} S) (α : S.Kind)
    (a : O.Obj α) : ¬ AugPow O ℚ 1 α (Finsupp.single a 1) :=
  not_augPow_one_single O ℚ a

/-- An expansion kills the degree zero part of every combination whose coefficients add up to
zero. -/
theorem isExpansion_degree_zero (S : AlgSignature.{0}) (O : AlgStructure.{0, 0} S)
    (Z : ∀ α, O.Obj α → ∀ m, O.GradPiece ℚ m α) (h : IsExpansion O ℚ Z)
    (α : S.Kind) (f : O.Obj α →₀ ℚ) (hf : (f.sum fun _ c => c) = 0) :
    extend O ℚ Z α f 0 = 0 :=
  (h 1 α ⟨f, AugPow.aug α f hf⟩).1 0 Nat.one_pos

/-- An expansion is a universal finite type invariant: a member of `I^m` on which the part of
degree `m` of the expansion vanishes lies in `I^(m+1)`. -/
theorem isExpansion_universal (S : AlgSignature.{0}) (O : AlgStructure.{0, 0} S)
    (Z : ∀ α, O.Obj α → ∀ m, O.GradPiece ℚ m α) (h : IsExpansion O ℚ Z)
    (m : ℕ) (α : S.Kind) (f : O.Obj α →₀ ℚ) (hf : AugPow O ℚ m α f)
    (h0 : extend O ℚ Z α f m = 0) : AugPow O ℚ (m + 1) α f :=
  (extend_eq_zero_iff O ℚ Z h m α f hf).1 h0

/-- The piece of degree zero sees only the sum of the coefficients. -/
theorem gradMk_zero_of_coeffSum (S : AlgSignature.{0}) (O : AlgStructure.{0, 0} S) (α : S.Kind)
    (f : O.Obj α →₀ ℚ) (hf : (f.sum fun _ c => c) = 0) :
    O.gradMk ℚ 0 α ⟨f, AugPow.all α f⟩ = 0 :=
  (gradMk_eq_zero_iff O ℚ 0 α ⟨f, AugPow.all α f⟩).2 (AugPow.aug α f hf)

/-- The zero map is never an expansion as soon as there is an object. -/
theorem not_isExpansion_zero_of_obj (S : AlgSignature.{0}) (O : AlgStructure.{0, 0} S)
    (α : S.Kind) (a : O.Obj α) : ¬ IsExpansion O ℚ (fun _ _ _ => 0) := by
  intro h
  refine not_augPow_one_single O ℚ a
    (isExpansion_universal S O _ h 0 α _ (AugPow.all _ _) ?_)
  simp [extend]

/-- The projection of a candidate is surjective: there is no expansion with values in the zero
candidate as soon as there is an object. -/
theorem not_isAExpansion_zero_module (S : AlgSignature.{0}) (O : AlgStructure.{0, 0} S)
    (α : S.Kind) (a : O.Obj α) :
    ¬ IsAExpansion O ℚ (A := fun _ _ => PUnit.{1}) (fun _ _ => 0) (fun _ _ _ => PUnit.unit) := by
  intro h
  exact not_augPow_one_single O ℚ a
    (augPow_succ_of_extend_eq_zero O ℚ h 0 α _ (AugPow.all _ _) rfl)

/-- Proposition 2.7: a candidate that is too big has no expansion; an element that projects to
zero is zero. -/
theorem isAExpansion_kernel (S : AlgSignature.{0}) (O : AlgStructure.{0, 0} S)
    (π : ∀ m α, ℚ →ₗ[ℚ] O.GradPiece ℚ m α) (Z : ∀ α, O.Obj α → ℕ → ℚ)
    (h : IsAExpansion O ℚ (A := fun _ _ => ℚ) π Z) (m : ℕ) (α : S.Kind) (a : ℚ)
    (ha : π m α a = 0) : a = 0 :=
  (pi_bijective O ℚ h m α).1 (ha.trans (map_zero _).symm)

/-- An operation may have no input at all: a constant, as the unit of a group. -/
theorem exists_nullary : ∃ (S : AlgSignature.{0}) (o : S.Op), S.dom o = [] :=
  ⟨groupSig, Sum.inr (Sum.inr ()), rfl⟩

/-- No axioms are imposed: an algebraic structure may have no object of some kind. -/
theorem exists_isEmpty_obj :
    ∃ (S : AlgSignature.{0}) (O : AlgStructure.{0, 0} S) (α : S.Kind), IsEmpty (O.Obj α) :=
  ⟨AlgSignature.mk Unit Empty Empty.elim Empty.elim, ⟨fun _ => Empty, fun β => β.elim⟩, (),
    inferInstanceAs (IsEmpty Empty)⟩

/-- A morphism commutes with the operations with several inputs: for the natural numbers with
addition as the one operation, a morphism is an additive map. -/
theorem isHom_add (Z : ℕ → ℕ)
    (h : IsHom (S := AlgSignature.mk Unit Unit (fun _ => [(), ()]) (fun _ => ()))
      ⟨fun _ => ℕ, fun _ a => a ⟨0, Nat.zero_lt_two⟩ + a ⟨1, Nat.one_lt_two⟩⟩
      ⟨fun _ => ℕ, fun _ a => a ⟨0, Nat.zero_lt_two⟩ + a ⟨1, Nat.one_lt_two⟩⟩ (fun _ => Z))
    (x y : ℕ) : Z (x + y) = Z x + Z y :=
  h () (fun i => if i.1 = 0 then x else y)

/-- The identity maps form a morphism. -/
theorem isHom_id {S : AlgSignature.{u}} (O : AlgStructure.{u, w} S) :
    IsHom O O (fun _ a => a) :=
  fun _ _ => rfl

/-- The composite of two morphisms is a morphism. -/
theorem isHom_comp {S : AlgSignature.{u}} (O : AlgStructure.{u, w} S)
    (O' : AlgStructure.{u, x} S) (O'' : AlgStructure.{u, y} S) (Z : ∀ α, O.Obj α → O'.Obj α)
    (Z' : ∀ α, O'.Obj α → O''.Obj α) (h : IsHom O O' Z) (h' : IsHom O' O'' Z') :
    IsHom O O'' (fun α a => Z' α (Z α a)) := fun β a => by
  change Z' _ (Z _ (O.op β a)) = _
  rw [h β a, h' β]

/-- The product of the signature of groups has two inputs, the inverse one and the unit
none. -/
theorem groupSig_dom_length :
    (AlgSignature.dom groupSig (Sum.inl ())).length = 2 ∧
      (AlgSignature.dom groupSig (Sum.inr (Sum.inl ()))).length = 1 ∧
      (AlgSignature.dom groupSig (Sum.inr (Sum.inr ()))).length = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- The operations of the algebraic structure of the integers under addition, written
multiplicatively: `b^2 * b^3 = b^5`, the inverse of `b^2` is `b^(-2)`, the unit is `b^0`. -/
theorem ofGroup_op_values :
    AlgStructure.op (ofGroup (Multiplicative ℤ)) (Sum.inl ())
        (fun i => if i.1 = 0 then Multiplicative.ofAdd (2 : ℤ) else Multiplicative.ofAdd (3 : ℤ)) =
        Multiplicative.ofAdd (5 : ℤ) ∧
      AlgStructure.op (ofGroup (Multiplicative ℤ)) (Sum.inr (Sum.inl ()))
        (fun _ => Multiplicative.ofAdd (2 : ℤ)) = Multiplicative.ofAdd (-2 : ℤ) ∧
      AlgStructure.op (ofGroup (Multiplicative ℤ)) (Sum.inr (Sum.inr ())) (fun i => i.elim0) =
        Multiplicative.ofAdd (0 : ℤ) :=
  ⟨rfl, rfl, rfl⟩

section Cyclic

open PowerSeries

/-- The series `e^(n c)` attached to the power `b^n` of the generator of the infinite cyclic
group. -/
noncomputable def expSeries (n : Multiplicative ℤ) : PowerSeries ℚ :=
  rescale ((Multiplicative.toAdd n : ℤ) : ℚ) (exp ℚ)

theorem expSeries_mul (a b : Multiplicative ℤ) :
    expSeries (a * b) = expSeries a * expSeries b := by
  simp only [expSeries, toAdd_mul, Int.cast_add]
  exact (exp_mul_exp_eq_exp_add _ _).symm

theorem expSeries_one : expSeries 1 = 1 := by
  ext n
  rcases n with _ | n <;> simp [expSeries, coeff_one]

theorem expSeries_inv (a : Multiplicative ℤ) :
    expSeries a⁻¹ = rescale (-1 : ℚ) (expSeries a) := by
  ext n
  simp only [expSeries, toAdd_inv, Int.cast_neg, coeff_rescale]
  ring

/-- The expansion of the infinite cyclic group: `b^n` goes to `e^(n c)`, whose part of degree
`m` is the coefficient `n^m / m!`. -/
noncomputable def cyclicZ : ∀ α, (ofGroup (Multiplicative ℤ)).Obj α → ∀ _ : ℕ, ℚ :=
  fun _ n m => coeff m (expSeries n)

/-- The sequences of rational numbers, as the coefficients of power series in `c`, with the
product of series, the substitution of `-c` for `c`, and the series `1`. -/
noncomputable def seriesStructure : AlgStructure groupSig where
  Obj _ := ℕ → ℚ
  op
    | Sum.inl _ => fun a m =>
      coeff m (mk (a ⟨0, Nat.zero_lt_two⟩) * mk (a ⟨1, Nat.one_lt_two⟩))
    | Sum.inr (Sum.inl _) => fun a m => (-1) ^ m * a ⟨0, Nat.zero_lt_one⟩ m
    | Sum.inr (Sum.inr _) => fun _ m => if m = 0 then 1 else 0

theorem mk_coeff (f : PowerSeries ℚ) : (mk fun m => coeff m f) = f := by
  ext n
  simp

/-- The expansion `b^n ↦ e^(n c)` is homomorphic. -/
theorem cyclicZ_isHom : IsHom (ofGroup (Multiplicative ℤ)) seriesStructure cyclicZ := by
  rintro (_ | _ | _) a
  · funext m
    have key : ∀ x y : Multiplicative ℤ, coeff m (expSeries (x * y)) =
        coeff m (mk (fun j => coeff j (expSeries x)) * mk (fun j => coeff j (expSeries y))) := by
      intro x y
      rw [mk_coeff, mk_coeff, expSeries_mul]
    exact key (a ⟨0, Nat.zero_lt_two⟩) (a ⟨1, Nat.one_lt_two⟩)
  · funext m
    have key : ∀ x : Multiplicative ℤ, coeff m (expSeries x⁻¹) =
        (-1) ^ m * coeff m (expSeries x) := by
      intro x
      rw [expSeries_inv, coeff_rescale]
    exact key (a ⟨0, Nat.zero_lt_one⟩)
  · funext m
    have key : coeff m (expSeries 1) = if m = 0 then 1 else 0 := by
      rw [expSeries_one, coeff_one]
    exact key

/-- The series attached to an object of the infinite cyclic group, of any kind. -/
noncomputable def cyclicVal (α : groupSig.Kind) (n : (ofGroup (Multiplicative ℤ)).Obj α) :
    PowerSeries ℚ :=
  expSeries n

/-- The linear extension of the expansion to formal combinations, as a power series. -/
noncomputable def cyclicSeries (α : groupSig.Kind) :
    ((ofGroup (Multiplicative ℤ)).Obj α →₀ ℚ) →ₗ[ℚ] PowerSeries ℚ :=
  lin (ofGroup (Multiplicative ℤ)) ℚ α (cyclicVal α)

theorem extend_cyclicZ (α : groupSig.Kind) (f : (ofGroup (Multiplicative ℤ)).Obj α →₀ ℚ)
    (m : ℕ) :
    extend (ofGroup (Multiplicative ℤ)) ℚ cyclicZ α f m = coeff m (cyclicSeries α f) := by
  rw [cyclicSeries, lin_apply, extend, Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coeff_smul]
  rfl

theorem constantCoeff_cyclicSeries (α : groupSig.Kind)
    (f : (ofGroup (Multiplicative ℤ)).Obj α →₀ ℚ) :
    coeff 0 (cyclicSeries α f) = f.sum fun _ c => c := by
  rw [cyclicSeries, lin_apply, Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coeff_smul]
  simp [cyclicVal, expSeries]

/-- The substitution of `-c` for `c`, as a linear map. -/
noncomputable def rescaleNeg : PowerSeries ℚ →ₗ[ℚ] PowerSeries ℚ where
  toFun := rescale (-1 : ℚ)
  map_add' := map_add _
  map_smul' c f := by
    ext n
    simp [coeff_rescale, mul_left_comm]

theorem dvd_rescaleNeg (n : ℕ) (g : PowerSeries ℚ) (h : (X : PowerSeries ℚ) ^ n ∣ g) :
    (X : PowerSeries ℚ) ^ n ∣ rescaleNeg g := by
  rw [X_pow_dvd_iff] at h ⊢
  intro m hm
  change coeff m (rescale (-1 : ℚ) g) = 0
  rw [coeff_rescale, h m hm, mul_zero]

theorem cyclicVal_mul (a : ∀ i : Fin (groupSig.dom (Sum.inl ())).length,
    (ofGroup (Multiplicative ℤ)).Obj ((groupSig.dom (Sum.inl ())).get i)) :
    cyclicVal _ ((ofGroup (Multiplicative ℤ)).op (Sum.inl ()) a) =
      (LinearMap.id : PowerSeries ℚ →ₗ[ℚ] PowerSeries ℚ) (∏ i, cyclicVal _ (a i)) :=
  (expSeries_mul _ _).trans (Fin.prod_univ_two fun i => cyclicVal _ (a i)).symm

theorem cyclicVal_inv (a : ∀ i : Fin (groupSig.dom (Sum.inr (Sum.inl ()))).length,
    (ofGroup (Multiplicative ℤ)).Obj ((groupSig.dom (Sum.inr (Sum.inl ()))).get i)) :
    cyclicVal _ ((ofGroup (Multiplicative ℤ)).op (Sum.inr (Sum.inl ())) a) =
      rescaleNeg (∏ i, cyclicVal _ (a i)) :=
  (expSeries_inv _).trans
    (congrArg rescaleNeg (Fin.prod_univ_one fun i => cyclicVal _ (a i)).symm)

theorem cyclicVal_one (a : ∀ i : Fin (groupSig.dom (Sum.inr (Sum.inr ()))).length,
    (ofGroup (Multiplicative ℤ)).Obj ((groupSig.dom (Sum.inr (Sum.inr ()))).get i)) :
    cyclicVal _ ((ofGroup (Multiplicative ℤ)).op (Sum.inr (Sum.inr ())) a) =
      (LinearMap.id : PowerSeries ℚ →ₗ[ℚ] PowerSeries ℚ) (∏ i, cyclicVal _ (a i)) :=
  expSeries_one.trans (Fin.prod_univ_zero fun i => cyclicVal _ (a i)).symm

/-- The linear extension of the expansion maps the `m`-th power of the augmentation ideal to
series divisible by `c^m`. -/
theorem dvd_cyclicSeries_of_augPow {m : ℕ} {α : groupSig.Kind}
    {f : (ofGroup (Multiplicative ℤ)).Obj α →₀ ℚ}
    (h : AugPow (ofGroup (Multiplicative ℤ)) ℚ m α f) :
    (X : PowerSeries ℚ) ^ m ∣ cyclicSeries α f := by
  induction h with
  | zero m α => simp
  | all α f => simp
  | aug α f h =>
    rw [X_pow_dvd_iff]
    intro j hj
    obtain rfl : j = 0 := by omega
    rw [constantCoeff_cyclicSeries, h]
  | op β m f _ ih =>
    have hprod : (X : PowerSeries ℚ) ^ (∑ i, m i) ∣ ∏ i, cyclicSeries _ (f i) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ih i
    rcases β with _ | _ | _
    · rw [cyclicSeries, lin_opLin_mul (ofGroup (Multiplicative ℤ)) ℚ (Sum.inl ()) cyclicVal
        (cyclicVal _) LinearMap.id cyclicVal_mul f]
      exact hprod
    · rw [cyclicSeries, lin_opLin_mul (ofGroup (Multiplicative ℤ)) ℚ (Sum.inr (Sum.inl ()))
        cyclicVal (cyclicVal _) rescaleNeg cyclicVal_inv f]
      exact dvd_rescaleNeg _ _ hprod
    · rw [cyclicSeries, lin_opLin_mul (ofGroup (Multiplicative ℤ)) ℚ (Sum.inr (Sum.inr ()))
        cyclicVal (cyclicVal _) LinearMap.id cyclicVal_one f]
      exact hprod
  | add m α f g _ _ ihf ihg =>
    rw [map_add]
    exact dvd_add ihf ihg
  | smul m α c f _ ih =>
    rw [map_smul, smul_eq_C_mul]
    exact Dvd.dvd.mul_left ih _
  | anti m α f _ ih => exact dvd_trans (pow_dvd_pow _ (Nat.le_succ m)) ih

/-- The symbol of the product of the signature of groups. -/
abbrev opMul : groupSig.Op :=
  Sum.inl ()

/-- The power `b^n` of the generator of the infinite cyclic group, as an object. -/
def bPow (n : ℤ) : (ofGroup (Multiplicative ℤ)).Obj (groupSig.cod opMul) :=
  Multiplicative.ofAdd n

/-- A pair of formal combinations, as the family of inputs of the product. -/
noncomputable def cyclicPair (f g : (ofGroup (Multiplicative ℤ)).Obj (groupSig.cod opMul) →₀ ℚ) :
    ∀ i : Fin (groupSig.dom opMul).length,
      (ofGroup (Multiplicative ℤ)).Obj ((groupSig.dom opMul).get i) →₀ ℚ :=
  fun i => if i.1 = 0 then f else g

/-- The element `b - 1` of the formal combinations of elements of the infinite cyclic
group. -/
noncomputable def bSubOne : (ofGroup (Multiplicative ℤ)).Obj (groupSig.cod opMul) →₀ ℚ :=
  Finsupp.single (bPow 1) 1 - Finsupp.single (bPow 0) 1

/-- The power `(b - 1)^m` in the formal combinations of elements of the infinite cyclic
group, built with the linear extension of the product. -/
noncomputable def bSubOnePow : ℕ → ((ofGroup (Multiplicative ℤ)).Obj (groupSig.cod opMul) →₀ ℚ)
  | 0 => Finsupp.single (bPow 0) 1
  | m + 1 => (ofGroup (Multiplicative ℤ)).opLin ℚ opMul (cyclicPair bSubOne (bSubOnePow m))

theorem cyclicSeries_single (n : ℤ) :
    cyclicSeries (groupSig.cod opMul) (Finsupp.single (bPow n) 1) =
      rescale (n : ℚ) (exp ℚ) := by
  rw [cyclicSeries, lin_single, one_smul]
  rfl

theorem cyclicSeries_bSubOne : cyclicSeries (groupSig.cod opMul) bSubOne = exp ℚ - 1 := by
  rw [bSubOne, map_sub, cyclicSeries_single, cyclicSeries_single]
  simp

theorem cyclicSeries_bSubOnePow (m : ℕ) :
    cyclicSeries (groupSig.cod opMul) (bSubOnePow m) = (exp ℚ - 1) ^ m := by
  induction m with
  | zero =>
    rw [bSubOnePow, cyclicSeries_single]
    simp
  | succ m ih =>
    have key := lin_opLin_mul (ofGroup (Multiplicative ℤ)) ℚ opMul cyclicVal (cyclicVal _)
      LinearMap.id cyclicVal_mul (cyclicPair bSubOne (bSubOnePow m))
    have h2 := Fin.prod_univ_two fun i : Fin (groupSig.dom opMul).length =>
      lin (ofGroup (Multiplicative ℤ)) ℚ _ (cyclicVal _)
        (cyclicPair bSubOne (bSubOnePow m) i)
    rw [pow_succ', ← ih, ← cyclicSeries_bSubOne]
    exact key.trans h2

theorem augPow_bSubOne :
    AugPow (ofGroup (Multiplicative ℤ)) ℚ 1 (groupSig.cod opMul) bSubOne := by
  refine AugPow.aug _ bSubOne ?_
  rw [bSubOne, Finsupp.sum_sub_index (fun _ _ _ => rfl)]
  simp

/-- The power `(b - 1)^m` lies in the `m`-th power of the augmentation ideal. -/
theorem augPow_bSubOnePow (m : ℕ) :
    AugPow (ofGroup (Multiplicative ℤ)) ℚ m (groupSig.cod opMul) (bSubOnePow m) := by
  induction m with
  | zero => exact AugPow.all _ _
  | succ m ih =>
    have h := AugPow.op (O := ofGroup (Multiplicative ℤ)) (k := ℚ) opMul
      (fun i => if i.1 = 0 then 1 else m) (cyclicPair bSubOne (bSubOnePow m)) (by
        intro i
        by_cases hi : i.1 = 0
        · simp only [cyclicPair, hi, if_true]
          exact augPow_bSubOne
        · simp only [cyclicPair, hi, if_false]
          exact ih)
    have hsum : (∑ i : Fin (groupSig.dom opMul).length, if i.1 = 0 then 1 else m) = m + 1 :=
      (Fin.sum_univ_two fun i : Fin (groupSig.dom opMul).length =>
        if i.1 = 0 then 1 else m).trans (by simp [add_comm])
    rw [hsum] at h
    exact h

theorem exp_sub_one :
    exp ℚ - 1 = X * PowerSeries.mk fun n => (1 : ℚ) / (n + 1).factorial := by
  ext n
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, coeff_mk, map_sub, coeff_exp, coeff_one]
    simp

theorem coeff_exp_sub_one_pow (m : ℕ) : coeff m ((exp ℚ - 1) ^ m) = 1 := by
  rw [exp_sub_one, mul_pow]
  have := coeff_X_pow_mul ((PowerSeries.mk fun n => (1 : ℚ) / (n + 1).factorial) ^ m) m 0
  rw [zero_add] at this
  rw [this, coeff_zero_eq_constantCoeff_apply, map_pow]
  simp

section Laurent

open LaurentPolynomial

/-- The Laurent monomial `T^n` attached to the power `b^n`. -/
noncomputable def laurentVal (α : groupSig.Kind) (n : (ofGroup (Multiplicative ℤ)).Obj α) :
    LaurentPolynomial ℚ :=
  T (Multiplicative.toAdd n)

/-- A formal combination of elements of the infinite cyclic group, as a Laurent polynomial. -/
noncomputable def toLaurent (α : groupSig.Kind) :
    ((ofGroup (Multiplicative ℤ)).Obj α →₀ ℚ) →ₗ[ℚ] LaurentPolynomial ℚ :=
  lin (ofGroup (Multiplicative ℤ)) ℚ α (laurentVal α)

theorem ofCoeff_sum_single (g : ℤ →₀ ℚ) :
    (g.sum fun a c => (AddMonoidAlgebra.ofCoeff (Finsupp.single a c) : LaurentPolynomial ℚ)) =
      AddMonoidAlgebra.ofCoeff g := by
  rw [← AddMonoidAlgebra.ofCoeff_finsuppSum, Finsupp.sum_single]

theorem toLaurent_eq (α : groupSig.Kind) (f : (ofGroup (Multiplicative ℤ)).Obj α →₀ ℚ) :
    toLaurent α f = AddMonoidAlgebra.ofCoeff (show ℤ →₀ ℚ from f) := by
  rw [toLaurent, lin_apply]
  have h : ∀ (a : (ofGroup (Multiplicative ℤ)).Obj α) (c : ℚ), c • laurentVal α a =
      AddMonoidAlgebra.ofCoeff (Finsupp.single (Multiplicative.toAdd a) c) := by
    intro a c
    rw [laurentVal, T, ← AddMonoidAlgebra.ofCoeff_single, ← AddMonoidAlgebra.ofCoeff_smul,
      Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl
  simp only [h]
  exact ofCoeff_sum_single _

theorem toLaurent_injective (α : groupSig.Kind) : Function.Injective (toLaurent α) := by
  intro f g h
  rw [toLaurent_eq, toLaurent_eq] at h
  exact AddMonoidAlgebra.ofCoeff_injective h

theorem toLaurent_surjective (α : groupSig.Kind) : Function.Surjective (toLaurent α) := by
  intro q
  exact ⟨(show (ofGroup (Multiplicative ℤ)).Obj α →₀ ℚ from q.coeff), by rw [toLaurent_eq]⟩


theorem T_sub_one_dvd (z : ℤ) : (T 1 - 1 : LaurentPolynomial ℚ) ∣ T z - 1 := by
  induction z using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h : (T ((n : ℤ) + 1) - 1 : LaurentPolynomial ℚ) = T n * (T 1 - 1) + (T n - 1) := by
      rw [T_add]
      ring
    rw [h]
    exact dvd_add (Dvd.intro_left _ rfl) ih
  | pred n ih =>
    have h0 : (T (-(n : ℤ)) : LaurentPolynomial ℚ) = T (-(n : ℤ) - 1) * T 1 := by
      rw [← T_add]
      congr 1
      ring
    have h : (T (-(n : ℤ) - 1) - 1 : LaurentPolynomial ℚ) =
        -T (-(n : ℤ) - 1) * (T 1 - 1) + (T (-(n : ℤ)) - 1) := by
      rw [h0]
      ring
    rw [h]
    exact dvd_add (Dvd.intro_left _ rfl) ih

/-- A combination whose coefficients add up to zero is a multiple of `T - 1`. -/
theorem dvd_toLaurent_of_coeffSum (α : groupSig.Kind)
    (f : (ofGroup (Multiplicative ℤ)).Obj α →₀ ℚ) (h : (f.sum fun _ c => c) = 0) :
    (T 1 - 1 : LaurentPolynomial ℚ) ∣ toLaurent α f := by
  have key : toLaurent α f = f.sum fun a c => c • (laurentVal α a - 1) := by
    rw [toLaurent, lin_apply]
    simp only [smul_sub]
    rw [Finsupp.sum_sub]
    have h1 : (f.sum fun _ c => c • (1 : LaurentPolynomial ℚ)) = (f.sum fun _ c => c) • 1 := by
      rw [Finsupp.sum, Finsupp.sum, Finset.sum_smul]
    rw [h1, h, zero_smul, sub_zero]
  rw [key]
  refine Finset.dvd_sum fun a _ => ?_
  change _ ∣ f a • (laurentVal α a - 1)
  rw [Algebra.smul_def]
  exact Dvd.dvd.mul_left (T_sub_one_dvd _) _

theorem laurentVal_mul (a : ∀ i : Fin (groupSig.dom (Sum.inl ())).length,
    (ofGroup (Multiplicative ℤ)).Obj ((groupSig.dom (Sum.inl ())).get i)) :
    laurentVal _ ((ofGroup (Multiplicative ℤ)).op (Sum.inl ()) a) =
      (LinearMap.id : LaurentPolynomial ℚ →ₗ[ℚ] LaurentPolynomial ℚ) (∏ i, laurentVal _ (a i)) :=
  (T_add _ _).trans (Fin.prod_univ_two fun i => laurentVal _ (a i)).symm

theorem laurentVal_inv (a : ∀ i : Fin (groupSig.dom (Sum.inr (Sum.inl ()))).length,
    (ofGroup (Multiplicative ℤ)).Obj ((groupSig.dom (Sum.inr (Sum.inl ()))).get i)) :
    laurentVal _ ((ofGroup (Multiplicative ℤ)).op (Sum.inr (Sum.inl ())) a) =
      (LaurentPolynomial.invert (R := ℚ)).toLinearMap (∏ i, laurentVal _ (a i)) :=
  (invert_T _).symm.trans (congrArg (LaurentPolynomial.invert (R := ℚ)).toLinearMap
    (Fin.prod_univ_one fun i => laurentVal _ (a i)).symm)

theorem laurentVal_one (a : ∀ i : Fin (groupSig.dom (Sum.inr (Sum.inr ()))).length,
    (ofGroup (Multiplicative ℤ)).Obj ((groupSig.dom (Sum.inr (Sum.inr ()))).get i)) :
    laurentVal _ ((ofGroup (Multiplicative ℤ)).op (Sum.inr (Sum.inr ())) a) =
      (LinearMap.id : LaurentPolynomial ℚ →ₗ[ℚ] LaurentPolynomial ℚ) (∏ i, laurentVal _ (a i)) :=
  T_zero.trans (Fin.prod_univ_zero fun i => laurentVal _ (a i)).symm

theorem dvd_invert (n : ℕ) (g : LaurentPolynomial ℚ) (h : (T 1 - 1 : LaurentPolynomial ℚ) ^ n ∣ g) :
    (T 1 - 1 : LaurentPolynomial ℚ) ^ n ∣ (LaurentPolynomial.invert (R := ℚ)).toLinearMap g := by
  obtain ⟨q, rfl⟩ := h
  change _ ∣ LaurentPolynomial.invert (R := ℚ) _
  rw [map_mul, map_pow, map_sub, invert_T, map_one]
  exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd (T_sub_one_dvd (-1)) n) _

/-- The members of the `m`-th power of the augmentation ideal of the infinite cyclic group are
multiples of `(T - 1)^m`. -/
theorem dvd_toLaurent_of_augPow {m : ℕ} {α : groupSig.Kind}
    {f : (ofGroup (Multiplicative ℤ)).Obj α →₀ ℚ}
    (h : AugPow (ofGroup (Multiplicative ℤ)) ℚ m α f) :
    (T 1 - 1 : LaurentPolynomial ℚ) ^ m ∣ toLaurent α f := by
  induction h with
  | zero m α => simp
  | all α f => simp
  | aug α f h =>
    rw [pow_one]
    exact dvd_toLaurent_of_coeffSum α f h
  | op β m f _ ih =>
    have hprod : (T 1 - 1 : LaurentPolynomial ℚ) ^ (∑ i, m i) ∣ ∏ i, toLaurent _ (f i) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ih i
    rcases β with _ | _ | _
    · rw [toLaurent, lin_opLin_mul (ofGroup (Multiplicative ℤ)) ℚ (Sum.inl ()) laurentVal
        (laurentVal _) LinearMap.id laurentVal_mul f]
      exact hprod
    · rw [toLaurent, lin_opLin_mul (ofGroup (Multiplicative ℤ)) ℚ (Sum.inr (Sum.inl ()))
        laurentVal (laurentVal _) (LaurentPolynomial.invert (R := ℚ)).toLinearMap
        laurentVal_inv f]
      exact dvd_invert _ _ hprod
    · rw [toLaurent, lin_opLin_mul (ofGroup (Multiplicative ℤ)) ℚ (Sum.inr (Sum.inr ()))
        laurentVal (laurentVal _) LinearMap.id laurentVal_one f]
      exact hprod
  | add m α f g _ _ ihf ihg =>
    rw [map_add]
    exact dvd_add ihf ihg
  | smul m α c f _ ih =>
    rw [map_smul, Algebra.smul_def]
    exact Dvd.dvd.mul_left ih _
  | anti m α f _ ih => exact dvd_trans (pow_dvd_pow _ (Nat.le_succ m)) ih

theorem toLaurent_single (n : ℤ) (c : ℚ) :
    toLaurent (groupSig.cod opMul) (Finsupp.single (bPow n) c) = c • T n := by
  rw [toLaurent, lin_single]
  rfl

theorem toLaurent_mul (f g : (ofGroup (Multiplicative ℤ)).Obj (groupSig.cod opMul) →₀ ℚ) :
    toLaurent (groupSig.cod opMul) ((ofGroup (Multiplicative ℤ)).opLin ℚ opMul (cyclicPair f g)) =
      toLaurent (groupSig.cod opMul) f * toLaurent (groupSig.cod opMul) g := by
  have key := lin_opLin_mul (ofGroup (Multiplicative ℤ)) ℚ opMul laurentVal (laurentVal _)
    LinearMap.id laurentVal_mul (cyclicPair f g)
  have h2 := Fin.prod_univ_two fun i : Fin (groupSig.dom opMul).length =>
    lin (ofGroup (Multiplicative ℤ)) ℚ _ (laurentVal _) (cyclicPair f g i)
  exact key.trans h2

theorem toLaurent_bSubOnePow (m : ℕ) :
    toLaurent (groupSig.cod opMul) (bSubOnePow m) = (T 1 - 1) ^ m := by
  induction m with
  | zero =>
    rw [bSubOnePow, toLaurent_single]
    simp
  | succ m ih =>
    rw [bSubOnePow, toLaurent_mul, ih, pow_succ', bSubOne, map_sub, toLaurent_single,
      toLaurent_single]
    simp

/-- Modulo the next power of the augmentation ideal, every member of the `m`-th power is a
multiple of `(b - 1)^m`. -/
theorem exists_augPow_sub_smul_bSubOnePow {m : ℕ}
    {f : (ofGroup (Multiplicative ℤ)).Obj (groupSig.cod opMul) →₀ ℚ}
    (h : AugPow (ofGroup (Multiplicative ℤ)) ℚ m (groupSig.cod opMul) f) :
    ∃ c : ℚ, AugPow (ofGroup (Multiplicative ℤ)) ℚ (m + 1) (groupSig.cod opMul)
      (f - c • bSubOnePow m) := by
  obtain ⟨q, hq⟩ := dvd_toLaurent_of_augPow h
  obtain ⟨r, rfl⟩ := toLaurent_surjective (groupSig.cod opMul) q
  set c : ℚ := r.sum fun _ x => x with hc
  set g : (ofGroup (Multiplicative ℤ)).Obj (groupSig.cod opMul) →₀ ℚ :=
    r - Finsupp.single (bPow 0) c with hg
  have hgI : AugPow (ofGroup (Multiplicative ℤ)) ℚ 1 (groupSig.cod opMul) g := by
    refine AugPow.aug _ g ?_
    rw [hg, Finsupp.sum_sub_index (fun _ _ _ => rfl)]
    simp [hc]
  have hP := AugPow.op (O := ofGroup (Multiplicative ℤ)) (k := ℚ) opMul
    (fun i => if i.1 = 0 then m else 1) (cyclicPair (bSubOnePow m) g) (by
      intro i
      by_cases hi : i.1 = 0
      · simp only [cyclicPair, hi, if_true]
        exact augPow_bSubOnePow m
      · simp only [cyclicPair, hi, if_false]
        exact hgI)
  have hsum : (∑ i : Fin (groupSig.dom opMul).length, if i.1 = 0 then m else 1) = m + 1 :=
    (Fin.sum_univ_two fun i : Fin (groupSig.dom opMul).length =>
      if i.1 = 0 then m else 1).trans (by simp)
  rw [hsum] at hP
  refine ⟨c, ?_⟩
  have heq : f - c • bSubOnePow m =
      (ofGroup (Multiplicative ℤ)).opLin ℚ opMul (cyclicPair (bSubOnePow m) g) := by
    apply toLaurent_injective
    rw [toLaurent_mul, map_sub, map_smul, hq, toLaurent_bSubOnePow, hg, map_sub,
      toLaurent_single]
    simp [Algebra.smul_def]
    ring
  rw [heq]
  exact hP

end Laurent

/-- The projection of the candidate `ℚ[[c]]` of the infinite cyclic group: `c^m` goes to the
class of `(b - 1)^m`. -/
noncomputable def cyclicPi (m : ℕ) (α : groupSig.Kind) :
    ℚ →ₗ[ℚ] (ofGroup (Multiplicative ℤ)).GradPiece ℚ m α :=
  LinearMap.toSpanSingleton ℚ _
    ((ofGroup (Multiplicative ℤ)).gradMk ℚ m α ⟨bSubOnePow m, augPow_bSubOnePow m⟩)

/-- Example 2.1: the classes of the `(b - 1)^m` generate the associated graded structure. -/
theorem cyclicPi_surjective (m : ℕ) (α : groupSig.Kind) : Function.Surjective (cyclicPi m α) := by
  intro y
  obtain ⟨f, rfl⟩ := gradMk_surjective (ofGroup (Multiplicative ℤ)) ℚ m α y
  obtain ⟨c, hc⟩ := exists_augPow_sub_smul_bSubOnePow f.2
  refine ⟨c, ?_⟩
  rw [cyclicPi, LinearMap.toSpanSingleton_apply, ← map_smul, eq_comm, gradMk_eq_iff]
  exact hc

/-- A family of maps to the coefficients of series in `c` is an expansion with values in
`ℚ[[c]]` as soon as it respects the filtrations and its part of degree `m` on `(b - 1)^m` is
`1`. -/
theorem isAExpansion_cyclicPi (Z : ∀ α, (ofGroup (Multiplicative ℤ)).Obj α → ℕ → ℚ)
    (hlow : ∀ m α f, AugPow (ofGroup (Multiplicative ℤ)) ℚ m α f → ∀ j < m,
      extend (ofGroup (Multiplicative ℤ)) ℚ (A := fun _ _ => ℚ) Z α f j = 0)
    (htop : ∀ m, extend (ofGroup (Multiplicative ℤ)) ℚ (A := fun _ _ => ℚ) Z
      (groupSig.cod opMul) (bSubOnePow m) m = 1) :
    IsAExpansion (ofGroup (Multiplicative ℤ)) ℚ cyclicPi Z := by
  refine ⟨cyclicPi_surjective, fun m α f => ⟨hlow m α f.1 f.2, fun a ha => ?_⟩⟩
  rw [cyclicPi, LinearMap.toSpanSingleton_apply, ← map_smul, gradMk_eq_iff] at ha
  cases α
  have h0 := hlow (m + 1) _ _ ha m (Nat.lt_succ_self m)
  have key : lin _ ℚ (groupSig.cod opMul) (fun b => Z (groupSig.cod opMul) b m)
      (a • bSubOnePow m - show (ofGroup (Multiplicative ℤ)).Obj (groupSig.cod opMul) →₀ ℚ from f.1) = 0 :=
    (extend_eq_lin (ofGroup (Multiplicative ℤ)) ℚ (A := fun _ _ => ℚ) Z _ _ m).symm.trans h0
  rw [map_sub] at key
  have h1 : lin _ ℚ (groupSig.cod opMul) (fun b => Z (groupSig.cod opMul) b m)
      (a • bSubOnePow m) = a := by
    rw [map_smul, ← extend_eq_lin, htop, smul_eq_mul, mul_one]
  exact (extend_eq_lin (ofGroup (Multiplicative ℤ)) ℚ (A := fun _ _ => ℚ) Z _ _ m).trans
    ((sub_eq_zero.1 key).symm.trans h1)

/-- The expansion of the infinite cyclic group with values in the power series in `c`: the
powers `c^m` span a candidate associated graded structure, `c^m` projecting to the class of
`(b - 1)^m`, and the map `b^n ↦ e^(n c)` is an expansion with values in it. -/
theorem cyclicZ_isExpansion :
    IsAExpansion (ofGroup (Multiplicative ℤ)) ℚ cyclicPi cyclicZ :=
  isAExpansion_cyclicPi cyclicZ
    (fun m α f h j hj => by
      rw [extend_cyclicZ]
      exact (X_pow_dvd_iff.1 (dvd_cyclicSeries_of_augPow h)) j hj)
    (fun m => (extend_cyclicZ _ (bSubOnePow m) m).trans
      ((congrArg (coeff m) (cyclicSeries_bSubOnePow m)).trans (coeff_exp_sub_one_pow m)))

/-- Example 2.1: every degree of the associated graded structure of the infinite cyclic group is
one-dimensional. -/
theorem gradPiece_cyclic (m : ℕ) (α : groupSig.Kind) :
    Nonempty (ℚ ≃ₗ[ℚ] (ofGroup (Multiplicative ℤ)).GradPiece ℚ m α) :=
  ⟨LinearEquiv.ofBijective (cyclicPi m α) (pi_bijective _ ℚ cyclicZ_isExpansion m α)⟩

/-- The infinite cyclic group has an expansion in the associated graded structure, whose value
on `b` is not zero in any degree: the expansion is not a finite sum. -/
theorem exists_isExpansion_cyclic :
    ∃ Z, IsExpansion (ofGroup (Multiplicative ℤ)) ℚ Z ∧
      ∀ m, Z (groupSig.cod opMul) (bPow 1) m ≠ 0 := by
  refine ⟨_, isExpansion_of_isAExpansion _ ℚ cyclicZ_isExpansion, fun m h => ?_⟩
  have h1 := (pi_bijective _ ℚ cyclicZ_isExpansion m _).1 (h.trans (map_zero _).symm)
  have h2 : cyclicZ (groupSig.cod opMul) (bPow 1) m = 1 / (m.factorial : ℚ) := by
    change coeff m (rescale (((1 : ℤ)) : ℚ) (exp ℚ)) = _
    simp [coeff_exp]
  rw [h2] at h1
  exact Nat.factorial_ne_zero m (by simpa using h1)

/-- The element `b - 1` is not in the square of the augmentation ideal. -/
theorem not_augPow_two_bSubOne :
    ¬ AugPow (ofGroup (Multiplicative ℤ)) ℚ 2 (groupSig.cod opMul) bSubOne := by
  intro h
  have h1 := (X_pow_dvd_iff.1 (dvd_cyclicSeries_of_augPow h)) 1 (by norm_num)
  have h2 := coeff_exp_sub_one_pow 1
  rw [pow_one] at h2
  rw [cyclicSeries_bSubOne, h2] at h1
  exact one_ne_zero h1

/-! ### The augmentation ideal of the infinite cyclic group modulo its square -/

/-- Example 2.1: the augmentation ideal of the infinite cyclic group is spanned by the
differences `b^n - 1`. -/
theorem eq_sum_smul_bPow_sub_one
    {f : (ofGroup (Multiplicative ℤ)).Obj (groupSig.cod opMul) →₀ ℚ}
    (hf : (f.sum fun _ c => c) = 0) :
    f = f.sum fun a c => c • (Finsupp.single a 1 - Finsupp.single (bPow 0) 1) := by
  have h1 : (f.sum fun a c => c • (Finsupp.single a (1 : ℚ) - Finsupp.single (bPow 0) 1)) =
      (f.sum fun a c => Finsupp.single a c) -
        (f.sum fun _ c => c) • Finsupp.single (bPow 0) 1 := by
    rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h1, hf, zero_smul, sub_zero, Finsupp.sum_single]

/-- Example 2.1: modulo the second power of the augmentation ideal of the infinite cyclic
group, `b^n - 1 = n (b - 1)`. -/
theorem augPow_two_bPow_sub_one_sub_smul (n : ℤ) :
    AugPow (ofGroup (Multiplicative ℤ)) ℚ 2 (groupSig.cod opMul)
      (Finsupp.single (bPow n) 1 - Finsupp.single (bPow 0) 1 - (n : ℚ) • bSubOne) := by
  refine augPow_succ_of_extend_eq_zero _ ℚ cyclicZ_isExpansion 1 _ _ ?_ ?_
  · rw [augPow_one_iff, ← constantCoeff_cyclicSeries]
    simp only [map_sub, map_smul, cyclicSeries_single, cyclicSeries_bSubOne]
    simp
  · rw [extend_cyclicZ]
    simp only [map_sub, map_smul, cyclicSeries_single, cyclicSeries_bSubOne]
    simp [coeff_exp, coeff_one]

/-! ### The expansions of the infinite cyclic group given by an invertible series -/

/-- The map `b^n ↦ U^n` of the infinite cyclic group to the coefficients of power series in
`c`, for an invertible power series `U`: the algebra map with `b ↦ U`. -/
noncomputable def unitZ (U : (PowerSeries ℚ)ˣ) :
    ∀ α, (ofGroup (Multiplicative ℤ)).Obj α → ∀ _ : ℕ, ℚ :=
  fun _ n m =>
    coeff m ((U ^ (Multiplicative.toAdd n : ℤ) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)

/-- The linear extension of `b^n ↦ U^n` is the evaluation of Laurent polynomials at `U`. -/
theorem extend_unitZ (U : (PowerSeries ℚ)ˣ) (α : groupSig.Kind)
    (f : (ofGroup (Multiplicative ℤ)).Obj α →₀ ℚ) (m : ℕ) :
    extend (ofGroup (Multiplicative ℤ)) ℚ (unitZ U) α f m =
      coeff m
        (LaurentPolynomial.eval₂ (algebraMap ℚ (PowerSeries ℚ)) U (toLaurent α f)) := by
  rw [toLaurent, lin_apply, extend, Finsupp.sum, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : (f a • laurentVal α a : LaurentPolynomial ℚ) =
      LaurentPolynomial.C (f a) * LaurentPolynomial.T (Multiplicative.toAdd a) := by
    rw [laurentVal, ← LaurentPolynomial.smul_eq_C_mul]
  rw [h, LaurentPolynomial.eval₂_C_mul_T]
  change f a • _ = coeff m (PowerSeries.C (f a) * _)
  rw [coeff_C_mul, smul_eq_mul]
  rfl

/-- Example 2.8: the algebra map with `b ↦ U` is an expansion of the infinite cyclic group
with values in the power series in `c`, the power `c^m` projecting to the class of `(b - 1)^m`,
exactly when `U = 1 + c + (higher order terms)`. -/
theorem unitZ_isExpansion_iff (U : (PowerSeries ℚ)ˣ) :
    IsAExpansion (ofGroup (Multiplicative ℤ)) ℚ cyclicPi (unitZ U) ↔
      coeff 0 (U : PowerSeries ℚ) = 1 ∧ coeff 1 (U : PowerSeries ℚ) = 1 := by
  have hev : ∀ m : ℕ, LaurentPolynomial.eval₂ (algebraMap ℚ (PowerSeries ℚ)) U
      (toLaurent (groupSig.cod opMul) (bSubOnePow m)) = ((U : PowerSeries ℚ) - 1) ^ m := by
    intro m
    rw [toLaurent_bSubOnePow, map_pow, map_sub, map_one, LaurentPolynomial.eval₂_T, zpow_one]
  constructor
  · intro h
    have h2 := h.2 1 (groupSig.cod opMul) ⟨bSubOnePow 1, augPow_bSubOnePow 1⟩
    have h5 := h2.1 0 Nat.one_pos
    have h6 := h2.2 1 (one_smul ℚ _)
    rw [extend_unitZ, hev, pow_one, map_sub, coeff_one, if_pos rfl, sub_eq_zero] at h5
    rw [extend_unitZ, hev, pow_one, map_sub, coeff_one, if_neg one_ne_zero, sub_zero] at h6
    exact ⟨h5, h6⟩
  · rintro ⟨h0, h1⟩
    obtain ⟨V, hV⟩ : (X : PowerSeries ℚ) ∣ (U : PowerSeries ℚ) - 1 := by
      rw [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply, map_sub, h0, coeff_one, if_pos rfl,
        sub_self]
    have hV0 : constantCoeff V = 1 := by
      have := congrArg (coeff 1) hV
      rw [map_sub, h1, coeff_one, if_neg one_ne_zero, sub_zero, coeff_succ_X_mul,
        coeff_zero_eq_constantCoeff_apply] at this
      exact this.symm
    refine isAExpansion_cyclicPi _ (fun m α f h j hj => ?_) (fun m => ?_)
    · rw [extend_unitZ]
      obtain ⟨q, hq⟩ := dvd_toLaurent_of_augPow h
      have hdvd : (X : PowerSeries ℚ) ^ m ∣
          LaurentPolynomial.eval₂ (algebraMap ℚ (PowerSeries ℚ)) U (toLaurent α f) := by
        rw [hq, map_mul, map_pow, map_sub, map_one, LaurentPolynomial.eval₂_T, zpow_one, hV,
          mul_pow, mul_assoc]
        exact dvd_mul_right _ _
      exact (X_pow_dvd_iff.1 hdvd) j hj
    · have key : coeff m (LaurentPolynomial.eval₂ (algebraMap ℚ (PowerSeries ℚ)) U
          (toLaurent (groupSig.cod opMul) (bSubOnePow m))) = 1 := by
        rw [hev, hV, mul_pow]
        have := coeff_X_pow_mul (V ^ m) m 0
        rw [zero_add] at this
        rw [this, coeff_zero_eq_constantCoeff_apply, map_pow, hV0, one_pow]
      exact (extend_unitZ U _ (bSubOnePow m) m).trans key

/-- The values of an expansion cannot be finite sums: the expansions `b ↦ U` of the infinite
cyclic group have infinitely many degrees on `b` or on its inverse. -/
theorem unitZ_not_finite (U : (PowerSeries ℚ)ˣ)
    (h : IsAExpansion (ofGroup (Multiplicative ℤ)) ℚ cyclicPi (unitZ U))
    (p q : Polynomial ℚ) (hp : (U : PowerSeries ℚ) = p) :
    ((U⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) ≠ q := by
  intro hq
  have hpq : p * q = 1 := by
    apply Polynomial.coe_injective ℚ
    rw [Polynomial.coe_mul, Polynomial.coe_one, ← hp, ← hq]
    exact U.mul_inv
  have h1 : p.coeff 1 = 1 := by
    rw [← Polynomial.coeff_coe, ← hp]
    exact ((unitZ_isExpansion_iff U).1 h).2
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt] at h1
  · exact zero_ne_one h1
  · rw [Polynomial.natDegree_eq_zero_of_isUnit ⟨⟨p, q, hpq, by rw [mul_comm, hpq]⟩, rfl⟩]
    exact Nat.one_pos

end Cyclic

/-- The zero map is not an expansion of the infinite cyclic group with values in `ℚ[[c]]`. -/
theorem not_isExpansion_zero :
    ¬ IsAExpansion (ofGroup (Multiplicative ℤ)) ℚ cyclicPi (fun _ _ _ => (0 : ℚ)) := by
  intro h
  refine not_augPow_one_single (ofGroup (Multiplicative ℤ)) ℚ (bPow 0)
    (augPow_succ_of_extend_eq_zero _ ℚ h 0 (groupSig.cod opMul) _ (AugPow.all _ _) ?_)
  simp [extend]

/-! ### A structure without operations -/

/-- A set of two points, as an algebraic structure without operations. -/
def twoPoint : AlgStructure.{0, 0} (AlgSignature.mk Unit Empty Empty.elim Empty.elim) :=
  ⟨fun _ => Bool, fun β => β.elim⟩

/-- The one kind of objects of two points. -/
def twoPointKind : AlgSignature.Kind (AlgSignature.mk Unit Empty Empty.elim Empty.elim) := ()

/-- The second of the two points, of the one kind. -/
def twoPointBase {α : AlgSignature.Kind (AlgSignature.mk Unit Empty Empty.elim Empty.elim)} :
    twoPoint.Obj α := false

/-- The representative in `I^m` of the part of degree `m` of the expansion of two points. -/
noncomputable def twoPointRep {α : AlgSignature.Kind (AlgSignature.mk Unit Empty Empty.elim Empty.elim)} :
    ℕ → twoPoint.Obj α → (twoPoint.Obj α →₀ ℚ)
  | 0, a => Finsupp.single a 1
  | 1, a => Finsupp.single a 1 - Finsupp.single twoPointBase 1
  | _ + 2, _ => 0

theorem augPow_twoPointRep (m : ℕ)
    (α : AlgSignature.Kind (AlgSignature.mk Unit Empty Empty.elim Empty.elim)) (a : twoPoint.Obj α) :
    AugPow twoPoint ℚ m α (twoPointRep m a) := by
  rcases m with _ | _ | m
  · exact AugPow.all _ _
  · refine AugPow.aug α (Finsupp.single a 1 - Finsupp.single twoPointBase 1) ?_
    rw [Finsupp.sum_sub_index (fun _ _ _ => rfl)]
    simp
  · exact AugPow.zero _ _

/-- The expansion of two points, with values in the associated graded structure. -/
noncomputable def twoPointZ : ∀ α, twoPoint.Obj α → ∀ m, twoPoint.GradPiece ℚ m α :=
  fun α a m => twoPoint.gradMk ℚ m α ⟨twoPointRep m a, augPow_twoPointRep m α a⟩

/-- An expansion of a set of two points, without operations. -/
theorem twoPoint_isExpansion : IsExpansion twoPoint ℚ twoPointZ := by
  have : IsEmpty (AlgSignature.Op (AlgSignature.mk Unit Empty Empty.elim Empty.elim)) :=
    inferInstanceAs (IsEmpty Empty)
  have hext : ∀ m α (f : twoPoint.Obj α →₀ ℚ),
      extend twoPoint ℚ twoPointZ α f m = twoPoint.gradMk ℚ m α
        ⟨f.sum fun a c => c • twoPointRep m a,
          (twoPoint.augSubmodule ℚ m α).sum_mem fun a _ =>
            (twoPoint.augSubmodule ℚ m α).smul_mem _ (augPow_twoPointRep m α a)⟩ := by
    intro m α f
    simp only [extend, twoPointZ, ← map_smul, Finsupp.sum, ← map_sum]
    exact congrArg _ (Subtype.ext (AddSubmonoidClass.coe_finsetSum _ _))
  intro m α f
  have h0 : ∀ g : twoPoint.Obj α →₀ ℚ, (g.sum fun a c => c • twoPointRep 0 a) = g := fun g => by
    refine Eq.trans ?_ (Finsupp.sum_single g)
    exact Finset.sum_congr rfl fun a _ => Finsupp.smul_single_one a (g a)
  rcases m with _ | _ | m
  · refine ⟨fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩
    rw [hext]
    exact congrArg _ (Subtype.ext (h0 f.1))
  · have hs := coeffSum_eq_zero_of_augPow twoPoint ℚ f.2 le_rfl
    refine ⟨fun j hj => ?_, ?_⟩
    · obtain rfl : j = 0 := by omega
      rw [hext, gradMk_eq_zero_iff]
      exact (congrArg (AugPow twoPoint ℚ 1 α) (h0 f.1)).mpr f.2
    · rw [hext]
      refine congrArg _ (Subtype.ext ?_)
      refine Eq.trans ?_ ((h0 f.1))
      simp only [twoPointRep, Finsupp.sum, smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [show (∑ a ∈ f.1.support, f.1 a) = 0 from hs, zero_smul, sub_zero]
  · have hf : f.1 = 0 := eq_zero_of_augPow_two twoPoint ℚ f.2 (Nat.le_add_left 2 m)
    have hz : ∀ j, extend twoPoint ℚ twoPointZ α f.1 j = 0 := fun j => by
      rw [hf]
      exact Finsupp.sum_zero_index
    refine ⟨fun j _ => hz j, ?_⟩
    rw [hz, show f = 0 from Subtype.ext hf, map_zero]

/-- The associated graded structure of two points vanishes from degree two on. -/
theorem twoPoint_gradPiece_subsingleton (m : ℕ) :
    Subsingleton (twoPoint.GradPiece ℚ (m + 2) twoPointKind) := by
  have : IsEmpty (AlgSignature.Op (AlgSignature.mk Unit Empty Empty.elim Empty.elim)) :=
    inferInstanceAs (IsEmpty Empty)
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨f, rfl⟩ := gradMk_surjective twoPoint ℚ (m + 2) twoPointKind y
  rw [show f = 0 from Subtype.ext (eq_zero_of_augPow_two twoPoint ℚ f.2 (Nat.le_add_left 2 m)),
    map_zero]

/-- In degree one the two points give a class that is not zero: their difference. -/
theorem twoPointZ_degree_one_ne_zero : twoPointZ twoPointKind true 1 ≠ 0 := by
  have : IsEmpty (AlgSignature.Op (AlgSignature.mk Unit Empty Empty.elim Empty.elim)) :=
    inferInstanceAs (IsEmpty Empty)
  intro h
  have h1 := (gradMk_eq_zero_iff twoPoint ℚ 1 twoPointKind _).1 h
  have h2 : twoPointRep (α := twoPointKind) 1 true = 0 := eq_zero_of_augPow_two twoPoint ℚ h1 le_rfl
  have key : ∀ (X : Type) (x y : X), x ≠ y →
      Finsupp.single x (1 : ℚ) - Finsupp.single y 1 ≠ 0 := fun X x y hxy h0 =>
    hxy (Finsupp.single_left_injective one_ne_zero (sub_eq_zero.1 h0))
  exact key _ (true : twoPoint.Obj twoPointKind) twoPointBase Bool.true_eq_false.mp h2

/-- The quotient of consecutive powers is the associated graded of the filtration by the
powers of the augmentation ideal, in the sense of filtered vector spaces: the two definitions
agree. -/
theorem gradPiece_eq_decreasingFiltration_gr {S : AlgSignature.{0}} (O : AlgStructure.{0, 0} S)
    (α : S.Kind) (F : DecreasingFiltration ℚ (O.Obj α →₀ ℚ))
    (hF : ∀ i, F i = O.augSubmodule ℚ i α) (m : ℕ) :
    Nonempty (F.gr m ≃ₗ[ℚ] O.GradPiece ℚ m α) := by
  obtain ⟨toFun, h0, h1⟩ := F
  obtain rfl : toFun = fun i => O.augSubmodule ℚ i α := funext hF
  exact ⟨LinearEquiv.refl ℚ _⟩

/-- The powers of the augmentation ideal are such a filtration. -/
theorem exists_decreasingFiltration {S : AlgSignature.{0}} (O : AlgStructure.{0, 0} S)
    (α : S.Kind) : ∃ F : DecreasingFiltration ℚ (O.Obj α →₀ ℚ),
      ∀ i, F i = O.augSubmodule ℚ i α :=
  ⟨⟨fun i => O.augSubmodule ℚ i α, eq_top_iff.2 fun f _ => AugPow.all α f,
    fun _ _ hij _ hf => augPow_of_le O ℚ hij hf⟩, fun _ => rfl⟩

/-- An expansion may have a part that is not zero in a degree above that of the object. -/
theorem exists_isExpansion_degree_one :
    ∃ (S : AlgSignature.{0}) (O : AlgStructure.{0, 0} S)
      (Z : ∀ α, O.Obj α → ∀ m, O.GradPiece ℚ m α) (α : S.Kind) (a : O.Obj α),
      IsExpansion O ℚ Z ∧ Z α a 1 ≠ 0 :=
  ⟨_, twoPoint, twoPointZ, twoPointKind, true, twoPoint_isExpansion,
    twoPointZ_degree_one_ne_zero⟩

/-- The same for expansions with values in a candidate. -/
theorem exists_isAExpansion_degree_one :
    ∃ (S : AlgSignature.{0}) (O : AlgStructure.{0, 0} S)
      (Z : ∀ α, O.Obj α → ∀ m, O.GradPiece ℚ m α) (α : S.Kind) (a : O.Obj α),
      IsAExpansion O ℚ (fun _ _ => LinearMap.id) Z ∧ Z α a 1 ≠ 0 :=
  ⟨_, twoPoint, twoPointZ, twoPointKind, true,
    (isExpansion_iff_isAExpansion_id twoPoint ℚ twoPointZ).1 twoPoint_isExpansion,
    twoPointZ_degree_one_ne_zero⟩

/-! ### Structures with several kinds of objects -/

/-- The signature of homomorphisms of groups: it has two kinds of objects, one per group (`false`
for the source, `true` for the target), and seven operations: the product, the inverse and
the unit of each group, and the homomorphism itself, which has one input of the first kind
and an output of the second kind. -/
def homSig : AlgSignature :=
  AlgSignature.mk Bool ((Bool × (Unit ⊕ Unit ⊕ Unit)) ⊕ Unit)
    (fun
      | Sum.inl (b, Sum.inl _) => [b, b]
      | Sum.inl (b, Sum.inr (Sum.inl _)) => [b]
      | Sum.inl (_, Sum.inr (Sum.inr _)) => []
      | Sum.inr _ => [false])
    (fun
      | Sum.inl (b, _) => b
      | Sum.inr _ => true)

/-- A group homomorphism as an algebraic structure with two kinds of objects: the elements
of the source group and those of the target group. -/
def ofMonoidHom {G H : Type} [Group G] [Group H] (f : G →* H) : AlgStructure homSig :=
  AlgStructure.mk (fun b : Bool => cond b H G) fun
    | Sum.inl (false, Sum.inl _) => fun a =>
      (show G from a ⟨0, Nat.zero_lt_two⟩) * (show G from a ⟨1, Nat.one_lt_two⟩)
    | Sum.inl (true, Sum.inl _) => fun a =>
      (show H from a ⟨0, Nat.zero_lt_two⟩) * (show H from a ⟨1, Nat.one_lt_two⟩)
    | Sum.inl (false, Sum.inr (Sum.inl _)) => fun a =>
      show G from (show G from a ⟨0, Nat.zero_lt_one⟩)⁻¹
    | Sum.inl (true, Sum.inr (Sum.inl _)) => fun a =>
      show H from (show H from a ⟨0, Nat.zero_lt_one⟩)⁻¹
    | Sum.inl (false, Sum.inr (Sum.inr _)) => fun _ => (1 : G)
    | Sum.inl (true, Sum.inr (Sum.inr _)) => fun _ => (1 : H)
    | Sum.inr _ => fun a => f (show G from a ⟨0, Nat.zero_lt_one⟩)

/-- The homomorphism is an operation between the two kinds: its one input is an object of the
first kind, an element of the source group, its output an object of the second kind, an
element of the target group, and its value is the value of the homomorphism. -/
theorem ofMonoidHom_op {G H : Type} [Group G] [Group H] (f : G →* H)
    (a : ∀ i : Fin (homSig.dom (Sum.inr ())).length,
      (ofMonoidHom f).Obj ((homSig.dom (Sum.inr ())).get i)) :
    homSig.dom (Sum.inr ()) = [false] ∧ homSig.cod (Sum.inr ()) = true ∧
      (ofMonoidHom f).Obj false = G ∧ (ofMonoidHom f).Obj true = H ∧
      ((ofMonoidHom f).op (Sum.inr ()) a : H) = f (a ⟨0, Nat.zero_lt_one⟩ : G) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The squaring map of the integers, written multiplicatively, as a structure with two kinds:
the homomorphism sends `b^3` of the first kind to `b^6` of the second kind. -/
theorem ofMonoidHom_pow
    (a : ∀ i : Fin (homSig.dom (Sum.inr ())).length,
      (ofMonoidHom (powMonoidHom 2 : Multiplicative ℤ →* Multiplicative ℤ)).Obj
        ((homSig.dom (Sum.inr ())).get i))
    (h : (a ⟨0, Nat.zero_lt_one⟩ : Multiplicative ℤ) = Multiplicative.ofAdd (3 : ℤ)) :
    ((ofMonoidHom (powMonoidHom 2 : Multiplicative ℤ →* Multiplicative ℤ)).op (Sum.inr ()) a :
      Multiplicative ℤ) = Multiplicative.ofAdd (6 : ℤ) := by
  exact (congrArg (powMonoidHom 2 : Multiplicative ℤ →* Multiplicative ℤ) h).trans (by decide)

/-- A morphism between two group homomorphisms, as algebraic structures with two kinds, is a
commutative square: its map on the objects of the second kind, applied to the value of the
first homomorphism, is the value of the second homomorphism on the map on the objects of the
first kind. -/
theorem isHom_ofMonoidHom_square {G H G' H' : Type} [Group G] [Group H] [Group G'] [Group H']
    (f : G →* H) (f' : G' →* H')
    (Z : ∀ b, (ofMonoidHom f).Obj b → (ofMonoidHom f').Obj b)
    (h : IsHom (ofMonoidHom f) (ofMonoidHom f') Z) (g : G) :
    (Z true (f g) : H') = f' (Z false g : G') :=
  h (Sum.inr ()) (Fin.cases (motive := fun i =>
    (ofMonoidHom f).Obj ((homSig.dom (Sum.inr ())).get i)) g fun j => j.elim0)

/-- The signature of the fibres of a map to a group `S`: the kinds are the elements of `S`,
and for every two kinds there is a product whose inputs have these kinds and whose output
has the kind of their product. -/
def fibreSig (S : Type) [Group S] : AlgSignature :=
  AlgSignature.mk S (S × S) (fun p => [p.1, p.2]) (fun p => p.1 * p.2)

/-- The fibres of a group homomorphism `ς : B → S` as an algebraic structure: the objects of
kind `s` are the elements of `B` over `s`, and the operations are given by the product of
`B`. -/
def ofFibres {B S : Type} [Group B] [Group S] (ς : B →* S) : AlgStructure (fibreSig S) where
  Obj s := {b : B // ς b = s}
  op p a := ⟨(a ⟨0, Nat.zero_lt_two⟩).1 * (a ⟨1, Nat.one_lt_two⟩).1, by
    rw [map_mul, (a ⟨0, Nat.zero_lt_two⟩).2, (a ⟨1, Nat.one_lt_two⟩).2]
    rfl⟩

/-- In the structure of the fibres of `ς : B → S`, the product of an object of kind `s` and
an object of kind `t` is their product in `B`, an object of kind `s * t`; the kinds of the
inputs of this operation are `s` and `t`. -/
theorem ofFibres_op {B S : Type} [Group B] [Group S] (ς : B →* S) (s t : S)
    (a : ∀ i : Fin ((fibreSig S).dom (s, t)).length,
      (ofFibres ς).Obj (((fibreSig S).dom (s, t)).get i)) :
    (fibreSig S).dom (s, t) = [s, t] ∧ (fibreSig S).cod (s, t) = s * t ∧
      ς (a ⟨0, Nat.zero_lt_two⟩).1 = s ∧ ς (a ⟨1, Nat.one_lt_two⟩).1 = t ∧
      ((ofFibres ς).op (s, t) a).1 = (a ⟨0, Nat.zero_lt_two⟩).1 * (a ⟨1, Nat.one_lt_two⟩).1 ∧
      ς ((ofFibres ς).op (s, t) a).1 = s * t :=
  ⟨rfl, rfl, (a ⟨0, Nat.zero_lt_two⟩).2, (a ⟨1, Nat.one_lt_two⟩).2, rfl,
    ((ofFibres ς).op (s, t) a).2⟩

/-- A fibre may be empty: no object of the structure of the fibres of `ς` has a kind outside
the image of `ς`. -/
theorem ofFibres_isEmpty {B S : Type} [Group B] [Group S] (ς : B →* S) (s : S)
    (h : ∀ b, ς b ≠ s) : IsEmpty ((ofFibres ς).Obj s) :=
  ⟨fun x => h x.1 x.2⟩

/-- The structure of the fibres of the doubling map of the integers, written multiplicatively
as the squaring map, has no object of kind `b`, as one is odd. -/
theorem ofFibres_isEmpty_odd :
    IsEmpty ((ofFibres (powMonoidHom 2 : Multiplicative ℤ →* Multiplicative ℤ)).Obj
      (Multiplicative.ofAdd (1 : ℤ))) :=
  ofFibres_isEmpty _ _ fun b hb => by
    have h3 : b ^ 2 = Multiplicative.ofAdd (1 : ℤ) := hb
    have h2 : (2 : ℤ) * Multiplicative.toAdd b = 1 := by
      simpa using congrArg Multiplicative.toAdd h3
    omega

/-! ### The operations of a candidate -/

section Candidate

variable {S : AlgSignature.{u}} (O : AlgStructure.{u, w} S) (k : Type x) [CommRing k]

theorem opLin_eq_sum (β : S.Op) (f : ∀ i : Fin (S.dom β).length, O.Obj ((S.dom β).get i) →₀ k)
    (s : ∀ i : Fin (S.dom β).length, Finset (O.Obj ((S.dom β).get i)))
    (hs : ∀ i, (f i).support ⊆ s i) :
    O.opLin k β f = ∑ a ∈ Fintype.piFinset s, (∏ i, f i (a i)) • Finsupp.single (O.op β a) 1 := by
  refine Finset.sum_subset (Fintype.piFinset_subset _ _ hs) fun a _ ha => ?_
  rw [Fintype.mem_piFinset, not_forall] at ha
  obtain ⟨i, hi⟩ := ha
  have h : ∏ i, f i (a i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (Finsupp.notMem_support_iff.1 hi)
  rw [h, zero_smul]

theorem prod_update_apply (β : S.Op) {_ : DecidableEq (Fin (S.dom β).length)}
    (f : ∀ i : Fin (S.dom β).length, O.Obj ((S.dom β).get i) →₀ k) (i)
    (z : O.Obj ((S.dom β).get i) →₀ k) (a : ∀ j, O.Obj ((S.dom β).get j)) :
    ∏ j, Function.update f i z j (a j) = MultilinearMap.mkPiAlgebra k (Fin (S.dom β).length) k
      (Function.update (fun j => f j (a j)) i (z (a i))) := by
  rw [MultilinearMap.mkPiAlgebra_apply]
  exact Finset.prod_congr rfl fun j _ =>
    Function.apply_update (fun j (g : O.Obj ((S.dom β).get j) →₀ k) => g (a j)) f i z j

/-- The operations extend to formal combinations of objects linearly in each input. -/
noncomputable def opMultilinear (β : S.Op) :
    MultilinearMap k (fun i : Fin (S.dom β).length => O.Obj ((S.dom β).get i) →₀ k)
      (O.Obj (S.cod β) →₀ k) where
  toFun := O.opLin k β
  map_update_add' f i x y := by
    classical
    let s (j : Fin (S.dom β).length) := (Function.update f i x j).support ∪
      ((Function.update f i y j).support ∪ (Function.update f i (x + y) j).support)
    rw [opLin_eq_sum O k β (Function.update f i x) s fun j => Finset.subset_union_left,
      opLin_eq_sum O k β (Function.update f i y) s fun j =>
        Finset.subset_union_left.trans Finset.subset_union_right,
      opLin_eq_sum O k β (Function.update f i (x + y)) s fun j =>
        Finset.subset_union_right.trans Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← add_smul, prod_update_apply, prod_update_apply, prod_update_apply, Finsupp.add_apply,
      MultilinearMap.map_update_add]
  map_update_smul' f i c x := by
    classical
    let s (j : Fin (S.dom β).length) := (Function.update f i x j).support ∪
      (Function.update f i (c • x) j).support
    rw [opLin_eq_sum O k β (Function.update f i x) s fun j => Finset.subset_union_left,
      opLin_eq_sum O k β (Function.update f i (c • x)) s fun j => Finset.subset_union_right,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul, prod_update_apply, prod_update_apply, Finsupp.smul_apply,
      MultilinearMap.map_update_smul, smul_eq_mul]

/-- An operation on elements of powers of the augmentation ideal. -/
noncomputable def augOp (β : S.Op) (m : Fin (S.dom β).length → ℕ)
    (f : ∀ i, O.augSubmodule k (m i) ((S.dom β).get i)) : O.augSubmodule k (∑ i, m i) (S.cod β) :=
  ⟨opMultilinear O k β fun i => (f i).1, AugPow.op β m _ fun i => (f i).2⟩

theorem augOp_update (β : S.Op) (m : Fin (S.dom β).length → ℕ)
    {_ : DecidableEq (Fin (S.dom β).length)} (f : ∀ i, O.augSubmodule k (m i) ((S.dom β).get i))
    (i) (X : O.augSubmodule k (m i) ((S.dom β).get i)) :
    (augOp O k β m (Function.update f i X)).1 =
      opMultilinear O k β (Function.update (fun j => (f j).1) i X.1) :=
  congrArg (opMultilinear O k β) <| funext fun j =>
    Function.apply_update (fun j (g : O.augSubmodule k (m j) ((S.dom β).get j)) => g.1) f i X j

/-- If each input of an operation changes by an element of the next power of the augmentation ideal,
so does the output. -/
theorem augPow_augOp_sub (β : S.Op) (m : Fin (S.dom β).length → ℕ)
    (f g : ∀ i, O.augSubmodule k (m i) ((S.dom β).get i))
    (h : ∀ i, AugPow O k (m i + 1) _ ((f i).1 - (g i).1)) :
    AugPow O k (∑ i, m i + 1) (S.cod β) ((augOp O k β m f).1 - (augOp O k β m g).1) := by
  classical
  have key (s : Finset (Fin (S.dom β).length)) :
      opMultilinear O k β (s.piecewise (fun i => (f i).1) fun i => (g i).1) -
        opMultilinear O k β (fun i => (g i).1) ∈ O.augSubmodule k (∑ i, m i + 1) (S.cod β) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      set p := s.piecewise (fun i => (f i).1) fun i => (g i).1 with hp
      have h1 : opMultilinear O k β (Function.update p i (f i).1) -
          opMultilinear O k β p ∈ O.augSubmodule k (∑ i, m i + 1) (S.cod β) := by
        have h2 : p = Function.update p i (g i).1 := by
          rw [hp, eq_comm, Function.update_eq_self_iff, Finset.piecewise_eq_of_notMem _ _ _ hi]
        have h3 : ∑ j, Function.update m i (m i + 1) j = ∑ j, m j + 1 := by
          rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
            ← Finset.add_sum_erase _ m (Finset.mem_univ i)]
          ring
        nth_rw 2 [h2]
        rw [← MultilinearMap.map_update_sub, ← h3]
        refine AugPow.op β _ _ fun j => ?_
        by_cases hj : j = i
        · subst hj
          simpa using h j
        · rw [Function.update_of_ne hj, Function.update_of_ne hj, hp]
          by_cases hs : j ∈ s
          · rw [Finset.piecewise_eq_of_mem _ _ _ hs]
            exact (f j).2
          · rw [Finset.piecewise_eq_of_notMem _ _ _ hs]
            exact (g j).2
      rw [Finset.piecewise_insert]
      simpa using (O.augSubmodule k (∑ i, m i + 1) (S.cod β)).add_mem h1 ih
  have := key Finset.univ
  rwa [Finset.piecewise_univ] at this

theorem gradMk_augOp_congr (β : S.Op) (m : Fin (S.dom β).length → ℕ)
    {f g : ∀ i, O.augSubmodule k (m i) ((S.dom β).get i)}
    (h : ∀ i, O.gradMk k _ _ (f i) = O.gradMk k _ _ (g i)) :
    O.gradMk k _ _ (augOp O k β m f) = O.gradMk k _ _ (augOp O k β m g) :=
  (gradMk_eq_iff O k _ _ _ _).2 <|
    augPow_augOp_sub O k β m f g fun i => (gradMk_eq_iff O k _ _ _ _).1 (h i)

/-- An element of a power of the augmentation ideal with the given class. -/
noncomputable def gradRep {m : ℕ} {α : S.Kind} (a : O.GradPiece k m α) : O.augSubmodule k m α :=
  (gradMk_surjective O k m α a).choose

theorem gradMk_gradRep {m : ℕ} {α : S.Kind} (a : O.GradPiece k m α) :
    O.gradMk k m α (gradRep O k a) = a :=
  (gradMk_surjective O k m α a).choose_spec

theorem gradMk_augOp_update (β : S.Op) (m : Fin (S.dom β).length → ℕ)
    {_ : DecidableEq (Fin (S.dom β).length)} (a : ∀ i, O.GradPiece k (m i) ((S.dom β).get i)) (i)
    (X : O.augSubmodule k (m i) ((S.dom β).get i)) :
    O.gradMk k _ _ (augOp O k β m
        fun j => gradRep O k (Function.update a i (O.gradMk k _ _ X) j)) =
      O.gradMk k _ _ (augOp O k β m (Function.update (fun j => gradRep O k (a j)) i X)) :=
  gradMk_augOp_congr O k β m fun j => (gradMk_gradRep O k _).trans <| by
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj, gradMk_gradRep]

/-- The operations of the associated graded structure.  They are induced by those on formal
combinations, are linear in each input, and add the degrees of the inputs. -/
noncomputable def gradOp (β : S.Op) (m : Fin (S.dom β).length → ℕ) :
    MultilinearMap k (fun i => O.GradPiece k (m i) ((S.dom β).get i))
      (O.GradPiece k (∑ i, m i) (S.cod β)) where
  toFun a := O.gradMk k _ _ (augOp O k β m fun i => gradRep O k (a i))
  map_update_add' a i x y := by
    obtain ⟨X, rfl⟩ := gradMk_surjective O k _ _ x
    obtain ⟨Y, rfl⟩ := gradMk_surjective O k _ _ y
    rw [← map_add, gradMk_augOp_update, gradMk_augOp_update, gradMk_augOp_update, ← map_add]
    congr 1
    refine Subtype.ext ?_
    rw [Submodule.coe_add, augOp_update, augOp_update, augOp_update, Submodule.coe_add,
      MultilinearMap.map_update_add]
  map_update_smul' a i c x := by
    obtain ⟨X, rfl⟩ := gradMk_surjective O k _ _ x
    rw [← map_smul, gradMk_augOp_update, gradMk_augOp_update, ← map_smul]
    congr 1
    refine Subtype.ext ?_
    rw [Submodule.coe_smul, augOp_update, augOp_update, Submodule.coe_smul,
      MultilinearMap.map_update_smul]

theorem gradOp_gradMk (β : S.Op) (m : Fin (S.dom β).length → ℕ)
    (f : ∀ i, O.augSubmodule k (m i) ((S.dom β).get i)) :
    gradOp O k β m (fun i => O.gradMk k _ _ (f i)) = O.gradMk k _ _ (augOp O k β m f) :=
  gradMk_augOp_congr O k β m fun _ => gradMk_gradRep O k _

variable {A : ℕ → S.Kind → Type y} [∀ m α, AddCommGroup (A m α)] [∀ m α, Module k (A m α)]

/-- The first half of Definition 2.6: the graded modules `A` with the operations `q`, which are
linear in each input and add the degrees, and the maps `π` are a candidate for the associated
graded structure, that is, `π` is surjective and commutes with the operations. -/
structure IsCandidate
    (q : ∀ (β : S.Op) (m : Fin (S.dom β).length → ℕ),
      MultilinearMap k (fun i => A (m i) ((S.dom β).get i)) (A (∑ i, m i) (S.cod β)))
    (π : ∀ m α, A m α →ₗ[k] O.GradPiece k m α) : Prop where
  surjective (m : ℕ) (α : S.Kind) : Function.Surjective (π m α)
  map_op (β : S.Op) (m : Fin (S.dom β).length → ℕ) (a : ∀ i, A (m i) ((S.dom β).get i)) :
    π _ _ (q β m a) = gradOp O k β m fun i => π _ _ (a i)

variable {π : ∀ m α, A m α →ₗ[k] O.GradPiece k m α} {Z : ∀ α, O.Obj α → ∀ m, A m α}

/-- **The operations of the candidate.**  If there is an `A`-expansion, exactly one choice of
operations on `A` makes `A` a candidate. -/
theorem existsUnique_isCandidate (h : IsAExpansion O k π Z) : ∃! q, IsCandidate O k q π := by
  let e (m : ℕ) (α : S.Kind) := LinearEquiv.ofBijective (π m α) (pi_bijective O k h m α)
  refine ⟨fun β m => (e _ _).symm.toLinearMap.compMultilinearMap
    ((gradOp O k β m).compLinearMap fun i => π (m i) _), ⟨h.1, fun β m a => ?_⟩, fun q hq => ?_⟩
  · exact (e _ _).apply_symm_apply _
  · funext β m
    ext a
    exact (pi_bijective O k h _ _).1 ((hq.map_op β m a).trans ((e _ _).apply_symm_apply _).symm)

/-- **Definition 2.6 as it is printed.**  A family `Z` is an `A`-expansion exactly when `A`, with
some operations, is a candidate for the associated graded structure and `Z` respects the
filtrations and has an associated graded map `G` with `G ∘ π = id`. -/
theorem isAExpansion_iff_isCandidate :
    IsAExpansion O k π Z ↔ (∃ q, IsCandidate O k q π) ∧
      ∃ G : ∀ m α, O.GradPiece k m α →ₗ[k] A m α,
        (∀ m α (f : O.augSubmodule k m α), (∀ j < m, O.extend k Z α f j = 0) ∧
          O.extend k Z α f m = G m α (O.gradMk k m α f)) ∧
        ∀ m α, G m α ∘ₗ π m α = LinearMap.id := by
  constructor
  · intro h
    let e (m : ℕ) (α : S.Kind) := LinearEquiv.ofBijective (π m α) (pi_bijective O k h m α)
    refine ⟨(existsUnique_isCandidate O k h).exists, fun m α => (e m α).symm,
      fun m α f => ⟨(h.2 m α f).1, (h.2 m α f).2 _ ((e m α).apply_symm_apply _)⟩,
      fun m α => LinearMap.ext (e m α).symm_apply_apply⟩
  · rintro ⟨⟨q, hq⟩, G, hG, hGπ⟩
    refine ⟨hq.surjective, fun m α f => ⟨(hG m α f).1, fun a ha => ?_⟩⟩
    rw [(hG m α f).2, ← ha]
    exact LinearMap.congr_fun (hGπ m α) a

end Candidate

section CyclicCandidate

open PowerSeries

/-- The operations of the candidate `ℚ[[c]]`, degree by degree: the product of `x c^i` and `y c^j` is
`x y c^(i + j)`, the inverse takes `x c^i` to `x (-c)^i`, and the unit is `1`. -/
noncomputable def cyclicOp : ∀ (β : groupSig.Op) (_ : Fin (groupSig.dom β).length → ℕ),
    MultilinearMap ℚ (fun _ : Fin (groupSig.dom β).length => ℚ) ℚ
  | Sum.inl _, _ => MultilinearMap.mkPiAlgebra ℚ _ ℚ
  | Sum.inr (Sum.inl _), m => ((-1) ^ ∑ i, m i : ℚ) • MultilinearMap.mkPiAlgebra ℚ _ ℚ
  | Sum.inr (Sum.inr _), _ => MultilinearMap.mkPiAlgebra ℚ _ ℚ

/-- Example 2.1: with these operations, `ℚ[[c]]` is a candidate for the associated graded structure
of the infinite cyclic group. -/
theorem cyclic_isCandidate :
    IsCandidate (ofGroup (Multiplicative ℤ)) ℚ (A := fun _ _ => ℚ) cyclicOp cyclicPi := by
  refine ⟨cyclicPi_surjective, fun β m a => ?_⟩
  let f (i : Fin (groupSig.dom β).length) :
      (ofGroup (Multiplicative ℤ)).augSubmodule ℚ (m i) ((groupSig.dom β).get i) :=
    a i • ⟨bSubOnePow (m i), augPow_bSubOnePow (m i)⟩
  have hf : (fun i => cyclicPi (m i) ((groupSig.dom β).get i) (a i)) =
      fun i => (ofGroup (Multiplicative ℤ)).gradMk ℚ _ _ (f i) :=
    funext fun i => (map_smul _ _ _).symm
  have hprod : ∏ i, cyclicSeries _ (f i).1 = (∏ i, a i) • (exp ℚ - 1) ^ ∑ i, m i := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_smul]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (map_smul _ _ _).trans (congrArg (a i • ·) (cyclicSeries_bSubOnePow (m i)))
  rw [hf, gradOp_gradMk, ← pi_extend _ ℚ cyclicZ_isExpansion, extend_cyclicZ]
  refine congrArg _ (Eq.symm ?_)
  rcases β with _ | _ | _
  · have h := lin_opLin_mul (ofGroup (Multiplicative ℤ)) ℚ (Sum.inl ()) cyclicVal
      (cyclicVal _) LinearMap.id cyclicVal_mul fun i => (f i).1
    refine (congrArg _ (h.trans hprod)).trans ?_
    rw [coeff_smul, coeff_exp_sub_one_pow]
    simp [cyclicOp]
  · have h := lin_opLin_mul (ofGroup (Multiplicative ℤ)) ℚ (Sum.inr (Sum.inl ())) cyclicVal
      (cyclicVal _) rescaleNeg cyclicVal_inv fun i => (f i).1
    refine (congrArg _ (h.trans (congrArg _ hprod))).trans ((coeff_rescale _ _ _).trans ?_)
    rw [coeff_smul, coeff_exp_sub_one_pow]
    simp [cyclicOp]
  · have h := lin_opLin_mul (ofGroup (Multiplicative ℤ)) ℚ (Sum.inr (Sum.inr ())) cyclicVal
      (cyclicVal _) LinearMap.id cyclicVal_one fun i => (f i).1
    refine (congrArg _ (h.trans hprod)).trans ?_
    rw [coeff_smul, coeff_exp_sub_one_pow]
    simp [cyclicOp]

end CyclicCandidate

end AlgStructureSanity

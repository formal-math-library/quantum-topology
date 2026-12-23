import Canon.Topology.Knot.FiniteType.ChordDiagram.Dashed
import Mathlib.Algebra.Ring.Int.Field


noncomputable section

open JacobiDiagram (HalfEdge)

namespace WideningConnectedPart

open JacobiDiagram JacobiAlgebra

def thetaMate (m v : ℕ) : ℕ := if v < 2 * m then (if v % 2 = 0 then v + 1 else v - 1) else v

def thetaPair (m : ℕ) : HalfEdge (.twist 0) Empty → HalfEdge (.twist 0) Empty
  | .inner v k => .inner (thetaMate m v) k
  | e => e

theorem inner_mem_thetas_iff (m v : ℕ) (k : Fin 3) :
    HalfEdge.inner v k ∈ ((Finset.range (2 * m) ×ˢ Finset.univ).image
      fun x : ℕ × Fin 3 => (.inner x.1 x.2 : HalfEdge (.twist 0) Empty)) ↔ v < 2 * m := by
  simp

def thetas (m : ℕ) : JacobiDiagram (.twist 0) Empty where
  ends := (Finset.range (2 * m) ×ˢ Finset.univ).image fun x : ℕ × Fin 3 => .inner x.1 x.2
  pair := thetaPair m
  pair_pair e := by
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · simp only [thetaPair, HalfEdge.inner.injEq, and_true, thetaMate]; split_ifs <;> omega
    · exact y.elim
    · exact j.elim Fin.elim0 Fin.elim0
  pair_eq_self e := by
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · rw [inner_mem_thetas_iff]
      simp only [thetaPair, HalfEdge.inner.injEq, and_true, thetaMate]
      split_ifs <;> constructor <;> intro <;> omega
    · exact y.elim
    · exact j.elim Fin.elim0 Fin.elim0
  inner_mem v k k' h := by rw [inner_mem_thetas_iff] at h ⊢; exact h

theorem theta_isConnectedVacuum : (thetas 1).IsConnectedVacuum := by
  have hmem : ∀ e ∈ (thetas 1).ends, ∃ v k, e = .inner v k ∧ v < 2 := fun e he => by
    obtain ⟨⟨v, k⟩, hvk, rfl⟩ := Finset.mem_image.1 he
    exact ⟨v, k, rfl, Finset.mem_range.1 (Finset.mem_product.1 hvk).1⟩
  refine ⟨⟨.inner 0 0, (inner_mem_thetas_iff 1 0 0).2 (by omega)⟩, fun e he e' he' => ?_⟩
  obtain ⟨v, k, rfl, hv⟩ := hmem e he
  obtain ⟨v', k', rfl, hv'⟩ := hmem e' he'
  by_cases hvv : v = v'
  · subst hvv; exact .single (Or.inr ⟨v, k, k', rfl, rfl⟩)
  · refine Relation.ReflTransGen.head (b := .inner v' k) (Or.inl ?_)
      (.single (Or.inr ⟨v', k, k', rfl, rfl⟩))
    show HalfEdge.inner v' k = .inner (thetaMate 1 v) k
    simp only [thetaMate, HalfEdge.inner.injEq, and_true]; split_ifs <;> omega

theorem ends_eq_empty_iff {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) :
    D.ends = ∅ ↔ ∀ e, D.pair e = e := by
  simp only [Finset.eq_empty_iff_forall_notMem, D.pair_eq_self]

theorem ends_eq_empty_iff_of_isRelabel {X : TangleSkeleton} {Y : Type*} {σ : Equiv.Perm _}
    {D D' : JacobiDiagram X Y} (h : IsRelabel σ D D') : D.ends = ∅ ↔ D'.ends = ∅ := by
  rw [ends_eq_empty_iff, ends_eq_empty_iff]
  refine ⟨fun hD e => ?_, fun hD' e => σ.injective ?_⟩
  · rw [← σ.apply_symm_apply e, h, hD]
  · rw [← h, hD']

theorem ends_ne_empty_of_pair_ne {X : TangleSkeleton} {Y : Type*} {D : JacobiDiagram X Y}
    {e : HalfEdge X Y} (h : D.pair e ≠ e) : D.ends ≠ ∅ :=
  fun hD => h ((ends_eq_empty_iff D).1 hD e)

variable (R : Type*) [CommRing R]

open Classical in
def emptyEval {X : TangleSkeleton} {Y : Type*} (w : R) : (JacobiDiagram X Y →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R fun D => if D.ends = ∅ then w else 0

theorem emptyEval_relator {X : TangleSkeleton} {Y : Type*} (w : R) {r : JacobiDiagram X Y →₀ R}
    (hr : Relator R true r) : emptyEval R w r = 0 := by
  cases hr with
  | iso h =>
    obtain ⟨σ, hσ, -⟩ := h
    simp only [emptyEval, map_sub, Finsupp.linearCombination_single, one_smul]
    split_ifs with h1 h2 h2
    · exact sub_self w
    · exact absurd ((ends_eq_empty_iff_of_isRelabel hσ).1 h1) h2
    · exact absurd ((ends_eq_empty_iff_of_isRelabel hσ).2 h2) h1
    · exact sub_self 0
  | as _ h =>
    obtain ⟨v, hv, hσ⟩ := h
    have hD := Finset.ne_empty_of_mem hv
    have hD' := (ends_eq_empty_iff_of_isRelabel hσ).not.1 hD
    simp only [emptyEval, map_add, Finsupp.linearCombination_single, one_smul, hD, hD',
      if_false, add_zero]
  | ihx _ h =>
    obtain ⟨u, u', hu, hp, h12, h23⟩ := h
    have h1 : _ ≠ ∅ := ends_ne_empty_of_pair_ne (e := .inner u 0) (by
      rw [hp]; exact fun h => hu (HalfEdge.inner.inj h).1.symm)
    have h2 := (ends_eq_empty_iff_of_isRelabel h12).not.1 h1
    have h3 := (ends_eq_empty_iff_of_isRelabel h23).not.1 h2
    simp only [emptyEval, map_add, Finsupp.linearCombination_single, one_smul, h1, h2, h3,
      if_false, add_zero]
  | @stu S T U h =>
    obtain ⟨v, j, t, t', htt, hS, -, hTU, hT⟩ := h
    have h1 : _ ≠ ∅ := ends_ne_empty_of_pair_ne (e := .inner v 0) (by rw [hS]; simp)
    have h2 : _ ≠ ∅ := ends_ne_empty_of_pair_ne (e := .foot j t) (by
      rw [hT, if_pos rfl]
      split_ifs
      · exact fun h => by simp only [HalfEdge.foot.injEq] at h; omega
      · intro h
        have := congrArg S.pair h
        rw [S.pair_pair, ← hS, S.pair_pair] at this
        exact absurd (HalfEdge.inner.inj this).2 (by decide))
    have h3 := (ends_eq_empty_iff_of_isRelabel hTU).not.1 h2
    simp only [emptyEval, map_add, map_sub, Finsupp.linearCombination_single, one_smul, h1, h2,
      h3, if_false, sub_zero, add_zero]

open Classical in
def emptyWeight (D : JacobiDiagram (.twist 0) Empty) : R := if D.ends = ∅ then 1 else 0

theorem lift_emptyWeight_linearCombination (r : JacobiDiagram (.twist 0) Empty →₀ R) :
    FreeAlgebra.lift R (emptyWeight R) (Finsupp.linearCombination R (FreeAlgebra.ι R) r) =
      emptyEval R 1 r := by
  rw [← AlgHom.toLinearMap_apply, Finsupp.apply_linearCombination]
  refine congrArg (fun f => Finsupp.linearCombination R f r) (funext fun D => ?_)
  simp only [Function.comp_apply, AlgHom.toLinearMap_apply, FreeAlgebra.lift_ι_apply, emptyWeight]
  congr

theorem emptyWeight_rel {x y : FreeAlgebra R (JacobiDiagram (.twist 0) Empty)}
    (h : AlgRel R Empty x y) :
    FreeAlgebra.lift R (emptyWeight R) x = FreeAlgebra.lift R (emptyWeight R) y := by
  cases h with
  | @union D E F hu =>
    have hF : F.ends = D.ends ∪ E.ends := by
      ext e
      rw [Finset.mem_union]
      exact hu.2.1 e
    simp only [map_mul, FreeAlgebra.lift_ι_apply, emptyWeight, hF, Finset.union_eq_empty]
    by_cases hD : D.ends = ∅ <;> by_cases hE : E.ends = ∅ <;> simp [hD, hE]
  | @empty D hD =>
    rw [FreeAlgebra.lift_ι_apply, map_one, emptyWeight, if_pos hD]
  | @relator r hr =>
    rw [map_zero, lift_emptyWeight_linearCombination]
    exact emptyEval_relator R 1 hr

def augmentation : JacobiAlgebra R Empty →ₐ[R] R :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (emptyWeight R), fun _ _ h => emptyWeight_rel R h⟩

theorem augmentation_class (D : JacobiDiagram (.twist 0) Empty) :
    augmentation R (RingQuot.mkAlgHom R (AlgRel R Empty) (FreeAlgebra.ι R D)) =
      emptyWeight R D := by
  rw [augmentation, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

theorem connectedPart_le_ker_augmentation :
    connectedPart R ≤ LinearMap.ker (augmentation R).toLinearMap := by
  rw [connectedPart, Submodule.span_le]
  rintro _ ⟨D, hD, rfl⟩
  have hne : D.ends ≠ ∅ := Finset.nonempty_iff_ne_empty.1 hD.1
  rw [SetLike.mem_coe, LinearMap.mem_ker, AlgHom.toLinearMap_apply, augmentation_class,
    emptyWeight, if_neg hne]

theorem one_not_mem_connectedPart [Nontrivial R] : (1 : JacobiAlgebra R Empty) ∉ connectedPart R :=
  fun h => one_ne_zero (by
    have := connectedPart_le_ker_augmentation R h
    rwa [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_one] at this)

theorem theta_mem_connectedPart :
    RingQuot.mkAlgHom R (AlgRel R Empty) (FreeAlgebra.ι R (thetas 1)) ∈ connectedPart R :=
  Submodule.subset_span ⟨_, theta_isConnectedVacuum, rfl⟩

theorem instance_int :
    RingQuot.mkAlgHom ℤ (AlgRel ℤ Empty) (FreeAlgebra.ι ℤ (thetas 1)) ∈ connectedPart ℤ ∧
      toCompletion ℤ Empty (RingQuot.mkAlgHom ℤ (AlgRel ℤ Empty) (FreeAlgebra.ι ℤ (thetas 1))) ∈
        completedConnectedPart ℤ ∧
      connectedPart ℤ ≠ ⊤ :=
  ⟨theta_mem_connectedPart ℤ, fun _ _ => Submodule.mem_map_of_mem (theta_mem_connectedPart ℤ),
    fun h => one_not_mem_connectedPart ℤ (h ▸ Submodule.mem_top)⟩

theorem not_isField_int : ¬ IsField ℤ :=
  Int.not_isField

theorem printed_case :
    RingQuot.mkAlgHom ℂ (AlgRel ℂ Empty) (FreeAlgebra.ι ℂ (thetas 1)) ∈ connectedPart ℂ ∧
      connectedPart ℂ ≠ ⊤ :=
  ⟨theta_mem_connectedPart ℂ, fun h => one_not_mem_connectedPart ℂ (h ▸ Submodule.mem_top)⟩

end WideningConnectedPart

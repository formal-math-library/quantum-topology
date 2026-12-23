import Canon.Topology.Knot.FiniteType.ChordDiagram.Dashed
import Mathlib.Algebra.Ring.Int.Field


noncomputable section

open JacobiDiagram (HalfEdge)

namespace WideningCircledSpace

open JacobiDiagram CircledJacobiSpace

def emptyDiagram (X : TangleSkeleton) (Y : Type*) : JacobiDiagram X Y where
  ends := ∅
  pair := id
  pair_pair _ := rfl
  pair_eq_self _ := by simp
  inner_mem _ _ _ h := by simp at h

def unitStrut : JacobiDiagram (.twist 0) Unit where
  ends := {.leg () 0, .leg () 1}
  pair := Equiv.swap (.leg () 0) (.leg () 1)
  pair_pair _ := Equiv.swap_apply_self _ _ _
  pair_eq_self e := by
    rw [← not_iff_not, not_not, ← ne_eq, Equiv.swap_apply_ne_self_iff]
    simp
  inner_mem _ _ _ h := by simp at h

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
def circledEval {X : TangleSkeleton} {Y : Type*} (w : ℕ → R) : CircledJacobiSpace R X Y →ₗ[R] R :=
  Submodule.liftQ _ (Finsupp.linearCombination R fun p : JacobiDiagram X Y × ℕ =>
      if p.1.ends = ∅ then w p.2 else 0) (Submodule.span_le.2 fun x ⟨r, c, hr, hx⟩ => by
    rw [SetLike.mem_coe, LinearMap.mem_ker, hx, Finsupp.linearCombination_mapDomain]
    exact emptyEval_relator R (w c) hr)

open Classical in
theorem circledEval_diagram {X : TangleSkeleton} {Y : Type*} (w : ℕ → R) (D : JacobiDiagram X Y)
    (c : ℕ) : circledEval R w (diagram R D c) = if D.ends = ∅ then w c else 0 := by
  simp only [circledEval, diagram, Submodule.liftQ_apply, Finsupp.linearCombination_single,
    one_smul]

theorem diagram_zero_ne_diagram_one [Nontrivial R] {X : TangleSkeleton} {Y : Type*} :
    diagram R (emptyDiagram X Y) 0 ≠ diagram R (emptyDiagram X Y) 1 := by
  intro h
  have := congrArg (circledEval R fun c => if c = 1 then 1 else 0) h
  simp [circledEval_diagram, emptyDiagram] at this

theorem emptyDiagram_mem_gradedPart {X : TangleSkeleton} {Y : Type*} (c : ℕ) :
    diagram R (emptyDiagram X Y) c ∈ gradedPart R X Y 0 :=
  Submodule.subset_span ⟨_, c, by simp [JacobiDiagram.degree, emptyDiagram], rfl⟩

theorem unitStrut_degree : unitStrut.degree = 1 := by
  decide

theorem instance_int_unit :
    diagram ℤ (emptyDiagram (.twist 0) Unit) 0 ≠ diagram ℤ (emptyDiagram (.twist 0) Unit) 1 ∧
      diagram ℤ unitStrut 0 ≠ diagram ℤ (emptyDiagram (.twist 0) Unit) 0 := by
  refine ⟨diagram_zero_ne_diagram_one ℤ, fun h => ?_⟩
  have := congrArg (circledEval ℤ fun _ => 1) h
  simp [circledEval_diagram, emptyDiagram, unitStrut] at this

theorem instance_mem_gradedPart :
    diagram ℤ unitStrut 0 ∈ gradedPart ℤ (.twist 0) Unit 1 ∧
      diagram ℤ (emptyDiagram (.twist 0) Unit) 1 ∈ gradedPart ℤ (.twist 0) Unit 0 :=
  ⟨Submodule.subset_span ⟨_, 0, unitStrut_degree, rfl⟩, emptyDiagram_mem_gradedPart ℤ 1⟩

theorem instance_completion_ne_zero :
    (Pi.single 0 ⟨diagram ℤ (emptyDiagram (.twist 0) Unit) 1, emptyDiagram_mem_gradedPart ℤ 1⟩ :
      CircledJacobiSpace.Completion ℤ (.twist 0) Unit) ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : CircledJacobiSpace.Completion ℤ (.twist 0) Unit =>
    (x 0 : CircledJacobiSpace ℤ (.twist 0) Unit)) h
  simp only [Pi.single_eq_same, Pi.zero_apply, ZeroMemClass.coe_zero] at h1
  have h2 := congrArg (circledEval ℤ fun c => if c = 1 then 1 else 0) h1
  simp [circledEval_diagram, emptyDiagram] at h2

theorem not_isEmpty_unit : ¬ IsEmpty Unit :=
  fun h => h.false ()

theorem not_isField_int : ¬ IsField ℤ :=
  Int.not_isField

theorem printed_case :
    diagram ℂ (emptyDiagram (.twist 0) Empty) 0 ≠ diagram ℂ (emptyDiagram (.twist 0) Empty) 1 :=
  diagram_zero_ne_diagram_one ℂ

end WideningCircledSpace

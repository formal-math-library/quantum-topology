import Canon.Topology.Knot.FiniteType.ChordDiagram.Dashed


noncomputable section

open JacobiDiagram (HalfEdge)

namespace WideningTrivialCircle

open JacobiDiagram CircledJacobiSpace

def emptyDiagram (X : TangleSkeleton) (Y : Type*) : JacobiDiagram X Y where
  ends := ∅
  pair := id
  pair_pair _ := rfl
  pair_eq_self _ := by simp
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

theorem trivialCircleRelation_le_ker {X : TangleSkeleton} {Y : Type*} (n : ℕ) :
    trivialCircleRelation R X Y n ≤
      LinearMap.ker (circledEval R fun c => (-(2 * n : R)) ^ c) := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨D, c, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_smul, circledEval_diagram,
    circledEval_diagram]
  split_ifs
  · rw [smul_eq_mul]; ring
  · simp

theorem diagram_succ_mem_trivialCircleRelation_zero {X : TangleSkeleton} {Y : Type*}
    (D : JacobiDiagram X Y) (c : ℕ) :
    diagram R D (c + 1) ∈ trivialCircleRelation R X Y 0 :=
  Submodule.subset_span ⟨D, c, by simp⟩

theorem instance_zero :
    diagram ℚ (emptyDiagram (.twist 0) Empty) 1 ∈ trivialCircleRelation ℚ (.twist 0) Empty 0 ∧
      (trivialCircleRelation ℚ (.twist 0) Empty 0).mkQ
        (diagram ℚ (emptyDiagram (.twist 0) Empty) 0) ≠ 0 := by
  refine ⟨diagram_succ_mem_trivialCircleRelation_zero ℚ _ 0, fun h => ?_⟩
  have := trivialCircleRelation_le_ker ℚ 0 ((Submodule.Quotient.mk_eq_zero _).1 h)
  rw [LinearMap.mem_ker, circledEval_diagram] at this
  simp [emptyDiagram] at this

theorem not_pos_zero : ¬ 0 < (0 : ℕ) :=
  lt_irrefl 0

theorem printed_case :
    diagram ℚ (emptyDiagram (.twist 0) Empty) 1 ∉ trivialCircleRelation ℚ (.twist 0) Empty 1 := by
  intro h
  have := trivialCircleRelation_le_ker ℚ 1 h
  rw [LinearMap.mem_ker, circledEval_diagram] at this
  norm_num [emptyDiagram] at this

end WideningTrivialCircle

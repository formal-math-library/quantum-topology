import Canon.Topology.Knot.FiniteType.ChordDiagram.Dashed.Widening.Agreement

noncomputable section

namespace JacobiAlgebra

open JacobiDiagram

variable (R : Type*) [CommRing R]

/-- Two vacuum diagrams have a product that is the class of one diagram, with as many half-edges
as the two together.
Catalogue: qt-def-connected-part-a-conn-and-its-completion-conn. -/
theorem exists_vacuumClass_mul (D E : JacobiDiagram (.twist 0) Empty) :
    ∃ F : JacobiDiagram (.twist 0) Empty, F.ends.card = D.ends.card + E.ends.card ∧
      vacuumClass R D * vacuumClass R E = vacuumClass R F := by
  classical
  let idx : HalfEdge (.twist 0) Empty → ℕ
    | .inner v _ => v
    | .leg _ n => n
    | .foot _ t => t
  obtain ⟨τ, hτ, hτN⟩ : ∃ τ : ℕ → ℕ, (∀ v, τ (τ v) = v) ∧
      ∀ v, v < (D.ends ∪ E.ends).sup idx + 1 → (D.ends ∪ E.ends).sup idx + 1 ≤ τ v := by
    refine ⟨fun v => if v < (D.ends ∪ E.ends).sup idx + 1 then
      v + ((D.ends ∪ E.ends).sup idx + 1) else
      if v < 2 * ((D.ends ∪ E.ends).sup idx + 1) then v - ((D.ends ∪ E.ends).sup idx + 1)
      else v, fun v => ?_, fun v hv => ?_⟩
    · dsimp only; split_ifs <;> omega
    · dsimp only; split_ifs; omega
  have hidx : ∀ e ∈ D.ends ∪ E.ends, idx e < (D.ends ∪ E.ends).sup idx + 1 :=
    fun e he => Nat.lt_succ_of_le (Finset.le_sup he)
  let s : HalfEdge (.twist 0) Empty → HalfEdge (.twist 0) Empty
    | .inner v k => .inner (τ v) k
    | .leg y n => .leg y (τ n)
    | .foot j t => .foot j t
  have hs : Function.Involutive s := by
    rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) <;> simp only [s, hτ]
  let σ := Function.Involutive.toPerm s hs
  have hσσ : ∀ e, σ (σ e) = e := hs
  let D' : JacobiDiagram (.twist 0) Empty :=
    { ends := D.ends.map σ.toEmbedding
      pair := fun e => σ (D.pair (σ e))
      pair_pair := fun e => by simp only [hσσ, D.pair_pair]
      pair_eq_self := fun e => by
        rw [Finset.mem_map_equiv, ← D.pair_eq_self]
        change _ ↔ D.pair (σ e) = σ e
        exact ⟨fun h => by have := congrArg σ h; rwa [hσσ] at this, fun h => by
          rw [h, hσσ]⟩
      inner_mem := fun v k k' h => by
        rw [Finset.mem_map_equiv] at h ⊢
        exact D.inner_mem (τ v) k k' h }
  have hiso : IsIso D D' := ⟨σ, fun e => by
      change σ (D.pair (σ (σ e))) = σ (D.pair e); rw [hσσ],
    fun v => ⟨τ v, 0, fun k => by rw [add_zero]; rfl⟩, fun y n => ⟨τ n, rfl⟩,
    fun _ t => t, fun _ _ => rfl, fun _ _ _ _ _ h => h,
    fun _ _ _ _ _ _ _ h1 h2 => Or.inl ⟨h1, h2⟩⟩
  have hdisj : Disjoint D'.ends E.ends := by
    rw [Finset.disjoint_left]
    intro a ha haE
    have ha' : σ a ∈ D.ends := (Finset.mem_map_equiv).1 ha
    have h1 := hidx _ (Finset.mem_union_left _ ha')
    have h2 := hidx _ (Finset.mem_union_right _ haE)
    rcases a with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · have := hτN v h2; change τ v < _ at h1; omega
    · exact y.elim
    · exact j.elim (fun i => i.elim0) (fun i => i.elim0)
  have hD'p : ∀ e ∈ D'.ends, D'.pair e ∈ D'.ends := fun e he => by
    by_contra hn
    exact (D'.pair_eq_self e).1 (by rw [← (D'.pair_eq_self _).2 hn, D'.pair_pair]) he
  have hEp : ∀ e ∈ E.ends, E.pair e ∈ E.ends := fun e he => by
    by_contra hn
    exact (E.pair_eq_self e).1 (by rw [← (E.pair_eq_self _).2 hn, E.pair_pair]) he
  let F : JacobiDiagram (.twist 0) Empty :=
    { ends := D'.ends ∪ E.ends
      pair := fun e => if e ∈ D'.ends then D'.pair e else E.pair e
      pair_pair := fun e => by
        by_cases he : e ∈ D'.ends
        · simp only [he, if_true, hD'p e he, D'.pair_pair]
        · by_cases hE : e ∈ E.ends
          · have : E.pair e ∉ D'.ends := Finset.disjoint_right.1 hdisj (hEp e hE)
            simp only [he, if_false, this, E.pair_pair]
          · have h' := (E.pair_eq_self e).2 hE
            simp only [he, if_false, h']
      pair_eq_self := fun e => by
        by_cases he : e ∈ D'.ends
        · simp only [he, if_true, Finset.mem_union, true_or, not_true_eq_false,
            iff_false]
          exact fun h => (D'.pair_eq_self e).1 h he
        · simp only [he, if_false, Finset.mem_union, false_or, E.pair_eq_self]
      inner_mem := fun v k k' h => by
        rw [Finset.mem_union] at h ⊢
        exact h.imp (D'.inner_mem v k k') (E.inner_mem v k k') }
  have hu : IsDisjUnion D' E F := ⟨hdisj, fun e => Finset.mem_union,
    fun e he => if_pos he, fun e he => if_neg (Finset.disjoint_right.1 hdisj he)⟩
  have hDD' : vacuumClass R D = vacuumClass R D' := by
    have := RingQuot.mkAlgHom_rel R (AlgRel.relator (R := R) (L := Empty) (Relator.iso hiso))
    simp only [map_sub, Finsupp.linearCombination_single, one_smul, map_zero] at this
    exact sub_eq_zero.1 this
  have hm : vacuumClass R D' * vacuumClass R E = vacuumClass R F := by
    rw [← map_mul]
    exact RingQuot.mkAlgHom_rel R (AlgRel.union hu)
  refine ⟨F, ?_, by rw [hDD', hm]⟩
  change (D'.ends ∪ E.ends).card = _
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]

/-- `A(φ)` is spanned by the classes of vacuum diagrams.
Catalogue: qt-def-connected-part-a-conn-and-its-completion-conn. -/
theorem span_vacuumClass : Submodule.span R (Set.range (vacuumClass R)) = ⊤ := by
  set S := Submodule.span R (Set.range (vacuumClass R)) with hS
  have hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
    intro a ha b hb
    induction ha using Submodule.span_induction with
    | mem x hx =>
      induction hb using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨D, rfl⟩ := hx
        obtain ⟨E, rfl⟩ := hy
        obtain ⟨F, -, hF⟩ := exists_vacuumClass_mul R D E
        rw [hF]
        exact Submodule.subset_span ⟨F, rfl⟩
      | zero => rw [mul_zero]; exact S.zero_mem
      | add y z _ _ hy hz => rw [mul_add]; exact S.add_mem hy hz
      | smul r y _ hy => rw [mul_smul_comm]; exact S.smul_mem r hy
    | zero => rw [zero_mul]; exact S.zero_mem
    | add x y _ _ hx hy => rw [add_mul]; exact S.add_mem hx hy
    | smul r x _ hx => rw [smul_mul_assoc]; exact S.smul_mem r hx
  have h1 : (1 : JacobiAlgebra R Empty) ∈ S := by
    let O : JacobiDiagram (.twist 0) Empty :=
      { ends := ∅
        pair := id
        pair_pair := fun _ => rfl
        pair_eq_self := fun e => by simp
        inner_mem := fun _ _ _ h => by simp at h }
    have hO : vacuumClass R O = 1 :=
      (RingQuot.mkAlgHom_rel R (AlgRel.empty (R := R) (D := O) rfl)).trans (map_one _)
    rw [← hO]
    exact Submodule.subset_span ⟨O, rfl⟩
  rw [eq_top_iff]
  intro a ha
  clear ha
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective R (AlgRel R Empty) a
  induction b using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact S.smul_mem r h1
  | grade1 D => exact Submodule.subset_span ⟨D, rfl⟩
  | mul a b ha hb => rw [map_mul]; exact hmul _ ha _ hb
  | add a b ha hb => rw [map_add]; exact S.add_mem ha hb

/-- The degree `d` part of `A(φ)`: the span of the vacuum diagrams of degree `d`.
Catalogue: qt-def-connected-part-a-conn-and-its-completion-conn. -/
def vacuumDegreePart (d : ℕ) : Submodule R (JacobiAlgebra R Empty) :=
  Submodule.span R (vacuumClass R '' {D | D.degree = d})

/-- The span of the connected non-empty vacuum diagrams of degree `d`.
Catalogue: qt-def-connected-part-a-conn-and-its-completion-conn. -/
def connectedDegreePart (d : ℕ) : Submodule R (JacobiAlgebra R Empty) :=
  Submodule.span R (vacuumClass R '' {D | D.IsConnectedVacuum ∧ D.degree = d})

/-- The degree `d` part of an element of `A(φ)`: the coefficients of `t^k`, `6d ≤ k < 6d + 6`,
of its grading, summed (a vacuum diagram of degree `d` has `k` half-edges, `k / 6 = d`).
Catalogue: qt-def-connected-part-a-conn-and-its-completion-conn. -/
def degreeComponent (d : ℕ) : JacobiAlgebra R Empty →ₗ[R] JacobiAlgebra R Empty :=
  (lowCoeffSum R (6 * d + 6) - lowCoeffSum R (6 * d)) ∘ₗ (vacuumGrading R).toLinearMap

/-- The degree `d` part of a combination of diagrams keeps the diagrams of degree `d`.
Catalogue: qt-def-connected-part-a-conn-and-its-completion-conn. -/
theorem degreeComponent_linearCombination (d : ℕ) (l : JacobiDiagram (.twist 0) Empty →₀ R) :
    degreeComponent R d (Finsupp.linearCombination R (vacuumClass R) l) =
      Finsupp.linearCombination R (vacuumClass R) (l.filter fun D => D.degree = d) := by
  classical
  induction l using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, Finsupp.filter_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, Finsupp.filter_add, map_add]
  | single D c =>
    rw [Finsupp.linearCombination_single, map_smul, degreeComponent, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, vacuumGrading_vacuumClass, LinearMap.sub_apply,
      lowCoeffSum_C_mul_X_pow, lowCoeffSum_C_mul_X_pow]
    by_cases hD : D.degree = d
    · have h6 : D.ends.card < 6 * d + 6 ∧ ¬ D.ends.card < 6 * d := by
        rw [vacuum_degree] at hD; omega
      rw [if_pos h6.1, if_neg h6.2, sub_zero, Finsupp.filter_single_of_pos
        (fun D' : JacobiDiagram (.twist 0) Empty => D'.degree = d) hD,
        Finsupp.linearCombination_single]
    · have h6 : ¬ (D.ends.card < 6 * d + 6 ∧ ¬ D.ends.card < 6 * d) := by
        rw [vacuum_degree] at hD; omega
      rw [Finsupp.filter_single_of_neg
        (fun D' : JacobiDiagram (.twist 0) Empty => D'.degree = d) hD, map_zero]
      by_cases ha : D.ends.card < 6 * d + 6
      · have hb : D.ends.card < 6 * d := by tauto
        rw [if_pos ha, if_pos hb, sub_self, smul_zero]
      · have hb : ¬ D.ends.card < 6 * d := by omega
        rw [if_neg ha, if_neg hb, sub_zero, smul_zero]

/-- The degree `d` part vanishes on `D_{≥d+1}`.
Catalogue: qt-def-connected-part-a-conn-and-its-completion-conn. -/
theorem degreeComponent_eq_zero (d : ℕ) {a : JacobiAlgebra R Empty}
    (ha : a ∈ degreeIdeal R Empty (d + 1)) : degreeComponent R d a = 0 := by
  have h := Ideal.mem_span_singleton.1
    (Ideal.mem_comap.1 (degreeIdeal_le_comap_vacuumGrading R (d + 1) ha))
  have h1 : Polynomial.X ^ (6 * d + 6) ∣ vacuumGrading R a := by
    rw [show 6 * d + 6 = 6 * (d + 1) by ring]; exact h
  have h2 : Polynomial.X ^ (6 * d) ∣ vacuumGrading R a :=
    (pow_dvd_pow _ (by omega)).trans h1
  rw [degreeComponent, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.sub_apply,
    lowCoeffSum_eq_zero R _ h1, lowCoeffSum_eq_zero R _ h2, sub_zero]

/-- The low part `∑_{d<n}` of the degree parts of `a` is `a` modulo `D_{≥n}`.
Catalogue: qt-def-connected-part-a-conn-and-its-completion-conn. -/
theorem sum_degreeComponent_sub_mem (n : ℕ) (a : JacobiAlgebra R Empty) :
    a - ∑ d ∈ Finset.range n, degreeComponent R d a ∈ degreeIdeal R Empty n := by
  classical
  have ha : a ∈ Submodule.span R (Set.range (vacuumClass R)) := by
    rw [span_vacuumClass]; exact Submodule.mem_top
  obtain ⟨l, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 ha
  rw [← Finsupp.linearCombination_apply]
  have hsum : ∀ m, ∑ d ∈ Finset.range m, degreeComponent R d
      (Finsupp.linearCombination R (vacuumClass R) l) =
        Finsupp.linearCombination R (vacuumClass R) (l.filter fun D => D.degree < m) := by
    intro m
    induction m with
    | zero =>
      rw [Finset.sum_range_zero]
      symm
      convert map_zero (Finsupp.linearCombination R (vacuumClass R))
      ext D
      simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, degreeComponent_linearCombination, ← map_add]
      congr 1
      ext D
      simp only [Finsupp.add_apply, Finsupp.filter_apply]
      rcases lt_trichotomy D.degree m with h | h | h
      · simp [h, h.ne, Nat.lt_succ_of_lt h]
      · simp [h]
      · simp [h.ne', not_lt.2 h.le, show ¬ D.degree < m + 1 by omega]
  have hl : l - l.filter (fun D => D.degree < n) = l.filter (fun D => ¬ D.degree < n) :=
    sub_eq_iff_eq_add'.2 (Finsupp.filter_add_filter_not l _).symm
  rw [hsum, ← map_sub, hl, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Ideal.sum_mem _ fun D hD => ?_
  rw [Finsupp.support_filter, Finset.mem_filter] at hD
  exact Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨D, not_lt.1 hD.2, rfl⟩)

/-- `A(φ)^conn` is graded: the sum of its intersections with the degree parts of `A(φ)`.
Catalogue: qt-def-connected-part-a-conn-and-its-completion-conn. -/
theorem connectedPart_eq_iSup_inf_vacuumDegreePart :
    connectedPart R = ⨆ d, connectedPart R ⊓ vacuumDegreePart R d := by
  apply le_antisymm
  · rw [connectedPart, Submodule.span_le]
    rintro _ ⟨D, hD, rfl⟩
    refine Submodule.mem_iSup_of_mem D.degree ⟨Submodule.subset_span ⟨D, hD, rfl⟩, ?_⟩
    exact Submodule.subset_span ⟨D, rfl, rfl⟩
  · exact iSup_le fun _ => inf_le_left

/-- The degree `d` part of `A(φ)^conn` is the span of the connected non-empty diagrams of degree
`d`.
Catalogue: qt-def-connected-part-a-conn-and-its-completion-conn. -/
theorem connectedPart_inf_vacuumDegreePart (d : ℕ) :
    connectedPart R ⊓ vacuumDegreePart R d = connectedDegreePart R d := by
  classical
  apply le_antisymm
  · rintro x ⟨hxC, hxD⟩
    obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1 hxC
    obtain ⟨l', hl', hll'⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1 hxD
    have hfix : l'.filter (fun D => D.degree = d) = l' := by
      rw [Finsupp.filter_eq_self_iff]
      exact fun D hD =>
        (Finsupp.mem_supported R l').1 hl' (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hD))
    have hx := congrArg (degreeComponent R d) hll'
    rw [degreeComponent_linearCombination, degreeComponent_linearCombination, hfix, hll'] at hx
    rw [hx]
    refine (Finsupp.mem_span_image_iff_linearCombination R).2 ⟨_, ?_, rfl⟩
    rw [Finsupp.mem_supported] at hl ⊢
    intro D hD
    rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hD
    exact ⟨hl hD.1, hD.2⟩
  · rw [connectedDegreePart, Submodule.span_le]
    rintro _ ⟨D, hD, rfl⟩
    exact ⟨Submodule.subset_span ⟨D, hD.1, rfl⟩, Submodule.subset_span ⟨D, hD.2, rfl⟩⟩

/-- The degree `d` part of an element `x` of `Â(φ)`: the degree `d` part of any element of `A(φ)`
with the truncation `x_{d+1}` of `x`.
Catalogue: qt-def-connected-part-a-conn-and-its-completion-conn. -/
def completedDegreeComponent (d : ℕ) (x : VacuumJacobiAlgebra R) : JacobiAlgebra R Empty :=
  degreeComponent R d (Function.surjInv Ideal.Quotient.mk_surjective (x.1 (d + 1)))

/-- The degree `d` part of `x` is that of any element with the truncation `x_{d+1}`.
Catalogue: qt-def-connected-part-a-conn-and-its-completion-conn. -/
theorem completedDegreeComponent_eq (d : ℕ) (x : VacuumJacobiAlgebra R)
    (a : JacobiAlgebra R Empty) (ha : Ideal.Quotient.mk (degreeIdeal R Empty (d + 1)) a =
      x.1 (d + 1)) : completedDegreeComponent R d x = degreeComponent R d a := by
  have h : Ideal.Quotient.mk (degreeIdeal R Empty (d + 1))
      (Function.surjInv Ideal.Quotient.mk_surjective (x.1 (d + 1))) =
        Ideal.Quotient.mk (degreeIdeal R Empty (d + 1)) a := by
    rw [Function.surjInv_eq Ideal.Quotient.mk_surjective, ha]
  rw [completedDegreeComponent, ← sub_eq_zero, ← map_sub]
  exact degreeComponent_eq_zero R d (Ideal.Quotient.eq.1 h)

/-- `x ∈ Â(φ)^conn` exactly when every degree `d` part of `x` lies in the span of the connected
non-empty diagrams of degree `d`.
Catalogue: qt-def-connected-part-a-conn-and-its-completion-conn. -/
theorem mem_completedConnectedPart_iff_degreeComponent (x : VacuumJacobiAlgebra R) :
    x ∈ completedConnectedPart R ↔
      ∀ d, completedDegreeComponent R d x ∈ connectedDegreePart R d := by
  classical
  rw [mem_completedConnectedPart_iff]
  constructor
  · intro hx d
    obtain ⟨c, hc, hcx⟩ := hx (d + 1)
    rw [AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk] at hcx
    rw [completedDegreeComponent_eq R d x c hcx, ← connectedPart_inf_vacuumDegreePart]
    obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1 hc
    rw [degreeComponent_linearCombination]
    refine ⟨(Finsupp.mem_span_image_iff_linearCombination R).2 ⟨_, ?_, rfl⟩,
      (Finsupp.mem_span_image_iff_linearCombination R).2 ⟨_, ?_, rfl⟩⟩
    · rw [Finsupp.mem_supported] at hl ⊢
      intro D hD
      rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hD
      exact hl hD.1
    · rw [Finsupp.mem_supported]
      intro D hD
      rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hD
      exact hD.2
  · intro hx n
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.1 n)
    have hd : ∀ d ∈ Finset.range n, completedDegreeComponent R d x = degreeComponent R d a := by
      intro d hd
      apply completedDegreeComponent_eq
      have h := x.2 (d + 1) n (by rw [Finset.mem_range] at hd; omega)
      rw [← ha, Ideal.Quotient.factor_mk] at h
      exact h
    refine ⟨∑ d ∈ Finset.range n, completedDegreeComponent R d x, ?_, ?_⟩
    · refine Submodule.sum_mem _ fun d _ => ?_
      have h := hx d
      rw [← connectedPart_inf_vacuumDegreePart] at h
      exact h.1
    · rw [AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, ← ha, Finset.sum_congr rfl hd,
        eq_comm, Ideal.Quotient.eq]
      exact sum_degreeComponent_sub_mem R n a

end JacobiAlgebra

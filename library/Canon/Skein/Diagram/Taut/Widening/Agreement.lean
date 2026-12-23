import Canon.Skein.Diagram.Taut
import Mathlib.Topology.Instances.AddCircle.Defs

namespace CurveDiagram

open Set

/-- The point of `X` named by `s` on `c`: on an arc `s` itself, as a real (in `[0, 1]` by
`WeakSegment.uIcc_subset_Icc_of_arc`); on a loop its class in `ℝ/ℤ`. -/
noncomputable def toX {α β : Type*} : α ⊕ β → ℝ → (α × ℝ) ⊕ (β × AddCircle (1 : ℝ))
  | .inl i, s => .inl (i, s)
  | .inr j, s => .inr (j, (s : AddCircle (1 : ℝ)))

/-- A closed parameter interval maps injectively into `ℝ/ℤ` exactly when it is shorter than `1`. -/
theorem injOn_coe_addCircle_uIcc_iff (s t : ℝ) :
    InjOn (fun x : ℝ ↦ (x : AddCircle (1 : ℝ))) (uIcc s t) ↔ |t - s| < 1 := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hlen : max s t - min s t = |t - s| := max_sub_min_eq_abs s t
  constructor
  · intro h
    by_contra hge
    rw [not_lt] at hge
    have hm : min s t ∈ uIcc s t := ⟨le_rfl, min_le_max⟩
    have hm1 : min s t + 1 ∈ uIcc s t := ⟨by linarith, by linarith⟩
    have := h hm hm1 (AddCircle.coe_add_period (1 : ℝ) (min s t)).symm
    linarith
  · intro hlt x hx y hy hxy
    have hsub : uIcc s t ⊆ Ico (min s t) (min s t + 1) := fun z hz ↦
      ⟨hz.1, lt_of_le_of_lt hz.2 (by linarith)⟩
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (hsub hx) (hsub hy)).1 hxy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} (D : CurveDiagram I S P)

/-- The printed segment on the component `c` from the parameter `s` to the parameter `t`: `s` and
`t` are distinct parameters in the domain of `c`, the projection `toX c` is injective on the
interval between them, and each endpoint either lies over a crossing or, on an arc component,
is an endpoint `0` or `1` of the arc.
See more: Thurston, Positive basis for surface skein algebras, Definition 2.7 (segment). -/
def IsPrintedSegment (c : Fin D.nA ⊕ Fin D.nL) (s t : ℝ) : Prop :=
  s ∈ dom c ∧ t ∈ dom c ∧ s ≠ t ∧ InjOn (toX c) (uIcc s t) ∧
    (D.path c s ∈ D.cross ∨ c.isLeft ∧ (s = 0 ∨ s = 1)) ∧
    (D.path c t ∈ D.cross ∨ c.isLeft ∧ (t = 0 ∨ t = 1))

variable {D}

namespace WeakSegment

/-- On a loop component, the parameter interval of a weak segment maps injectively into `ℝ/ℤ`,
and into `X`, exactly when it is less than once round. -/
theorem injOn_toX_iff_of_loop (σ : D.WeakSegment) {j : Fin D.nL} (hj : σ.comp = .inr j) :
    (InjOn (fun x : ℝ ↦ (x : AddCircle (1 : ℝ))) (uIcc σ.src σ.tgt) ↔ |σ.tgt - σ.src| < 1) ∧
      (InjOn (toX σ.comp) (uIcc σ.src σ.tgt) ↔ |σ.tgt - σ.src| < 1) := by
  refine ⟨injOn_coe_addCircle_uIcc_iff _ _, ?_⟩
  rw [← injOn_coe_addCircle_uIcc_iff, hj]
  refine ⟨fun h x hx y hy hxy ↦ h hx hy ?_, fun h x hx y hy hxy ↦ h hx hy ?_⟩
  · simp only [toX, hxy]
  · simpa only [toX, Sum.inr.injEq, Prod.mk.injEq, true_and] using hxy

/-- On an arc component, the parameter interval of a weak segment lies in `[0, 1]`. -/
theorem uIcc_subset_Icc_of_arc (σ : D.WeakSegment) {i : Fin D.nA} (hi : σ.comp = .inl i) :
    uIcc σ.src σ.tgt ⊆ Icc 0 1 := by
  have hs := σ.src_mem
  have ht := σ.tgt_mem
  rw [hi] at hs ht
  exact uIcc_subset_Icc hs ht

/-- On an arc component, the parameter interval of a weak segment maps injectively into `X`. -/
theorem injOn_toX_of_arc (σ : D.WeakSegment) {i : Fin D.nA} (hi : σ.comp = .inl i) :
    InjOn (toX σ.comp) (uIcc σ.src σ.tgt) := by
  rw [hi]
  intro x _ y _ hxy
  simpa only [toX, Sum.inl.injEq, Prod.mk.injEq, true_and] using hxy

/-- A weak segment is a segment exactly when its parameter interval maps injectively into `X`. -/
theorem isSegment_iff_injOn_toX (σ : D.WeakSegment) :
    σ.IsSegment ↔ InjOn (toX σ.comp) (uIcc σ.src σ.tgt) := by
  rcases hc : σ.comp with i | j
  · simp only [IsSegment, hc, Sum.isLeft_inl, true_or, true_iff]
    exact hc ▸ σ.injOn_toX_of_arc hc
  · simp only [IsSegment, hc, Sum.isLeft_inr, Bool.false_eq_true, false_or]
    rw [← hc]
    exact (σ.injOn_toX_iff_of_loop hc).2.symm

/-- A weak segment is a segment exactly when its data form a printed segment. -/
theorem isSegment_iff_isPrintedSegment (σ : D.WeakSegment) :
    σ.IsSegment ↔ D.IsPrintedSegment σ.comp σ.src σ.tgt := by
  rw [isSegment_iff_injOn_toX]
  exact ⟨fun h ↦ ⟨σ.src_mem, σ.tgt_mem, σ.src_ne_tgt, h, σ.isSegmentEnd_src,
    σ.isSegmentEnd_tgt⟩, fun h ↦ h.2.2.2.1⟩

/-- A weak segment once round a loop component is not a segment. -/
theorem not_isSegment_of_abs_eq_one (σ : D.WeakSegment) {j : Fin D.nL} (hj : σ.comp = .inr j)
    (h : |σ.tgt - σ.src| = 1) : ¬ σ.IsSegment := by
  simp only [IsSegment, hj, Sum.isLeft_inr, Bool.false_eq_true, false_or, h, lt_irrefl,
    not_false_eq_true]

/-- On a loop, shifting a parameter by an integer names the same point of `X`. -/
theorem toX_add_intCast_of_loop (σ : D.WeakSegment) {j : Fin D.nL} (hj : σ.comp = .inr j)
    (n : ℤ) (x : ℝ) : toX σ.comp (x + n) = toX σ.comp x := by
  have hn : ((n : ℝ) : AddCircle (1 : ℝ)) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨n, by simp⟩
  rw [hj]
  simp only [toX, Sum.inr.injEq, Prod.mk.injEq, true_and]
  rw [AddCircle.coe_add, hn, add_zero]

end WeakSegment

/-- The data of a printed segment are exactly those of a weak segment that is a segment. -/
theorem isPrintedSegment_iff (c : Fin D.nA ⊕ Fin D.nL) (s t : ℝ) :
    D.IsPrintedSegment c s t ↔
      ∃ σ : D.WeakSegment, σ.comp = c ∧ σ.src = s ∧ σ.tgt = t ∧ σ.IsSegment := by
  constructor
  · rintro h
    refine ⟨⟨c, s, t, h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, rfl, rfl, rfl, ?_⟩
    exact (WeakSegment.isSegment_iff_isPrintedSegment _).2 h
  · rintro ⟨σ, rfl, rfl, rfl, h⟩
    exact σ.isSegment_iff_isPrintedSegment.1 h

end CurveDiagram

/-
Tests for the attachment of handles.
-/
import Canon.Lemmas.Kirby.Trace
import Canon.Published2.HandleAttachment.Basic
import Canon.Skein.Relative
import Mathlib.Analysis.Complex.Norm

/-!
# Tests for the attachment of handles

The trace of a framed link is the 4-ball with 2-handles attached, and the boundary after attaching
them is the surgered sphere. The result of attaching handles is determined by the attaching maps,
and it is the quotient space that they glue together.
-/

namespace Published2.HandleAttachment.Sanity

open Metric Set Topology
open scoped Manifold ContDiff

variable {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W] {B X Y : Type*}
  [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
  {φ : Fin n → sphere (0 : V) 1 × closedBall (0 : W) 1 → B} {b : B → X}
  {η : Fin n → closedBall (0 : V) 1 × closedBall (0 : W) 1 → X} {N : Set B}

/-- The attaching maps of the trace of the tubes `t i`, as maps to the ball. -/
def traceMaps {m : ℕ}
    (t : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (i : Fin m) (p : sphere (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :
    closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨t i (⟨p.1.1, p.1.2⟩, p.2), sphere_subset_closedBall (t i (⟨p.1.1, p.1.2⟩, p.2)).2⟩

/-- Example. The trace of disjoint tubes is the 4-ball with a 2-handle attached along every tube. -/
theorem isAttachment_trace {m : ℕ}
    (t : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (ht : ∀ i, Continuous (t i)) (hinj : ∀ i j p q, t i p = t j q → i = j ∧ p = q) :
    IsAttachment (traceMaps t) (Kirby.Trace.ball t) (Kirby.Trace.handle t) {x | ‖x.1‖ = 1} := by
  have hT := Kirby.Trace.t2Space t ht
  have hh : ∀ i j p q, Kirby.Trace.handle t i p = Kirby.Trace.handle t j q → i = j ∧ p = q := by
    intro i j p q h
    rcases (Kirby.Trace.handle_eq_handle_iff t).1 h with h | ⟨hp, hq, h⟩
    · exact h
    · rw [Kirby.Trace.attach_of_norm_eq_one t hp, Kirby.Trace.attach_of_norm_eq_one t hq,
        Subtype.mk.injEq, Subtype.coe_inj] at h
      obtain ⟨h1, h2⟩ := hinj _ _ _ _ h
      obtain ⟨h2, h3⟩ := Prod.mk.inj h2
      exact ⟨h1, Prod.ext (Subtype.ext (congrArg (fun z : Circle => (z : ℂ)) h2)) h3⟩
  refine ⟨Kirby.Trace.isClosedEmbedding_ball t ht, fun i => (Kirby.Trace.continuous_handle t i
    ).isClosedEmbedding fun p q h => (hh i i p q h).2, fun i p => mem_sphere_zero_iff_norm.1
    (t i (⟨p.1.1, p.1.2⟩, p.2)).2, fun i x y => (Kirby.Trace.ball_tube t i ⟨x.1, x.2⟩ y).symm,
    fun i p z h => ((Kirby.Trace.ball_eq_handle_iff t).1 h.symm).1,
    fun i j hij => disjoint_left.2 ?_, eq_univ_of_forall fun p => ?_⟩
  · rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hij (hh _ _ _ _ hq).1.symm
  · rcases Kirby.Trace.exists_ball_or_handle t p with h | ⟨i, h⟩
    · exact Or.inl h
    · exact Or.inr (mem_iUnion.2 ⟨i, h⟩)

/-- Example. The boundary of the 4-ball after attaching 2-handles is the surgered sphere. -/
theorem newBoundary_trace {m : ℕ}
    (t : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    newBoundary (traceMaps t) (Kirby.Trace.ball t) (Kirby.Trace.handle t) {x | ‖x.1‖ = 1} =
      Kirby.Trace.surgeredSphere t := by
  have key : ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (z : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1), x.1 = z.1 → (x ∈ Kirby.Trace.exterior t ↔
        z ∉ ⋃ i, traceMaps t i '' {p | ‖(p.2 : ℂ)‖ < 1}) := fun x z hxz => by
    simp only [mem_iUnion, not_exists]
    refine ⟨fun hx i ⟨p, hp, hz⟩ => hx i ⟨p.1.1, p.1.2⟩ p.2 hp (Subtype.ext ?_),
      fun hz i a c hc hx => hz i ⟨(⟨a.1, a.2⟩, c), hc, Subtype.ext ?_⟩⟩
    · exact (Subtype.ext_iff.1 hz).trans hxz.symm
    · exact (Subtype.ext_iff.1 hx).trans hxz
  refine congrArg (· ∪ _) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
    exact ⟨⟨z.1, mem_sphere_zero_iff_norm.2 hz⟩, (key _ z rfl).2 hz', rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z.1, sphere_subset_closedBall z.2⟩,
      ⟨mem_sphere_zero_iff_norm.1 z.2, (key z ⟨z.1, sphere_subset_closedBall z.2⟩ rfl).1 hz⟩, rfl⟩

/-- Value. A point of a handle is a point of `B` exactly if the attaching map sends it there. -/
theorem handle_eq_base_iff (h : IsAttachment φ b η N) {i : Fin n}
    {p : closedBall (0 : V) 1 × closedBall (0 : W) 1} {z : B} :
    η i p = b z ↔ ∃ hp : ‖(p.1 : V)‖ = 1, φ i (⟨p.1, mem_sphere_zero_iff_norm.2 hp⟩, p.2) = z := by
  refine ⟨fun hz => ⟨h.norm_eq_one i p z hz, h.isClosedEmbedding_base.injective ?_⟩, ?_⟩
  · rw [← h.glue, ← hz]
  · rintro ⟨hp, rfl⟩
    rw [← h.glue]

/-- Value. The handles are embedded and disjoint. -/
theorem handle_eq_handle_iff (h : IsAttachment φ b η N) {i j : Fin n}
    {p q : closedBall (0 : V) 1 × closedBall (0 : W) 1} : η i p = η j q ↔ i = j ∧ p = q := by
  refine ⟨fun hpq => ?_, fun ⟨hi, hp⟩ => by rw [hi, hp]⟩
  by_cases hij : i = j
  · subst hij
    exact ⟨rfl, (h.isClosedEmbedding_handle i).injective hpq⟩
  · exact absurd ⟨q, hpq.symm⟩ (disjoint_left.1 (h.disjoint hij) ⟨p, rfl⟩)

/-- Value. The points of the old boundary that are in the new one: an attaching region loses its
interior. -/
theorem base_mem_newBoundary_iff (h : IsAttachment φ b η N) (z : B) :
    b z ∈ newBoundary φ b η N ↔ z ∈ N ∧ ∀ i p, φ i p = z → ‖(p.2 : W)‖ = 1 := by
  constructor
  · rintro (⟨w, ⟨hw, hw'⟩, hwz⟩ | hz)
    · obtain rfl := h.isClosedEmbedding_base.injective hwz
      refine ⟨hw, fun i p hp =>
        le_antisymm (mem_closedBall_zero_iff.1 p.2.2) (not_lt.1 fun hlt => ?_)⟩
      exact hw' (mem_iUnion.2 ⟨i, p, hlt, hp⟩)
    · obtain ⟨i, p, hp, hz⟩ := mem_iUnion.1 hz
      obtain ⟨hp1, rfl⟩ := (handle_eq_base_iff h).1 hz
      refine ⟨h.mem_boundary _ _, fun j q hq => ?_⟩
      have := (h.glue j q.1 q.2).trans ((congrArg b hq).trans (h.glue i _ _).symm)
      obtain ⟨-, h2⟩ := (handle_eq_handle_iff h).1 this
      rw [(Prod.mk.inj h2).2]
      exact hp
  · rintro ⟨hz, hz'⟩
    refine Or.inl ⟨z, ⟨hz, fun h => ?_⟩, rfl⟩
    obtain ⟨i, p, hp, h⟩ := mem_iUnion.1 h
    exact hp.ne (hz' i p h)

/-- The map of the disjoint union of `B` and the handles. -/
def glueMap (b : B → X) (η : Fin n → closedBall (0 : V) 1 × closedBall (0 : W) 1 → X) :
    B ⊕ Fin n × closedBall (0 : V) 1 × closedBall (0 : W) 1 → X :=
  Sum.elim b fun p => η p.1 p.2

/-- Property. The space is the quotient of the disjoint union of `B` and the handles. -/
theorem isQuotientMap_glueMap (h : IsAttachment φ b η N) : IsQuotientMap (glueMap b η) := by
  refine IsClosedMap.isQuotientMap (h.isClosedEmbedding_base.isClosedMap.sumElim fun C hC => ?_)
    (h.isClosedEmbedding_base.continuous.sumElim
      (continuous_prod_of_discrete_left.2 fun i => (h.isClosedEmbedding_handle i).continuous))
    fun x => ?_
  · have : (fun p : Fin n × closedBall (0 : V) 1 × closedBall (0 : W) 1 => η p.1 p.2) '' C =
        ⋃ i, η i '' (Prod.mk i ⁻¹' C) := by
      ext x
      simp only [mem_image, Prod.exists, mem_iUnion, mem_preimage]
    rw [this]
    exact isClosed_iUnion_of_finite fun i =>
      (h.isClosedEmbedding_handle i).isClosedMap _ (hC.preimage (Continuous.prodMk_right i))
  · rcases h.union.ge (mem_univ x) with ⟨z, hz⟩ | hx
    · exact ⟨.inl z, hz⟩
    · obtain ⟨i, p, hp⟩ := mem_iUnion.1 hx
      exact ⟨.inr ⟨i, p⟩, hp⟩

/-- Property. The attaching maps determine the result up to homeomorphism. -/
theorem exists_homeomorph {b' : B → Y}
    {η' : Fin n → closedBall (0 : V) 1 × closedBall (0 : W) 1 → Y}
    (h : IsAttachment φ b η N) (h' : IsAttachment φ b' η' N) :
    ∃ e : X ≃ₜ Y, (∀ z, e (b z) = b' z) ∧ ∀ i p, e (η i p) = η' i p := by
  have key : ∀ x y, glueMap b η x = glueMap b η y ↔ glueMap b' η' x = glueMap b' η' y := by
    rintro (z | ⟨i, p⟩) (w | ⟨j, q⟩)
    · exact h.isClosedEmbedding_base.injective.eq_iff.trans
        h'.isClosedEmbedding_base.injective.eq_iff.symm
    · exact eq_comm.trans
        (((handle_eq_base_iff h).trans (handle_eq_base_iff h').symm).trans eq_comm)
    · exact (handle_eq_base_iff h).trans (handle_eq_base_iff h').symm
    · exact (handle_eq_handle_iff h).trans (handle_eq_handle_iff h').symm
  have he : ∀ x, (isQuotientMap_glueMap h).homeomorphOfKerEq (isQuotientMap_glueMap h') key
      (glueMap b η x) = glueMap b' η' x := fun x =>
    (key _ _).1 (Function.surjInv_eq (isQuotientMap_glueMap h).surjective _)
  exact ⟨_, fun z => he (.inl z), fun i p => he (.inr (i, p))⟩

/-- Property. A closed region of a 3-manifold with a 2-handle `D² × [-1, 1]` of the manifold
attached is the result of attaching a 2-handle to the region, whose boundary is its frontier. -/
theorem exists_isAttachment_of_isTwoHandleAttachment {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] {N h γ N' : Set M}
    (hN : IsClosed N) (hh : Skein.IsTwoHandleAttachment I N h γ N') :
    ∃ (φ : Fin 1 → sphere (0 : ℂ) 1 × closedBall (0 : ℝ) 1 → N)
      (η : Fin 1 → closedBall (0 : ℂ) 1 × closedBall (0 : ℝ) 1 → N'),
      IsAttachment φ (inclusion (hh.2 ▸ subset_union_left)) η {x | x.1 ∈ frontier N} := by
  obtain ⟨⟨-, η, hη, -, hinj, rfl, hmeet, -⟩, rfl⟩ := hh
  let e : closedBall (0 : ℂ) 1 × closedBall (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 3) := fun p =>
    !₂[p.1.1.re, p.1.1.im, p.2.1]
  have hnorm : ∀ p, e p 0 * e p 0 + e p 1 * e p 1 = ‖(p.1 : ℂ)‖ ^ 2 := fun p => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rfl
  have he : ∀ p, e p ∈ Skein.standardHandle := fun p =>
    ⟨(hnorm p).trans_le (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 p.1.2)),
      mem_closedBall_zero_iff.1 p.2.2⟩
  have hann : ∀ p, ‖(p.1 : ℂ)‖ = 1 ↔ e p 0 * e p 0 + e p 1 * e p 1 = 1 ∧ |e p 2| ≤ 1 := fun p => by
    rw [hnorm, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, and_iff_left (he p).2]
  have hec : Continuous e := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)
    · exact Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)
    · exact continuous_subtype_val.comp continuous_snd
  have hei : Function.Injective e := fun p q h => Prod.ext
    (Subtype.ext (Complex.ext (congrArg (· 0) h) (congrArg (· 1) h)))
    (Subtype.ext (congrArg (· 2) h))
  refine ⟨fun _ p => ⟨η (e (⟨p.1, sphere_subset_closedBall p.1.2⟩, p.2)), (hmeet.ge
    ⟨_, (hann (⟨p.1, sphere_subset_closedBall p.1.2⟩, p.2)).1 (mem_sphere_zero_iff_norm.1 p.1.2),
      rfl⟩).2⟩, fun _ p => ⟨η (e p), Or.inr ⟨_, he p, rfl⟩⟩,
    .inclusion _ (hN.preimage continuous_subtype_val), fun _ => ?_, fun _ p => ?_, fun _ _ _ => rfl,
    fun _ p z hz => (hann p).2 ?_, fun i j hij => absurd (Subsingleton.elim i j) hij, ?_⟩
  · refine Continuous.isClosedEmbedding (Continuous.subtype_mk
      (hη.continuousOn.comp_continuous hec he) _) fun p q hpq => hei (hinj (he p) (he q) ?_)
    exact Subtype.ext_iff.1 hpq
  · -- the points of the handle near the attaching region lie outside of the given region
    let c (r : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[r * p.1.1.re, r * p.1.1.im, p.2.1]
    have hcn (r : ℝ) : c r 0 * c r 0 + c r 1 * c r 1 = r ^ 2 := by
      have := (Complex.sq_norm p.1.1).symm
      rw [mem_sphere_zero_iff_norm.1 p.1.2, Complex.normSq_apply] at this
      show r * p.1.1.re * (r * p.1.1.re) + r * p.1.1.im * (r * p.1.1.im) = r ^ 2
      linear_combination r ^ 2 * this
    have hch : MapsTo c (Icc 0 1) Skein.standardHandle := fun r hr =>
      ⟨(hcn r).trans_le (pow_le_one₀ hr.1 hr.2), mem_closedBall_zero_iff.1 p.2.2⟩
    have hcc : Continuous c := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      exacts [continuous_id.mul continuous_const, continuous_id.mul continuous_const,
        continuous_const]
    have hη1 : η (c 1) = η (e (⟨p.1, sphere_subset_closedBall p.1.2⟩, p.2)) := by
      simp only [c, e, one_mul]
    have hmem := ((hη.continuousOn.comp hcc.continuousOn hch 1 ⟨zero_le_one, le_rfl⟩).mono
      Ico_subset_Icc_self).mem_closure_image (by rw [closure_Ico zero_ne_one]; simp)
    rw [Function.comp_apply, hη1] at hmem
    rw [mem_ofPred_eq, hN.frontier_eq]
    refine ⟨Subtype.prop _, fun hint => ?_⟩
    obtain ⟨_, hr', r, hr, rfl⟩ := mem_closure_iff.1 hmem _ isOpen_interior hint
    obtain ⟨q, hq, hqr⟩ := hmeet.le ⟨⟨_, hch ⟨hr.1, hr.2.le⟩, rfl⟩, interior_subset hr'⟩
    have hqc : q = c r := hinj ⟨hq.1.le, hq.2⟩ (hch ⟨hr.1, hr.2.le⟩) hqr
    have := (hcn r).symm.trans (hqc ▸ hq.1)
    nlinarith [hr.1, hr.2]
  · have hz' : η (e p) = z.1 := Subtype.ext_iff.1 hz
    obtain ⟨q, hq, hqp⟩ := hmeet.le ⟨⟨_, he p, rfl⟩, hz' ▸ z.2⟩
    have : q = e p := hinj ⟨hq.1.le, hq.2⟩ (he p) hqp
    exact this ▸ hq
  · refine eq_univ_of_forall fun x => ?_
    rcases x.2 with hx | ⟨q, hq, hqx⟩
    · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
    · have h1 : ‖(⟨q 0, q 1⟩ : ℂ)‖ ≤ 1 := by
        rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
        exact hq.1
      refine Or.inr (mem_iUnion.2 ⟨0, (⟨⟨q 0, q 1⟩, mem_closedBall_zero_iff.2 h1⟩,
        ⟨q 2, mem_closedBall_zero_iff.2 hq.2⟩), Subtype.ext (Eq.trans (congrArg η ?_) hqx)⟩)
      ext i
      fin_cases i <;> rfl

/-- Example. Handles of index zero have no attaching region: they are new components. -/
theorem disjoint_of_subsingleton [Subsingleton V] (h : IsAttachment φ b η N) (i : Fin n) :
    Disjoint (range b) (range (η i)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨z, rfl⟩ ⟨p, hp⟩
  have := h.norm_eq_one i p z hp
  simp [Subsingleton.elim (p.1 : V) 0] at this

/-- Value. Without handles the space does not change. -/
theorem isHomeomorph_of_isEmpty
    {φ : Fin 0 → sphere (0 : V) 1 × closedBall (0 : W) 1 → B}
    {η : Fin 0 → closedBall (0 : V) 1 × closedBall (0 : W) 1 → X} (h : IsAttachment φ b η N) :
    IsHomeomorph b := by
  refine isHomeomorph_iff_isEmbedding_surjective.2 ⟨h.isClosedEmbedding_base.isEmbedding, ?_⟩
  simpa [← range_eq_univ] using h.union

/-- Non-example. The space itself is not the result of attaching a handle to it. -/
theorem not_isAttachment_id (φ : Fin 1 → sphere (0 : V) 1 × closedBall (0 : W) 1 → B)
    (η : Fin 1 → closedBall (0 : V) 1 × closedBall (0 : W) 1 → B) : ¬ IsAttachment φ id η N :=
  fun h => by
    have := h.norm_eq_one 0 (⟨0, by simp⟩, ⟨0, by simp⟩) _ rfl
    simp at this

end Published2.HandleAttachment.Sanity

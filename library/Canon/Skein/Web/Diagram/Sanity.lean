/-
Laws and examples of diagrams with crossings and of the moves between them.
-/
import Canon.Combinatorics.LabeledGraph.Crossing
import Canon.Lemmas.Skein.Web.DoubleKinkModel
import Canon.Lemmas.Skein.Web.KinkModel
import Canon.Lemmas.Skein.Web.MoveModelFacts
import Canon.Skein.Web.Diagram
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Diagrams with crossings: tests

Laws: a crossing is four-valent with four different tangents; local moves can be read backwards;
the counts of crossings changed by each move.

Examples in the plane: an oriented crossing and a pattern that is no crossing; a crossing change,
which is a local move but no Reidemeister move; the kink and the pair of kinks of either signs;
the triangle, whose move is RIII unless the levels are cyclic; the fork with and without its
crossing, which is move V; the strand pushed across a univalent vertex over or under, which is
move `V_{k,l}`.
-/

namespace LabeledManifoldGraph.WithCrossings

open Set Metric
open scoped Manifold ContDiff

section Laws

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {Λ : Type*} {τ : Λ → Λ} (D : WithCrossings I M τ)

/-- A crossing is four-valent. -/
theorem valence_eq_four {x : M} (hx : x ∈ D.X) : D.valence x = 4 := by
  classical
  have h1 := D.card_strand x hx true
  have h2 := D.card_strand x hx false
  simp only [ManifoldGraph.valence, Nat.card_eq_fintype_card, Fintype.card_subtype] at h1 h2 ⊢
  rw [← Finset.card_filter_add_card_filter_not (fun p => D.over p = true),
    Finset.filter_filter, Finset.filter_filter]
  simp only [Bool.not_eq_true]
  rw [h1, h2]

/-- The tangent at an end of an edge does not vanish. -/
theorem outwardTangent_ne_zero (p : Fin D.nE × Bool) :
    ManifoldGraph.outwardTangent I (D.edge p.1) p.2 ≠ 0 := by
  unfold ManifoldGraph.outwardTangent
  refine smul_ne_zero (by split_ifs <;> norm_num) fun h0 => ?_
  exact D.mfderivWithin_edge_ne_zero p.1 (if p.2 then 1 else 0) (by split_ifs <;> simp)
    (ContinuousLinearMap.ext_ring h0)

/-- The four ends at a crossing leave in four different directions: no tangent is a positive
multiple of another. -/
theorem outwardTangent_ne_pos_smul (p q : Fin D.nE × Bool) (hpq : p ≠ q) (hx : D.endPt p ∈ D.X)
    (he : D.endPt q = D.endPt p) {c : ℝ} (hc : 0 < c) :
    ManifoldGraph.outwardTangent I (D.edge q.1) q.2 ≠
      c • ManifoldGraph.outwardTangent I (D.edge p.1) p.2 := by
  intro h
  by_cases ho : D.over q = D.over p
  · obtain ⟨⟨d, hd, hd'⟩, -⟩ := D.opposite p q hpq hx he ho
    rw [h] at hd'
    rcases smul_eq_zero.1 (show (c - d) • _ = (0 : E) by rw [sub_smul, hd', sub_self]) with h0 | h0
    · linarith
    · exact D.outwardTangent_ne_zero p h0
  · have hli := LinearIndependent.pair_iff.1 (D.transverse p q hx he ho) (-c) 1
      (by rw [neg_smul, one_smul, h, neg_add_cancel])
    exact one_ne_zero hli.2

/-- When the labels of the two directions of an edge differ, a strand is oriented through the
crossing: it does not arrive at both of its ends. -/
theorem label_ne_of_sameStrand (hτ : ∀ l, τ l ≠ l) (p q : Fin D.nE × Bool) (hpq : p ≠ q)
    (hx : D.endPt p ∈ D.X) (he : D.endPt q = D.endPt p) (ho : D.over q = D.over p) :
    D.label (.inl p.1) p.2 ≠ D.label (.inl q.1) q.2 := by
  rw [(D.opposite p q hpq hx he ho).2, D.label_not]
  exact hτ _

/-- No crossing lies on the boundary. -/
theorem X_inter_boundary : D.X ∩ I.boundary M = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx => (D.X_subset hx.1).2 hx.2

/-- A graph without vertices has no crossings. -/
theorem X_eq_empty_of_V_eq_empty (h : D.V = ∅) : D.X = ∅ :=
  Set.subset_empty_iff.1 fun _ hx => h ▸ (D.X_subset hx).1

/-- Equal points of the strands lie over equal points. -/
theorem path_eq_of_mk_eq {a b : (Fin D.nE ⊕ Fin D.nC) × ℝ}
    (h : (Quot.mk _ a : D.Strands) = Quot.mk _ b) : D.path a.1 a.2 = D.path b.1 b.2 :=
  congrArg (Quot.lift (fun a : (Fin D.nE ⊕ Fin D.nC) × ℝ => D.path a.1 a.2)
    fun _ _ h => h.2.2.1) h

/-- A piece passes through a crossing at ends of edges only. -/
theorem exists_end_of_mem_X {c : Fin D.nE ⊕ Fin D.nC} {t : ℝ} (ht : t ∈ D.dom c)
    (hX : D.path c t ∈ D.X) :
    ∃ p : Fin D.nE × Bool, (c, t) = (.inl p.1, if p.2 then 1 else 0) := by
  rcases c with i | j
  · rcases eq_or_lt_of_le ht.1 with h0 | h0
    · exact ⟨(i, false), by simp [← h0]⟩
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · exact ⟨(i, true), by simp [h1]⟩
    exact absurd (Or.inl (D.X_subset hX).1) (D.cell_notMem (.inl i) t ⟨h0, h1⟩)
  · exfalso
    have hc := D.cell_notMem (.inr j) (Int.fract t) ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    have he : D.loop j (Int.fract t) = D.loop j t := by
      rw [Int.fract, ← mul_one (⌊t⌋ : ℝ)]
      exact (D.periodic_loop j).sub_int_mul_eq _
    exact hc (Or.inl (show D.loop j (Int.fract t) ∈ D.V by rw [he]; exact (D.X_subset hX).1))

/-- The strands keep the upper and the lower strand apart at a crossing. -/
theorem endLift_ne_of_over_ne (p q : Fin D.nE × Bool) (hp : D.endPt p ∈ D.X)
    (ho : D.over p ≠ D.over q) : D.endLift p ≠ D.endLift q := by
  classical
  let f : (Fin D.nE ⊕ Fin D.nC) × ℝ → Option Bool := fun a =>
    if D.path a.1 a.2 ∈ D.X then
      Sum.elim (fun i => some (D.over (i, decide (a.2 = 1)))) (fun _ => none) a.1 else none
  have hend : ∀ r : Fin D.nE × Bool, D.endPt r ∈ D.X →
      f (.inl r.1, if r.2 then 1 else 0) = some (D.over r) := by
    rintro ⟨i, b⟩ hr
    change D.path (.inl i) (if b then 1 else 0) ∈ D.X at hr
    simp only [f, if_pos hr, Sum.elim_inl]
    cases b <;> simp
  have hf : ∀ a b, D.SameStrandPoint a b → f a = f b := by
    rintro ⟨c, s⟩ ⟨c', s'⟩ ⟨hs, hs', he, hX⟩
    by_cases hm : D.path c' s' ∈ D.X
    · obtain ⟨a, ha⟩ := D.exists_end_of_mem_X hs (he ▸ hm)
      obtain ⟨b, hb⟩ := D.exists_end_of_mem_X hs' hm
      have hab := hX a b ha hb (he ▸ hm)
      rw [Prod.mk.injEq] at ha hb
      obtain ⟨rfl, rfl⟩ := ha
      obtain ⟨rfl, rfl⟩ := hb
      have ha' : D.endPt a ∈ D.X := by
        change D.path (.inl a.1) _ ∈ D.X
        rw [he]; exact hm
      rw [hend a ha', hend b hm, hab]
    · have hm' : D.path c s ∉ D.X := by rw [he]; exact hm
      simp only [f, if_neg hm, if_neg hm']
  intro h
  have hq : D.endPt q ∈ D.X := by
    have h1 : D.endPt p = D.endPt q := D.path_eq_of_mk_eq h
    rwa [← h1]
  have h' : f _ = f _ := congrArg (Quot.lift f hf) h
  rw [hend p hp, hend q hq] at h'
  exact ho (Option.some.inj h')

/-- Two ends at one point that is no crossing, or with one mark, are one point of the strands. -/
theorem endLift_eq (p q : Fin D.nE × Bool) (he : D.endPt p = D.endPt q)
    (ho : D.endPt p ∈ D.X → D.over p = D.over q) : D.endLift p = D.endLift q := by
  refine Quot.sound ⟨?_, ?_, he, ?_⟩
  · cases p.2 <;> exact ⟨by norm_num, by norm_num⟩
  · cases q.2 <;> exact ⟨by norm_num, by norm_num⟩
  · intro p' q' hp hq hX
    have key : ∀ r r' : Fin D.nE × Bool,
        ((Sum.inl r.1 : Fin D.nE ⊕ Fin D.nC), if r.2 then (1 : ℝ) else 0) =
          (Sum.inl r'.1, if r'.2 then 1 else 0) → r = r' := by
      rintro ⟨i, b⟩ ⟨i', b'⟩ h
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      obtain ⟨rfl, h⟩ := h
      cases b <;> cases b' <;> simp at h ⊢
    rw [← key p p' hp, ← key q q' hq]
    exact ho hX

/-- Being joined is symmetric. -/
theorem JoinedIn.symm {K : Set M} {a b : D.Strands} (h : D.JoinedIn K a b) : D.JoinedIn K b a :=
  let ⟨S, hS, ha, hb, h⟩ := h
  ⟨S, hS, hb, ha, h⟩

/-- Being joined is transitive. -/
theorem JoinedIn.trans {K : Set M} {a b c : D.Strands} (h₁ : D.JoinedIn K a b)
    (h₂ : D.JoinedIn K b c) : D.JoinedIn K a c := by
  obtain ⟨S, hS, haS, hbS, hS'⟩ := h₁
  obtain ⟨T, hT, hbT, hcT, hT'⟩ := h₂
  exact ⟨S ∪ T, IsPreconnected.union b hbS hbT hS hT, Or.inl haS, Or.inr hcT,
    fun s hs => hs.elim (hS' s) (hT' s)⟩

/-- A determinant of two vectors with independent images is not zero. -/
theorem det_ne_zero_of_indep {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (L : ℂ →L[ℝ] F) (a b : ℂ) (u v : F) (ha : L a = u) (hb : L b = v)
    (hli : ∀ s t : ℝ, s • u + t • v = 0 → s = 0 ∧ t = 0) :
    a.re * b.im - a.im * b.re ≠ 0 := by
  subst ha hb
  intro hdet
  have k1 : b.re • a + (-a.re) • b = 0 := by
    apply Complex.ext <;> simp [Complex.real_smul] <;> linarith
  have k2 : b.im • a + (-a.im) • b = 0 := by
    apply Complex.ext <;> simp [Complex.real_smul] <;> linarith
  have l1 := hli _ _ (by rw [← L.map_smul, ← L.map_smul, ← L.map_add, k1, L.map_zero])
  have l2 := hli _ _ (by rw [← L.map_smul, ← L.map_smul, ← L.map_add, k2, L.map_zero])
  have ha : a = 0 := Complex.ext (by simp; linarith [l1.2]) (by simp; linarith [l2.2])
  have := hli 1 0 (by simp [ha])
  norm_num at this

/-- The sign of a kink is `1` or `-1`. -/
theorem not_isKink_zero (φ : ℂ → M) (ℓ : Fin D.nE) : ¬ D.IsKink φ ℓ 0 := by
  rintro ⟨h0, hX, ho, z, a, b, -, ha, hb, hs⟩
  have hli := D.transverse (ℓ, false) (ℓ, true) (by simpa using hX) (by simpa using h0.symm)
    (Ne.symm ho)
  refine det_ne_zero_of_indep _ a b _ _ ha hb ?_ (sign_eq_zero_iff.1 hs)
  intro s t hst
  have hσ : (if D.over (ℓ, false) = true then (1 : ℝ) else -1) ≠ 0 := by
    split_ifs <;> norm_num
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hli
    (s * (if D.over (ℓ, false) = true then (1 : ℝ) else -1)) (-t)
    (by rw [mul_smul, neg_smul, ← smul_neg]; exact hst)
  exact ⟨(mul_eq_zero.1 h1).resolve_right hσ, neg_eq_zero.1 h2⟩

/-- A piece that passes through a point of a loop is that loop. -/
theorem eq_inr_of_mem_range {j : Fin D.nC} {c : Fin D.nE ⊕ Fin D.nC} {t : ℝ} (ht : t ∈ D.dom c)
    (h : D.path c t ∈ Set.range (D.loop j)) : c = .inr j := by
  have hrep : ∀ (k : Fin D.nC) (t : ℝ), D.loop k t = D.loop k (Int.fract t) := fun k t => by
    rw [Int.fract, ← mul_one (⌊t⌋ : ℝ)]
    exact ((D.periodic_loop k).sub_int_mul_eq _).symm
  have hfr : ∀ t : ℝ, Int.fract t ∈ Ico (0 : ℝ) 1 := fun t =>
    ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  obtain ⟨s, he⟩ := h
  rw [hrep j s] at he
  have hn := D.cell_notMem (.inr j) _ (hfr s)
  rcases c with i | k
  · change D.loop j (Int.fract s) = D.edge i t at he
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · refine absurd (Or.inl ?_) hn
      change D.loop j (Int.fract s) ∈ D.V
      rw [he, ← h0]
      exact D.edge_end_mem i false
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · refine absurd (Or.inl ?_) hn
      change D.loop j (Int.fract s) ∈ D.V
      rw [he, h1]
      exact D.edge_end_mem i true
    exact (D.cell_inj (.inl i) (.inr j) t _ ⟨h0, h1⟩ (hfr s) he.symm).1
  · change D.loop j (Int.fract s) = D.loop k t at he
    rw [hrep k] at he
    exact (D.cell_inj (.inr k) (.inr j) _ _ (hfr t) (hfr s) he.symm).1

/-- In a disc where a diagram is connected and gets to the rim, no circle of it lies inside. -/
theorem not_range_loop_subset_of_isConnected [T2Space M] {φ : ℂ → M} (hφ : φ.Injective)
    (hc : IsConnected (D.support ∩ φ '' closedBall 0 1))
    (hrim : (D.support ∩ φ '' sphere 0 1).Nonempty) (j : Fin D.nC) :
    ¬ Set.range (D.loop j) ⊆ φ '' ball 0 1 := by
  intro hsub
  have hC : IsClosed (range (D.loop j)) := by
    have := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).image (D.contMDiff_loop j).continuous
    have hI := (D.periodic_loop j).image_Icc one_pos 0
    rw [zero_add] at hI
    exact hI ▸ this.isClosed
  have hR : IsClosed (D.V ∪ ⋃ c ∈ {c | c ≠ Sum.inr j}, D.path c '' Icc (0 : ℝ) 1) := by
    refine D.finite_V.isClosed.union ((toFinite _).isClosed_biUnion fun c _ => ?_)
    refine (isCompact_Icc.image_of_continuousOn ?_).isClosed
    rcases c with i | k
    · exact (D.contMDiffOn_edge i).continuousOn
    · exact (D.contMDiff_loop k).continuous.continuousOn
  have cover : D.support ∩ φ '' closedBall 0 1 ⊆ range (D.loop j) ∪
      (D.V ∪ ⋃ c ∈ {c | c ≠ Sum.inr j}, D.path c '' Icc (0 : ℝ) 1) := by
    rintro x ⟨hx | hx, -⟩
    · exact Or.inr (Or.inl hx)
    obtain ⟨c, t, ht, rfl⟩ := mem_iUnion.1 hx
    by_cases hc : c = .inr j
    · subst hc
      exact Or.inl ⟨t, rfl⟩
    refine Or.inr (Or.inr (mem_iUnion₂.2 ⟨c, hc, ?_⟩))
    rcases c with i | k
    · exact ⟨t, ht, rfl⟩
    · refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
      show D.loop k (Int.fract t) = D.loop k t
      rw [Int.fract, ← mul_one (⌊t⌋ : ℝ)]
      exact (D.periodic_loop k).sub_int_mul_eq _
  obtain ⟨y, hy, z, hz, rfl⟩ := hrim
  have hout : φ z ∉ φ '' ball 0 1 := by
    rintro ⟨w, hw, he⟩
    rw [hφ he] at hw
    exact absurd (mem_sphere_iff_norm.1 hz) (by simpa using (mem_ball_zero_iff.1 hw).ne)
  have hy' : φ z ∈ D.support ∩ φ '' closedBall 0 1 :=
    ⟨hy, z, sphere_subset_closedBall hz, rfl⟩
  obtain ⟨x, -, hxC, hx⟩ := isPreconnected_closed_iff.1 hc.isPreconnected _ _ hC hR cover
    ⟨D.loop j 0, ⟨Or.inr (mem_iUnion.2 ⟨.inr j, 0, trivial, rfl⟩),
      image_mono ball_subset_closedBall (hsub ⟨0, rfl⟩)⟩, 0, rfl⟩
    ⟨φ z, hy', (cover hy').resolve_left fun hl => hout (hsub hl)⟩
  rcases hx with hx | hx
  · obtain ⟨s, rfl⟩ := hxC
    refine D.cell_notMem (.inr j) (Int.fract s) ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ (Or.inl ?_)
    change D.loop j (Int.fract s) ∈ D.V
    rw [Int.fract, ← mul_one (⌊s⌋ : ℝ), (D.periodic_loop j).sub_int_mul_eq]
    exact hx
  obtain ⟨c, hcj, t, ht, rfl⟩ := mem_iUnion₂.1 hx
  refine hcj (D.eq_inr_of_mem_range ?_ hxC)
  rcases c with i | k
  · exact ht
  · trivial

/-- In a disc in which every piece gets to the rim along its strand, no circle lies inside. -/
theorem not_range_loop_subset_of_rimReached {φ : ℂ → M} (hφ : φ.Injective)
    (h : LocalMove.RimReached D (φ '' closedBall 0 1) (φ '' sphere 0 1)) (j : Fin D.nC) :
    ¬ Set.range (D.loop j) ⊆ φ '' ball 0 1 := by
  classical
  intro hsub
  obtain ⟨y, ⟨z, hz, rfl⟩, c, t, hct, S, hS, ha, hb, hall⟩ :=
    h (.inr j) 0 trivial (image_mono ball_subset_closedBall (hsub ⟨0, rfl⟩))
  let f : D.Strands → Bool := Quot.lift (fun a => decide (a.2 ∈ D.dom a.1 ∧ a.1 = .inr j))
    fun a b ⟨ha, hb, he, _⟩ => decide_eq_decide.2
      ⟨fun h => ⟨hb, D.eq_inr_of_mem_range hb
          (he ▸ ⟨a.2, by obtain ⟨c, s⟩ := a; obtain ⟨-, rfl⟩ := h; rfl⟩)⟩,
        fun h => ⟨ha, D.eq_inr_of_mem_range ha
          (he.symm ▸ ⟨b.2, by obtain ⟨c, s⟩ := b; obtain ⟨-, rfl⟩ := h; rfl⟩)⟩⟩
  have hf : ContinuousOn f S := by
    refine (continuous_quot_lift _ ?_).continuousOn
    refine continuous_prod_of_discrete_left.2 fun c => ?_
    rcases c with i | k
    · simp only [reduceCtorEq, and_false, decide_false]
      exact continuous_const
    · by_cases hk : k = j
      · subst hk
        have : ∀ x : ℝ, x ∈ D.dom (.inr k) := fun _ => trivial
        simp only [this, true_and]
        exact continuous_const
      · simp only [Sum.inr.injEq, hk, and_false, decide_false]
        exact continuous_const
  obtain ⟨c', t', ht', -, hq⟩ := hall _ hb
  have h' : true = f (Quot.mk _ (c', t')) := by
    rw [hq, ← hS.constant hf ha hb]
    exact (decide_eq_true ⟨trivial, rfl⟩).symm
  obtain ⟨-, rfl⟩ := of_decide_eq_true (p := t' ∈ D.dom c' ∧ c' = .inr j) h'.symm
  obtain ⟨w, hw, he⟩ := hsub ⟨t', rfl⟩
  change φ w = D.path (.inr j) t' at he
  rw [D.path_eq_of_mk_eq hq] at he
  rw [hφ (he.trans hct)] at hw
  exact absurd (mem_sphere_iff_norm.1 hz) (by simpa using (mem_ball_zero_iff.1 hw).ne)

namespace LocalMove

variable {D} {D' : WithCrossings I M τ} (m : D.LocalMove D')

/-- A point of the rim is not inside. -/
theorem notMem_ball_of_mem_rim {x : M} (hx : x ∈ m.rim) : x ∉ m.φ '' ball 0 1 := by
  rintro ⟨z, hz, hzx⟩
  obtain ⟨w, hw, rfl⟩ := hx
  rw [m.isSmoothEmbedding.isEmbedding.injective hzx] at hz
  exact absurd (mem_sphere_iff_norm.1 hw) (by simpa using (mem_ball_zero_iff.1 hz).ne)

/-- The same move read backwards. -/
def symm : D'.LocalMove D where
  φ := m.φ
  isSmoothEmbedding := m.isSmoothEmbedding
  disjoint_boundary := m.disjoint_boundary
  agreesOff := m.agreesOff.symm
  disjoint_V := Set.disjoint_left.2 fun x hx hr => by
    have hxD : x ∈ D.V \ m.φ '' ball 0 1 := by
      rw [m.agreesOff.1.2.1]
      exact ⟨hx, m.notMem_ball_of_mem_rim hr⟩
    exact Set.disjoint_left.1 m.disjoint_V hxD.1 hr
  X_eq := m.X_eq.symm
  overRays_eq x hx := by
    have hxD : x ∈ D.X \ m.φ '' ball 0 1 := by
      rw [m.X_eq]
      exact ⟨hx.1, fun h => hx.2 (image_mono ball_subset_closedBall h)⟩
    exact (m.overRays_eq x ⟨hxD.1, hx.2⟩).symm
  crosses y hy := by
    have hyD : y ∈ D.support \ m.φ '' ball 0 1 := by
      rw [m.agreesOff.1.1]
      exact ⟨hy.1, m.notMem_ball_of_mem_rim hy.2⟩
    have hsub : D.support \ m.φ '' closedBall 0 1 ⊆ D'.support \ m.φ '' closedBall 0 1 :=
      fun x hx => by
        have hxD : x ∈ D'.support \ m.φ '' ball 0 1 := by
          rw [← m.agreesOff.1.1]
          exact ⟨hx.1, fun h => hx.2 (image_mono ball_subset_closedBall h)⟩
        exact ⟨hxD.1, hx.2⟩
    obtain ⟨h₁, h₂, h₃⟩ := m.crosses y ⟨hyD.1, hy.2⟩
    exact ⟨h₂, h₁, closure_mono hsub h₃⟩

/-- Without vertices in the disc there are no crossings in it. -/
theorem X_inter_disc_eq_empty {D₀ : WithCrossings I M τ} (h : D₀.V ∩ m.disc = ∅) :
    D₀.X ∩ m.disc = ∅ :=
  Set.eq_empty_of_subset_empty fun _ hx => h ▸ ⟨(D₀.X_subset hx.1).1, hx.2⟩

/-- RI removes one crossing. -/
theorem IsRI.ncard_X (h : m.IsRI) : (D.X ∩ m.disc).ncard = (D'.X ∩ m.disc).ncard + 1 := by
  rw [m.X_inter_disc_eq_empty h.2.2.2.1, Set.ncard_empty, h.2.1]

/-- RI trades a kink for a plain arc: no circle of either diagram lies inside the disc. -/
theorem IsRI.not_loop_subset [T2Space M] (h : m.IsRI) :
    (∀ j, ¬ Set.range (D.loop j) ⊆ m.φ '' ball 0 1) ∧
      ∀ j, ¬ Set.range (D'.loop j) ⊆ m.φ '' ball 0 1 := by
  obtain ⟨y, hy⟩ : (D.support ∩ m.rim).Nonempty :=
    nonempty_of_ncard_ne_zero (by rw [h.1]; norm_num)
  have hy' : y ∈ D'.support ∩ m.rim :=
    ⟨(m.agreesOff.1.1.subset ⟨hy.1, m.notMem_ball_of_mem_rim hy.2⟩).1, hy.2⟩
  have hi := m.isSmoothEmbedding.isEmbedding.injective
  exact ⟨D.not_range_loop_subset_of_isConnected hi h.2.2.2.2.1 ⟨y, hy⟩,
    D'.not_range_loop_subset_of_isConnected hi h.2.2.2.2.2 ⟨y, hy'⟩⟩

/-- RII has arcs only: no circle of either diagram lies inside the disc. -/
theorem IsBigon.not_loop_subset (h : m.IsBigon) :
    (∀ j, ¬ Set.range (D.loop j) ⊆ m.φ '' ball 0 1) ∧
      ∀ j, ¬ Set.range (D'.loop j) ⊆ m.φ '' ball 0 1 :=
  have hi := m.isSmoothEmbedding.isEmbedding.injective
  ⟨D.not_range_loop_subset_of_rimReached hi h.2.2.2.2.1,
    D'.not_range_loop_subset_of_rimReached hi h.2.2.2.2.2.1⟩

/-- In RII an arc keeps its ends: what an arc on one level reaches on the rim stays connected. -/
theorem IsBigon.connects_of_over (h : m.IsBigon) {p q : Fin D.nE × Bool}
    (hp : D.endPt p ∈ D.X ∩ m.disc) (hq : D.endPt q ∈ D.X ∩ m.disc) (ho : D.over p = D.over q)
    {y z : M} (hy : y ∈ m.rim) (hz : z ∈ m.rim) (hpy : D.Reaches m.disc (D.endLift p) y)
    (hqz : D.Reaches m.disc (D.endLift q) z) : D'.Connects m.disc y z := by
  obtain ⟨c, t, he, hj⟩ := hqz
  exact (h.2.2.2.2.2.2.1 y hy z hz).1 ⟨D.endLift p, hpy, c, t, he,
    ((h.2.2.2.2.2.2.2 p q hp hq).2 ho).trans _ hj⟩

/-- RII removes two crossings. -/
theorem IsBigon.ncard_X (h : m.IsBigon) : (D.X ∩ m.disc).ncard = (D'.X ∩ m.disc).ncard + 2 := by
  rw [m.X_inter_disc_eq_empty h.2.2.2.1, Set.ncard_empty, h.2.1]

/-- RIII keeps the number of crossings. -/
theorem IsRIII.ncard_X (h : m.IsRIII) : (D.X ∩ m.disc).ncard = (D'.X ∩ m.disc).ncard :=
  h.1.2.1.trans h.2.1.2.1.symm

/-- A diagram is not turned into itself by RIII once some strand is met first from a point of the
rim. -/
theorem not_isRIII_self_of_meetsFirst {m : D.LocalMove D} {y z : M} (hy : y ∈ m.rim)
    (hz : z ∈ m.rim) (h : D.MeetsFirst m.disc y z) : ¬ m.IsRIII :=
  fun ⟨_, _, _, _, hf, _⟩ => hf y hy z hz h h

/-- RIb changes the number of crossings by two, in one of the two ways. -/
theorem IsRIb.ncard_X (h : m.IsRIb) :
    (D.X ∩ m.disc).ncard = (D'.X ∩ m.disc).ncard + 2 ∨
      (D'.X ∩ m.disc).ncard = (D.X ∩ m.disc).ncard + 2 := by
  obtain ⟨D₁, D₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -, h2, -, h0, -⟩ := h
  · left
    rw [m.X_inter_disc_eq_empty h0, Set.ncard_empty, h2]
  · right
    rw [m.X_inter_disc_eq_empty h0, Set.ncard_empty, h2]

/-- RIb is not RI. -/
theorem not_isRI_and_isRIb : ¬ (m.IsRI ∧ m.IsRIb) := fun ⟨h₁, h₂⟩ => by
  have := IsRI.ncard_X m h₁
  rcases IsRIb.ncard_X m h₂ with h | h <;> omega

/-- Diagrams without crossings are not related by RIb. -/
theorem not_isRIb_of_X_eq_empty (hD : D.X = ∅) (hD' : D'.X = ∅) : ¬ m.IsRIb := fun h => by
  rcases IsRIb.ncard_X m h with h | h <;> simp [hD, hD'] at h

/-- RIb read backwards is RIb. -/
theorem isRIb_symm_iff : m.symm.IsRIb ↔ m.IsRIb :=
  ⟨fun ⟨D₁, D₂, h, hr⟩ => ⟨D₁, D₂, h.symm, hr⟩, fun ⟨D₁, D₂, h, hr⟩ => ⟨D₁, D₂, h.symm, hr⟩⟩

/-- RIII read backwards is RIII: it is its own inverse. -/
theorem isRIII_symm_iff : m.symm.IsRIII ↔ m.IsRIII := by
  suffices key : ∀ {D₁ D₂ : WithCrossings I M τ} (m : D₁.LocalMove D₂),
      m.IsRIII → m.symm.IsRIII from ⟨key m.symm, key m⟩
  intro D₁ D₂ m ⟨h₁, h₂, h₃, h₄, h₅, y, hy, h₆⟩
  have hs : ∀ w ∈ m.rim, (w ∈ D₁.support ↔ w ∈ D₂.support) := fun w hw =>
    ⟨fun h => (m.agreesOff.1.1.subset ⟨h, m.notMem_ball_of_mem_rim hw⟩).1,
      fun h => (m.agreesOff.1.1.superset ⟨h, m.notMem_ball_of_mem_rim hw⟩).1⟩
  refine ⟨h₂, h₁, fun a ha b hb => (h₃ a ha b hb).symm, fun a ha b hb => (h₄ a ha b hb).symm,
    fun a ha b hb hf hg => h₅ a ha b hb hg hf, y, ⟨(hs y hy.2).1 hy.1, hy.2⟩, ?_⟩
  have back : ∀ z ∈ D₂.support ∩ m.rim, ¬ D₂.Connects m.disc y z →
      z ∈ D₁.support ∩ m.rim ∧ ¬ D₁.Connects m.disc y z := fun z hz hn =>
    ⟨⟨(hs z hz.2).2 hz.1, hz.2⟩, fun hc => hn ((h₃ y hy.2 z hz.2).1 hc)⟩
  exact h₆.imp (fun h z hz hn => (h₄ y hy.2 z hz.2).1 (h z (back z hz hn).1 (back z hz hn).2))
    (fun h z hz hn => (h₄ z hz.2 y hy.2).1 (h z (back z hz hn).1 (back z hz hn).2))

/-- Move V read backwards is move V: the crossing is created as well as removed. -/
theorem isV_symm_iff : m.symm.IsV ↔ m.IsV :=
  ⟨fun ⟨D₁, D₂, h, hr⟩ => ⟨D₁, D₂, h.symm, hr⟩, fun ⟨D₁, D₂, h, hr⟩ => ⟨D₁, D₂, h.symm, hr⟩⟩

/-- Move V changes the number of crossings by one. -/
theorem IsV.ncard_X (h : m.IsV) :
    (D.X ∩ m.disc).ncard = (D'.X ∩ m.disc).ncard + 1 ∨
      (D'.X ∩ m.disc).ncard = (D.X ∩ m.disc).ncard + 1 := by
  obtain ⟨D₁, D₂, hd, v, -, -, h1, h2, h3, -⟩ := h
  have h0 : D₂.X ∩ m.disc = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
    h3 ((mem_singleton_iff.1 (h2.subset ⟨(D₂.X_subset hx.1).1, hx.2⟩)) ▸ hx.1)
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hd
  · exact Or.inl (by rw [h0, Set.ncard_empty, h1])
  · exact Or.inr (by rw [h0, Set.ncard_empty, h1])

/-- Move V is not RI: a vertex stays in the disc. -/
theorem not_isV_and_isRI : ¬ (m.IsV ∧ m.IsRI) := by
  rintro ⟨⟨D₁, D₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, v, hV, -, -, hV', -⟩, hRI⟩
  · exact Set.singleton_ne_empty v (hV'.symm.trans hRI.2.2.2.1)
  · exact (Set.insert_nonempty v _).ne_empty (hV.symm.trans hRI.2.2.2.1)

/-- The vertex of move V is at least trivalent. -/
theorem IsV.three_le_valence (h : m.IsV) :
    ∃ v, v ∈ m.disc ∧ (v ∈ D.V \ D.X ∧ 3 ≤ D.valence v ∨ v ∈ D'.V \ D'.X ∧ 3 ≤ D'.valence v) := by
  obtain ⟨D₁, D₂, hd, v, hV, hv, -, -, -, -, -, -, -, p, q, hpq, -, -, -, hp, hq, -, -⟩ := h
  have hmem : v ∈ D₁.V ∩ m.disc := hV ▸ mem_insert v _
  have : Nontrivial {p : Fin D₁.nE × Bool // D₁.edge p.1 (if p.2 then 1 else 0) = v} :=
    ⟨⟨⟨(p.1, !p.2), hp⟩, ⟨(q.1, !q.2), hq⟩, fun h => hpq (congrArg (fun r => r.1.1) h)⟩⟩
  have h2 : 1 < D₁.valence v := Finite.one_lt_card
  have h3 : D₁.valence v ≠ 2 := D₁.valence_ne_two v hmem.1
  refine ⟨v, hmem.2, ?_⟩
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hd
  · exact Or.inl ⟨⟨hmem.1, hv⟩, by omega⟩
  · exact Or.inr ⟨⟨hmem.1, hv⟩, by omega⟩

/-- The ends are the same for the move read backwards. -/
theorem sameEnds_symm_iff : m.symm.SameEnds ↔ m.SameEnds :=
  ⟨fun h y hy z hz => (h y hy z hz).symm, fun h y hy z hz => (h y hy z hz).symm⟩

/-- Move `V_{k,l}` read backwards is move `V_{k,l}`. -/
theorem isVkl_symm_iff (k l : ℕ) : m.symm.IsVkl k l ↔ m.IsVkl k l := by
  constructor <;> rintro ⟨D₁, D₂, h, v, y, b, h₁, h₂, h₃, h₄⟩
  · exact ⟨D₁, D₂, h.symm, v, y, b, h₁, h₂, m.sameEnds_symm_iff.1 h₃, h₄⟩
  · exact ⟨D₁, D₂, h.symm, v, y, b, h₁, h₂, m.sameEnds_symm_iff.2 h₃, h₄⟩

/-- Move `V_{k,l}` is move `V_{l,k}`. -/
theorem isVkl_comm (k l : ℕ) : m.IsVkl k l ↔ m.IsVkl l k := by
  suffices ∀ k l, m.IsVkl k l → m.IsVkl l k from ⟨this k l, this l k⟩
  rintro k l ⟨D₁, D₂, h, v, y, b, h₁, h₂, h₃, h₄⟩
  exact ⟨D₂, D₁, Or.symm (h.imp And.symm And.symm), v, y, b, add_comm k l ▸ h₂,
    add_comm k l ▸ h₁, h₃, h₄.symm⟩

/-- One side of move `V_{k,l}` has `l` crossings and the other `k`. -/
theorem IsVkl.ncard_X {k l : ℕ} (h : m.IsVkl k l) :
    (D.X ∩ m.disc).ncard = l ∧ (D'.X ∩ m.disc).ncard = k ∨
      (D.X ∩ m.disc).ncard = k ∧ (D'.X ∩ m.disc).ncard = l := by
  obtain ⟨D₁, D₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, v, y, b, h₁, h₂, -⟩ := h
  · exact Or.inl ⟨h₁.2.2.1, h₂.2.2.1⟩
  · exact Or.inr ⟨h₂.2.2.1, h₁.2.2.1⟩

/-- There is no move `V_{k,l}` with `k + l = 2`. -/
theorem IsVkl.add_ne_two {k l : ℕ} (h : m.IsVkl k l) : k + l ≠ 2 := by
  obtain ⟨D₁, D₂, -, v, y, b, ⟨hV, -, -, hn, -⟩, -⟩ := h
  rw [← hn]
  exact D₁.valence_ne_two v (hV ▸ mem_insert v _ : v ∈ D₁.V ∩ m.disc).1

/-- A disc in whose rim the diagram has an isolated point carries no local move. -/
theorem no_move_of_rim_isolated {φ : ℂ → M} {y : M} (hy : y ∈ D.support ∩ φ '' sphere 0 1)
    (hc : y ∉ closure (D.support \ φ '' closedBall 0 1)) : ¬ ∃ m : D.LocalMove D', m.φ = φ := by
  rintro ⟨m, rfl⟩
  exact hc (m.crosses y hy).2.2

/-- A local move changes the number of crossings as it does in its disc. -/
theorem ncard_X_add_ncard_inter_disc :
    D.X.ncard + (D'.X ∩ m.disc).ncard = D'.X.ncard + (D.X ∩ m.disc).ncard := by
  have hrim : ∀ x, x ∈ m.φ '' closedBall 0 1 → x ∉ m.φ '' ball 0 1 → x ∈ m.rim := by
    rintro _ ⟨z, hz, rfl⟩ hzB
    rw [← sphere_union_ball] at hz
    exact ⟨z, hz.resolve_right fun h => hzB ⟨z, h, rfl⟩, rfl⟩
  have key : ∀ D₀ : WithCrossings I M τ, D₀.X \ m.φ '' ball 0 1 ⊆ D.X →
      D₀.X ∩ m.disc = D₀.X ∩ m.φ '' ball 0 1 := fun D₀ h₀ => by
    refine Subset.antisymm (fun x hx => ⟨hx.1, ?_⟩)
      (inter_subset_inter_right _ (image_mono ball_subset_closedBall))
    by_contra hB
    exact Set.disjoint_left.1 m.disjoint_V (D.X_subset (h₀ ⟨hx.1, hB⟩)).1 (hrim x hx.2 hB)
  have hf : D.X.Finite := D.finite_V.subset fun x hx => (D.X_subset hx).1
  have hf' : D'.X.Finite := D'.finite_V.subset fun x hx => (D'.X_subset hx).1
  rw [key D sdiff_subset, key D' (m.X_eq ▸ sdiff_subset),
    ← ncard_inter_add_ncard_sdiff_eq_ncard D.X _ hf,
    ← ncard_inter_add_ncard_sdiff_eq_ncard D'.X (m.φ '' ball 0 1) hf', m.X_eq]
  omega

end LocalMove

variable {D} {D' : WithCrossings I M τ}

/-- A Reidemeister move may be made backwards. -/
theorem ReidemeisterMove.symm (h : D.ReidemeisterMove D') : D'.ReidemeisterMove D :=
  let ⟨D₁, D₂, hd, hm⟩ := h
  ⟨D₁, D₂, hd.symm, hm⟩

/-- A Reidemeister move changes the number of crossings by at most two. -/
theorem ReidemeisterMove.ncard_X_le (h : D.ReidemeisterMove D') :
    D.X.ncard ≤ D'.X.ncard + 2 ∧ D'.X.ncard ≤ D.X.ncard + 2 := by
  obtain ⟨D₁, D₂, hd, m, hm⟩ := h
  have h' := m.ncard_X_add_ncard_inter_disc
  have : D₁.X.ncard ≤ D₂.X.ncard + 2 ∧ D₂.X.ncard ≤ D₁.X.ncard + 2 := by
    rcases hm with hm | hm | hm
    · have := LocalMove.IsRI.ncard_X m hm; omega
    · have := LocalMove.IsBigon.ncard_X m hm; omega
    · have := LocalMove.IsRIII.ncard_X m hm; omega
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hd
  · exact this
  · exact this.symm

/-- Diagrams without crossings are not related by a Reidemeister move. -/
theorem not_reidemeisterMove_of_X_eq_empty (hD : D.X = ∅) (hD' : D'.X = ∅) :
    ¬ D.ReidemeisterMove D' := by
  rintro ⟨D₁, D₂, hd, m, hm⟩
  have h₁ : D₁.X = ∅ := by rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  rcases hm with h | h | ⟨h, -⟩
  · simpa [h₁] using h.2.1
  · simpa [h₁] using h.2.1
  · simpa [h₁] using h.2.1

/-- Diagrams with the same single crossing are not related by a Reidemeister move, so changing a
crossing is none. -/
theorem not_reidemeisterMove_of_X_eq_singleton {x : M} (hD : D.X = {x}) (hD' : D'.X = {x}) :
    ¬ D.ReidemeisterMove D' := by
  rintro ⟨D₁, D₂, hd, m, h⟩
  have hD₁ : D₁.X = {x} := by rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hD₂ : D₂.X = {x} := by rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hle : (D₁.X ∩ m.disc).ncard ≤ 1 := by
    rw [hD₁]
    exact (ncard_le_ncard inter_subset_left (finite_singleton x)).trans (ncard_singleton x).le
  rcases h with h | h | ⟨h, -⟩
  · have hx : x ∈ m.disc := by
      by_contra hx
      have h1 := h.2.1
      rw [hD₁, singleton_inter_eq_empty.2 hx, ncard_empty] at h1
      exact absurd h1 (by norm_num)
    have hV : x ∈ D₂.V ∩ m.disc := ⟨(D₂.X_subset (hD₂ ▸ rfl)).1, hx⟩
    rw [h.2.2.2.1] at hV
    exact hV
  · have := h.2.1
    omega
  · have := h.2.1
    omega

/-- The diagram with the two strands exchanged at every crossing. -/
def flipOver (D : WithCrossings I M τ) : WithCrossings I M τ where
  toLabeledManifoldGraph := D.toLabeledManifoldGraph
  X := D.X
  X_subset := D.X_subset
  over p := !D.over p
  card_strand x hx b := by
    rw [← D.card_strand x hx (!b)]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun p => by
      cases D.over p <;> cases b <;> simp)
  opposite p q hpq hx he ho := D.opposite p q hpq hx he (by simpa using ho)
  transverse p q hx he ho := D.transverse p q hx he (by simpa using ho)

/-- Exchanging the strands keeps them. -/
theorem connects_flipOver_iff (D : WithCrossings I M τ) (K : Set M) (y z : M) :
    (flipOver D).Connects K y z ↔ D.Connects K y z := by
  have h : (flipOver D).SameStrandPoint = D.SameStrandPoint := by
    funext a b
    simp [SameStrandPoint, flipOver]
  have h1 : D.Connects K y z ↔ ∃ a : Quot D.SameStrandPoint,
      (∃ c t, D.path c t = y ∧ ∃ S : Set (Quot D.SameStrandPoint), IsPreconnected S ∧ a ∈ S ∧
        Quot.mk _ (c, t) ∈ S ∧ ∀ s ∈ S, ∃ c t, t ∈ D.dom c ∧ D.path c t ∈ K ∧ Quot.mk _ (c, t) = s) ∧
      (∃ c t, D.path c t = z ∧ ∃ S : Set (Quot D.SameStrandPoint), IsPreconnected S ∧ a ∈ S ∧
        Quot.mk _ (c, t) ∈ S ∧
          ∀ s ∈ S, ∃ c t, t ∈ D.dom c ∧ D.path c t ∈ K ∧ Quot.mk _ (c, t) = s) := Iff.rfl
  rw [h1, ← h]
  rfl

/-- Exchanging the strands keeps what is reached. -/
theorem reaches_flipOver_iff (D : WithCrossings I M τ) (K : Set M)
    (a : (Fin D.nE ⊕ Fin D.nC) × ℝ) (y : M) :
    (flipOver D).Reaches K (Quot.mk _ a) y ↔ D.Reaches K (Quot.mk _ a) y := by
  have h : (flipOver D).SameStrandPoint = D.SameStrandPoint := by
    funext a b
    simp [SameStrandPoint, flipOver]
  have h1 : D.Reaches K (Quot.mk _ a) y ↔ ∃ c t, D.path c t = y ∧
      ∃ S : Set (Quot D.SameStrandPoint), IsPreconnected S ∧
        Quot.mk D.SameStrandPoint a ∈ S ∧ Quot.mk _ (c, t) ∈ S ∧
          ∀ s ∈ S, ∃ c t, t ∈ D.dom c ∧ D.path c t ∈ K ∧ Quot.mk _ (c, t) = s := Iff.rfl
  rw [h1, ← h]
  rfl

/-- Exchanging the strands turns above into below. -/
theorem above_flipOver_iff (D : WithCrossings I M τ) (K : Set M) (y z : M) :
    (flipOver D).Above K y z ↔ D.Above K z y := by
  constructor
  · rintro ⟨p, q, hp, hq, ho, ho', hy, hz⟩
    refine ⟨q, p, ?_, hq.symm, by simpa [flipOver] using ho', by simpa [flipOver] using ho,
      (reaches_flipOver_iff D K _ z).1 hz, (reaches_flipOver_iff D K _ y).1 hy⟩
    rw [show D.endPt q = D.endPt p from hq]
    exact hp
  · rintro ⟨p, q, hp, hq, ho, ho', hy, hz⟩
    refine ⟨q, p, ?_, hq.symm, by simp [flipOver, ho'], by simp [flipOver, ho],
      (reaches_flipOver_iff D K (.inl q.1, if q.2 then 1 else 0) y).2 hz,
      (reaches_flipOver_iff D K (.inl p.1, if p.2 then 1 else 0) z).2 hy⟩
    show D.endPt q ∈ D.X ∩ K
    rw [hq]
    exact hp

/-- The diagram with other marks at ends off the crossings. -/
def remark (D : WithCrossings I M τ) (o : Fin D.nE × Bool → Bool)
    (h : ∀ p, D.endPt p ∈ D.X → o p = D.over p) : WithCrossings I M τ where
  toLabeledManifoldGraph := D.toLabeledManifoldGraph
  X := D.X
  X_subset := D.X_subset
  over := o
  card_strand x hx b := by
    rw [← D.card_strand x hx b]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun p =>
      and_congr_right fun he => by rw [h p (by rw [endPt, he]; exact hx)])
  opposite p q hpq hx he ho := D.opposite p q hpq hx he
    (by rw [← h p hx, ← h q (by rw [endPt, he]; exact hx)]; exact ho)
  transverse p q hx he ho := D.transverse p q hx he
    (by rw [← h p hx, ← h q (by rw [endPt, he]; exact hx)]; exact ho)

/-- The marks off the crossings are immaterial: the strands, and at each crossing the upper strand,
do not depend on them. -/
theorem remark_strands (D : WithCrossings I M τ) (o : Fin D.nE × Bool → Bool)
    (h : ∀ p, D.endPt p ∈ D.X → o p = D.over p) :
    (remark D o h).SameStrandPoint = D.SameStrandPoint ∧
      ∀ x ∈ D.X, (remark D o h).overRays x = D.overRays x := by
  have key : ∀ a b, (remark D o h).SameStrandPoint a b ↔ D.SameStrandPoint a b := by
    intro a b
    show (_ ∧ _ ∧ _ ∧ ∀ p q : Fin D.nE × Bool, _ → _ → _ → o p = o q) ↔ _
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr_right fun he =>
      forall_congr' fun p => forall_congr' fun q => imp_congr_right fun ha =>
        imp_congr_right fun hb => imp_congr_right fun hX => ?_))
    subst ha hb
    have hq : D.endPt q ∈ D.X := Eq.mp (congrArg (· ∈ D.X) he) hX
    rw [h p hX, h q hq]
  refine ⟨funext fun a => funext fun b => propext (key a b), fun x hx => ?_⟩
  ext w
  show (∃ p, D.endPt p = x ∧ o p = true ∧ _) ↔ ∃ p, D.endPt p = x ∧ D.over p = true ∧ _
  exact exists_congr fun p => and_congr_right fun he => by rw [h p (he ▸ hx)]; rfl

/-- The vertices and edge directions of a diagram as an abstract labelled graph: the direction
`(i, b)` leaves the end `b` of the edge `i`. -/
def abstractGraph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] (D : WithCrossings I M τ) : AbstractLabeledGraph Λ τ where
  V := M
  E := Fin D.nE × Bool
  tail := D.endPt
  rev p := (p.1, !p.2)
  rev_involutive p := by simp
  rev_ne p h := by simpa using congrArg Prod.snd h
  label p := D.label (.inl p.1) (!p.2)
  involutive := D.involutive
  label_rev p := by simp only [Bool.not_not]; rw [← D.label_not, Bool.not_not]
  ext := ∅
  valency_eq_one _ h := h.elim

/-- A crossing of a diagram is a crossing of its abstract labelled graph: for a cyclic order in
which the strands alternate, with the same strand in front. -/
theorem exists_abstract_crossing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] (D : WithCrossings I M τ) {x : M} (hx : x ∈ D.X) :
    ∃ next, ∃ C : (abstractGraph D).Crossing next,
      C.vertex = x ∧ C.over = {p | D.endPt p = x ∧ D.over p = true} := by
  classical
  have pair : ∀ b, ∃ a a', a ≠ a' ∧ {p | D.endPt p = x ∧ D.over p = b} = {a, a'} := fun b => by
    have h := D.card_strand x hx b
    exact ncard_eq_two.1 ((Nat.card_coe_set_eq {p | D.endPt p = x ∧ D.over p = b}).symm.trans h)
  obtain ⟨a, a', ha, hA⟩ := pair true
  obtain ⟨b, b', hb, hB⟩ := pair false
  have ma : D.endPt a = x ∧ D.over a = true := hA.superset (mem_insert a _)
  have ma' : D.endPt a' = x ∧ D.over a' = true := hA.superset (mem_insert_of_mem a rfl)
  have mb : D.endPt b = x ∧ D.over b = false := hB.superset (mem_insert b _)
  have mb' : D.endPt b' = x ∧ D.over b' = false := hB.superset (mem_insert_of_mem b rfl)
  have hab : a ≠ b ∧ a ≠ b' ∧ a' ≠ b ∧ a' ≠ b' := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp_all
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hab
  have four : ∀ p, D.endPt p = x → p = a ∨ p = a' ∨ p = b ∨ p = b' := fun p hp => by
    cases hop : D.over p
    · rcases hB.subset ⟨hp, hop⟩ with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases hA.subset ⟨hp, hop⟩ with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  let next : Fin D.nE × Bool → Fin D.nE × Bool := fun e =>
    if e = a then b else if e = b then a' else if e = a' then b' else a
  have na : next a = b := if_pos rfl
  have nb : next b = a' := by simp [next, h₁.symm]
  have na' : next a' = b' := by simp [next, ha.symm, h₃]
  have nb' : next b' = a := by simp [next, h₂.symm, h₄.symm, hb.symm]
  refine ⟨next, ⟨x, ?_, ⟨fun e he => ?_, fun e e' he he' => ?_⟩, {a, a'},
    ⟨a, a', ⟨ma.1, ma'.1, ha, ?_, ?_⟩, rfl⟩, fun e e' h => ?_⟩, rfl, hA.symm⟩
  · have hset : {p | D.endPt p = x} = ({a, a', b, b'} : Set _) := Subset.antisymm
      (fun p hp => by simpa using four p hp) (by rintro p (rfl | rfl | rfl | rfl) <;> tauto)
    show {p | D.endPt p = x}.encard = 4
    rw [hset, encard_insert_of_notMem (by simp [ha, h₁, h₂]),
      encard_insert_of_notMem (by simp [h₃, h₄]), encard_pair hb]
    rfl
  · show D.endPt (next e) = x
    rcases four e he with rfl | rfl | rfl | rfl
    · rw [na]; exact mb.1
    · rw [na']; exact mb'.1
    · rw [nb]; exact ma'.1
    · rw [nb']; exact ma.1
  · show ∃ k : ℕ, next^[k] e = e'
    have tr : ∀ {u v w}, (∃ k, next^[k] u = v) → (∃ k, next^[k] v = w) → ∃ k, next^[k] u = w :=
      fun ⟨k, hk⟩ ⟨l, hl⟩ => ⟨l + k, by rw [Function.iterate_add_apply, hk, hl]⟩
    have one : ∀ {u v}, next u = v → ∃ k, next^[k] u = v := fun h => ⟨1, h⟩
    have toA : ∀ p, D.endPt p = x → ∃ k, next^[k] p = a := fun p hp => by
      rcases four p hp with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact tr (one na') (one nb')
      · exact tr (one nb) (tr (one na') (one nb'))
      · exact one nb'
    refine tr (toA e he) ?_
    rcases four e' he' with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact tr (one na) (one nb)
    · exact one na
    · exact tr (one na) (tr (one nb) (one na'))
  · rw [na]; exact h₃.symm
  · rw [na']; exact h₂.symm
  · obtain ⟨he, he', hne, hn, hn'⟩ := h
    change next e ≠ e' at hn
    change D.endPt e = x at he
    change D.endPt e' = x at he'
    change next e' ≠ e at hn'
    have ho : D.over e = D.over e' := by
      rcases four e he with rfl | rfl | rfl | rfl <;>
        rcases four e' he' with rfl | rfl | rfl | rfl <;> simp_all
    show D.label (.inl e.1) (!e.2) = D.label (.inl e'.1) (!(!e'.2))
    rw [Bool.not_not]
    exact (D.opposite e' e (Ne.symm hne) (show D.endPt e' ∈ D.X by rw [he']; exact hx)
      (he.trans he'.symm) ho).2.symm

end Laws

/-! ### A crossing of straight lines -/

/-- The directions of four straight edges from the origin. -/
noncomputable def stdCrossingDir : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]

/-- The four directions are distinct. -/
theorem stdCrossingDir_injective : Function.Injective stdCrossingDir := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [stdCrossingDir, Complex.ext_iff] at h)

/-- The four directions are unit vectors. -/
theorem norm_stdCrossingDir (i : Fin 4) : ‖stdCrossingDir i‖ = 1 := by
  fin_cases i <;> simp [stdCrossingDir]

/-- The velocity of a straight edge. -/
theorem mfderivWithin_stdCrossingEdge (i : Fin 4) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun s : ℝ => s • stdCrossingDir i) (Icc 0 1) t (1 : ℝ) : ℂ) =
      stdCrossingDir i := by
  rw [mfderivWithin_eq_fderivWithin]
  have : HasDerivAt (fun s : ℝ => s • stdCrossingDir i) (stdCrossingDir i) t := by
    simpa using HasDerivAt.smul_const (hasDerivAt_id' (x := t)) (stdCrossingDir i)
  exact this.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht)

/-- The ends of the straight edges. -/
theorem stdCrossingEnd_eq (p : Fin 4 × Bool) :
    (if p.2 then (1 : ℝ) else 0) • stdCrossingDir p.1 = if p.2 then stdCrossingDir p.1 else 0 := by
  cases p.2 <;> simp

/-- The ends at the origin are the starts. -/
theorem stdCrossingEnd_eq_zero_iff (p : Fin 4 × Bool) :
    (if p.2 then (1 : ℝ) else 0) • stdCrossingDir p.1 = 0 ↔ p.2 = false := by
  rw [stdCrossingEnd_eq]
  cases p.2 <;> simp [← norm_ne_zero_iff, norm_stdCrossingDir]

/-- The graph of four straight edges from the origin to `±1` and `±i`. -/
noncomputable def stdCrossingGraph : ManifoldGraph 𝓘(ℝ, ℂ) ℂ where
  V := insert 0 (range stdCrossingDir)
  finite_V := (finite_range stdCrossingDir).insert 0
  nE := 4
  nC := 0
  edge i t := t • stdCrossingDir i
  loop j := j.elim0
  contMDiffOn_edge i := contMDiffOn_iff_contDiffOn.2 (contDiff_id.smul contDiff_const).contDiffOn
  mfderivWithin_edge_ne_zero i t ht h := by
    have := mfderivWithin_stdCrossingEdge i t ht
    rw [h] at this
    have h1 := norm_stdCrossingDir i
    rw [← this] at h1
    change ‖(0 : ℂ)‖ = 1 at h1
    simp at h1
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem i b := by cases b <;> simp
  cell_notMem c s hs := by
    rcases c with i | j
    · simp only [Sum.elim_inl, mem_Ioo] at hs ⊢
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty, union_empty]
      rintro (h | ⟨j, h⟩)
      · exact smul_ne_zero hs.1.ne'
          (norm_ne_zero_iff.1 (by rw [norm_stdCrossingDir]; norm_num)) h
      · have := congrArg norm h
        rw [norm_smul, norm_stdCrossingDir, norm_stdCrossingDir, mul_one,
          Real.norm_of_nonneg hs.1.le] at this
        exact hs.2.ne this.symm
    · exact j.elim0
  cell_inj c c' s s' hs hs' h := by
    rcases c with i | j
    · rcases c' with i' | j'
      · simp only [Sum.elim_inl, mem_Ioo] at hs hs' h
        have hn := congrArg norm h
        rw [norm_smul, norm_smul, norm_stdCrossingDir, norm_stdCrossingDir,
          Real.norm_of_nonneg hs.1.le,
          Real.norm_of_nonneg hs'.1.le] at hn
        simp only [mul_one] at hn
        subst hn
        exact ⟨congrArg Sum.inl (stdCrossingDir_injective (smul_right_injective ℂ hs.1.ne' h)), rfl⟩
      · exact j'.elim0
    · exact j.elim0
  valence_ne_two v hv := by
    rcases hv with rfl | ⟨j, rfl⟩
    · rw [Nat.card_congr (Equiv.subtypeEquivRight fun p => stdCrossingEnd_eq_zero_iff p)]
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
      decide
    · have h : ∀ p : Fin 4 × Bool, (if p.2 then (1 : ℝ) else 0) • stdCrossingDir p.1 =
          stdCrossingDir j ↔ p = (j, true) := by
        rintro ⟨i, b⟩
        rw [stdCrossingEnd_eq]
        cases b
        · simp only [Bool.false_eq_true, ite_false, Prod.mk.injEq, and_false, iff_false]
          intro h
          simpa [h.symm] using norm_stdCrossingDir j
        · simp [stdCrossingDir_injective.eq_iff]
      rw [Nat.card_congr (Equiv.subtypeEquivRight h)]
      simp
  valence_ext v _ hv := by simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hv

/-- The labels of two oriented lines: `false` is the direction towards `1` and towards `i`. -/
def stdCrossingLabel (c : Fin 4 ⊕ Fin 0) (b : Bool) : Bool :=
  b ^^ Sum.elim ![false, true, false, true] Fin.elim0 c

/-- Opposite edges carry one label when oriented through the origin. -/
theorem stdCrossingLabel_opp (i j : Fin 4) (hij : i ≠ j)
    (ho : decide ((j : ℕ) < 2) = decide ((i : ℕ) < 2)) :
    stdCrossingLabel (.inl i) false = stdCrossingLabel (.inl j) true := by
  fin_cases i <;> fin_cases j <;> simp_all [stdCrossingLabel]

/-- The two oriented lines as a labelled graph. -/
noncomputable def stdOrientedGraph : LabeledManifoldGraph 𝓘(ℝ, ℂ) ℂ Bool not where
  toManifoldGraph := stdCrossingGraph
  label := stdCrossingLabel
  involutive := Bool.not_not
  label_not _ _ := Bool.not_xor _ _

/-- The two directions on one line are opposite. -/
theorem stdCrossingDir_opp (i j : Fin 4) (hij : i ≠ j)
    (ho : decide ((j : ℕ) < 2) = decide ((i : ℕ) < 2)) :
    stdCrossingDir j = (-1 : ℝ) • stdCrossingDir i := by
  fin_cases i <;> fin_cases j <;> simp_all [stdCrossingDir]

/-- Directions on different lines are independent. -/
theorem stdCrossingDir_indep (i j : Fin 4) (ho : decide ((j : ℕ) < 2) ≠ decide ((i : ℕ) < 2)) :
    LinearIndependent ℝ ![stdCrossingDir i, stdCrossingDir j] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  fin_cases i <;> fin_cases j <;> simp_all [stdCrossingDir, Complex.ext_iff]

/-- The tangent at the origin of a straight edge. -/
theorem outwardTangent_stdCrossingGraph (i : Fin stdCrossingGraph.nE) :
    ManifoldGraph.outwardTangent 𝓘(ℝ, ℂ) (stdCrossingGraph.edge i) false = stdCrossingDir i := by
  simp only [ManifoldGraph.outwardTangent, Bool.false_eq_true, ite_false, one_smul]
  exact mfderivWithin_stdCrossingEdge i 0 (by simp)

/-- The oriented lines through `±1` and `±i` crossing at the origin, the real line over. -/
noncomputable def stdOrientedCrossing : WithCrossings 𝓘(ℝ, ℂ) ℂ (not : Bool → Bool) where
  toLabeledManifoldGraph := stdOrientedGraph
  X := {0}
  X_subset := by
    simp [stdOrientedGraph, stdCrossingGraph, ModelWithCorners.Boundaryless.boundary_eq_empty]
  over p := decide ((p.1 : ℕ) < 2)
  card_strand x hx b := by
    rw [mem_singleton_iff] at hx
    subst hx
    refine (Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun p : Fin 4 × Bool => p.2 = false ∧ decide ((p.1 : ℕ) < 2) = b)
      fun p => and_congr_left' (stdCrossingEnd_eq_zero_iff p))).trans ?_
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    cases b <;> decide
  opposite p q hpq hx he ho := by
    obtain ⟨i, bi⟩ := p
    obtain ⟨j, bj⟩ := q
    have hi : bi = false := (stdCrossingEnd_eq_zero_iff (i, bi)).1 hx
    have hj : bj = false := (stdCrossingEnd_eq_zero_iff (j, bj)).1 (he.trans hx)
    subst hi hj
    have hij : i ≠ j := fun h => hpq (h ▸ rfl)
    refine ⟨⟨-1, by norm_num, ?_⟩, stdCrossingLabel_opp i j hij ho⟩
    exact (outwardTangent_stdCrossingGraph j).trans ((stdCrossingDir_opp i j hij ho).trans
      (congrArg _ (outwardTangent_stdCrossingGraph i).symm))
  transverse p q hx he ho := by
    obtain ⟨i, bi⟩ := p
    obtain ⟨j, bj⟩ := q
    have hi : bi = false := (stdCrossingEnd_eq_zero_iff (i, bi)).1 hx
    have hj : bj = false := (stdCrossingEnd_eq_zero_iff (j, bj)).1 (he.trans hx)
    subst hi hj
    have key : ∀ u v : ℂ, u = stdCrossingDir i → v = stdCrossingDir j →
        LinearIndependent ℝ ![u, v] := by
      rintro u v rfl rfl
      exact stdCrossingDir_indep i j ho
    exact key _ _ (outwardTangent_stdCrossingGraph i) (outwardTangent_stdCrossingGraph j)

/-- The origin is a four-valent crossing of the oriented lines. -/
theorem stdOrientedCrossing_valence : stdOrientedCrossing.valence 0 = 4 :=
  stdOrientedCrossing.valence_eq_four rfl

/-- Non-example: edges at a right angle are not the two ends of one strand. -/
theorem not_exists_over_bent :
    ¬ ∃ D : WithCrossings 𝓘(ℝ, ℂ) ℂ (not : Bool → Bool), D.X = {0} ∧
      ∃ i j, D.edge i = (fun t => t • (1 : ℂ)) ∧ D.edge j = (fun t => t • Complex.I) ∧
        D.over (i, false) = D.over (j, false) := by
  rintro ⟨D, hX, i, j, hi, hj, ho⟩
  have he : ∀ k, (D.edge k = fun t => t • (1 : ℂ)) ∨ (D.edge k = fun t => t • Complex.I) →
      D.edge k 0 = 0 := by
    rintro k (h | h) <;> simp [h]
  have hij : (i, false) ≠ (j, false) := fun h => by
    obtain rfl : i = j := congrArg Prod.fst h
    have := congrFun (hi.symm.trans hj) 1
    simp [Complex.ext_iff] at this
  obtain ⟨⟨c, hc, h⟩, -⟩ := D.opposite (i, false) (j, false) hij
    (by simpa [he i (Or.inl hi)] using hX.symm ▸ rfl) (by simp [he i (Or.inl hi), he j (Or.inr hj)])
    ho.symm
  have hd : ∀ (v : ℂ), ManifoldGraph.outwardTangent 𝓘(ℝ, ℂ) (fun t : ℝ => t • v) false = v := by
    intro v
    simp only [ManifoldGraph.outwardTangent, Bool.false_eq_true, ite_false, one_smul,
      mfderivWithin_eq_fderivWithin]
    have : HasDerivAt (fun s : ℝ => s • v) v 0 := by
      simpa using HasDerivAt.smul_const (hasDerivAt_id' (x := (0 : ℝ))) v
    exact this.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc zero_lt_one) 0 (by simp))
  simp only [hi, hj, hd] at h
  simp [Complex.ext_iff] at h

/-- The pieces of the crossing lie in the closed unit disc. -/
theorem norm_stdCrossing_support {y : ℂ} (hy : y ∈ stdOrientedCrossing.support) : ‖y‖ ≤ 1 := by
  rcases hy with hv | hp
  · rcases hv with rfl | ⟨i, rfl⟩
    · simp
    · exact (norm_stdCrossingDir i).le
  · obtain ⟨c, t, ht, rfl⟩ := mem_iUnion.1 hp
    rcases c with i | j
    · have hd : ‖stdCrossingDir i‖ = 1 := norm_stdCrossingDir i
      show ‖t • stdCrossingDir i‖ ≤ 1
      rw [norm_smul, hd, mul_one, Real.norm_of_nonneg ht.1]
      exact ht.2
    · exact j.elim0

/-- The disc of radius `1/2`. -/
noncomputable def halfDisc : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)

/-- The disc of radius `1/2` is smoothly embedded. -/
theorem isSmoothEmbedding_halfDisc :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ halfDisc := by
  have hinv : halfDisc.symm.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ ℂ := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn <;>
      rw [contMDiffOn_iff_contDiffOn]
    · exact ((contDiff_id (E := ℂ)).const_smul ((1 / 2 : ℝ))⁻¹).contDiffOn
    · exact ((contDiff_id (E := ℂ)).const_smul ((1 / 2 : ℝ))).contDiffOn
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := Unit) fun x => ?_,
    halfDisc.isEmbedding⟩
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt halfDisc.continuous.continuousAt
    (.prodUnique ℝ ℂ Unit) (chartAt ℂ x) halfDisc.symm.toOpenPartialHomeomorph
    (mem_chart_source ℂ x) (by simp) (IsManifold.chart_mem_maximalAtlas x) hinv ?_
  intro y _
  simp [chartAt_self_eq, halfDisc]

/-- The norm in the disc of radius `1/2`. -/
theorem norm_halfDisc (z : ℂ) : ‖halfDisc z‖ = ‖z‖ / 2 := by
  simp [halfDisc]; ring

/-- Changing the crossing of the oriented lines is a local move in the disc of radius `1/2`. -/
noncomputable def crossingChange :
    stdOrientedCrossing.LocalMove (flipOver stdOrientedCrossing) where
  φ := halfDisc
  isSmoothEmbedding := isSmoothEmbedding_halfDisc
  disjoint_boundary := by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]
  agreesOff := by
    have h : ∀ (S : Set ℂ) (Γ : LabeledManifoldGraph 𝓘(ℝ, ℂ) ℂ Bool not), AgreesOff S Γ Γ :=
      fun S Γ => ⟨rfl, rfl, fun c s _ _ => ⟨c, false, id, 1, one_pos, fun x _ y _ h => h,
        fun t ht => ht.1, fun _ _ => rfl, fun b => congrArg (Γ.label c) (Bool.xor_false b)⟩⟩
    exact ⟨h _ _, h _ _⟩
  disjoint_V := by
    rw [Set.disjoint_left]
    rintro x hx ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    rcases hx with h | ⟨i, h⟩ <;> have := congrArg norm h <;>
      simp [norm_halfDisc, hz, norm_stdCrossingDir] at this
  X_eq := rfl
  overRays_eq x hx := (hx.2 ⟨0, by simp, by rw [hx.1]; simp [halfDisc]⟩).elim
  crosses := by
    rintro y ⟨hs, z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    have hn : ‖halfDisc z‖ = 1 / 2 := by rw [norm_halfDisc, hz]
    rcases hs with hv | hp
    · rcases hv with h | ⟨i, h⟩ <;> have := congrArg norm h <;>
        simp [hn, norm_stdCrossingDir] at this
    obtain ⟨c, t, ht, he⟩ := mem_iUnion.1 hp
    rcases c with i | j
    swap
    · exact j.elim0
    change t • stdCrossingDir i = halfDisc z at he
    have hd : ‖stdCrossingDir i‖ = 1 := norm_stdCrossingDir i
    have ht2 : t = 1 / 2 := by
      have := congrArg norm he
      rwa [hn, norm_smul, hd, mul_one, Real.norm_of_nonneg ht.1] at this
    rw [← he, ht2]
    have hcont : Continuous (fun s : ℝ => s • stdCrossingDir i) := by fun_prop
    have hmem : ∀ s : ℝ, 0 < s → s < 1 → s • stdCrossingDir i ∈ stdOrientedCrossing.support :=
      fun s h₀ h₁ => Or.inr (mem_iUnion.2 ⟨.inl i, s, ⟨h₀.le, h₁.le⟩, rfl⟩)
    have hin : (1 / 2 : ℝ) • stdCrossingDir i ∈
        closure (stdOrientedCrossing.support ∩ halfDisc '' ball 0 1) := by
      refine mem_closure_of_tendsto ((hcont.tendsto (1 / 2)).mono_left
        (nhdsWithin_le_nhds (s := Iio (1 / 2 : ℝ)))) ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs
      refine ⟨hmem s hs.1 (by linarith [hs.2]), (2 * s) • stdCrossingDir i, ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, hd, mul_one, Real.norm_of_nonneg (by linarith [hs.1])]
        linarith [hs.2]
      · show halfDisc ((2 * s) • stdCrossingDir i) = s • stdCrossingDir i
        simp [halfDisc, Complex.real_smul]; ring
    refine ⟨hin, hin, mem_closure_of_tendsto ((hcont.tendsto (1 / 2)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (1 / 2 : ℝ)))) ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (show (1 / 2 : ℝ) < 1 by norm_num)] with s hs
    refine ⟨hmem s (by linarith [hs.1]) hs.2, ?_⟩
    rintro ⟨w, hw, hw'⟩
    rw [mem_closedBall_zero_iff] at hw
    have := congrArg norm hw'
    rw [norm_halfDisc, norm_smul, hd, mul_one, Real.norm_of_nonneg (by linarith [hs.1])] at this
    linarith [hs.1]

/-- The oriented lines with their meeting no longer marked as a crossing. -/
noncomputable def stdUnmarked : WithCrossings 𝓘(ℝ, ℂ) ℂ (not : Bool → Bool) where
  toLabeledManifoldGraph := stdOrientedGraph
  X := ∅
  X_subset := empty_subset _
  over := stdOrientedCrossing.over
  card_strand _ hx := hx.elim
  opposite _ _ _ hx := hx.elim
  transverse _ _ hx := hx.elim

/-- Over and under are kept off the disc: a local move that changes the crossing has it in its
disc. -/
theorem zero_mem_disc_crossingChange
    (m : stdOrientedCrossing.LocalMove (flipOver stdOrientedCrossing)) : (0 : ℂ) ∈ m.disc := by
  by_contra h0
  have h1 : (1 : ℂ) ∈ stdOrientedCrossing.overRays 0 :=
    ⟨((0 : Fin 4), false), (stdCrossingEnd_eq_zero_iff ((0 : Fin 4), false)).2 rfl, rfl, 1, by
      rw [one_smul]; exact (outwardTangent_stdCrossingGraph (0 : Fin 4)).symm⟩
  rw [m.overRays_eq 0 ⟨rfl, h0⟩] at h1
  obtain ⟨⟨i, b⟩, hp, ho, c, hc⟩ := h1
  obtain rfl : b = false := (stdCrossingEnd_eq_zero_iff (i, b)).1 hp
  replace ho : (!decide ((i : ℕ) < 2)) = true := ho
  replace hc : (1 : ℂ) = c • stdCrossingDir i :=
    hc.trans (congrArg (c • ·) (outwardTangent_stdCrossingGraph i))
  have key : ∀ i : Fin 4, ¬ (i : ℕ) < 2 → (stdCrossingDir i).re = 0 := by
    intro i
    fin_cases i <;> simp [stdCrossingDir]
  have := congrArg Complex.re hc
  simp [Complex.real_smul, key i (by simpa using ho)] at this

/-- Crossings are kept off the disc: a local move that removes the mark of the crossing has it in
its disc. -/
theorem zero_mem_disc_stdUnmarked (m : stdOrientedCrossing.LocalMove stdUnmarked) :
    (0 : ℂ) ∈ m.disc := by
  by_contra h0
  exact (m.X_eq.subset ⟨rfl, fun h => h0 (image_mono ball_subset_closedBall h)⟩).1

/-- A crossing change keeps the ends of the strands. -/
theorem crossingChange_sameEnds : crossingChange.SameEnds :=
  fun y _ z _ => (connects_flipOver_iff stdOrientedCrossing _ y z).symm

/-- A crossing change changes the diagram. -/
theorem crossingChange_ne : stdOrientedCrossing ≠ flipOver stdOrientedCrossing := by
  intro h
  have hP : ∀ D : WithCrossings 𝓘(ℝ, ℂ) ℂ (not : Bool → Bool), D = stdOrientedCrossing →
      ∀ p : Fin D.nE × Bool, (p.1 : ℕ) = 0 → D.over p = true := by
    rintro D rfl ⟨i, b⟩ hi
    simp only at hi
    simp [stdOrientedCrossing]
    omega
  have := hP (flipOver stdOrientedCrossing) h.symm ((0 : Fin 4), false) rfl
  simp [stdOrientedCrossing, flipOver] at this

/-- A crossing change is no Reidemeister move. -/
theorem not_reidemeisterMove_crossingChange :
    ¬ stdOrientedCrossing.ReidemeisterMove (flipOver stdOrientedCrossing) :=
  not_reidemeisterMove_of_X_eq_singleton (x := 0) rfl rfl

/-- A crossing change is no move at a vertex. -/
theorem crossingChange_not_isV_isVkl :
    ¬ crossingChange.IsV ∧ ∀ k l, ¬ crossingChange.IsVkl k l := by
  have key : ∀ (D : WithCrossings 𝓘(ℝ, ℂ) ℂ (not : Bool → Bool)),
      D = stdOrientedCrossing ∨ D = flipOver stdOrientedCrossing →
      ∀ v, D.V ∩ crossingChange.disc = insert v (D.X ∩ crossingChange.disc) → v ∈ D.X := by
    intro D hD v hv
    have hVX : D.V = stdCrossingGraph.V ∧ D.X = {0} := by rcases hD with rfl | rfl <;> exact ⟨rfl, rfl⟩
    obtain ⟨hm, z, hz, hzv⟩ := (hv ▸ mem_insert v _ : v ∈ D.V ∩ crossingChange.disc)
    rw [hVX.2]
    rw [hVX.1] at hm
    rcases hm with h | ⟨i, h⟩
    · exact h
    · have := congrArg norm (h.trans hzv.symm)
      rw [norm_stdCrossingDir, show crossingChange.φ z = halfDisc z from rfl, norm_halfDisc] at this
      rw [mem_closedBall_zero_iff] at hz
      linarith
  constructor
  · rintro ⟨D₁, D₂, hd, v, hV, hv, -⟩
    exact hv (key D₁ (by rcases hd with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]) v hV)
  · rintro k l ⟨D₁, D₂, hd, v, y, b, ⟨hV, hv, -⟩, -⟩
    exact hv (key D₁ (by rcases hd with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]) v hV)

end LabeledManifoldGraph.WithCrossings

namespace LabeledManifoldGraph.WithCrossings.KinkRemoval

open Set Metric
open scoped Manifold ContDiff

open ManifoldGraph ManifoldGraph.KinkModel

/-- A connected piece of a graph in the closed disc of radius `2` approaches each of its finitely
many points on the rim from inside. -/
theorem mem_closure_inside {Γ : LabeledManifoldGraph 𝓘(ℝ, ℂ) ℂ Unit id}
    (hc : IsConnected (Γ.support ∩ kinkPhi '' closedBall 0 1))
    (hfin : (Γ.support ∩ kinkPhi '' sphere 0 1).ncard = 2) {z : ℂ} (hz : z ∈ Γ.support)
    (hzB : ‖z‖ < 2) {y : ℂ} (hy : y ∈ Γ.support) (hyn : ‖y‖ = 2) :
    y ∈ closure (Γ.support ∩ kinkPhi '' ball 0 1) := by
  refine mem_closure_inter_of_isPreconnected hc.isPreconnected inter_subset_left
    ⟨hy, (mem_kinkPhi_closedBall y).2 hyn.le⟩
    ⟨z, ⟨hz, (mem_kinkPhi_closedBall z).2 hzB.le⟩, (mem_kinkPhi_ball z).2 hzB⟩
    (Set.finite_of_ncard_ne_zero (by rw [hfin]; norm_num)) fun x hx => ?_
  rcases lt_or_eq_of_le ((mem_kinkPhi_closedBall x).1 hx.2) with h | h
  · exact Or.inl ((mem_kinkPhi_ball x).2 h)
  · exact Or.inr ⟨hx.1, (mem_kinkPhi_sphere x).2 h⟩

/-- The straight arc meets the rim in two points. -/
theorem ncard_arcGraph_support_rim : (arcGraph.support ∩ kinkPhi '' sphere 0 1).ncard = 2 := by
  have h : arcGraph.support ∩ kinkPhi '' sphere 0 1 =
      kinkGraph.support ∩ kinkPhi '' sphere 0 1 := by
    have hb : ∀ y : ℂ, y ∈ kinkPhi '' sphere 0 1 → y ∉ kinkPhi '' ball 0 1 := fun y hy hb => by
      rw [mem_kinkPhi_sphere] at hy
      rw [mem_kinkPhi_ball, hy] at hb
      exact lt_irrefl _ hb
    ext y
    exact ⟨fun hy => ⟨(agreesOff_kink_arc.1.1.superset ⟨hy.1, hb y hy.2⟩).1, hy.2⟩,
      fun hy => ⟨(agreesOff_kink_arc.1.1.subset ⟨hy.1, hb y hy.2⟩).1, hy.2⟩⟩
  rw [h, ncard_kinkGraph_support_rim]

/-- The origin is on the straight arc. -/
theorem zero_mem_arcGraph : (0 : ℂ) ∈ arcGraph.support := by
  have h := arcEdge_mem_support (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [arcEdge_eq] at h
  norm_num at h
  exact h

/-- The strand along the real axis with one loop, the part entering the loop over the part that
leaves it. -/
noncomputable def kink : WithCrossings 𝓘(ℝ, ℂ) ℂ (id : Unit → Unit) where
  toLabeledManifoldGraph := kinkGraph
  X := {0}
  X_subset := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty, sdiff_empty]
    exact singleton_subset_iff.2 ⟨1, by simp [kinkVtx]⟩
  over := kinkOver
  card_strand x hx b := by
    rw [mem_singleton_iff] at hx
    subst hx
    exact kink_card_strand b
  opposite p q hpq hx he ho :=
    ⟨kink_opposite p q hpq ((kinkEnd_eq_zero_iff p).1 hx)
      ((kinkEnd_eq_zero_iff q).1 (he.trans hx)) ho, rfl⟩
  transverse p q hx he ho :=
    kink_transverse p q ((kinkEnd_eq_zero_iff p).1 hx) ((kinkEnd_eq_zero_iff q).1 (he.trans hx)) ho

/-- The straight strand from `-3` to `3`. -/
noncomputable def arc : WithCrossings 𝓘(ℝ, ℂ) ℂ (id : Unit → Unit) where
  toLabeledManifoldGraph := arcGraph
  X := ∅
  X_subset := empty_subset _
  over _ := false
  card_strand _ hx := by simp at hx
  opposite _ _ _ hx := by simp at hx
  transverse _ _ hx := by simp at hx

/-- The kink is pulled straight in the disc of radius `2`. -/
noncomputable def kinkMove : kink.LocalMove arc where
  φ := kinkPhi
  isSmoothEmbedding := isSmoothEmbedding_kinkPhi
  disjoint_boundary := by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]
  agreesOff := agreesOff_kink_arc
  disjoint_V := disjoint_kinkGraph_V_rim
  X_eq := by
    change ({0} : Set ℂ) \ _ = (∅ : Set ℂ) \ _
    rw [empty_sdiff, sdiff_eq_empty]
    rintro y rfl
    exact (mem_kinkPhi_ball _).2 (by simp)
  overRays_eq x hx :=
    absurd ((mem_kinkPhi_closedBall x).2 (by rw [show x = 0 from hx.1]; simp)) hx.2
  crosses y hy := by
    have hn := (mem_kinkPhi_sphere y).1 hy.2
    have h' : y ∈ arcGraph.support := (agreesOff_kink_arc.1.1.subset
      ⟨hy.1, fun hb => by rw [mem_kinkPhi_ball, hn] at hb; exact lt_irrefl _ hb⟩).1
    exact ⟨mem_closure_inside isConnected_kinkGraph_disc ncard_kinkGraph_support_rim
        (kinkEnd_eq_zero_iff (0, true) |>.2 rfl ▸ kinkEdge_mem_support ⟨zero_le_one, le_rfl⟩)
        (by simp) hy.1 hn,
      mem_closure_inside isConnected_arcGraph_disc ncard_arcGraph_support_rim zero_mem_arcGraph
        (by simp) h' hn,
      kinkGraph_crosses y hy⟩

/-- Pulling the kink straight is RI. -/
theorem kinkMove_isRI : kinkMove.IsRI := by
  refine ⟨ncard_kinkGraph_support_rim, ?_, ?_, arcGraph_V_inter_disc, isConnected_kinkGraph_disc,
    isConnected_arcGraph_disc⟩
  · change (({0} : Set ℂ) ∩ kinkPhi '' closedBall 0 1).ncard = 1
    rw [inter_eq_left.2 (singleton_subset_iff.2 ((mem_kinkPhi_closedBall 0).2 (by simp))),
      ncard_singleton]
  · change kinkGraph.V ∩ kinkPhi '' closedBall 0 1 ⊆ {0}
    rw [kinkGraph_V_inter_disc]

/-- Removing a kink is a Reidemeister move. -/
theorem reidemeisterMove_kink_arc : kink.ReidemeisterMove arc :=
  ⟨_, _, Or.inl ⟨rfl, rfl⟩, kinkMove, Or.inl kinkMove_isRI⟩

/-- Adding a kink is a Reidemeister move. -/
theorem reidemeisterMove_arc_kink : arc.ReidemeisterMove kink :=
  ⟨_, _, Or.inr ⟨rfl, rfl⟩, kinkMove, Or.inl kinkMove_isRI⟩

/-- No Reidemeister move takes the kink to itself. -/
theorem not_reidemeisterMove_kink_self : ¬ kink.ReidemeisterMove kink :=
  not_reidemeisterMove_of_X_eq_singleton (x := 0) rfl rfl

/-- The strand with two kinks, at `-1` and at `1`; their signs are opposite for `s = false` and
equal for `s = true`. -/
noncomputable def dkink (s : Bool) : WithCrossings 𝓘(ℝ, ℂ) ℂ (id : Unit → Unit) where
  toLabeledManifoldGraph := dkGraph
  X := {-1, 1}
  X_subset := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty, sdiff_empty]
    rintro y (rfl | rfl)
    · exact ⟨1, by simp [dkVtx]⟩
    · exact ⟨2, by simp [dkVtx]⟩
  over := dkOver s
  card_strand _ hx b := dk_card_strand_mem s hx b
  opposite p q hpq hx he ho :=
    ⟨dk_opposite s p q hpq ((dkEnd_mem_iff p).1 hx) (dkEndIdx_eq he) ho, rfl⟩
  transverse p q hx he ho :=
    dk_transverse s p q ((dkEnd_mem_iff p).1 hx) (dkEndIdx_eq he) ho

/-- The two kinks are pulled straight in the disc of radius `2`. -/
noncomputable def dkMove (s : Bool) : (dkink s).LocalMove arc where
  φ := kinkPhi
  isSmoothEmbedding := isSmoothEmbedding_kinkPhi
  disjoint_boundary := by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]
  agreesOff := agreesOff_dk_arc
  disjoint_V := disjoint_dkGraph_V_rim
  X_eq := by
    change ({-1, 1} : Set ℂ) \ _ = (∅ : Set ℂ) \ _
    rw [empty_sdiff, sdiff_eq_empty]
    exact dkX_subset_ball
  overRays_eq x hx :=
    absurd (image_mono ball_subset_closedBall (dkX_subset_ball hx.1)) hx.2
  crosses y hy := by
    have hn := (mem_kinkPhi_sphere y).1 hy.2
    have h' : y ∈ arcGraph.support := (agreesOff_dk_arc.1.1.subset
      ⟨hy.1, fun hb => by rw [mem_kinkPhi_ball, hn] at hb; exact lt_irrefl _ hb⟩).1
    have h1 : (-1 : ℂ) ∈ dkGraph.support := by
      have h := dkEdge_mem_support (i := 1) (t := 0) ⟨le_rfl, zero_le_one⟩
      rw [show dkEdge 1 0 = dkVtx (dkEndIdx (1, false)) from dkEdge_end (1, false)] at h
      simpa [dkVtx, dkEndIdx] using h
    exact ⟨mem_closure_inside isConnected_dkGraph_disc ncard_dkGraph_support_rim h1
        (by norm_num) hy.1 hn,
      mem_closure_inside isConnected_arcGraph_disc ncard_arcGraph_support_rim zero_mem_arcGraph
        (by simp) h' hn,
      dkGraph_crosses y hy⟩

/-- The kinks of `dkink s` in the coordinates of the disc, and their signs. -/
theorem dkink_isKink_iff (s : Bool) (ℓ : Fin 5) (ε : SignType) :
    (dkink s).IsKink kinkPhi ℓ ε ↔
      (ℓ = 1 ∨ ℓ = 3) ∧ ε = if dkOver s (ℓ, false) then -1 else 1 := by
  constructor
  · rintro ⟨hloop, -, -, z, a, b, -, ha, hb, hs⟩
    have hℓ := (dkEdge_loop_iff ℓ).1 hloop
    exact ⟨hℓ, hs.symm.trans (dk_lobe_sign hℓ (dkOver s (ℓ, false)) ha hb)⟩
  · rintro ⟨hℓ, rfl⟩
    have hv := dk_lobe_vectors hℓ (dkOver s (ℓ, false)) (dkEdge ℓ 0 / 2)
    refine ⟨(dkEdge_loop_iff ℓ).2 hℓ, ?_, ?_, dkEdge ℓ 0 / 2, _, _, ?_, hv.1, hv.2,
      dk_lobe_sign hℓ _ hv.1 hv.2⟩
    · exact (dkEnd_mem_iff (ℓ, false)).2 (by rcases hℓ with rfl | rfl <;> decide)
    · rcases hℓ with rfl | rfl
      · exact Bool.noConfusion
      · cases s <;> exact Bool.noConfusion
    · show 2 * (dkEdge ℓ 0 / 2) = dkEdge ℓ 0
      ring

/-- Two kinks of opposite signs: the move is RIb. -/
theorem dkMove_isRIb : (dkMove false).IsRIb := by
  refine ⟨dkink false, arc, Or.inl ⟨rfl, rfl⟩, ncard_dkGraph_support_rim, ?_, ?_,
    arcGraph_V_inter_disc, isConnected_dkGraph_disc,
    isConnected_arcGraph_disc, (3 : Fin 5), (1 : Fin 5), ?_, ?_,
    (dkink_isKink_iff false 3 1).2 ⟨Or.inr rfl, rfl⟩,
    (dkink_isKink_iff false 1 (-1)).2 ⟨Or.inl rfl, rfl⟩⟩
  · change (({-1, 1} : Set ℂ) ∩ kinkPhi '' closedBall 0 1).ncard = 2
    rw [inter_eq_left.2 (dkX_subset_ball.trans (image_mono ball_subset_closedBall)), ncard_dkX]
  · change dkGraph.V ∩ kinkPhi '' closedBall 0 1 ⊆ {-1, 1}
    rw [dkGraph_V_inter_disc]
  · rintro _ ⟨t, ht, rfl⟩
    exact dkEdge_three_mem_disc ht
  · rintro _ ⟨t, ht, rfl⟩
    exact dkEdge_one_mem_disc ht

/-- Adding two kinks of opposite signs is RIb too. -/
theorem exists_isRIb_arc_dkink : ∃ m : arc.LocalMove (dkink false), m.φ = kinkPhi ∧ m.IsRIb :=
  ⟨(dkMove false).symm, rfl, (dkMove false).isRIb_symm_iff.2 dkMove_isRIb⟩

/-- Two kinks of equal signs: the move is not RIb. -/
theorem not_isRIb_dkink_equal_signs : ¬ (dkMove true).IsRIb := by
  rintro ⟨D₁, D₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -, h2, -, -, -, -, ℓ, -, -, -, h, -⟩
  · rcases (dkink_isKink_iff true ℓ 1).1 h with ⟨rfl | rfl, h⟩ <;> exact absurd h (by decide)
  · exact absurd h2 (by simp [arc])

/-- A single kink is not RIb. -/
theorem not_isRIb_kink_arc (m : kink.LocalMove arc) : ¬ m.IsRIb := fun h => by
  have h1 : (kink.X ∩ m.disc).ncard ≤ 1 :=
    (ncard_le_ncard inter_subset_left (finite_singleton (0 : ℂ))).trans (ncard_singleton 0).le
  have h0 : (arc.X ∩ m.disc).ncard = 0 := by simp [arc]
  rcases LocalMove.IsRIb.ncard_X m h with h | h <;> omega

end LabeledManifoldGraph.WithCrossings.KinkRemoval

namespace LabeledManifoldGraph.WithCrossings.MoveExamples

open Set Metric
open scoped Manifold ContDiff

open ManifoldGraph ManifoldGraph.MoveModels
open ManifoldGraph.KinkModel (graphPt)
open ArcModel

/-! ### Diagrams from models -/

section Models

variable {nV nE : ℕ} {A : ArcModel nV nE}

/-- The diagram of a model with marked crossings. -/
noncomputable def ofMarking (μ : A.Marking) : WithCrossings 𝓘(ℝ, ℂ) ℂ (id : Unit → Unit) where
  toLabeledManifoldGraph := A.toGraph
  X := μ.points
  X_subset := μ.points_subset
  over := μ.over
  card_strand _ hx b := μ.card_points hx b
  opposite _ _ hpq hx he ho := ⟨μ.opposite hpq hx he ho, rfl⟩
  transverse _ _ hx he ho := μ.transverse hx he ho

/-- Two models that coincide off the disc of radius `5/2`, their crossings inside it, give a
local move. -/
noncomputable def moveOfModels {mV mE : ℕ} {B : ArcModel mV mE} (μ : A.Marking) (ν : B.Marking)
    {cA : Fin nE → ℝ} {cB : Fin mE → ℝ} (hA : IsCutAt A cA) (hB : IsCutAt B cB)
    (h : AgreesOff (movePhi '' ball 0 1) A.toGraph B.toGraph ∧
      AgreesOff (movePhi '' ball 0 1) B.toGraph A.toGraph)
    (hμ : ∀ k ∈ μ.crossings, ‖A.vtx k‖ < 5 / 2) (hν : ∀ k ∈ ν.crossings, ‖B.vtx k‖ < 5 / 2) :
    (ofMarking μ).LocalMove (ofMarking ν) where
  φ := movePhi
  isSmoothEmbedding := isSmoothEmbedding_movePhi
  disjoint_boundary := by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]
  agreesOff := h
  disjoint_V := Set.disjoint_left.2 <| by
    rintro _ ⟨k, rfl⟩ hk
    exact hA.vtx k ((mem_movePhi_sphere _).1 hk)
  X_eq := by
    have inside : ∀ {a b : ℕ} {C : ArcModel a b} (ρ : C.Marking),
        (∀ k ∈ ρ.crossings, ‖C.vtx k‖ < 5 / 2) → ρ.points \ movePhi '' ball 0 1 = ∅ := by
      intro a b C ρ hρ
      refine sdiff_eq_empty.2 ?_
      rintro _ ⟨k, hk, rfl⟩
      exact (mem_movePhi_ball _).2 (hρ k hk)
    exact (inside μ hμ).trans (inside ν hν).symm
  overRays_eq x hx := by
    obtain ⟨⟨k, hk, rfl⟩, hout⟩ := hx
    exact absurd ((mem_movePhi_closedBall _).2 (hμ k hk).le) hout
  crosses y hy := by
    have hy' : y ∈ B.toGraph.support := (h.1.1.subset ⟨hy.1, fun hb => by
      rw [mem_movePhi_ball, (mem_movePhi_sphere y).1 hy.2] at hb
      exact lt_irrefl _ hb⟩).1
    exact ⟨(hA.crosses y hy).1, (hB.crosses y ⟨hy', hy.2⟩).1, (hA.crosses y hy).2⟩

/-- The disc of the moves between models. -/
abbrev moveDisc : Set ℂ := movePhi '' closedBall 0 1

/-- The rim of the moves between models. -/
abbrev moveRim : Set ℂ := movePhi '' sphere 0 1

variable {μ : A.Marking}

/-- Two parameters of one point of the strands lie on pieces with one value of an invariant:
a function of the edge that agrees on two ends at one point, unless they are the upper and the
lower strand of a crossing. -/
theorem invariant_eq {α : Type*} (g : Fin nE → α)
    (hg : ∀ p q : Fin nE × Bool, A.endIdx p = A.endIdx q →
      (A.endIdx p ∈ μ.crossings → μ.over p = μ.over q) → g p.1 = g q.1)
    {i j : Fin nE} {s t : ℝ} (h : (ofMarking μ).SameStrandPoint (.inl i, s) (.inl j, t)) :
    g i = g j := by
  obtain ⟨hs, ht, he, hX⟩ := h
  change s ∈ Icc (0 : ℝ) 1 at hs
  change t ∈ Icc (0 : ℝ) 1 at ht
  change A.curve i s = A.curve j t at he
  have split : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 →
      u ∈ Ioo (0 : ℝ) 1 ∨ ∃ b : Bool, u = if b then 1 else 0 := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · exact Or.inr ⟨false, by simp [← h0]⟩
    rcases eq_or_lt_of_le hu.2 with h1 | h1
    · exact Or.inr ⟨true, by simp [h1]⟩
    exact Or.inl ⟨h0, h1⟩
  have hmem : ∀ (i : Fin nE) (b : Bool), A.curve i (if b then 1 else 0) ∈ range A.vtx :=
    fun i b => ⟨_, (A.curve_end (i, b)).symm⟩
  rcases split hs with hs' | ⟨b, rfl⟩ <;> rcases split ht with ht' | ⟨c, rfl⟩
  · obtain ⟨hij, -⟩ := A.toGraph.cell_inj (.inl i) (.inl j) s t hs' ht' he
    rw [Sum.inl.inj hij]
  · exact absurd (Or.inl (show A.curve i s ∈ range A.vtx from he ▸ hmem j c))
      (A.toGraph.cell_notMem (.inl i) s hs')
  · exact absurd (Or.inl (show A.curve j t ∈ range A.vtx from he ▸ hmem i b))
      (A.toGraph.cell_notMem (.inl j) t ht')
  · refine hg (i, b) (j, c) ?_ fun hk => hX (i, b) (j, c) rfl rfl ?_
    · rw [← A.vtx_injective.eq_iff, ← A.curve_end, ← A.curve_end]
      exact he
    · exact (μ.curve_end_mem_points (i, b)).2 hk

/-- The value of an invariant at a point of the strands. -/
noncomputable def strandValue {α : Type*} (g : Fin nE → α)
    (hg : ∀ p q : Fin nE × Bool, A.endIdx p = A.endIdx q →
      (A.endIdx p ∈ μ.crossings → μ.over p = μ.over q) → g p.1 = g q.1) :
    (ofMarking μ).Strands → α :=
  Quot.lift (fun a => Sum.elim g (fun j => j.elim0) a.1) <| by
    rintro ⟨i | j, s⟩ ⟨i' | j', t⟩ h
    · exact invariant_eq g hg h
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0

/-- An invariant is constant along a strand: a point reached inside `K` is in `K`, on an edge with
the same value. -/
theorem exists_of_reaches {α : Type*} (g : Fin nE → α)
    (hg : ∀ p q : Fin nE × Bool, A.endIdx p = A.endIdx q →
      (A.endIdx p ∈ μ.crossings → μ.over p = μ.over q) → g p.1 = g q.1)
    {K : Set ℂ} {a : (ofMarking μ).Strands} {y : ℂ} (h : (ofMarking μ).Reaches K a y) :
    ∃ j, ∃ x ∈ Icc (A.lo j) (A.hi j),
      graphPt (A.height j) x = y ∧ g j = strandValue g hg a ∧ y ∈ K := by
  obtain ⟨c, t, rfl, S, hS, ha, hb, hall⟩ := h
  let _ : TopologicalSpace α := ⊥
  have _ : DiscreteTopology α := ⟨rfl⟩
  have hcont : Continuous (strandValue g hg) :=
    continuous_quot_lift _ (continuous_of_discreteTopology.comp continuous_fst)
  have heq : strandValue g hg a = strandValue g hg (Quot.mk _ (c, t)) :=
    hS.constant hcont.continuousOn ha hb
  obtain ⟨c', t', ht', hK, hq⟩ := hall _ hb
  have hp := (ofMarking μ).path_eq_of_mk_eq hq
  rw [heq, ← hq]
  rcases c' with j | j
  swap
  · exact j.elim0
  exact ⟨j, _, A.abscissa_mem ht', hp, rfl, hp ▸ hK⟩

/-- Two joined points have one value. -/
theorem strandValue_eq_of_joinedIn {α : Type*} (g : Fin nE → α)
    (hg : ∀ p q : Fin nE × Bool, A.endIdx p = A.endIdx q →
      (A.endIdx p ∈ μ.crossings → μ.over p = μ.over q) → g p.1 = g q.1)
    {K : Set ℂ} {a b : (ofMarking μ).Strands} (h : (ofMarking μ).JoinedIn K a b) :
    strandValue g hg a = strandValue g hg b := by
  obtain ⟨S, hS, ha, hb, -⟩ := h
  let _ : TopologicalSpace α := ⊥
  have _ : DiscreteTopology α := ⟨rfl⟩
  exact hS.constant (continuous_quot_lift _
    (continuous_of_discreteTopology.comp continuous_fst)).continuousOn ha hb

variable (μ) in
/-- The point of the strands over the abscissa `x` of the edge `i`. -/
noncomputable def pt (i : Fin nE) (x : ℝ) : (ofMarking μ).Strands :=
  Quot.mk _ (.inl i, A.param i x)

/-- The ends as points over abscissae. -/
theorem endLift_eq_pt (p : Fin nE × Bool) :
    (ofMarking μ).endLift p = pt μ p.1 (A.vtx (A.endIdx p)).re := by
  obtain ⟨i, b⟩ := p
  have h : (if b then (1 : ℝ) else 0) = A.param i (A.vtx (A.endIdx (i, b))).re := by
    cases b
    · simp [param, lo]
    · rw [param, if_pos rfl]
      exact (div_self (A.sub_pos i).ne').symm
  exact congrArg (Quot.mk _) (Prod.ext rfl h)

/-- An interval of an edge inside `K` joins the points over its abscissae. -/
theorem joinedIn_pt {K : Set ℂ} {i : Fin nE} {x₁ x₂ : ℝ} (h₁ : x₁ ∈ Icc (A.lo i) (A.hi i))
    (h₂ : x₂ ∈ Icc (A.lo i) (A.hi i)) (hK : ∀ x ∈ uIcc x₁ x₂, graphPt (A.height i) x ∈ K) :
    (ofMarking μ).JoinedIn K (pt μ i x₁) (pt μ i x₂) := by
  have hc : Continuous (pt μ i) :=
    continuous_quot_mk.comp (continuous_const.prodMk (by unfold param; fun_prop))
  refine ⟨pt μ i '' uIcc x₁ x₂, isPreconnected_uIcc.image _ hc.continuousOn,
    mem_image_of_mem _ left_mem_uIcc, mem_image_of_mem _ right_mem_uIcc, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨.inl i, A.param i x, A.param_mem (uIcc_subset_Icc h₁ h₂ hx), ?_, rfl⟩
  change A.curve i (A.param i x) ∈ K
  rw [A.curve_param]
  exact hK x hx

/-- Two abscissae within the cut are joined in the disc along their edge. -/
theorem joinedIn_disc {c : Fin nE → ℝ} (hA : IsCutAt A c) {i : Fin nE} {x₁ x₂ : ℝ}
    (h₁ : x₁ ∈ Icc (A.lo i) (A.hi i)) (h₂ : x₂ ∈ Icc (A.lo i) (A.hi i)) (ha : |x₁| ≤ c i)
    (hb : |x₂| ≤ c i) : (ofMarking μ).JoinedIn moveDisc (pt μ i x₁) (pt μ i x₂) := by
  refine joinedIn_pt h₁ h₂ fun x hx => (mem_movePhi_closedBall _).2 ?_
  rw [hA.le_iff (uIcc_subset_Icc h₁ h₂ hx)]
  exact abs_le.2 (uIcc_subset_Icc (abs_le.1 ha) (abs_le.1 hb) hx)

/-- The point over an abscissa is reached from what is joined to it. -/
theorem reaches_pt {K : Set ℂ} {a : (ofMarking μ).Strands} {i : Fin nE} {x : ℝ}
    (h : (ofMarking μ).JoinedIn K a (pt μ i x)) :
    (ofMarking μ).Reaches K a (graphPt (A.height i) x) :=
  ⟨.inl i, A.param i x, A.curve_param i x, h⟩

/-- A point of a piece is the point over its abscissa. -/
theorem mk_eq_pt (i : Fin nE) (t : ℝ) :
    (Quot.mk _ (.inl i, t) : (ofMarking μ).Strands) =
      pt μ i (A.lo i + (A.hi i - A.lo i) * t) := by
  have := (A.sub_pos i).ne'
  refine congrArg (Quot.mk _) (Prod.ext rfl ?_)
  show t = _
  rw [param]
  field_simp
  ring

end Models

/-- A point reached is a point of the diagram. -/
theorem support_of_reaches {nV nE : ℕ} {A : ArcModel nV nE} {μ : A.Marking} {K : Set ℂ}
    {a : (ofMarking μ).Strands} {y : ℂ} (h : (ofMarking μ).Reaches K a y) :
    y ∈ (ofMarking μ).support := by
  obtain ⟨c, t, rfl, S, -, -, hS, hall⟩ := h
  obtain ⟨c', t', ht', -, hq⟩ := hall _ hS
  exact Or.inr (mem_iUnion.2 ⟨c', t', ht', (ofMarking μ).path_eq_of_mk_eq hq⟩)

/-! ### The triangle -/

/-- The triangle with the moving strand above the meeting of the others (`σ = true`) or below it,
with levels in a linear order (`cyc = false`) or cyclic. -/
noncomputable def tri (σ cyc : Bool) : WithCrossings 𝓘(ℝ, ℂ) ℂ (id : Unit → Unit) :=
  ofMarking (triMarking σ cyc)

/-- The strand number is an invariant. -/
theorem triStrand_invariant (σ cyc : Bool) : ∀ p q : Fin 9 × Bool,
    (triangle σ).endIdx p = (triangle σ).endIdx q →
      ((triangle σ).endIdx p ∈ (triMarking σ cyc).crossings →
        (triMarking σ cyc).over p = (triMarking σ cyc).over q) →
      triStrand p.1 = triStrand q.1 := by
  show ∀ p q : Fin 9 × Bool, triEndIdx σ p = triEndIdx σ q →
    (triEndIdx σ p ∈ ({6, 7, 8} : Finset (Fin 9)) → triUpper σ cyc p = triUpper σ cyc q) →
      triStrand p.1 = triStrand q.1
  cases σ <;> cases cyc <;> decide

/-- The strand through a point of the strands of the triangle. -/
noncomputable def strandOf (σ cyc : Bool) : (tri σ cyc).Strands → Fin 3 :=
  strandValue triStrand (triStrand_invariant σ cyc)

/-- The abscissa at which a strand leaves the disc. -/
noncomputable def cutOf (k : Fin 3) : ℝ := if k = 2 then 12 / 5 else 2

/-- The point where the strand `k` meets the rim on the right (`s = true`) or on the left. -/
noncomputable def rimPt (k : Fin 3) (s : Bool) : ℂ :=
  graphPt (triHeight true k) (if s then cutOf k else -cutOf k)

/-- The six points on the rim are different. -/
theorem rimPt_injective {k k' : Fin 3} {s s' : Bool} (h : rimPt k s = rimPt k' s') :
    k = k' ∧ s = s' := by
  have h0 : bar true (12 / 5) = 7 / 10 ∧ bar true (-(12 / 5)) = 7 / 10 := ⟨rfl, rfl⟩
  fin_cases k <;> fin_cases k' <;> cases s <;> cases s' <;>
    simp [rimPt, cutOf, graphPt, Complex.ext_iff, triHeight, line, bar] at h ⊢ <;>
    norm_num at h

/-- At the rim a strand has the same height in both triangles. -/
theorem height_at_cut (σ : Bool) (k : Fin 3) {x : ℝ} (h : |x| = cutOf k) :
    triHeight σ k x = triHeight true k x := by
  fin_cases k
  · rfl
  · rfl
  · simp [cutOf] at h
    exact (bar_of_two_le (by rw [h]; norm_num) σ).trans (bar_of_two_le (by rw [h]; norm_num) true).symm

/-- The cut of a strand is between `2` and `12/5`. -/
theorem cutOf_bounds (k : Fin 3) : 2 ≤ cutOf k ∧ cutOf k ≤ 12 / 5 := by
  unfold cutOf; split_ifs <;> norm_num

/-- The middle edge of a strand. -/
def midEdge : Fin 3 → Fin 9 := ![1, 4, 7]

/-- The meetings are the last three listed points. -/
theorem mem_meetings_iff {k : Fin 9} : k ∈ ({6, 7, 8} : Finset (Fin 9)) ↔ ¬ (k : ℕ) < 6 := by
  revert k; decide

/-- The abscissae of the three meetings are small. -/
theorem abs_re_meeting (σ : Bool) {k : Fin 9} (h : k ∈ ({6, 7, 8} : Finset (Fin 9))) :
    |(triVtx σ k).re| ≤ 14 / 15 := by
  fin_cases k <;> simp at h <;> cases σ <;> simp [triVtx] <;> norm_num [abs_of_pos]

/-- With any marks that let each strand pass on to its middle edge, a point of a strand in the
disc is joined there to the start of that edge. -/
theorem joinedIn_middle {σ : Bool} (μ : (triangle σ).Marking)
    (htable : ∀ i, i = midEdge (triStrand i) ∨ ∃ b,
      triEndIdx σ (i, !b) = triEndIdx σ (midEdge (triStrand i), b) ∧
        μ.over (i, !b) = μ.over (midEdge (triStrand i), b)) (i : Fin 9) {x : ℝ}
    (hx : x ∈ Icc ((triangle σ).lo i) ((triangle σ).hi i)) (hc : |x| ≤ triCut i) :
    (ofMarking μ).JoinedIn moveDisc (pt μ i x)
      ((ofMarking μ).endLift (midEdge (triStrand i), false)) := by
  have hcut : ∀ j, (14 / 15 : ℝ) ≤ triCut j := fun j => by
    unfold triCut; split_ifs <;> norm_num
  have small : ∀ p : Fin 9 × Bool, triEndIdx σ p ∈ ({6, 7, 8} : Finset (Fin 9)) →
      |((triangle σ).vtx ((triangle σ).endIdx p)).re| ≤ triCut p.1 :=
    fun p hp => (abs_re_meeting σ hp).trans (hcut _)
  have hmid : ∀ k, ∀ b, triEndIdx σ (midEdge k, b) ∈ ({6, 7, 8} : Finset (Fin 9)) := by
    cases σ <;> decide
  have seg : ∀ (e : Fin 9) (b : Bool) {x' : ℝ},
      triEndIdx σ (e, b) ∈ ({6, 7, 8} : Finset (Fin 9)) →
      x' ∈ Icc ((triangle σ).lo e) ((triangle σ).hi e) → |x'| ≤ triCut e →
      (ofMarking μ).JoinedIn moveDisc (pt μ e x') ((ofMarking μ).endLift (e, b)) := by
    intro e b x' he hx' hc'
    have hend : ((triangle σ).vtx ((triangle σ).endIdx (e, b))).re ∈
        Icc ((triangle σ).lo e) ((triangle σ).hi e) := by
      have := (triangle σ).re_lt e
      cases b <;> constructor <;> simp only [lo, hi] <;> linarith
    have h := endLift_eq_pt (μ := μ) (e, b)
    exact h.symm ▸ joinedIn_disc (triangle_isCutAt σ) hx' hend hc' (small (e, b) he)
  rcases htable i with hi | ⟨b, hb, ho⟩
  · have h' := seg i false (hi ▸ hmid (triStrand i) false) hx hc
    rwa [← hi]
  · have h₁ := seg i (!b) (hb ▸ hmid _ b) hx hc
    have heq : (ofMarking μ).endLift (i, !b) =
        (ofMarking μ).endLift (midEdge (triStrand i), b) :=
      (ofMarking μ).endLift_eq _ _ (by
        show (triangle σ).curve i _ = (triangle σ).curve _ _
        rw [(triangle σ).curve_end (i, !b), (triangle σ).curve_end (midEdge (triStrand i), b)]
        exact congrArg _ hb) fun _ => ho
    rw [heq] at h₁
    cases b
    · exact h₁
    · refine h₁.trans _ ?_
      have hlt := (triangle σ).re_lt (midEdge (triStrand i))
      have h₂ := seg (midEdge (triStrand i)) false (hmid _ false)
        (x' := ((triangle σ).vtx ((triangle σ).endIdx (midEdge (triStrand i), true))).re)
        ⟨hlt.le, le_rfl⟩ (small (_, true) (hmid _ true))
      have h := endLift_eq_pt (μ := μ) (midEdge (triStrand i), true)
      exact h.symm ▸ h₂

/-- The strands of the triangle pass on to their middle edges. -/
theorem tri_table (σ cyc : Bool) : ∀ i, i = midEdge (triStrand i) ∨ ∃ b,
    triEndIdx σ (i, !b) = triEndIdx σ (midEdge (triStrand i), b) ∧
      (triMarking σ cyc).over (i, !b) = (triMarking σ cyc).over (midEdge (triStrand i), b) := by
  show ∀ i, _ ∨ ∃ b, _ ∧ triUpper σ cyc (i, !b) = triUpper σ cyc (midEdge (triStrand i), b)
  cases σ <;> cases cyc <;> decide

/-- An end at a meeting is joined to the middle of its strand. -/
theorem endLift_joined_middle {σ : Bool} (μ : (triangle σ).Marking)
    (htable : ∀ i, i = midEdge (triStrand i) ∨ ∃ b,
      triEndIdx σ (i, !b) = triEndIdx σ (midEdge (triStrand i), b) ∧
        μ.over (i, !b) = μ.over (midEdge (triStrand i), b)) {p : Fin 9 × Bool}
    (h : triEndIdx σ p ∈ ({6, 7, 8} : Finset (Fin 9))) :
    (ofMarking μ).JoinedIn moveDisc ((ofMarking μ).endLift p)
      ((ofMarking μ).endLift (midEdge (triStrand p.1), false)) := by
  have hlt := (triangle σ).re_lt p.1
  have h' := joinedIn_middle μ htable p.1 (x := ((triangle σ).vtx ((triangle σ).endIdx p)).re)
    (by obtain ⟨i, b⟩ := p; cases b <;> constructor <;> simp only [lo, hi] <;> linarith)
    ((abs_re_meeting σ h).trans (by unfold triCut; split_ifs <;> norm_num))
  have h'' := endLift_eq_pt (μ := μ) p
  exact h''.symm ▸ h'

/-- A strand gets to both of its points on the rim inside the disc. -/
theorem reaches_rim {σ : Bool} (μ : (triangle σ).Marking)
    (htable : ∀ i, i = midEdge (triStrand i) ∨ ∃ b,
      triEndIdx σ (i, !b) = triEndIdx σ (midEdge (triStrand i), b) ∧
        μ.over (i, !b) = μ.over (midEdge (triStrand i), b))
    {a : (ofMarking μ).Strands} {k : Fin 3} (s : Bool)
    (h : (ofMarking μ).JoinedIn moveDisc a ((ofMarking μ).endLift (midEdge k, false))) :
    (ofMarking μ).Reaches moveDisc a (rimPt k s) := by
  obtain ⟨-, -, ⟨j, hj, hjl, hjh⟩, j', hj', hjl', hjh'⟩ := triangle_intervals σ (midEdge k)
  have hk : triStrand (midEdge k) = k := by fin_cases k <;> rfl
  rw [hk] at hj hj'
  obtain ⟨hc1, hc2⟩ := cutOf_bounds k
  have key : ∀ e x, triStrand e = k → x ∈ Icc ((triangle σ).lo e) ((triangle σ).hi e) →
      |x| = cutOf k → (ofMarking μ).Reaches moveDisc a (graphPt (triHeight true k) x) := by
    intro e x he hx hc
    have hcut : |x| ≤ triCut e := by
      rw [hc, triCut, cutOf, he]
    have h' := joinedIn_middle μ htable e hx hcut
    rw [he] at h'
    have hr := reaches_pt (h.trans _ h'.symm)
    have hh : graphPt ((triangle σ).height e) x = graphPt (triHeight true k) x := by
      show graphPt (triHeight σ (triStrand e)) x = _
      rw [he]
      simp only [graphPt, height_at_cut σ k hc]
    exact hh ▸ hr
  cases s
  · exact key j (-cutOf k) hj ⟨by linarith, by linarith⟩ (by rw [abs_neg, abs_of_pos]; linarith)
  · exact key j' (cutOf k) hj' ⟨by linarith, by linarith⟩ (by rw [abs_of_pos]; linarith)

/-- An edge of the triangle that goes through a point of the rim belongs to the strand of that
point. -/
theorem triStrand_eq_of_rimPt {σ : Bool} {j : Fin 9} {x : ℝ} {k : Fin 3} {s : Bool}
    (hx : x ∈ Icc ((triangle σ).lo j) ((triangle σ).hi j))
    (he : graphPt ((triangle σ).height j) x = rimPt k s) : triStrand j = k := by
  have hn : ‖rimPt k s‖ = 5 / 2 := by
    fin_cases k <;> cases s <;> simp [rimPt, cutOf, triHeight] <;>
      first
        | exact (norm_line_cmp _ _).2.2.2 (by norm_num [abs_of_pos])
        | exact (norm_bar_cmp _ _).2.2.2 (by norm_num [abs_of_pos])
  have hc : |x| = cutOf (triStrand j) := ((triangle_isCutAt σ).eq_iff j x hx).1 (he ▸ hn)
  refine (rimPt_injective (s := decide (0 ≤ x)) (s' := s) ?_).1
  have hx' : (if decide (0 ≤ x) then cutOf (triStrand j) else -cutOf (triStrand j)) = x := by
    rcases le_or_gt 0 x with h0 | h0
    · rw [if_pos (by simpa using h0), ← hc, abs_of_nonneg h0]
    · rw [if_neg (by simpa using h0), ← hc, abs_of_neg h0, neg_neg]
  rw [← he]
  show graphPt (triHeight true (triStrand j)) _ = graphPt (triHeight σ (triStrand j)) x
  rw [hx']
  exact Complex.ext rfl (height_at_cut σ _ hc).symm

/-- A point of the rim that a strand gets to is one of that strand's. -/
theorem strandOf_eq_of_reaches (σ cyc : Bool) {a : (tri σ cyc).Strands} {k : Fin 3} {s : Bool}
    {K : Set ℂ} (h : (tri σ cyc).Reaches K a (rimPt k s)) : strandOf σ cyc a = k := by
  obtain ⟨j, x, hx, he, hv, -⟩ := exists_of_reaches triStrand (triStrand_invariant σ cyc) h
  exact hv.symm.trans (triStrand_eq_of_rimPt hx he)

/-- The points of the triangle on the rim. -/
theorem tri_support_rim (σ cyc : Bool) :
    (tri σ cyc).support ∩ moveRim = range fun p : Fin 3 × Bool => rimPt p.1 p.2 := by
  ext y
  constructor
  · intro hy
    obtain ⟨i, x, hx, hc, rfl⟩ := ((triangle_isCutAt σ).mem_rim_iff y).1 hy
    refine ⟨(triStrand i, decide (0 ≤ x)), ?_⟩
    have hc' : |x| = cutOf (triStrand i) := hc
    have hx' : (if decide (0 ≤ x) then cutOf (triStrand i) else -cutOf (triStrand i)) = x := by
      rcases le_or_gt 0 x with h0 | h0
      · rw [if_pos (by simpa using h0), ← hc', abs_of_nonneg h0]
      · rw [if_neg (by simpa using h0), ← hc', abs_of_neg h0, neg_neg]
    show graphPt (triHeight true (triStrand i)) _ = graphPt (triHeight σ (triStrand i)) x
    rw [hx']
    exact Complex.ext rfl (height_at_cut σ _ hc').symm
  · rintro ⟨⟨k, s⟩, rfl⟩
    obtain ⟨-, -, ⟨j, hj, hjl, hjh⟩, j', hj', hjl', hjh'⟩ := triangle_intervals σ (midEdge k)
    have hk : triStrand (midEdge k) = k := by fin_cases k <;> rfl
    rw [hk] at hj hj'
    obtain ⟨hc1, hc2⟩ := cutOf_bounds k
    refine ((triangle_isCutAt σ).mem_rim_iff _).2 ?_
    have fin : ∀ e x, triStrand e = k → |x| = cutOf k →
        |x| = triCut e ∧ graphPt ((triangle σ).height e) x = graphPt (triHeight true k) x := by
      intro e x he hc
      refine ⟨by rw [hc, triCut, cutOf, he], ?_⟩
      show graphPt (triHeight σ (triStrand e)) x = _
      rw [he]
      exact Complex.ext rfl (height_at_cut σ k hc)
    cases s
    · exact ⟨j, _, ⟨by linarith, by linarith⟩,
        fin j (-cutOf k) hj (by rw [abs_neg, abs_of_pos]; linarith)⟩
    · exact ⟨j', _, ⟨by linarith, by linarith⟩,
        fin j' (cutOf k) hj' (by rw [abs_of_pos]; linarith)⟩

/-- Two points on the rim are joined by a strand exactly when they are the ends of one of the
three. -/
theorem tri_connects_iff (σ cyc : Bool) {k k' : Fin 3} {s s' : Bool} :
    (tri σ cyc).Connects moveDisc (rimPt k s) (rimPt k' s') ↔ k = k' := by
  constructor
  · rintro ⟨a, h, h'⟩
    exact (strandOf_eq_of_reaches σ cyc h).symm.trans (strandOf_eq_of_reaches σ cyc h')
  · rintro rfl
    have hrefl : (tri σ cyc).JoinedIn moveDisc ((tri σ cyc).endLift (midEdge k, false))
        ((tri σ cyc).endLift (midEdge k, false)) := by
      have hlt := (triangle σ).re_lt (midEdge k)
      have hmem : (triangle σ).endIdx (midEdge k, false) ∈ ({6, 7, 8} : Finset (Fin 9)) := by
        cases σ <;> fin_cases k <;> decide
      have h := joinedIn_middle _ (tri_table σ cyc) (midEdge k) (x := (triangle σ).lo (midEdge k))
        ⟨le_rfl, hlt.le⟩ ((abs_re_meeting σ hmem).trans (by unfold triCut; split_ifs <;> norm_num))
      have hk : triStrand (midEdge k) = k := by fin_cases k <;> rfl
      rw [hk] at h
      exact h.symm.trans _ h
    exact ⟨_, reaches_rim _ (tri_table σ cyc) s hrefl, reaches_rim _ (tri_table σ cyc) s' hrefl⟩

/-- Which of two strands is upper. -/
def triLevel (cyc : Bool) (k k' : Fin 3) : Bool :=
  if cyc then decide (k = 0 ∧ k' = 1 ∨ k = 2 ∧ k' = 0 ∨ k = 1 ∧ k' = 2)
  else decide (k = 2 ∧ k' ≠ 2 ∨ k = 0 ∧ k' = 1)

/-- A crossing of the triangle is a meeting, inside the disc. -/
theorem tri_endPt_mem (σ cyc : Bool) (p : Fin 9 × Bool) :
    (tri σ cyc).endPt p ∈ (tri σ cyc).X ∩ moveDisc ↔
      triEndIdx σ p ∈ ({6, 7, 8} : Finset (Fin 9)) := by
  refine ⟨fun h => ((triMarking σ cyc).curve_end_mem_points p).1 h.1, fun h =>
    ⟨((triMarking σ cyc).curve_end_mem_points p).2 h, (mem_movePhi_closedBall _).2 ?_⟩⟩
  show ‖(triangle σ).curve p.1 _‖ ≤ _
  rw [(triangle σ).curve_end p]
  have h' := norm_triVtx σ (triEndIdx σ p)
  rw [if_neg (mem_meetings_iff.1 h)] at h'
  exact h'.le

/-- Two ends at one point of the triangle. -/
theorem tri_endPt_eq (σ cyc : Bool) (p q : Fin 9 × Bool) :
    (tri σ cyc).endPt q = (tri σ cyc).endPt p ↔ triEndIdx σ q = triEndIdx σ p := by
  show (triangle σ).curve q.1 _ = (triangle σ).curve p.1 _ ↔ _
  rw [(triangle σ).curve_end q, (triangle σ).curve_end p, (triangle σ).vtx_injective.eq_iff]
  rfl

/-- The levels seen from the rim. -/
theorem tri_above_iff (σ cyc : Bool) {k k' : Fin 3} {s s' : Bool} :
    (tri σ cyc).Above moveDisc (rimPt k s) (rimPt k' s') ↔ triLevel cyc k k' = true := by
  constructor
  · rintro ⟨p, q, hp, hq, hop, hoq, hpy, hqz⟩
    have key : ∀ p q : Fin 9 × Bool, triEndIdx σ p ∈ ({6, 7, 8} : Finset (Fin 9)) →
        triEndIdx σ q = triEndIdx σ p → triUpper σ cyc p = true → triUpper σ cyc q = false →
        triLevel cyc (triStrand p.1) (triStrand q.1) = true := by
      cases σ <;> cases cyc <;> decide
    have h1 : triStrand p.1 = k := strandOf_eq_of_reaches σ cyc hpy
    have h2 : triStrand q.1 = k' := strandOf_eq_of_reaches σ cyc hqz
    rw [← h1, ← h2]
    exact key p q ((tri_endPt_mem σ cyc p).1 hp) ((tri_endPt_eq σ cyc p q).1 hq) hop hoq
  · intro h
    have key : ∀ k k', triLevel cyc k k' = true → ∃ p q : Fin 9 × Bool,
        triEndIdx σ p ∈ ({6, 7, 8} : Finset (Fin 9)) ∧ triEndIdx σ q = triEndIdx σ p ∧
          triUpper σ cyc p = true ∧ triUpper σ cyc q = false ∧ triStrand p.1 = k ∧
            triStrand q.1 = k' := by
      cases σ <;> cases cyc <;> decide
    obtain ⟨p, q, hp, hq, hop, hoq, rfl, rfl⟩ := key k k' h
    exact ⟨p, q, (tri_endPt_mem σ cyc p).2 hp, (tri_endPt_eq σ cyc p q).2 hq, hop, hoq,
      reaches_rim _ (tri_table σ cyc) s (endLift_joined_middle _ (tri_table σ cyc) hp),
      reaches_rim _ (tri_table σ cyc) s' (endLift_joined_middle _ (tri_table σ cyc) (hq ▸ hp))⟩

/-- Either pattern of levels gives a triangle. -/
theorem tri_isTriangle (σ cyc : Bool) : LocalMove.IsTriangle (tri σ cyc) moveDisc moveRim := by
  have hX : (tri σ cyc).X = (triangle σ).vtx '' (({6, 7, 8} : Finset (Fin 9)) : Set (Fin 9)) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tri_support_rim, ← image_univ, ncard_image_of_injective _ fun p q h => by
      obtain ⟨h₁, h₂⟩ := rimPt_injective h
      exact Prod.ext h₁ h₂]
    simp
  · rw [inter_eq_left.2, hX, ncard_image_of_injective _ (triangle σ).vtx_injective,
      ncard_coe_finset]
    · decide
    · rintro _ ⟨k, hk, rfl⟩
      refine (mem_movePhi_closedBall _).2 ?_
      have h' := norm_triVtx σ k
      rw [if_neg (mem_meetings_iff.1 hk)] at h'
      exact h'.le
  · rintro _ ⟨⟨k, rfl⟩, hk⟩
    have h' := norm_triVtx σ k
    rw [mem_movePhi_closedBall] at hk
    have h6 : ¬ (k : ℕ) < 6 := fun h => by rw [if_pos h] at h'; exact absurd hk (not_le.2 h')
    exact ⟨k, mem_meetings_iff.2 h6, rfl⟩
  · rintro (i | j) t ht hK
    swap
    · exact j.elim0
    have hx := (triangle σ).abscissa_mem (i := i) ht
    have hc := ((triangle_isCutAt σ).le_iff hx).1 ((mem_movePhi_closedBall _).1 hK)
    have hj := joinedIn_middle _ (tri_table σ cyc) i hx hc
    refine ⟨rimPt (triStrand i) true, ((tri_support_rim σ cyc).superset ⟨(_, true), rfl⟩).2, ?_⟩
    exact (mk_eq_pt (μ := triMarking σ cyc) i t).symm ▸ reaches_rim _ (tri_table σ cyc) true hj
  · intro p q hp hq ho hj
    have key : ∀ p q : Fin 9 × Bool, triEndIdx σ p ∈ ({6, 7, 8} : Finset (Fin 9)) →
        triEndIdx σ q = triEndIdx σ p → triUpper σ cyc p ≠ triUpper σ cyc q →
        triStrand p.1 ≠ triStrand q.1 := by
      cases σ <;> cases cyc <;> decide
    exact key p q ((tri_endPt_mem σ cyc p).1 hp) ((tri_endPt_eq σ cyc p q).1 hq) ho
      (strandValue_eq_of_joinedIn triStrand (triStrand_invariant σ cyc) hj)
  · intro y hy z hz hn
    rw [tri_support_rim] at hy hz
    obtain ⟨⟨k, s⟩, rfl⟩ := hy
    obtain ⟨⟨k', s'⟩, rfl⟩ := hz
    simp only [tri_connects_iff] at hn
    simp only [tri_above_iff]
    revert hn
    revert k k'
    cases cyc <;> decide

/-- The triangles have the same points on the rim. -/
theorem rim_support_eq {σ σ' cyc : Bool} {y : ℂ} (hy : y ∈ moveRim)
    (h : y ∈ (tri σ' cyc).support) : y ∈ (tri σ cyc).support :=
  ((tri_support_rim σ cyc).superset ((tri_support_rim σ' cyc).subset ⟨h, hy⟩)).1

/-- The crossings of the triangle are inside the disc. -/
theorem norm_meeting_lt (σ cyc : Bool) :
    ∀ k ∈ (triMarking σ cyc).crossings, ‖(triangle σ).vtx k‖ < 5 / 2 := by
  intro k hk
  have h := norm_triVtx σ k
  rwa [if_neg (mem_meetings_iff.1 hk)] at h

/-- Pushing the moving strand across the meeting of the other two. -/
noncomputable def triMove (σ σ' cyc : Bool) : (tri σ cyc).LocalMove (tri σ' cyc) :=
  moveOfModels (triMarking σ cyc) (triMarking σ' cyc) (triangle_isCutAt σ) (triangle_isCutAt σ')
    (triangle_agreesOff σ σ') (norm_meeting_lt σ cyc) (norm_meeting_lt σ' cyc)

/-- The meeting that is met first from a point of the rim has no other meeting of the same strand
between it and that point. -/
theorem exists_of_meetsFirst (σ cyc : Bool) {k k' : Fin 3} {s s' : Bool}
    (h : (tri σ cyc).MeetsFirst moveDisc (rimPt k s) (rimPt k' s')) :
    ∃ p q : Fin 9 × Bool, triEndIdx σ p ∈ ({6, 7, 8} : Finset (Fin 9)) ∧
      triEndIdx σ q = triEndIdx σ p ∧ triStrand p.1 = k ∧ triStrand q.1 = k' ∧ k ≠ k' ∧
      ∀ r : Fin 9 × Bool, triEndIdx σ r ∈ ({6, 7, 8} : Finset (Fin 9)) → triStrand r.1 = k →
        triEndIdx σ r ≠ triEndIdx σ p →
        (triVtx σ (triEndIdx σ r)).re ∉
          uIcc (triVtx σ (triEndIdx σ p)).re (if s then cutOf k else -cutOf k) := by
  obtain ⟨p, q, hp, hq, ho, ⟨c, t, hct, S, hS, ha, hb, hall⟩, hqz⟩ := h
  have hp' := (tri_endPt_mem σ cyc p).1 hp
  have hq' := (tri_endPt_eq σ cyc p q).1 hq
  have hg : strandOf σ cyc ((tri σ cyc).endLift p) = k :=
    strandOf_eq_of_reaches σ cyc ⟨c, t, hct, S, hS, ha, hb, hall⟩
  have hne : ∀ p q : Fin 9 × Bool, triEndIdx σ p ∈ ({6, 7, 8} : Finset (Fin 9)) →
      triEndIdx σ q = triEndIdx σ p → triUpper σ cyc q ≠ triUpper σ cyc p →
      triStrand p.1 ≠ triStrand q.1 := by
    cases σ <;> cases cyc <;> decide
  have hk' : triStrand q.1 = k' := strandOf_eq_of_reaches σ cyc hqz
  refine ⟨p, q, hp', hq', hg, hk', hg ▸ hk' ▸ hne p q hp' hq' ho, fun r hr hrk hrp hmem => ?_⟩
  let re' : (tri σ cyc).Strands → ℝ :=
    Quot.lift (fun a => ((tri σ cyc).path a.1 a.2).re) fun a b h => congrArg Complex.re h.2.2.1
  have hre : Continuous re' := by
    refine continuous_quot_lift _ ?_
    have hpath : ∀ c, Continuous fun t => ((tri σ cyc).path c t).re := by
      rintro (i | j)
      · show Continuous fun t => (triangle σ).lo i + ((triangle σ).hi i - (triangle σ).lo i) * t
        fun_prop
      · exact j.elim0
    exact continuous_prod_of_discrete_left.2 hpath
  have hend : re' ((tri σ cyc).endLift p) = (triVtx σ (triEndIdx σ p)).re :=
    congrArg Complex.re ((triangle σ).curve_end p)
  have hrim : re' (Quot.mk _ (c, t)) = if s then cutOf k else -cutOf k :=
    congrArg Complex.re hct
  have hsub := (hS.image re' hre.continuousOn).ordConnected.uIcc_subset (mem_image_of_mem re' ha)
    (mem_image_of_mem re' hb)
  rw [hend, hrim] at hsub
  obtain ⟨w, hw, hwre⟩ := hsub hmem
  obtain ⟨c', t', ht', hK, rfl⟩ := hall w hw
  rcases c' with j | j
  swap
  · exact j.elim0
  have hj : triStrand j = k := by
    have := strandValue_eq_of_joinedIn triStrand (triStrand_invariant σ cyc)
      (μ := triMarking σ cyc) ⟨S, hS, ha, hw, hall⟩
    exact this.symm.trans hg
  have hpt : (tri σ cyc).path (.inl j) t' = triVtx σ (triEndIdx σ r) := by
    refine Complex.ext hwre ?_
    show triHeight σ (triStrand j) _ = _
    rw [show (triangle σ).lo j + ((triangle σ).hi j - (triangle σ).lo j) * t' =
      (triVtx σ (triEndIdx σ r)).re from hwre, hj, ← hrk]
    exact (triangle σ).height_end r
  refine hK.2 ⟨hpt ▸ ⟨triEndIdx σ r, hr, rfl⟩, fun h => hrp ?_⟩
  refine (triangle σ).vtx_injective (Eq.trans ?_ ((triangle σ).curve_end p))
  exact hpt.symm.trans h

/-- Along each strand the other two are met in the opposite order after the push. -/
theorem not_meetsFirst_both (cyc cyc' : Bool) {k k' : Fin 3} {s s' : Bool}
    (h : (tri true cyc).MeetsFirst moveDisc (rimPt k s) (rimPt k' s'))
    (h' : (tri false cyc').MeetsFirst moveDisc (rimPt k s) (rimPt k' s')) : False := by
  obtain ⟨p, q, hp, hpq, hpk, hqk, hkk, hA⟩ := exists_of_meetsFirst true cyc h
  obtain ⟨p', q', hp', hpq', hpk', hqk', -, hB⟩ := exists_of_meetsFirst false cyc' h'
  have meet : ∀ σ, ∀ p q : Fin 9 × Bool, triEndIdx σ p ∈ ({6, 7, 8} : Finset (Fin 9)) →
      triEndIdx σ q = triEndIdx σ p → triStrand p.1 ≠ triStrand q.1 →
      triEndIdx σ p = (![![0, 6, 7], ![6, 0, 8], ![7, 8, 0]] : Fin 3 → Fin 3 → Fin 9)
        (triStrand p.1) (triStrand q.1) := by
    intro σ; cases σ <;> decide
  have hpa := meet true p q hp hpq (by rw [hpk, hqk]; exact hkk)
  have hpa' := meet false p' q' hp' hpq' (by rw [hpk', hqk']; exact hkk)
  rw [hpk, hqk] at hpa
  rw [hpk', hqk', ← hpa] at hpa'
  have other : ∀ k (a : Fin 9), ∃ r r' : Fin 9 × Bool,
      triEndIdx true r ∈ ({6, 7, 8} : Finset (Fin 9)) ∧ triStrand r.1 = k ∧
        triEndIdx true r ≠ a ∧ triEndIdx false r' = triEndIdx true r ∧ triStrand r'.1 = k := by
    decide
  obtain ⟨r, r', hr, hrk, hra, hrr, hrk'⟩ := other k (triEndIdx true p)
  have hr' := hB r' (hrr ▸ hr) hrk' (by rw [hpa', hrr]; exact hra)
  rw [hrr, hpa'] at hr'
  have hneg : ∀ a ∈ ({6, 7, 8} : Finset (Fin 9)), (triVtx false a).re = -(triVtx true a).re := by
    intro a ha
    fin_cases a <;> simp at ha <;> simp [triVtx]
  have hr'' := hA r hr hrk hra
  rw [hneg _ hr, hneg _ hp] at hr'
  have h1 := abs_le.1 (abs_re_meeting true hr)
  have h2 := abs_le.1 (abs_re_meeting true hp)
  have hc := (cutOf_bounds k).1
  cases s
  · rw [mem_uIcc] at hr' hr''
    simp only [Bool.false_eq_true, if_false] at hr' hr''
    rcases le_total (triVtx true (triEndIdx true r)).re (triVtx true (triEndIdx true p)).re with
      h | h
    · exact hr'' (Or.inr ⟨by linarith [h1.1], h⟩)
    · exact hr' (Or.inr ⟨by linarith [h1.2], by linarith⟩)
  · rw [mem_uIcc] at hr' hr''
    simp only [if_true] at hr' hr''
    rcases le_total (triVtx true (triEndIdx true r)).re (triVtx true (triEndIdx true p)).re with
      h | h
    · exact hr' (Or.inl ⟨by linarith, by linarith [h1.1]⟩)
    · exact hr'' (Or.inl ⟨h, by linarith [h1.2]⟩)

/-- Pushing the moving strand across the meeting of the other two, when it is on top, is RIII. -/
theorem triMove_isRIII : (triMove true false false).IsRIII := by
  refine ⟨tri_isTriangle true false, tri_isTriangle false false, ?_, ?_, ?_,
    rimPt 2 true, ((tri_support_rim true false).superset ⟨(2, true), rfl⟩), Or.inl ?_⟩
  · intro y hy z hz
    by_cases hy' : y ∈ (tri true false).support
    · by_cases hz' : z ∈ (tri true false).support
      · obtain ⟨⟨k, s⟩, rfl⟩ := (tri_support_rim true false).subset ⟨hy', hy⟩
        obtain ⟨⟨k', s'⟩, rfl⟩ := (tri_support_rim true false).subset ⟨hz', hz⟩
        exact (tri_connects_iff true false).trans (tri_connects_iff false false).symm
      · exact iff_of_false
          (fun ⟨a, _, h⟩ => hz' (support_of_reaches h))
          (fun ⟨a, _, h⟩ => hz' (rim_support_eq hz (support_of_reaches h)))
    · exact iff_of_false
        (fun ⟨a, h, _⟩ => hy' (support_of_reaches h))
        (fun ⟨a, h, _⟩ => hy' (rim_support_eq hy (support_of_reaches h)))
  · intro y hy z hz
    have aux : ∀ σ, (tri σ false).Above moveDisc y z →
        y ∈ range (fun p : Fin 3 × Bool => rimPt p.1 p.2) ∧
          z ∈ range (fun p : Fin 3 × Bool => rimPt p.1 p.2) := by
      rintro σ ⟨p, q, -, -, -, -, h₁, h₂⟩
      exact ⟨(tri_support_rim σ false).subset ⟨support_of_reaches h₁, hy⟩,
        (tri_support_rim σ false).subset ⟨support_of_reaches h₂, hz⟩⟩
    constructor <;> intro h
    all_goals
      obtain ⟨⟨⟨k, s⟩, rfl⟩, ⟨k', s'⟩, rfl⟩ := aux _ h
      exact (tri_above_iff _ false).2 ((tri_above_iff _ false).1 h)
  · intro y hy z hz h h'
    obtain ⟨p, q, -, -, -, h₁, h₂⟩ := id h
    obtain ⟨⟨k, s⟩, rfl⟩ := (tri_support_rim true false).subset ⟨support_of_reaches h₁, hy⟩
    obtain ⟨⟨k', s'⟩, rfl⟩ := (tri_support_rim true false).subset ⟨support_of_reaches h₂, hz⟩
    exact not_meetsFirst_both false false h h'
  · intro z hz hn
    obtain ⟨⟨k, s⟩, rfl⟩ := (tri_support_rim true false).subset hz
    refine (tri_above_iff true false).2 ?_
    have hk : k ≠ 2 := fun h => hn ((tri_connects_iff true false).2 h.symm)
    simp [triLevel, hk]

/-- Pushing is a Reidemeister move, either way. -/
theorem reidemeisterMove_tri :
    (tri true false).ReidemeisterMove (tri false false) ∧
      (tri false false).ReidemeisterMove (tri true false) :=
  have h : (tri true false).ReidemeisterMove (tri false false) :=
    ⟨_, _, Or.inl ⟨rfl, rfl⟩, triMove true false false, Or.inr (Or.inr triMove_isRIII)⟩
  ⟨h, h.symm⟩

/-- With levels cyclic both sides are triangles, but the move is not RIII: no arc is on top or at
the bottom. -/
theorem triMove_cyclic_not_isRIII : ¬ (triMove true false true).IsRIII := by
  rintro ⟨-, -, -, -, -, y, hy, h⟩
  obtain ⟨⟨k, s⟩, rfl⟩ := (tri_support_rim true true).subset hy
  have hmem : ∀ k', rimPt k' true ∈ (tri true true).support ∩ moveRim := fun k' =>
    (tri_support_rim true true).superset ⟨(k', true), rfl⟩
  rcases h with h | h
  all_goals
    have h' : ∀ k', k ≠ k' → _ := fun k' hk =>
      (tri_above_iff true true).1 (h _ (hmem k') fun hc => hk ((tri_connects_iff true true).1 hc))
    clear h hy
    simp only at h'
    revert h'
    generalize k = j
    revert j
    decide

/-- From the right end of the moving strand the first line is met first. -/
theorem tri_meetsFirst :
    (tri true false).MeetsFirst moveDisc (rimPt 2 true) (rimPt 0 true) := by
  refine ⟨((8 : Fin 9), false), ((1 : Fin 9), true), (tri_endPt_mem true false (8, false)).2
    (by decide), (tri_endPt_eq true false (8, false) (1, true)).2 (by decide),
    show triUpper true false (1, true) ≠ triUpper true false (8, false) by decide, ?_,
    reaches_rim _ (tri_table true false) true
      (endLift_joined_middle _ (tri_table true false) (p := (1, true)) (by decide))⟩
  have hlo : (triangle true).lo 8 = 14 / 15 := by simp [lo, triangle, triVtx, triEndIdx]
  have hhi : (triangle true).hi 8 = 3 := by simp [hi, triangle, triVtx, triEndIdx]
  have h : (tri true false).JoinedIn
      (moveDisc \ ((tri true false).X \ {(tri true false).endPt ((8 : Fin 9), false)}))
      (pt (triMarking true false) 8 ((triangle true).lo 8))
      (pt (triMarking true false) 8 (12 / 5)) := by
    refine joinedIn_pt ⟨le_rfl, by rw [hlo, hhi]; norm_num⟩
      ⟨by rw [hlo]; norm_num, by rw [hhi]; norm_num⟩ fun x hx => ?_
    rw [hlo, uIcc_of_le (by norm_num)] at hx
    refine ⟨(mem_movePhi_closedBall _).2 (((triangle_isCutAt true).le_iff
      ⟨by rw [hlo]; exact hx.1, by rw [hhi]; linarith [hx.2]⟩).2 ?_), ?_⟩
    · rw [abs_of_nonneg (by linarith [hx.1]), triCut]
      simpa [triStrand] using hx.2
    rintro ⟨⟨k, -, hk⟩, hne⟩
    rcases eq_or_lt_of_le hx.1 with h0 | h0
    · refine hne ?_
      show graphPt ((triangle true).height 8) x = (triangle true).curve 8 (if false then 1 else 0)
      rw [(triangle true).curve_end (8, false), ← h0, ← hlo]
      exact Complex.ext rfl ((triangle true).height_end (8, false))
    · refine (triangle true).off_vtx 8 k ?_ ?_ ?_
      · show (triangle true).lo 8 < _
        rw [hk, hlo]; exact h0
      · show _ < (triangle true).hi 8
        rw [hk, hhi]; exact lt_of_le_of_lt hx.2 (by norm_num)
      · rw [hk]; rfl
  have hp : (tri true false).endLift ((8 : Fin 9), false) =
      pt (triMarking true false) 8 ((triangle true).lo 8) :=
    endLift_eq_pt (μ := triMarking true false) ((8 : Fin 9), false)
  have hy : graphPt ((triangle true).height 8) (12 / 5) = rimPt 2 true := by
    simp [rimPt, cutOf, triangle, triStrand]
  exact hy ▸ reaches_pt (hp.symm ▸ h)

/-- A triangle is not turned into itself by RIII. -/
theorem triMove_self_not_isRIII : ¬ (triMove true true false).IsRIII :=
  LocalMove.not_isRIII_self_of_meetsFirst
    ((tri_support_rim true false).superset ⟨(2, true), rfl⟩).2
    ((tri_support_rim true false).superset ⟨(0, true), rfl⟩).2 tri_meetsFirst

/-- The triangle pushed across and turned over, the top arc going to the bottom. -/
noncomputable def triFlipMove : (tri true false).LocalMove (flipOver (tri false false)) :=
  moveOfModels (triMarking true false) (triMarking false false).flip (triangle_isCutAt true)
    (triangle_isCutAt false) (triangle_agreesOff true false) (norm_meeting_lt true false)
    (norm_meeting_lt false false)

/-- RIII keeps which of two arcs is upper: the top arc pushed across and put at the bottom is no
RIII. -/
theorem triFlipMove_not_isRIII : ¬ triFlipMove.IsRIII := by
  rintro ⟨-, -, -, h, -⟩
  have hmem : ∀ k, rimPt k true ∈ moveRim := fun k =>
    ((tri_support_rim true false).superset ⟨(k, true), rfl⟩).2
  have h' := (h _ (hmem 2) _ (hmem 0)).1 ((tri_above_iff true false).2 rfl)
  have h'' := (tri_above_iff false false).1 ((above_flipOver_iff _ _ _ _).1 h')
  simp [triLevel] at h''

/-! ### The fork -/

/-- The crossings of the fork, either edge on top. -/
noncomputable def forkMarks (upper : Bool) : forkCrossed.Marking :=
  if upper then forkMarking else forkMarking.flip

/-- The fork whose edges cross, either of them on top. -/
noncomputable def forkX (upper : Bool) : WithCrossings 𝓘(ℝ, ℂ) ℂ (id : Unit → Unit) :=
  ofMarking (forkMarks upper)

/-- The fork without crossings. -/
noncomputable def fork₀ : WithCrossings 𝓘(ℝ, ℂ) ℂ (id : Unit → Unit) :=
  ofMarking (noMarking fork)

/-- Either way the crossing of the fork is the point `1/2`, and the ends of the two edges from
the vertex differ there. -/
theorem forkMarks_spec (upper : Bool) : (forkMarks upper).crossings = {4} ∧
    (forkMarks upper).over (1, true) ≠ (forkMarks upper).over (2, true) := by
  cases upper <;> exact ⟨rfl, by simp [forkMarks, forkMarking, ArcModel.Marking.flip]⟩

/-- The crossing is removed in the disc. -/
noncomputable def forkMove (upper : Bool) : (forkX upper).LocalMove fork₀ :=
  moveOfModels (forkMarks upper) (noMarking fork) forkCrossed_isCutAt fork_isCutAt fork_agreesOff
    (fun k hk => by
      rw [(forkMarks_spec upper).1, Finset.mem_singleton] at hk
      subst hk
      refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
      simp [forkCrossed, forkVtx]
      norm_num)
    (fun _ hk => absurd hk (Finset.notMem_empty _))

/-- A vertex with three edges, two of which cross right after leaving it, and the vertex alone:
move V, with either edge on top. -/
theorem forkMove_isV (upper : Bool) : (forkMove upper).IsV := by
  obtain ⟨hX, hover⟩ := forkMarks_spec upper
  have hpts : (forkX upper).X = {⟨1 / 2, 0⟩} := by
    show forkCrossed.vtx '' ((forkMarks upper).crossings : Set (Fin 5)) = _
    rw [hX]
    simp [forkCrossed, forkVtx]
  have hin : ∀ z : ℂ, |z.re| + |z.im| ≤ 5 / 2 → z ∈ moveDisc := fun z h =>
    (mem_movePhi_closedBall z).2 ((Complex.norm_le_abs_re_add_abs_im z).trans h)
  have hout : ∀ z : ℂ, 5 / 2 < |z.re| → z ∉ moveDisc := fun z h hz =>
    absurd ((mem_movePhi_closedBall z).1 hz)
      (not_le.2 (lt_of_lt_of_le h (Complex.abs_re_le_norm z)))
  have hv : (⟨-(1 / 2), 0⟩ : ℂ) ∈ moveDisc := hin _ (by norm_num)
  have hc : (⟨1 / 2, 0⟩ : ℂ) ∈ moveDisc := hin _ (by norm_num [abs_of_pos])
  have hval : ∀ {nV nE : ℕ} (A : ArcModel nV nE) (k : Fin nV),
      A.toGraph.valence (A.vtx k) = (Finset.univ.filter fun p => A.endIdx p = k).card := by
    intro nV nE A k
    show Nat.card {p : Fin nE × Bool // A.curve p.1 (if p.2 then 1 else 0) = A.vtx k} = _
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun p => A.curve_end_eq_iff p k),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hval₁ : (forkX upper).valence ⟨-(1 / 2), 0⟩ = 3 := by
    have h := hval forkCrossed 0
    simp only [forkCrossed, forkVtx, Matrix.cons_val_zero] at h
    exact h.trans (by decide)
  have hval₀ : fork₀.valence ⟨-(1 / 2), 0⟩ = 3 := by
    have h := hval fork 0
    simp only [fork, Matrix.cons_val_zero] at h
    exact h.trans (by decide)
  refine ⟨forkX upper, fork₀, Or.inl ⟨rfl, rfl⟩, ⟨-(1 / 2), 0⟩, ?_, ?_, ?_, ?_, ?_,
    forkCrossed_isConnected, fork_isConnected, ?_, hval₀.trans hval₁.symm,
    ((1 : Fin 5), true), ((2 : Fin 5), true), show (1 : Fin 5) ≠ 2 by decide, ?_, ?_, hover,
    ?_, ?_, ?_, ?_⟩
  · show (forkX upper).V ∩ moveDisc = insert _ ((forkX upper).X ∩ moveDisc)
    rw [hpts]
    ext z
    constructor
    · rintro ⟨⟨k, rfl⟩, hk⟩
      fin_cases k
      · exact Or.inl rfl
      · exact absurd hk (hout _ (by simp [forkCrossed, forkVtx]; norm_num))
      · exact absurd hk (hout _ (by simp [forkCrossed, forkVtx]; norm_num))
      · exact absurd hk (hout _ (by simp [forkCrossed, forkVtx]; norm_num))
      · exact Or.inr ⟨rfl, hk⟩
    · rintro (rfl | ⟨rfl, hd⟩)
      · exact ⟨⟨0, rfl⟩, hv⟩
      · exact ⟨⟨4, rfl⟩, hd⟩
  · rw [hpts]
    intro h
    have := congrArg Complex.re (mem_singleton_iff.1 h)
    norm_num at this
  · show ((forkX upper).X ∩ moveDisc).ncard = 1
    rw [hpts, inter_eq_left.2 (singleton_subset_iff.2 hc), ncard_singleton]
  · show fork₀.V ∩ moveDisc = _
    ext z
    constructor
    · rintro ⟨⟨k, rfl⟩, hk⟩
      fin_cases k
      · exact rfl
      · exact absurd hk (hout _ (by simp [fork]; norm_num))
      · exact absurd hk (hout _ (by simp [fork]; norm_num))
      · exact absurd hk (hout _ (by simp [fork]; norm_num))
    · rintro rfl
      exact ⟨⟨0, rfl⟩, hv⟩
  · exact fun h => by simp [fork₀, ofMarking, ArcModel.Marking.points, noMarking] at h
  · show ((forkX upper).support ∩ moveRim).ncard = _
    rw [hval₁, show (forkX upper).support ∩ moveRim = _ from fork_rim.1, ncard_insert_of_notMem,
      ncard_pair] <;> simp [Complex.ext_iff] <;> norm_num
  · refine ⟨((forkMarks upper).curve_end_mem_points (1, true)).2 ?_, ?_⟩
    · rw [hX]; decide
    · show forkCrossed.curve 1 (if true then 1 else 0) ∈ moveDisc
      rw [forkCrossed.curve_end (1, true)]
      exact hc
  · show forkCrossed.curve 2 (if true then 1 else 0) = forkCrossed.curve 1 (if true then 1 else 0)
    rw [forkCrossed.curve_end (1, true), forkCrossed.curve_end (2, true)]
    rfl
  · show forkCrossed.curve 1 (if !true then 1 else 0) = _
    rw [forkCrossed.curve_end (1, !true)]
    rfl
  · show forkCrossed.curve 2 (if !true then 1 else 0) = _
    rw [forkCrossed.curve_end (2, !true)]
    rfl
  · rintro _ ⟨t, ht, rfl⟩
    have h := forkCrossed.abscissa_mem (i := 1) ht
    refine (mem_movePhi_closedBall _).2 ((forkCrossed_isCutAt.le_iff h).2 ?_)
    simp [forkCrossed, forkVtx, lo, hi] at h ⊢
    exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  · rintro _ ⟨t, ht, rfl⟩
    have h := forkCrossed.abscissa_mem (i := 2) ht
    refine (mem_movePhi_closedBall _).2 ((forkCrossed_isCutAt.le_iff h).2 ?_)
    simp [forkCrossed, forkVtx, lo, hi] at h ⊢
    exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The crossing may be created as well: the move read backwards is move V. -/
theorem forkMove_symm_isV (upper : Bool) : (forkMove upper).symm.IsV :=
  (forkMove upper).isV_symm_iff.2 (forkMove_isV upper)

/-! ### The strand pushed across a univalent vertex -/

/-- The strand, with the mark `b`, crosses the edge at the vertex. -/
noncomputable def slideX (b : Bool) : WithCrossings 𝓘(ℝ, ℂ) ℂ (id : Unit → Unit) :=
  ofMarking (slideMarking b)

/-- The strand after it has been pushed across the vertex. -/
noncomputable def slide₀ : WithCrossings 𝓘(ℝ, ℂ) ℂ (id : Unit → Unit) :=
  ofMarking (noMarking slideFar)

/-- The strand is pushed across the vertex. -/
noncomputable def slideMove (b : Bool) : (slideX b).LocalMove slide₀ :=
  moveOfModels (slideMarking b) (noMarking slideFar) slideNear_isCutAt slideFar_isCutAt
    slide_agreesOff
    (fun k hk => by
      obtain rfl := Finset.mem_singleton.1 (show k ∈ ({4} : Finset (Fin 5)) from hk)
      refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
      simp [slideNear]
      norm_num [abs_of_pos])
    (fun _ hk => absurd hk (Finset.notMem_empty _))

/-- The arc and the fork differ at the point `3`, so a local move between them has it in its
disc. -/
theorem three_mem_disc_arc_fork (m : KinkRemoval.arc.LocalMove fork₀) : (3 : ℂ) ∈ m.disc := by
  by_contra h
  obtain ⟨⟨k, hk⟩, -⟩ := m.agreesOff.1.2.1.subset
    (show (3 : ℂ) ∈ KinkRemoval.arc.V \ m.φ '' ball 0 1 from
      ⟨⟨1, rfl⟩, fun hb => h (image_mono ball_subset_closedBall hb)⟩)
  fin_cases k <;> simp [fork, Complex.ext_iff] at hk <;> norm_num at hk

/-- The three points of the slide on the rim, the edge at the vertex leading to the first. -/
noncomputable def slideRim : Fin 3 → ℂ :=
  ![⟨2, 3 / 2⟩, ⟨-(12 / 5), 7 / 10⟩, ⟨12 / 5, 7 / 10⟩]

/-- The three points differ. -/
theorem slideRim_ne : slideRim 1 ≠ slideRim 0 ∧ slideRim 2 ≠ slideRim 0 ∧
    slideRim 1 ≠ slideRim 2 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> have := congrArg Complex.re h <;>
    simp [slideRim] at this <;> norm_num at this

/-- The rim seen by two strands: one at the first point, the other at the remaining two. -/
theorem two_strands {nV nE : ℕ} {A : ArcModel nV nE} {μ : A.Marking} (g : Fin nE → Bool)
    (hg : ∀ p q : Fin nE × Bool, A.endIdx p = A.endIdx q →
      (A.endIdx p ∈ μ.crossings → μ.over p = μ.over q) → g p.1 = g q.1)
    (hclass : ∀ j, ∀ x ∈ Icc (A.lo j) (A.hi j), graphPt (A.height j) x ∈ moveRim →
      if g j then graphPt (A.height j) x = slideRim 1 ∨ graphPt (A.height j) x = slideRim 2
      else graphPt (A.height j) x = slideRim 0)
    (a : Bool → (ofMarking μ).Strands)
    (h₀ : (ofMarking μ).Reaches moveDisc (a false) (slideRim 0))
    (h₁ : (ofMarking μ).Reaches moveDisc (a true) (slideRim 1))
    (h₂ : (ofMarking μ).Reaches moveDisc (a true) (slideRim 2)) :
    (∀ b y, y ∈ moveRim → (ofMarking μ).Reaches moveDisc b y →
      (strandValue g hg b = false ↔ y = slideRim 0)) ∧
    ∀ y ∈ moveRim, ∀ z ∈ moveRim, (ofMarking μ).Connects moveDisc y z ↔
      (y = slideRim 0 ∧ z = slideRim 0) ∨
        ((y = slideRim 1 ∨ y = slideRim 2) ∧ (z = slideRim 1 ∨ z = slideRim 2)) := by
  have key : ∀ b y, y ∈ moveRim → (ofMarking μ).Reaches moveDisc b y →
      if strandValue g hg b then y = slideRim 1 ∨ y = slideRim 2 else y = slideRim 0 := by
    intro b y hy hr
    obtain ⟨j, x, hx, rfl, hv, -⟩ := exists_of_reaches g hg hr
    rw [← hv]
    exact hclass j x hx hy
  obtain ⟨ne₁, ne₂, -⟩ := slideRim_ne
  constructor
  · intro b y hy hr
    have h := key b y hy hr
    cases hb : strandValue g hg b
    · rw [hb] at h
      simpa using h
    · rw [hb] at h
      refine iff_of_false (by simp) fun h0 => ?_
      rcases h with h | h <;> rw [h] at h0 <;> contradiction
  · intro y hy z hz
    constructor
    · rintro ⟨b, hby, hbz⟩
      have h₁ := key b y hy hby
      have h₂ := key b z hz hbz
      cases hb : strandValue g hg b <;> rw [hb] at h₁ h₂
      · exact Or.inl ⟨h₁, h₂⟩
      · exact Or.inr ⟨h₁, h₂⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hy', hz'⟩)
      · exact ⟨_, h₀, h₀⟩
      · refine ⟨a true, ?_, ?_⟩
        · rcases hy' with rfl | rfl <;> assumption
        · rcases hz' with rfl | rfl <;> assumption

/-- The strand or the edge at the vertex, before the push. -/
theorem slideX_invariant (b : Bool) : ∀ p q : Fin 4 × Bool,
    slideNear.endIdx p = slideNear.endIdx q →
      (slideNear.endIdx p ∈ (slideMarking b).crossings →
        (slideMarking b).over p = (slideMarking b).over q) →
      decide (p.1 = 2 ∨ p.1 = 3) = decide (q.1 = 2 ∨ q.1 = 3) := by
  show ∀ p q : Fin 4 × Bool, slideNear.endIdx p = slideNear.endIdx q →
    (slideNear.endIdx p ∈ ({4} : Finset (Fin 5)) →
      (if p.1 = 2 ∨ p.1 = 3 then b else !b) = if q.1 = 2 ∨ q.1 = 3 then b else !b) → _
  cases b <;> decide

/-- The strand or the edge at the vertex, after the push. -/
theorem slide₀_invariant : ∀ p q : Fin 2 × Bool, slideFar.endIdx p = slideFar.endIdx q →
    (slideFar.endIdx p ∈ (noMarking slideFar).crossings →
      (noMarking slideFar).over p = (noMarking slideFar).over q) →
    decide (p.1 = 1) = decide (q.1 = 1) := by
  show ∀ p q : Fin 2 × Bool, slideFar.endIdx p = slideFar.endIdx q →
    (slideFar.endIdx p ∈ (∅ : Finset (Fin 4)) → false = false) → _
  decide

/-- Where the edges of the slide meet the rim. -/
theorem slideNear_class : ∀ j, ∀ x ∈ Icc (slideNear.lo j) (slideNear.hi j),
    graphPt (slideNear.height j) x ∈ moveRim →
      if decide (j = 2 ∨ j = 3) then
        graphPt (slideNear.height j) x = slideRim 1 ∨ graphPt (slideNear.height j) x = slideRim 2
      else graphPt (slideNear.height j) x = slideRim 0 := by
  intro j x hx hr
  have hc := (slideNear_isCutAt.eq_iff j x hx).1 ((mem_movePhi_sphere _).1 hr)
  have hbar : ∀ x : ℝ, |x| = 12 / 5 → j = 2 ∨ j = 3 →
      graphPt (slideNear.height j) x = slideRim 1 ∨ graphPt (slideNear.height j) x = slideRim 2 := by
    intro x h hj
    have h2 : graphPt (slideNear.height j) x = ⟨x, 7 / 10⟩ := by
      rcases hj with rfl | rfl <;> simp [slideNear, graphPt, bar]
    rw [h2]
    rcases abs_choice x with h' | h' <;> rw [h'] at h
    · right; rw [h]; rfl
    · left; rw [show x = -(12 / 5) by linarith]; rfl
  fin_cases j <;> simp [slideNear, lo, hi] at hx hc ⊢
  · exfalso
    rw [abs_of_nonneg hx.1] at hc
    linarith [hx.2]
  · rw [abs_of_nonneg (by linarith [hx.1])] at hc
    subst hc
    apply Complex.ext <;> simp [graphPt, slideRim, line]
    norm_num
  · exact hbar x hc (Or.inl rfl)
  · exact hbar x hc (Or.inr rfl)

/-- Where the edges meet the rim after the push. -/
theorem slideFar_class : ∀ j, ∀ x ∈ Icc (slideFar.lo j) (slideFar.hi j),
    graphPt (slideFar.height j) x ∈ moveRim →
      if decide (j = 1) then
        graphPt (slideFar.height j) x = slideRim 1 ∨ graphPt (slideFar.height j) x = slideRim 2
      else graphPt (slideFar.height j) x = slideRim 0 := by
  intro j x hx hr
  have hc := (slideFar_isCutAt.eq_iff j x hx).1 ((mem_movePhi_sphere _).1 hr)
  have hb : ∀ x, |x| = (12 / 5 : ℝ) → bar false x = 7 / 10 := fun x h =>
    bar_of_two_le (by rw [h]; norm_num) false
  fin_cases j <;> simp [slideFar, lo, hi] at hx hc ⊢
  · rw [abs_of_nonneg hx.1] at hc
    subst hc
    apply Complex.ext <;> simp [graphPt, slideRim, line]
    norm_num
  · have h2 : graphPt (bar false) x = ⟨x, 7 / 10⟩ := Complex.ext rfl (hb x hc)
    rw [h2]
    rcases abs_choice x with h' | h' <;> rw [h'] at hc
    · right; rw [hc]; rfl
    · left; rw [show x = -(12 / 5) by linarith]; rfl

/-- The starting points of the two strands before the push: the two ways into the crossing. -/
noncomputable def slideBase (b c : Bool) : (slideX b).Strands :=
  (slideX b).endLift (if c then ((2 : Fin 4), true) else ((0 : Fin 4), true))

/-- Before the push, every point in the disc is joined to the crossing along its strand. -/
theorem slideX_joined (b : Bool) (i : Fin 4) {x : ℝ}
    (hx : x ∈ Icc (slideNear.lo i) (slideNear.hi i))
    (hc : |x| ≤ (![2, 2, 12 / 5, 12 / 5] : Fin 4 → ℝ) i) :
    (slideX b).JoinedIn moveDisc (pt (slideMarking b) i x)
      (slideBase b (decide (i = 2 ∨ i = 3))) := by
  have seg : ∀ (e : Fin 4) (c : Bool), slideNear.endIdx (e, c) = 4 →
      ∀ {x' : ℝ}, x' ∈ Icc (slideNear.lo e) (slideNear.hi e) →
        |x'| ≤ (![2, 2, 12 / 5, 12 / 5] : Fin 4 → ℝ) e →
        (slideX b).JoinedIn moveDisc (pt (slideMarking b) e x') ((slideX b).endLift (e, c)) := by
    intro e c he x' hx' hc'
    have h := endLift_eq_pt (μ := slideMarking b) (e, c)
    refine h.symm ▸ joinedIn_disc slideNear_isCutAt hx' ?_ hc' ?_
    · have := slideNear.re_lt e
      cases c <;> constructor <;> simp only [lo, hi] <;> linarith
    · rw [he]
      fin_cases e <;> simp [slideNear] <;> norm_num [abs_of_pos]
  have glue : ∀ e e' : Fin 4, slideNear.endIdx (e, false) = slideNear.endIdx (e', true) →
      (slideMarking b).over (e, false) = (slideMarking b).over (e', true) →
      (slideX b).endLift (e, false) = (slideX b).endLift (e', true) := fun e e' he ho =>
    (slideX b).endLift_eq _ _ (by
      show slideNear.curve e _ = slideNear.curve e' _
      rw [slideNear.curve_end (e, false), slideNear.curve_end (e', true), he]) fun _ => ho
  fin_cases i
  · exact seg 0 true rfl hx hc
  · have h := seg 1 false rfl hx hc
    rw [glue 1 0 rfl rfl] at h
    exact h
  · exact seg 2 true rfl hx hc
  · have h := seg 3 false rfl hx hc
    rw [glue 3 2 rfl rfl] at h
    exact h

/-- Before the push each strand gets to its points on the rim. -/
theorem slideX_reaches (b : Bool) :
    (slideX b).Reaches moveDisc (slideBase b false) (slideRim 0) ∧
      (slideX b).Reaches moveDisc (slideBase b true) (slideRim 1) ∧
        (slideX b).Reaches moveDisc (slideBase b true) (slideRim 2) := by
  have key : ∀ (i : Fin 4) (x : ℝ) (z : ℂ), x ∈ Icc (slideNear.lo i) (slideNear.hi i) →
      |x| ≤ (![2, 2, 12 / 5, 12 / 5] : Fin 4 → ℝ) i → graphPt (slideNear.height i) x = z →
      (slideX b).Reaches moveDisc (slideBase b (decide (i = 2 ∨ i = 3))) z := by
    rintro i x z hx hc rfl
    exact reaches_pt (slideX_joined b i hx hc).symm
  refine ⟨key 1 2 _ ?_ ?_ ?_, key 2 (-(12 / 5)) _ ?_ ?_ ?_, key 3 (12 / 5) _ ?_ ?_ ?_⟩ <;>
    simp [slideNear, slideRim, lo, hi, graphPt, line, bar, Complex.ext_iff] <;>
    norm_num [abs_of_pos]

/-- The starting points of the two strands after the push. -/
noncomputable def slide₀Base (c : Bool) : slide₀.Strands :=
  if c then pt (noMarking slideFar) 1 0 else pt (noMarking slideFar) 0 0

/-- After the push, every point in the disc is joined to the start of its strand. -/
theorem slide₀_joined (i : Fin 2) {x : ℝ} (hx : x ∈ Icc (slideFar.lo i) (slideFar.hi i))
    (hc : |x| ≤ (![2, 12 / 5] : Fin 2 → ℝ) i) :
    slide₀.JoinedIn moveDisc (pt (noMarking slideFar) i x) (slide₀Base (decide (i = 1))) := by
  fin_cases i <;>
    exact joinedIn_disc slideFar_isCutAt hx
      (by simp [slideFar, lo, hi]) hc (by simp <;> norm_num)

/-- After the push each strand gets to its points on the rim. -/
theorem slide₀_reaches :
    slide₀.Reaches moveDisc (slide₀Base false) (slideRim 0) ∧
      slide₀.Reaches moveDisc (slide₀Base true) (slideRim 1) ∧
        slide₀.Reaches moveDisc (slide₀Base true) (slideRim 2) := by
  have key : ∀ (i : Fin 2) (x : ℝ) (z : ℂ), x ∈ Icc (slideFar.lo i) (slideFar.hi i) →
      |x| ≤ (![2, 12 / 5] : Fin 2 → ℝ) i → graphPt (slideFar.height i) x = z →
      slide₀.Reaches moveDisc (slide₀Base (decide (i = 1))) z := by
    rintro i x z hx hc rfl
    exact reaches_pt (slide₀_joined i hx hc).symm
  have hb : bar false (-(12 / 5)) = 7 / 10 ∧ bar false (12 / 5) = 7 / 10 :=
    ⟨bar_of_two_le (by norm_num [abs_of_pos]) false, bar_of_two_le (by norm_num [abs_of_pos]) false⟩
  refine ⟨key 0 2 _ ?_ ?_ ?_, key 1 (-(12 / 5)) _ ?_ ?_ ?_, key 1 (12 / 5) _ ?_ ?_ ?_⟩ <;>
    simp [slideFar, slideRim, lo, hi, graphPt, line, hb.1, hb.2, Complex.ext_iff] <;>
    norm_num [abs_of_pos]

/-- The three points lie on the rim. -/
theorem slideRim_mem (k : Fin 3) : slideRim k ∈ moveRim := by
  refine (mem_movePhi_sphere _).2 ?_
  have h : ‖slideRim k‖ ^ 2 = (5 / 2 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    fin_cases k <;> simp [slideRim] <;> norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 h

/-- A point of the slide in the disc, named by its parameter, is joined to the crossing. -/
theorem slideX_joined_mk (b : Bool) (i : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hK : slideNear.curve i t ∈ moveDisc) :
    (slideX b).JoinedIn moveDisc (Quot.mk _ (.inl i, t))
      (slideBase b (decide (i = 2 ∨ i = 3))) := by
  have hx := slideNear.abscissa_mem (i := i) ht
  have h := slideX_joined b i hx
    ((slideNear_isCutAt.le_iff hx).1 ((mem_movePhi_closedBall _).1 hK))
  exact (mk_eq_pt (μ := slideMarking b) i t).symm ▸ h

/-- The same after the push. -/
theorem slide₀_joined_mk (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hK : slideFar.curve i t ∈ moveDisc) :
    slide₀.JoinedIn moveDisc (Quot.mk _ (.inl i, t)) (slide₀Base (decide (i = 1))) := by
  have hx := slideFar.abscissa_mem (i := i) ht
  have h := slide₀_joined i hx
    ((slideFar_isCutAt.le_iff hx).1 ((mem_movePhi_closedBall _).1 hK))
  exact (mk_eq_pt (μ := noMarking slideFar) i t).symm ▸ h

/-- An end of an edge of the slide in the disc is joined to the crossing. -/
theorem slideX_joined_end (b : Bool) (p : Fin 4 × Bool)
    (hK : slideNear.vtx (slideNear.endIdx p) ∈ moveDisc) :
    (slideX b).JoinedIn moveDisc ((slideX b).endLift p)
      (slideBase b (decide (p.1 = 2 ∨ p.1 = 3))) :=
  slideX_joined_mk b p.1 (by cases p.2 <;> simp) (by rw [slideNear.curve_end p]; exact hK)

/-- The same after the push. -/
theorem slide₀_joined_end (p : Fin 2 × Bool)
    (hK : slideFar.vtx (slideFar.endIdx p) ∈ moveDisc) :
    slide₀.JoinedIn moveDisc (slide₀.endLift p) (slide₀Base (decide (p.1 = 1))) :=
  slide₀_joined_mk p.1 (by cases p.2 <;> simp) (by rw [slideFar.curve_end p]; exact hK)

/-- A preconnected subset of the disc through the vertex that avoids the strand stays on the side
of the vertex. -/
theorem sign_of_mem_component {f : ℝ → ℝ} (hf : Continuous f) {B : Set ℂ}
    (hB : ∀ w ∈ moveDisc, w.im = f w.re → w ∈ B) {w : ℂ}
    (hw : w ∈ connectedComponentIn (moveDisc \ B) 0) :
    (w.im < f w.re ↔ 0 < f 0) ∧ (f w.re < w.im ↔ f 0 < 0) := by
  have hc : IsPreconnected ((fun z : ℂ => z.im - f z.re) ''
      connectedComponentIn (moveDisc \ B) 0) :=
    isPreconnected_connectedComponentIn.image _
      (Complex.continuous_im.sub (hf.comp Complex.continuous_re)).continuousOn
  have h0 : (0 : ℂ) ∈ connectedComponentIn (moveDisc \ B) 0 := by
    by_cases h : (0 : ℂ) ∈ moveDisc \ B
    · exact mem_connectedComponentIn h
    · rw [connectedComponentIn_eq_empty h] at hw
      exact hw.elim
  have hne : ∀ z ∈ connectedComponentIn (moveDisc \ B) 0, z.im - f z.re ≠ 0 := fun z hz h => by
    have h' := connectedComponentIn_subset _ _ hz
    exact h'.2 (hB z h'.1 (sub_eq_zero.1 h))
  have hsub := hc.ordConnected.uIcc_subset (mem_image_of_mem _ hw) (mem_image_of_mem _ h0)
  have hno : (0 : ℝ) ∉ uIcc (w.im - f w.re) (Complex.im 0 - f (Complex.re 0)) := fun h => by
    obtain ⟨z, hz, he⟩ := hsub h
    exact hne z hz he
  simp only [Complex.zero_im, Complex.zero_re, mem_uIcc, not_or, not_and, not_le] at hno
  rcases lt_trichotomy (w.im) (f w.re) with h | h | h
  · have := hno.1 (by linarith)
    exact ⟨iff_of_true h (by linarith), iff_of_false h.not_gt (by linarith)⟩
  · exact absurd (sub_eq_zero.2 h) (hne w hw)
  · have := hno.2
    refine ⟨iff_of_false h.not_gt (fun h0 => ?_), iff_of_true h ?_⟩
    · have := hno.2 (by linarith); linarith
    · by_contra h0
      have := this (by linarith [not_lt.1 h0])
      linarith

/-- A point of the disc at the height of the strand after the push is within its cut. -/
theorem abs_re_le_of_bar {w : ℂ} {σ : Bool} (hw : w ∈ moveDisc) (h : w.im = bar σ w.re) :
    |w.re| ≤ 12 / 5 := by
  have hw' : w = graphPt (bar σ) w.re := Complex.ext rfl h
  rw [mem_movePhi_closedBall, hw'] at hw
  exact (norm_bar_cmp σ w.re).2.1.1 hw

/-- The rim has no point both on the vertex's side of the strand before a push and on that side
after it. -/
theorem disjoint_sides {B₁ B₂ : Set ℂ} (h₁ : ∀ z ∈ moveDisc, z.im = bar true z.re → z ∈ B₁)
    (h₂ : ∀ z ∈ moveDisc, z.im = bar false z.re → z ∈ B₂) :
    Disjoint (connectedComponentIn (moveDisc \ B₁) 0 ∩ moveRim)
      (connectedComponentIn (moveDisc \ B₂) 0 ∩ moveRim) := by
  rw [Set.disjoint_left]
  rintro w ⟨hw₁, hwr⟩ ⟨hw₂, -⟩
  have s₁ := (sign_of_mem_component (contDiff_bar true).continuous h₁ hw₁).1
  have s₂ := (sign_of_mem_component (contDiff_bar false).continuous h₂ hw₂).2
  have h₁' : w.im < bar true w.re := s₁.2 (by norm_num [bar])
  have h₂' : bar false w.re < w.im := s₂.2 (by
    rw [bar_of_abs_le_one (by norm_num) false]; norm_num)
  rcases le_or_gt 2 |w.re| with h | h
  · rw [bar_of_two_le h] at h₁' h₂'
    linarith
  · have hn : w.re ^ 2 + w.im ^ 2 = 25 / 4 := by
      have h5 : ‖w‖ ^ 2 = (5 / 2) ^ 2 := by rw [(mem_movePhi_sphere w).1 hwr]
      rw [Complex.sq_norm, Complex.normSq_apply] at h5
      linarith
    have hb := abs_le.1 (abs_bar_le false w.re)
    have hbt : bar true w.re = 7 / 10 := rfl
    nlinarith [abs_lt.1 h, hb.1]

/-- The graph point of the origin. -/
theorem slide_vertex_mem : (0 : ℂ) ∈ moveDisc := (mem_movePhi_closedBall _).2 (by norm_num)

/-- The strand pushed across a univalent vertex, over or under, crosses its edge on one side and
not on the other: move `V_{0,1}`. -/
theorem slideMove_isVkl (b : Bool) : (slideMove b).IsVkl 0 1 := by
  obtain ⟨ne₁, ne₂, ne₃⟩ := slideRim_ne
  have hX : (slideX b).X = {⟨14 / 15, 7 / 10⟩} := by
    show slideNear.vtx '' (({4} : Finset (Fin 5)) : Set (Fin 5)) = _
    simp [slideNear]
  have hX₀ : slide₀.X = ∅ := by simp [slide₀, ofMarking, ArcModel.Marking.points, noMarking]
  have hvtx : slideNear.vtx 0 = 0 ∧ slideFar.vtx 0 = 0 := ⟨rfl, rfl⟩
  have hout : ∀ z : ℂ, 5 / 2 < |z.re| → z ∉ moveDisc := fun z h hz =>
    absurd ((mem_movePhi_closedBall z).1 hz)
      (not_le.2 (lt_of_lt_of_le h (Complex.abs_re_le_norm z)))
  have hc : (⟨14 / 15, 7 / 10⟩ : ℂ) ∈ moveDisc := (mem_movePhi_closedBall _).2
    ((Complex.norm_le_abs_re_add_abs_im _).trans (by norm_num [abs_of_pos]))
  obtain ⟨rX₀, rX₁, rX₂⟩ := slideX_reaches b
  obtain ⟨r₀₀, r₀₁, r₀₂⟩ := slide₀_reaches
  obtain ⟨valX, connX⟩ := two_strands _ (slideX_invariant b) slideNear_class (slideBase b)
    rX₀ rX₁ rX₂
  obtain ⟨val₀, conn₀⟩ := two_strands _ slide₀_invariant slideFar_class slide₀Base r₀₀ r₀₁ r₀₂
  have rimX : (slideX b).support ∩ moveRim = range slideRim := by
    refine Subset.antisymm ?_ (range_subset_iff.2 fun k => ?_)
    · rintro y hy
      obtain ⟨j, x, hx, -, rfl⟩ := (slideNear_isCutAt.mem_rim_iff y).1 hy
      have := slideNear_class j x hx hy.2
      split_ifs at this
      · rcases this with h | h <;> exact h ▸ mem_range_self _
      · exact this ▸ mem_range_self _
    · exact ⟨by fin_cases k <;> [exact support_of_reaches rX₀; exact support_of_reaches rX₁;
        exact support_of_reaches rX₂], slideRim_mem k⟩
  have rim₀ : slide₀.support ∩ moveRim = range slideRim := by
    refine Subset.antisymm ?_ (range_subset_iff.2 fun k => ?_)
    · rintro y hy
      obtain ⟨j, x, hx, -, rfl⟩ := (slideFar_isCutAt.mem_rim_iff y).1 hy
      have := slideFar_class j x hx hy.2
      split_ifs at this
      · rcases this with h | h <;> exact h ▸ mem_range_self _
      · exact this ▸ mem_range_self _
    · exact ⟨by fin_cases k <;> [exact support_of_reaches r₀₀; exact support_of_reaches r₀₁;
        exact support_of_reaches r₀₂], slideRim_mem k⟩
  have hinj : Function.Injective slideRim := by
    intro k k' h
    fin_cases k <;> fin_cases k' <;> first
      | rfl
      | exact absurd h ne₁
      | exact absurd h.symm ne₁
      | exact absurd h ne₂
      | exact absurd h.symm ne₂
      | exact absurd h ne₃
      | exact absurd h.symm ne₃
  have hrim : (range slideRim).ncard = 3 := by
    rw [← image_univ, ncard_image_of_injective _ hinj]
    simp
  refine ⟨slideX b, slide₀, Or.inl ⟨rfl, rfl⟩, 0, slideRim 1, b, ?_, ?_, ?_, ?_⟩
  · -- the picture with the crossing
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (slideX b).V ∩ moveDisc = insert _ ((slideX b).X ∩ moveDisc)
      rw [hX]
      ext z
      constructor
      · rintro ⟨⟨k, rfl⟩, hk⟩
        fin_cases k
        · exact Or.inl hvtx.1
        · exact absurd hk (hout _ (by simp [slideNear]; norm_num))
        · exact absurd hk (hout _ (by simp [slideNear]; norm_num))
        · exact absurd hk (hout _ (by simp [slideNear]; norm_num))
        · exact Or.inr ⟨rfl, hk⟩
      · rintro (rfl | ⟨rfl, hd⟩)
        · exact ⟨⟨0, hvtx.1⟩, slide_vertex_mem⟩
        · exact ⟨⟨4, rfl⟩, hd⟩
    · rw [hX]
      intro h
      have := congrArg Complex.re (mem_singleton_iff.1 h)
      norm_num at this
    · show ((slideX b).X ∩ moveDisc).ncard = 1
      rw [hX, inter_eq_left.2 (singleton_subset_iff.2 hc), ncard_singleton]
    · show Nat.card {p : Fin 4 × Bool // slideNear.curve p.1 (if p.2 then 1 else 0) = 0} = 1
      rw [← hvtx.1, Nat.card_congr (Equiv.subtypeEquivRight fun p => slideNear.curve_end_eq_iff p 0),
        Nat.card_eq_fintype_card, Fintype.card_subtype]
      decide
    · show ((slideX b).support ∩ moveRim).ncard = 3
      rw [rimX, hrim]
    · have hq : ∀ q : Fin 4 × Bool, (slideX b).endPt q = 0 ↔ q = (0, false) := by
        intro q
        show slideNear.curve q.1 _ = 0 ↔ _
        rw [← hvtx.1, slideNear.curve_end_eq_iff q 0]
        revert q; decide
      show {z ∈ moveRim | _}.ncard = 1
      rw [ncard_eq_one]
      refine ⟨slideRim 0, ?_⟩
      ext z
      constructor
      · rintro ⟨hz, q, hq', hr⟩
        obtain rfl := (hq q).1 hq'
        exact (valX _ z hz hr).1 rfl
      · rintro rfl
        refine ⟨slideRim_mem 0, _, (hq _).2 rfl, ?_⟩
        obtain ⟨c, t, h, hj⟩ := rX₀
        exact ⟨c, t, h, (slideX_joined_end b (0, false) (hvtx.1.symm ▸ slide_vertex_mem)).trans _ hj⟩
    · rintro (i | j) t ht hK
      swap
      · exact j.elim0
      have key : ∀ c a, (slideX b).JoinedIn moveDisc a (slideBase b c) →
          ∃ y ∈ moveRim, (slideX b).Reaches moveDisc a y := by
        rintro (_ | _) a hj
        · obtain ⟨c, s, h, hj'⟩ := rX₀
          exact ⟨_, slideRim_mem 0, c, s, h, hj.trans _ hj'⟩
        · obtain ⟨c, s, h, hj'⟩ := rX₁
          exact ⟨_, slideRim_mem 1, c, s, h, hj.trans _ hj'⟩
      exact key _ _ (slideX_joined_mk b i ht hK)
    · exact rimX.superset ⟨1, rfl⟩
    · intro q hq hr
      have key : ∀ q : Fin 4 × Bool, slideNear.endIdx q = 0 → q = (0, false) := by decide
      obtain rfl : q = ((0 : Fin 4), false) := key q
        ((slideNear.curve_end_eq_iff q 0).1 (hvtx.1.symm ▸ hq))
      exact ne₁ ((valX _ _ (slideRim_mem 1) hr).1 rfl)
    · rintro x ⟨hx, -⟩
      rw [hX, mem_singleton_iff] at hx
      subst hx
      refine ⟨fun p hp ho => ?_, ((0 : Fin 4), false), ?_, ?_, ?_, ?_⟩
      · have hp' : slideNear.endIdx p = 4 := (slideNear.curve_end_eq_iff p 4).1 hp
        have hg : ∀ q : Fin 4 × Bool, (if q.1 = 2 ∨ q.1 = 3 then b else !b) = b →
            decide (q.1 = 2 ∨ q.1 = 3) = true := by
          cases b <;> decide
        have h' := slideX_joined_end b p (by rw [hp']; exact hc)
        rw [hg p ho] at h'
        obtain ⟨c, s, h, hj'⟩ := rX₁
        exact ⟨c, s, h, h'.trans _ hj'⟩
      · show slideNear.curve 0 (if false then 1 else 0) = 0
        rw [slideNear.curve_end (0, false)]
        exact hvtx.1
      · show slideNear.curve 0 (if !false then 1 else 0) = _
        rw [slideNear.curve_end (0, !false)]
        rfl
      · show (!b) ≠ b
        cases b <;> simp
      · rintro _ ⟨t, ht, rfl⟩
        have h := slideNear.abscissa_mem (i := 0) ht
        refine (mem_movePhi_closedBall _).2 ((slideNear_isCutAt.le_iff h).2 ?_)
        generalize slideNear.lo 0 + (slideNear.hi 0 - slideNear.lo 0) * t = x at h ⊢
        simp [slideNear, lo, hi] at h ⊢
        exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  · -- the picture without
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show slide₀.V ∩ moveDisc = insert _ (slide₀.X ∩ moveDisc)
      rw [hX₀, empty_inter]
      ext z
      constructor
      · rintro ⟨⟨k, rfl⟩, hk⟩
        fin_cases k
        · exact Or.inl hvtx.2
        · exact absurd hk (hout _ (by simp [slideFar]; norm_num))
        · exact absurd hk (hout _ (by simp [slideFar]; norm_num))
        · exact absurd hk (hout _ (by simp [slideFar]; norm_num))
      · rintro (rfl | h)
        · exact ⟨⟨0, hvtx.2⟩, slide_vertex_mem⟩
        · exact h.elim
    · simp [hX₀]
    · simp [hX₀]
    · show Nat.card {p : Fin 2 × Bool // slideFar.curve p.1 (if p.2 then 1 else 0) = 0} = 1
      rw [← hvtx.2, Nat.card_congr (Equiv.subtypeEquivRight fun p => slideFar.curve_end_eq_iff p 0),
        Nat.card_eq_fintype_card, Fintype.card_subtype]
      decide
    · show (slide₀.support ∩ moveRim).ncard = 3
      rw [rim₀, hrim]
    · have hq : ∀ q : Fin 2 × Bool, slide₀.endPt q = 0 ↔ q = (0, false) := by
        intro q
        show slideFar.curve q.1 _ = 0 ↔ _
        rw [← hvtx.2, slideFar.curve_end_eq_iff q 0]
        revert q; decide
      show {z ∈ moveRim | _}.ncard = 1
      rw [ncard_eq_one]
      refine ⟨slideRim 0, ?_⟩
      ext z
      constructor
      · rintro ⟨hz, q, hq', hr⟩
        obtain rfl := (hq q).1 hq'
        exact (val₀ _ z hz hr).1 rfl
      · rintro rfl
        refine ⟨slideRim_mem 0, _, (hq _).2 rfl, ?_⟩
        obtain ⟨c, t, h, hj⟩ := r₀₀
        exact ⟨c, t, h, (slide₀_joined_end (0, false) (hvtx.2.symm ▸ slide_vertex_mem)).trans _ hj⟩
    · rintro (i | j) t ht hK
      swap
      · exact j.elim0
      have key : ∀ c a, slide₀.JoinedIn moveDisc a (slide₀Base c) →
          ∃ y ∈ moveRim, slide₀.Reaches moveDisc a y := by
        rintro (_ | _) a hj
        · obtain ⟨c, s, h, hj'⟩ := r₀₀
          exact ⟨_, slideRim_mem 0, c, s, h, hj.trans _ hj'⟩
        · obtain ⟨c, s, h, hj'⟩ := r₀₁
          exact ⟨_, slideRim_mem 1, c, s, h, hj.trans _ hj'⟩
      exact key _ _ (slide₀_joined_mk i ht hK)
    · exact rim₀.superset ⟨1, rfl⟩
    · intro q hq hr
      have key : ∀ q : Fin 2 × Bool, slideFar.endIdx q = 0 → q = (0, false) := by decide
      obtain rfl : q = ((0 : Fin 2), false) := key q
        ((slideFar.curve_end_eq_iff q 0).1 (hvtx.2.symm ▸ hq))
      exact ne₁ ((val₀ _ _ (slideRim_mem 1) hr).1 rfl)
    · simp [hX₀]
  · intro y hy z hz
    exact (connX y hy z hz).trans (conn₀ y hy z hz).symm
  · -- the two sides of the strand
    show Disjoint (connectedComponentIn (moveDisc \ {w | (slideX b).Connects moveDisc _ w}) 0 ∩ _)
      (connectedComponentIn (moveDisc \ {w | slide₀.Connects moveDisc _ w}) 0 ∩ _)
    have B₁ : ∀ z ∈ moveDisc, z.im = bar true z.re →
        z ∈ {w | (slideX b).Connects moveDisc (slideRim 1) w} := by
      intro z hz him
      have hre := abs_re_le_of_bar hz him
      obtain ⟨j, hj, hjx⟩ : ∃ j : Fin 4, decide (j = 2 ∨ j = 3) = true ∧
          z.re ∈ Icc (slideNear.lo j) (slideNear.hi j) := by
        rcases le_or_gt z.re (14 / 15) with h | h
        · exact ⟨2, rfl, by
            simp [slideNear, lo, hi]; exact ⟨by linarith [(abs_le.1 hre).1], h⟩⟩
        · exact ⟨3, rfl, by
            simp [slideNear, lo, hi]; exact ⟨h.le, by linarith [(abs_le.1 hre).2]⟩⟩
      refine ⟨slideBase b true, rX₁, ?_⟩
      have hcut : |z.re| ≤ (![2, 2, 12 / 5, 12 / 5] : Fin 4 → ℝ) j := by
        fin_cases j <;> simp at hj ⊢ <;> exact hre
      have h := slideX_joined b j hjx hcut
      rw [hj] at h
      have hz' : graphPt (slideNear.height j) z.re = z := by
        refine Complex.ext rfl ?_
        rw [him]
        fin_cases j <;> simp at hj <;> rfl
      exact hz' ▸ reaches_pt h.symm
    have B₂ : ∀ z ∈ moveDisc, z.im = bar false z.re →
        z ∈ {w | slide₀.Connects moveDisc (slideRim 1) w} := by
      intro z hz him
      have hre := abs_re_le_of_bar hz him
      refine ⟨slide₀Base true, r₀₁, ?_⟩
      have h := slide₀_joined 1 (x := z.re)
        (by simp [slideFar, lo, hi]; exact ⟨by linarith [(abs_le.1 hre).1], by linarith [(abs_le.1 hre).2]⟩)
        hre
      exact (Complex.ext rfl him.symm : graphPt (slideFar.height 1) z.re = z) ▸ reaches_pt h.symm
    exact disjoint_sides B₁ B₂

/-- Pushing back: `V_{1,0}`. -/
theorem slideMove_symm_isVkl (b : Bool) : (slideMove b).symm.IsVkl 1 0 :=
  ((slideMove b).symm.isVkl_comm 1 0).2 (((slideMove b).isVkl_symm_iff 0 1).2 (slideMove_isVkl b))

/-! ### The strand pushed across a vertex of valency four -/

/-- A strand with the mark `b` beside a vertex of valency four, crossing two of its edges:
the upper two for `σ = true`, the lower two otherwise. -/
noncomputable def crossX (σ b : Bool) : WithCrossings 𝓘(ℝ, ℂ) ℂ (id : Unit → Unit) :=
  ofMarking (crossMarking σ b)

/-- The strand is pushed across the vertex, or left where it is. -/
noncomputable def crossMove (σ σ' b : Bool) : (crossX σ b).LocalMove (crossX σ' b) :=
  moveOfModels (crossMarking σ b) (crossMarking σ' b) (triangle_isCutAt σ) (triangle_isCutAt σ')
    (triangle_agreesOff σ σ')
    (fun k hk => norm_meeting_lt σ false k (Finset.mem_insert_of_mem hk))
    (fun k hk => norm_meeting_lt σ' false k (Finset.mem_insert_of_mem hk))

/-- The strand and the edges at the vertex pass on to the middle edges. -/
theorem cross_table (σ b : Bool) : ∀ i, i = midEdge (triStrand i) ∨ ∃ c,
    triEndIdx σ (i, !c) = triEndIdx σ (midEdge (triStrand i), c) ∧
      (crossMarking σ b).over (i, !c) = (crossMarking σ b).over (midEdge (triStrand i), c) := by
  show ∀ i, _ ∨ ∃ c, _ ∧ (if triStrand i = 2 then b else !b) =
    if triStrand (midEdge (triStrand i)) = 2 then b else !b
  cases σ <;> cases b <;> decide

/-- Being the strand is an invariant. -/
theorem cross_invariant (σ b : Bool) : ∀ p q : Fin 9 × Bool,
    (triangle σ).endIdx p = (triangle σ).endIdx q →
      ((triangle σ).endIdx p ∈ (crossMarking σ b).crossings →
        (crossMarking σ b).over p = (crossMarking σ b).over q) →
      decide (triStrand p.1 = 2) = decide (triStrand q.1 = 2) := by
  show ∀ p q : Fin 9 × Bool, triEndIdx σ p = triEndIdx σ q →
    (triEndIdx σ p ∈ ({7, 8} : Finset (Fin 9)) →
      (if triStrand p.1 = 2 then b else !b) = if triStrand q.1 = 2 then b else !b) → _
  cases σ <;> cases b <;> decide

/-- The meetings are in the disc. -/
theorem meeting_mem_disc (σ : Bool) {k : Fin 9} (h : k ∈ ({6, 7, 8} : Finset (Fin 9))) :
    triVtx σ k ∈ moveDisc := by
  have h' := norm_triVtx σ k
  rw [if_neg (mem_meetings_iff.1 h)] at h'
  exact (mem_movePhi_closedBall _).2 h'.le

/-- The middle edges of the two lines are joined through the vertex. -/
theorem cross_joined_lines (σ b : Bool) {k k' : Fin 3} (hk : k ≠ 2) (hk' : k' ≠ 2) :
    (crossX σ b).JoinedIn moveDisc ((crossX σ b).endLift (midEdge k, false))
      ((crossX σ b).endLift (midEdge k', false)) := by
  have key : ∀ k : Fin 3, k ≠ 2 → ∃ p : Fin 9 × Bool, triEndIdx σ p = 6 ∧ triStrand p.1 = k := by
    cases σ <;> decide
  obtain ⟨p, hp, rfl⟩ := key k hk
  obtain ⟨q, hq, rfl⟩ := key k' hk'
  have h6 : ∀ r : Fin 9 × Bool, triEndIdx σ r = 6 → (crossX σ b).endPt r = triVtx σ 6 :=
    fun r hr => ((triangle σ).curve_end r).trans (congrArg _ hr)
  have he : (crossX σ b).endLift p = (crossX σ b).endLift q :=
    (crossX σ b).endLift_eq p q ((h6 p hp).trans (h6 q hq).symm) fun hX => by
      have h := ((crossMarking σ b).curve_end_mem_points p).1 hX
      rw [show (triangle σ).endIdx p = triEndIdx σ p from rfl, hp] at h
      exact absurd h (show (6 : Fin 9) ∉ ({7, 8} : Finset (Fin 9)) by decide)
  have hj := endLift_joined_middle _ (cross_table σ b) (p := p) (by rw [hp]; decide)
  exact hj.symm.trans _ (he ▸ endLift_joined_middle _ (cross_table σ b) (p := q) (by rw [hq]; decide))

/-- A point of the rim that something gets to is on the strand exactly when that is. -/
theorem cross_value_of_reaches (σ b : Bool) {a : (crossX σ b).Strands} {k : Fin 3} {s : Bool}
    {K : Set ℂ} (h : (crossX σ b).Reaches K a (rimPt k s)) :
    strandValue (fun i : Fin 9 => decide (triStrand i = 2)) (cross_invariant σ b) a = decide (k = 2) := by
  obtain ⟨j, x, hx, he, hv, -⟩ := exists_of_reaches (fun i : Fin 9 => decide (triStrand i = 2))
    (cross_invariant σ b) h
  rw [← hv, triStrand_eq_of_rimPt hx he]

/-- Two points of the rim are connected when both or neither end the strand. -/
theorem cross_connects_iff (σ b : Bool) {k k' : Fin 3} {s s' : Bool} :
    (crossX σ b).Connects moveDisc (rimPt k s) (rimPt k' s') ↔ (k = 2 ↔ k' = 2) := by
  constructor
  · rintro ⟨a, h, h'⟩
    simpa using (cross_value_of_reaches σ b h).symm.trans (cross_value_of_reaches σ b h')
  · intro h
    have hrefl : ∀ j : Fin 3, (crossX σ b).JoinedIn moveDisc
        ((crossX σ b).endLift (midEdge j, false)) ((crossX σ b).endLift (midEdge j, false)) := by
      intro j
      have hmid : ∀ j, triEndIdx σ (midEdge j, false) ∈ ({6, 7, 8} : Finset (Fin 9)) := by
        cases σ <;> decide
      have h := endLift_joined_middle _ (cross_table σ b) (hmid j)
      exact h.trans _ h.symm
    refine ⟨_, reaches_rim _ (cross_table σ b) s (hrefl k), reaches_rim _ (cross_table σ b) s' ?_⟩
    by_cases hk : k = 2
    · rw [hk, h.1 hk]
      exact hrefl 2
    · exact cross_joined_lines σ b hk fun h' => hk (h.2 h')

/-- The strand pushed across leaves connected what was connected. -/
theorem crossMove_sameEnds (σ σ' b : Bool) : (crossMove σ σ' b).SameEnds := by
  intro y hy z hz
  have aux : ∀ σ₁, (crossX σ₁ b).Connects moveDisc y z →
      ∀ σ₂, (crossX σ₂ b).Connects moveDisc y z := by
    intro σ₁ h σ₂
    obtain ⟨a, ha, ha'⟩ := id h
    obtain ⟨⟨k, s⟩, rfl⟩ := (tri_support_rim σ₁ false).subset 
      ⟨support_of_reaches (μ := crossMarking σ₁ b) ha, hy⟩
    obtain ⟨⟨k', s'⟩, rfl⟩ := (tri_support_rim σ₁ false).subset 
      ⟨support_of_reaches (μ := crossMarking σ₁ b) ha', hz⟩
    exact (cross_connects_iff σ₂ b).2 ((cross_connects_iff σ₁ b).1 h)
  exact ⟨fun h => aux σ h σ', fun h => aux σ' h σ⟩

/-- On either side of a push the picture is a four-valent vertex and the strand, crossing two of
its edges on one level. -/
theorem crossX_strandPastVertex (σ b : Bool) :
    LocalMove.StrandPastVertex (crossX σ b) moveDisc moveRim 0 (rimPt 2 true) b 4 2 := by
  have h6 : (triangle σ).vtx 6 = 0 := rfl
  have hin : triVtx σ 6 ∈ moveDisc := meeting_mem_disc σ (by decide)
  have hX : (crossX σ b).X = (triangle σ).vtx '' (({7, 8} : Finset (Fin 9)) : Set (Fin 9)) := rfl
  have hXd : (crossX σ b).X ⊆ moveDisc := by
    rintro _ ⟨k, hk, rfl⟩
    exact meeting_mem_disc σ (Finset.mem_insert_of_mem hk)
  have hend : ∀ q k, (crossX σ b).endPt q = triVtx σ k ↔ triEndIdx σ q = k := fun q k =>
    (triangle σ).curve_end_eq_iff q k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨⟨k, rfl⟩, hk⟩
      by_cases hk6 : k = 6
      · exact Or.inl (by rw [hk6]; exact h6)
      · refine Or.inr ⟨⟨k, ?_, rfl⟩, hk⟩
        have hlt : ¬ (k : ℕ) < 6 := fun h => by
          have h' := norm_triVtx σ k
          rw [if_pos h] at h'
          exact absurd ((mem_movePhi_closedBall _).1 hk) (not_le.2 h')
        revert hlt hk6
        clear hk
        revert k
        show ∀ k : Fin 9, k ≠ 6 → ¬ (k : ℕ) < 6 → k ∈ ({7, 8} : Finset (Fin 9))
        decide
    · rintro (rfl | ⟨⟨k, hk, rfl⟩, hd⟩)
      · exact ⟨⟨6, h6⟩, h6 ▸ hin⟩
      · exact ⟨⟨k, rfl⟩, hd⟩
  · rw [hX, ← h6, (triangle σ).vtx_injective.mem_set_image]
    decide
  · rw [inter_eq_left.2 hXd, hX, ncard_image_of_injective _ (triangle σ).vtx_injective,
      ncard_coe_finset]
    rfl
  · show Nat.card {p : Fin 9 × Bool // (triangle σ).curve p.1 (if p.2 then 1 else 0) = 0} = 4
    rw [← h6, Nat.card_congr (Equiv.subtypeEquivRight fun p => (triangle σ).curve_end_eq_iff p 6),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    cases σ <;> decide
  · show ((tri σ false).support ∩ moveRim).ncard = 6
    exact (tri_isTriangle σ false).1
  · have hset : {z ∈ moveRim | ∃ q, (crossX σ b).endPt q = 0 ∧
        (crossX σ b).Reaches moveDisc ((crossX σ b).endLift q) z} =
        (fun p : Fin 3 × Bool => rimPt p.1 p.2) '' {p | p.1 ≠ 2} := by
      ext z
      constructor
      · rintro ⟨hz, q, hq, hr⟩
        obtain ⟨⟨k, s⟩, rfl⟩ := (tri_support_rim σ false).subset 
          ⟨support_of_reaches (μ := crossMarking σ b) hr, hz⟩
        refine ⟨(k, s), fun hk => ?_, rfl⟩
        have hv := cross_value_of_reaches σ b hr
        have key : ∀ q : Fin 9 × Bool, triEndIdx σ q = 6 → triStrand q.1 ≠ 2 := by
          cases σ <;> decide
        change decide (triStrand q.1 = 2) = decide (k = 2) at hv
        simp [key q ((hend q 6).1 (hq.trans h6.symm)), show k = 2 from hk] at hv
      · rintro ⟨⟨k, s⟩, hk, rfl⟩
        have key : ∀ k : Fin 3, k ≠ 2 → ∃ q : Fin 9 × Bool, triEndIdx σ q = 6 ∧ triStrand q.1 = k := by
          cases σ <;> decide
        obtain ⟨q, hq, rfl⟩ := key k hk
        exact ⟨((tri_support_rim σ false).superset ⟨(_, s), rfl⟩).2, q,
          ((hend q 6).2 hq).trans h6,
          reaches_rim _ (cross_table σ b) s
            (endLift_joined_middle _ (cross_table σ b) (by rw [hq]; decide))⟩
    rw [hset, ncard_image_of_injective _ fun p q h => Prod.ext (rimPt_injective h).1
      (rimPt_injective h).2, ncard_eq_toFinset_card']
    decide
  · rintro (i | j) t ht hK
    swap
    · exact j.elim0
    have hx := (triangle σ).abscissa_mem (i := i) ht
    have hc := ((triangle_isCutAt σ).le_iff hx).1 ((mem_movePhi_closedBall _).1 hK)
    have hj := joinedIn_middle _ (cross_table σ b) i hx hc
    refine ⟨rimPt (triStrand i) true, ((tri_support_rim σ false).superset ⟨(_, true), rfl⟩).2, ?_⟩
    exact (mk_eq_pt (μ := crossMarking σ b) i t).symm ▸ reaches_rim _ (cross_table σ b) true hj
  · exact (tri_support_rim σ false).superset ⟨(2, true), rfl⟩
  · intro q hq hr
    have hv := cross_value_of_reaches σ b hr
    have key : ∀ q : Fin 9 × Bool, triEndIdx σ q = 6 → triStrand q.1 ≠ 2 := by
      cases σ <;> decide
    change decide (triStrand q.1 = 2) = _ at hv
    simp [key q ((hend q 6).1 (hq.trans h6.symm))] at hv
  · rintro x ⟨⟨k, hk, rfl⟩, -⟩
    have hk' : k = 7 ∨ k = 8 := by
      simpa using (show k ∈ ({7, 8} : Finset (Fin 9)) from hk)
    refine ⟨fun p hp ho => ?_, ?_⟩
    · have hpk := (hend p k).1 hp
      have key : ∀ p : Fin 9 × Bool, (if triStrand p.1 = 2 then b else !b) = b →
          triStrand p.1 = 2 := by
        cases b <;> decide
      have hj := endLift_joined_middle _ (cross_table σ b) (p := p)
        (by rw [hpk]; exact Finset.mem_insert_of_mem hk)
      rw [key p ho] at hj
      exact reaches_rim _ (cross_table σ b) true hj
    · have key : ∀ k : Fin 9, k = 7 ∨ k = 8 → ∃ q : Fin 9 × Bool, triEndIdx σ q = 6 ∧
          triEndIdx σ (q.1, !q.2) = k ∧ triStrand q.1 ≠ 2 := by
        cases σ <;> decide
      obtain ⟨q, hq, hqk, hq2⟩ := key k hk'
      refine ⟨q, ((hend q 6).2 hq).trans h6, (hend _ k).2 hqk, ?_, ?_⟩
      · show (if triStrand q.1 = 2 then b else !b) ≠ b
        rw [if_neg hq2]
        cases b <;> simp
      · rintro _ ⟨t, ht, rfl⟩
        have hx := (triangle σ).abscissa_mem (i := q.1) ht
        refine (mem_movePhi_closedBall _).2 (((triangle_isCutAt σ).le_iff hx).2 ?_)
        have hb : ∀ c, |((triangle σ).vtx ((triangle σ).endIdx (q.1, c))).re| ≤ 14 / 15 := by
          intro c
          refine abs_re_meeting σ ?_
          change triEndIdx σ (q.1, c) ∈ _
          obtain ⟨i, d⟩ := q
          cases c <;> cases d <;> simp only [Bool.not_true, Bool.not_false] at hq hqk <;>
            first
              | (rw [hq]; decide)
              | (rw [hqk]; rcases hk' with rfl | rfl <;> decide)
        have h0 := abs_le.1 (hb false)
        have h1 := abs_le.1 (hb true)
        have hcut : (2 : ℝ) ≤ triCut q.1 := by unfold triCut; split_ifs <;> norm_num
        simp only [lo, hi] at hx ⊢
        exact abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The points at the height of the strand are connected to its end on the rim. -/
theorem cross_bar_connects (σ b : Bool) {z : ℂ} (hz : z ∈ moveDisc) (him : z.im = bar σ z.re) :
    (crossX σ b).Connects moveDisc (rimPt 2 true) z := by
  have hre := abs_re_le_of_bar hz him
  have hl : ∀ {i : Fin 9}, triStrand i = 2 → (triangle σ).height i = bar σ := fun {i} h => by
    show triHeight σ (triStrand i) = bar σ
    rw [h]; rfl
  obtain ⟨i, hi, hx⟩ : ∃ i, triStrand i = 2 ∧
      z.re ∈ Icc ((triangle σ).lo i) ((triangle σ).hi i) := by
    rcases le_or_gt z.re (-(14 / 15)) with h | h
    · exact ⟨6, rfl, by
        cases σ <;> simp [triangle, triVtx, triEndIdx, lo, hi] <;>
          constructor <;> linarith [(abs_le.1 hre).1]⟩
    rcases le_or_gt z.re (14 / 15) with h' | h'
    · exact ⟨7, rfl, by
        cases σ <;> simp [triangle, triVtx, triEndIdx, lo, hi] <;> constructor <;> linarith⟩
    · exact ⟨8, rfl, by
        cases σ <;> simp [triangle, triVtx, triEndIdx, lo, hi] <;>
          constructor <;> linarith [(abs_le.1 hre).2]⟩
  have h := joinedIn_middle _ (cross_table σ b) i hx (by rw [triCut, if_pos hi]; exact hre)
  rw [hi] at h
  have hpt : graphPt ((triangle σ).height i) z.re = z := by
    rw [hl hi]
    exact Complex.ext rfl him.symm
  exact ⟨_, reaches_rim _ (cross_table σ b) true (h.symm.trans _ h), hpt ▸ reaches_pt h.symm⟩

/-- A strand over or under everything is pushed from across two edges of a four-valent vertex to
across the other two: move `V_{2,2}`. -/
theorem crossMove_isVkl (b : Bool) : (crossMove true false b).IsVkl 2 2 :=
  ⟨crossX true b, crossX false b, Or.inl ⟨rfl, rfl⟩, 0, rimPt 2 true, b,
    crossX_strandPastVertex true b, crossX_strandPastVertex false b,
    crossMove_sameEnds true false b,
    disjoint_sides (fun _ => cross_bar_connects true b) fun _ => cross_bar_connects false b⟩

/-- A strand that is not pushed across makes no `V_{2,2}`. -/
theorem crossMove_self_not_isVkl (b : Bool) : ¬ (crossMove true true b).IsVkl 2 2 := by
  rintro ⟨D₁, D₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, v, y, c, ⟨hV, hv, -, -, -, -, -, hy, hno, -⟩, -, -,
    hdis⟩
  all_goals
    obtain ⟨hVX, -⟩ := crossX_strandPastVertex true b
    have hv0 : v = 0 := ((hVX ▸ hV ▸ mem_insert v _ :
      v ∈ insert (0 : ℂ) ((crossX true b).X ∩ moveDisc))).resolve_right fun h => hv h.1
    subst hv0
    obtain ⟨⟨k, s⟩, rfl⟩ := (tri_support_rim true false).subset hy
    have hk : k = 2 := by
      by_contra hk
      have key : ∀ k : Fin 3, k ≠ 2 →
          ∃ q : Fin 9 × Bool, triEndIdx true q = 6 ∧ triStrand q.1 = k := by
        decide
      obtain ⟨q, hq, rfl⟩ := key k hk
      exact hno q (((triangle true).curve_end_eq_iff q 6).2 hq)
        (reaches_rim _ (cross_table true b) s
          (endLift_joined_middle _ (cross_table true b) (by rw [hq]; decide)))
    subst hk
    have hseg : segment ℝ (0 : ℂ) ⟨0, -(5 / 2)⟩ ⊆
        moveDisc \ {w | (crossX true b).Connects moveDisc (rimPt 2 s) w} := by
      rintro w ⟨u, t, hu, ht, hut, rfl⟩
      refine ⟨(mem_movePhi_closedBall _).2 ?_, ?_⟩
      · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        simp [Complex.real_smul, abs_of_nonneg ht]
        nlinarith
      · rintro ⟨a, ha, hw⟩
        obtain ⟨j, x, -, he, hj, -⟩ := exists_of_reaches (fun i : Fin 9 => decide (triStrand i = 2)) (cross_invariant true b) hw
        rw [cross_value_of_reaches true b ha, decide_eq_decide] at hj
        have him := congrArg Complex.im he
        change triHeight true (triStrand j) x = _ at him
        rw [hj.2 rfl] at him
        simp [triHeight, bar, Complex.real_smul] at him
        nlinarith
    have hP : (⟨0, -(5 / 2)⟩ : ℂ) ∈ moveRim := (mem_movePhi_sphere _).2 (by
      rw [show (⟨0, -(5 / 2)⟩ : ℂ) = -((5 / 2 : ℝ) : ℂ) * Complex.I by
        apply Complex.ext <;> simp]
      simp)
    have hC := (convex_segment (0 : ℂ) ⟨0, -(5 / 2)⟩).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ _ _) hseg (right_mem_segment ℝ _ _)
    exact Set.disjoint_left.1 hdis ⟨hC, hP⟩ ⟨hC, hP⟩

/-- The strand is pushed across the vertex and changes its level. -/
noncomputable def crossMoveSwitch (b : Bool) : (crossX true b).LocalMove (crossX false !b) :=
  moveOfModels (crossMarking true b) (crossMarking false !b) (triangle_isCutAt true)
    (triangle_isCutAt false) (triangle_agreesOff true false)
    (fun k hk => norm_meeting_lt true false k (Finset.mem_insert_of_mem hk))
    (fun k hk => norm_meeting_lt false false k (Finset.mem_insert_of_mem hk))

/-- The level of a strand past the vertex is the mark that it was given. -/
theorem mark_of_strandPastVertex {σ b c : Bool} {v y : ℂ} {n l : ℕ}
    (h : LocalMove.StrandPastVertex (crossX σ b) moveDisc moveRim v y c n l) : c = b := by
  obtain ⟨hV, hv, -, -, -, -, -, hy, hno, hx⟩ := h
  obtain ⟨hVX, -⟩ := crossX_strandPastVertex σ b
  have hv0 : v = 0 := ((hVX ▸ hV ▸ mem_insert v _ :
    v ∈ insert (0 : ℂ) ((crossX σ b).X ∩ moveDisc))).resolve_right fun h => hv h.1
  subst hv0
  obtain ⟨⟨k, s⟩, rfl⟩ := (tri_support_rim σ false).subset hy
  have hk : k = 2 := by
    by_contra hk
    have key : ∀ k : Fin 3, k ≠ 2 →
        ∃ q : Fin 9 × Bool, triEndIdx σ q = 6 ∧ triStrand q.1 = k := by
      cases σ <;> decide
    obtain ⟨q, hq, rfl⟩ := key k hk
    exact hno q (((triangle σ).curve_end_eq_iff q 6).2 hq)
      (reaches_rim _ (cross_table σ b) s
        (endLift_joined_middle _ (cross_table σ b) (by rw [hq]; decide)))
  subst hk
  obtain ⟨p, hp, hpc⟩ : ∃ p : Fin 9 × Bool,
      triEndIdx σ p = 7 ∧ (if triStrand p.1 = 2 then b else !b) = c := by
    cases σ <;> cases b <;> cases c <;> decide
  have hX : (triangle σ).vtx 7 ∈ (crossX σ b).X ∩ moveDisc :=
    ⟨⟨7, show (7 : Fin 9) ∈ ({7, 8} : Finset (Fin 9)) by decide, rfl⟩,
      meeting_mem_disc σ (k := 7) (by decide)⟩
  have hv := cross_value_of_reaches σ b
    ((hx _ hX).1 p (((triangle σ).curve_end_eq_iff p 7).2 hp) hpc)
  change decide (triStrand p.1 = 2) = _ at hv
  simp only [decide_eq_decide, iff_true] at hv
  rw [if_pos hv] at hpc
  exact hpc.symm

/-- The strand has one level in both pictures: changing it makes no `V_{2,2}`. -/
theorem crossMoveSwitch_not_isVkl (b : Bool) : ¬ (crossMoveSwitch b).IsVkl 2 2 := by
  rintro ⟨D₁, D₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, v, y, c, h₁, h₂, -⟩
  all_goals
    have e₁ := mark_of_strandPastVertex h₁
    have e₂ := mark_of_strandPastVertex h₂
    cases b <;> cases c <;> simp at e₁ e₂

/-! ### The bigon -/

/-- The ends on the rim of the two arcs, the axis for `true` and the parabola for `false`. -/
noncomputable def arcEnds (c : Bool) : Set ℂ :=
  if c then {⟨-(5 / 2), 0⟩, ⟨5 / 2, 0⟩} else {⟨-2, 3 / 2⟩, ⟨2, 3 / 2⟩}

/-- Two arcs in a model, told apart by an invariant `g`: all their points in the disc are joined
to a base point and they get to their ends. Then each point reaches the rim, the rim carries
just the ends, and two of these are connected exactly when they end one arc. -/
theorem arcs_spec {nV nE : ℕ} {A : ArcModel nV nE} {μ : A.Marking} {cut : Fin nE → ℝ}
    (hA : IsCutAt A cut) (g : Fin nE → Bool)
    (hg : ∀ p q : Fin nE × Bool, A.endIdx p = A.endIdx q →
      (A.endIdx p ∈ μ.crossings → μ.over p = μ.over q) → g p.1 = g q.1)
    (base : Bool → (ofMarking μ).Strands)
    (hj : ∀ i, ∀ x ∈ Icc (A.lo i) (A.hi i), |x| ≤ cut i →
      (ofMarking μ).JoinedIn moveDisc (pt μ i x) (base (g i)))
    (hin : ∀ i, ∀ x ∈ Icc (A.lo i) (A.hi i), |x| = cut i →
      graphPt (A.height i) x ∈ arcEnds (g i))
    (hout : ∀ c, ∀ y ∈ arcEnds c,
      ∃ i, ∃ x ∈ Icc (A.lo i) (A.hi i), |x| = cut i ∧ g i = c ∧ graphPt (A.height i) x = y) :
    LocalMove.RimReached (ofMarking μ) moveDisc moveRim ∧
      (ofMarking μ).support ∩ moveRim = arcEnds true ∪ arcEnds false ∧
      ∀ y ∈ moveRim, ∀ z ∈ moveRim, (ofMarking μ).Connects moveDisc y z ↔
        ∃ c, y ∈ arcEnds c ∧ z ∈ arcEnds c := by
  have hreach : ∀ c, ∀ y ∈ arcEnds c, (ofMarking μ).Reaches moveDisc (base c) y := by
    intro c y hy
    obtain ⟨i, x, hx, hc, rfl, rfl⟩ := hout c y hy
    exact reaches_pt (hj i x hx hc.le).symm
  have hrim : ∀ c, ∀ y ∈ arcEnds c, y ∈ (ofMarking μ).support ∩ moveRim := by
    intro c y hy
    obtain ⟨i, x, hx, hc, -, rfl⟩ := hout c y hy
    exact (hA.mem_rim_iff _).2 ⟨i, x, hx, hc, rfl⟩
  refine ⟨?_, ?_, fun y hy z hz => ⟨?_, ?_⟩⟩
  · rintro (i | j) t ht hK
    swap
    · exact j.elim0
    have hx := A.abscissa_mem (i := i) ht
    have h := hj i _ hx ((hA.le_iff hx).1 ((mem_movePhi_closedBall _).1 hK))
    replace h := (mk_eq_pt (μ := μ) i t).symm ▸ h
    obtain ⟨y, hy⟩ : (arcEnds (g i)).Nonempty := by
      cases g i <;> exact insert_nonempty _ _
    obtain ⟨c, s, he, hs⟩ := hreach (g i) y hy
    exact ⟨y, (hrim _ y hy).2, c, s, he, h.trans _ hs⟩
  · refine Subset.antisymm (fun y hy => ?_)
      (union_subset (fun y => hrim true y) fun y => hrim false y)
    obtain ⟨i, x, hx, hc, rfl⟩ := (hA.mem_rim_iff y).1 hy
    have h := hin i x hx hc
    cases hgi : g i <;> rw [hgi] at h
    · exact Or.inr h
    · exact Or.inl h
  · rintro ⟨a, hay, haz⟩
    have key : ∀ {w}, w ∈ moveRim → (ofMarking μ).Reaches moveDisc a w →
        w ∈ arcEnds (strandValue g hg a) := by
      intro w hw hr
      obtain ⟨j, x, hx, rfl, hv, -⟩ := exists_of_reaches g hg hr
      exact hv ▸ hin j x hx ((hA.eq_iff j x hx).1 ((mem_movePhi_sphere _).1 hw))
    exact ⟨_, key hy hay, key hz haz⟩
  · rintro ⟨c, hy', hz'⟩
    exact ⟨base c, hreach c y hy', hreach c z hz'⟩

/-- The axis and the parabola crossing twice, the axis with the mark `b` both times. -/
noncomputable def bigonX (b : Bool) : WithCrossings 𝓘(ℝ, ℂ) ℂ (id : Unit → Unit) :=
  ofMarking (twoArcsMarking b)

/-- The two arcs apart. -/
noncomputable def bigon₀ : WithCrossings 𝓘(ℝ, ℂ) ℂ (id : Unit → Unit) :=
  ofMarking (noMarking twoArcsApart)

/-- The axis is pushed off the parabola. -/
noncomputable def bigonMove (b : Bool) : (bigonX b).LocalMove bigon₀ :=
  moveOfModels (twoArcsMarking b) (noMarking twoArcsApart) twoArcsCrossed_isCutAt
    twoArcsApart_isCutAt twoArcs_agreesOff
    (fun k hk => by
      have hk' : k = 4 ∨ k = 5 := by
        simpa using (show k ∈ ({4, 5} : Finset (Fin 6)) from hk)
      refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
      rcases hk' with rfl | rfl <;> simp [twoArcsCrossed, twoArcsVtx] <;> norm_num)
    (fun _ hk => absurd hk (Finset.notMem_empty _))

/-- The arc of an edge of the bigon. -/
def onAxis (i : Fin 6) : Bool := decide ((i : ℕ) < 3)

/-- Each arc is an invariant. -/
theorem bigonX_invariant (b : Bool) : ∀ p q : Fin 6 × Bool,
    twoArcsCrossed.endIdx p = twoArcsCrossed.endIdx q →
      (twoArcsCrossed.endIdx p ∈ (twoArcsMarking b).crossings →
        (twoArcsMarking b).over p = (twoArcsMarking b).over q) → onAxis p.1 = onAxis q.1 := by
  show ∀ p q : Fin 6 × Bool, twoArcsCrossed.endIdx p = twoArcsCrossed.endIdx q →
    (twoArcsCrossed.endIdx p ∈ ({4, 5} : Finset (Fin 6)) →
      (if (p.1 : ℕ) < 3 then b else !b) = if (q.1 : ℕ) < 3 then b else !b) → _
  cases b <;> decide

/-- The arcs apart are invariants. -/
theorem bigon₀_invariant : ∀ p q : Fin 2 × Bool, twoArcsApart.endIdx p = twoArcsApart.endIdx q →
    (twoArcsApart.endIdx p ∈ (noMarking twoArcsApart).crossings →
      (noMarking twoArcsApart).over p = (noMarking twoArcsApart).over q) →
    decide (p.1 = 0) = decide (q.1 = 0) := by
  show ∀ p q : Fin 2 × Bool, twoArcsApart.endIdx p = twoArcsApart.endIdx q →
    (twoArcsApart.endIdx p ∈ (∅ : Finset (Fin 4)) → false = false) → _
  decide

/-- The left crossing seen on either arc. -/
noncomputable def bigonBase (b c : Bool) : (bigonX b).Strands :=
  (bigonX b).endLift (if c then ((1 : Fin 6), false) else ((4 : Fin 6), false))

/-- Every point of the bigon in the disc is joined to the left crossing along its arc. -/
theorem bigonX_joined (b : Bool) (i : Fin 6) {x : ℝ}
    (hx : x ∈ Icc (twoArcsCrossed.lo i) (twoArcsCrossed.hi i)) (hc : |x| ≤ twoArcsCut i) :
    (bigonX b).JoinedIn moveDisc (pt (twoArcsMarking b) i x) (bigonBase b (onAxis i)) := by
  have seg : ∀ (e : Fin 6) (c : Bool), (twoArcsCrossed.endIdx (e, c) = 4 ∨
        twoArcsCrossed.endIdx (e, c) = 5) →
      ∀ {x' : ℝ}, x' ∈ Icc (twoArcsCrossed.lo e) (twoArcsCrossed.hi e) → |x'| ≤ twoArcsCut e →
        (bigonX b).JoinedIn moveDisc (pt (twoArcsMarking b) e x') ((bigonX b).endLift (e, c)) := by
    intro e c he x' hx' hc'
    refine (endLift_eq_pt (μ := twoArcsMarking b) (e, c)).symm ▸
      joinedIn_disc twoArcsCrossed_isCutAt hx' ?_ hc' ?_
    · have := twoArcsCrossed.re_lt e
      cases c <;> constructor <;> simp only [lo, hi] <;> linarith
    · rcases he with he | he <;> rw [he] <;> fin_cases e <;>
        simp [twoArcsCrossed, twoArcsVtx, twoArcsCut] <;> norm_num
  have glue : ∀ e e' : Fin 6, twoArcsCrossed.endIdx (e, false) = twoArcsCrossed.endIdx (e', true) →
      (twoArcsMarking b).over (e, false) = (twoArcsMarking b).over (e', true) →
      (bigonX b).endLift (e, false) = (bigonX b).endLift (e', true) := fun e e' he ho =>
    (bigonX b).endLift_eq _ _ (by
      show twoArcsCrossed.curve e _ = twoArcsCrossed.curve e' _
      rw [twoArcsCrossed.curve_end (e, false), twoArcsCrossed.curve_end (e', true), he])
      fun _ => ho
  have across : ∀ e : Fin 6, e = 1 ∨ e = 4 →
      (bigonX b).JoinedIn moveDisc ((bigonX b).endLift (e, true))
        ((bigonX b).endLift (e, false)) := by
    intro e he
    have hx' : (twoArcsCrossed.vtx (twoArcsCrossed.endIdx (e, true))).re ∈
        Icc (twoArcsCrossed.lo e) (twoArcsCrossed.hi e) := ⟨(twoArcsCrossed.re_lt e).le, le_rfl⟩
    have h := seg e false (by rcases he with rfl | rfl <;> exact Or.inl rfl) hx' (by
      rcases he with rfl | rfl <;> simp [twoArcsCrossed, twoArcsVtx, twoArcsCut]; norm_num)
    rwa [← endLift_eq_pt (μ := twoArcsMarking b) (e, true)] at h
  fin_cases i
  · have h := seg 0 true (Or.inl rfl) hx hc
    rw [← glue 1 0 rfl rfl] at h
    exact h
  · exact seg 1 false (Or.inl rfl) hx hc
  · have h := seg 2 false (Or.inr rfl) hx hc
    rw [glue 2 1 rfl rfl] at h
    exact h.trans _ (across 1 (Or.inl rfl))
  · have h := seg 3 true (Or.inl rfl) hx hc
    rw [← glue 4 3 rfl rfl] at h
    exact h
  · exact seg 4 false (Or.inl rfl) hx hc
  · have h := seg 5 false (Or.inr rfl) hx hc
    rw [glue 5 4 rfl rfl] at h
    exact h.trans _ (across 4 (Or.inr rfl))

/-- Two ends at crossings of the bigon are joined in the disc exactly when their marks agree: each
arc is on one level. -/
theorem bigonX_joinedIn_iff (b : Bool) (p q : Fin 6 × Bool)
    (hp : (bigonX b).endPt p ∈ moveDisc) (hq : (bigonX b).endPt q ∈ moveDisc) :
    (bigonX b).JoinedIn moveDisc ((bigonX b).endLift p) ((bigonX b).endLift q) ↔
      (bigonX b).over p = (bigonX b).over q := by
  have hjoin : ∀ r : Fin 6 × Bool, (bigonX b).endPt r ∈ moveDisc →
      (bigonX b).JoinedIn moveDisc ((bigonX b).endLift r) (bigonBase b (onAxis r.1)) := by
    intro r hr
    have hr' : twoArcsCrossed.vtx (twoArcsCrossed.endIdx r) ∈ moveDisc :=
      twoArcsCrossed.curve_end r ▸ hr
    have hx : (twoArcsCrossed.vtx (twoArcsCrossed.endIdx r)).re ∈
        Icc (twoArcsCrossed.lo r.1) (twoArcsCrossed.hi r.1) := by
      obtain ⟨e, c⟩ := r
      have := twoArcsCrossed.re_lt e
      cases c <;> constructor <;> simp only [lo, hi] <;> linarith
    refine (endLift_eq_pt (μ := twoArcsMarking b) r).symm ▸
      bigonX_joined b r.1 hx ((twoArcsCrossed_isCutAt.le_iff hx).1 ?_)
    rw [show graphPt (twoArcsCrossed.height r.1) _ = twoArcsCrossed.vtx (twoArcsCrossed.endIdx r)
      from Complex.ext rfl (twoArcsCrossed.height_end r)]
    exact (mem_movePhi_closedBall _).1 hr'
  have hover : (twoArcsMarking b).over p = (twoArcsMarking b).over q ↔
      onAxis p.1 = onAxis q.1 := by
    show ((if (p.1 : ℕ) < 3 then b else !b) = if (q.1 : ℕ) < 3 then b else !b) ↔ _
    by_cases h : (p.1 : ℕ) < 3 <;> by_cases h' : (q.1 : ℕ) < 3 <;> simp [onAxis, h, h']
  constructor
  · intro h
    exact hover.2 (strandValue_eq_of_joinedIn onAxis (bigonX_invariant b) h)
  · intro h
    exact (hjoin p hp).trans _ ((hover.1 h) ▸ (hjoin q hq).symm)

/-- Two arcs crossing twice, one over both times, against two arcs apart: RII. -/
theorem bigonMove_isBigon (b : Bool) : (bigonMove b).IsBigon := by
  have hX : (bigonX b).X = {(⟨-1, 0⟩ : ℂ), ⟨1, 0⟩} := by
    show twoArcsCrossed.vtx '' (({4, 5} : Finset (Fin 6)) : Set (Fin 6)) = _
    simp [twoArcsCrossed, twoArcsVtx, image_insert_eq]
  have hXd : {(⟨-1, 0⟩ : ℂ), ⟨1, 0⟩} ⊆ moveDisc := by
    rintro z (rfl | rfl) <;> refine (mem_movePhi_closedBall _).2
      ((Complex.norm_le_abs_re_add_abs_im _).trans ?_) <;> norm_num
  have hsplit : ∀ {x c : ℝ}, |x| = c → x = c ∨ x = -c := fun {x c} h => by
    rcases abs_choice x with h' | h' <;> rw [h'] at h <;> [left; right] <;> linarith
  have hb₂ : bent (5 / 2) = 0 := bent_of_two_le (by norm_num [abs_of_pos])
  have hb₂' : bent (-(5 / 2)) = 0 := bent_of_two_le (by norm_num [abs_of_pos])
  obtain ⟨reachX, rimX, connX⟩ := arcs_spec twoArcsCrossed_isCutAt onAxis (bigonX_invariant b)
    (bigonBase b) (fun i x => bigonX_joined b i (x := x)) (fun i x hx hc => by
      fin_cases i <;> simp [twoArcsCrossed, twoArcsVtx, twoArcsCut, lo, hi] at hx hc <;>
        rcases hsplit hc with rfl | rfl <;>
        first
          | (exfalso; linarith [hx.1, hx.2])
          | (simp [twoArcsCrossed, onAxis, arcEnds, graphPt, bowl, Complex.ext_iff]; done)
          | (simp [twoArcsCrossed, onAxis, arcEnds, graphPt, bowl, Complex.ext_iff]; norm_num))
    (fun c y hy => by
      cases c <;> simp [arcEnds] at hy <;> rcases hy with rfl | rfl <;>
        [refine ⟨3, -2, ?_, ?_, rfl, ?_⟩; refine ⟨5, 2, ?_, ?_, rfl, ?_⟩;
          refine ⟨0, -(5 / 2), ?_, ?_, rfl, ?_⟩; refine ⟨2, 5 / 2, ?_, ?_, rfl, ?_⟩] <;>
        simp [twoArcsCrossed, twoArcsVtx, twoArcsCut, lo, hi, graphPt, bowl, Complex.ext_iff] <;>
        norm_num [abs_of_pos])
  obtain ⟨reach₀, rim₀, conn₀⟩ := arcs_spec twoArcsApart_isCutAt (fun i => decide (i = 0))
    bigon₀_invariant (fun c => pt (noMarking twoArcsApart) (if c then 0 else 1) 0)
    (fun i x hx hc => by
      fin_cases i <;>
        exact joinedIn_disc twoArcsApart_isCutAt hx
          (by simp [twoArcsApart, twoArcsVtx, lo, hi]) hc (by simp <;> norm_num))
    (fun i x hx hc => by
      fin_cases i <;> simp [twoArcsApart, twoArcsVtx, lo, hi] at hx hc <;>
        rcases hsplit hc with rfl | rfl <;>
        simp [twoArcsApart, arcEnds, graphPt, bowl, hb₂, hb₂', Complex.ext_iff] <;> norm_num)
    (fun c y hy => by
      cases c <;> simp [arcEnds] at hy <;> rcases hy with rfl | rfl <;>
        [refine ⟨1, -2, ?_, ?_, rfl, ?_⟩; refine ⟨1, 2, ?_, ?_, rfl, ?_⟩;
          refine ⟨0, -(5 / 2), ?_, ?_, rfl, ?_⟩; refine ⟨0, 5 / 2, ?_, ?_, rfl, ?_⟩] <;>
        simp [twoArcsApart, twoArcsVtx, lo, hi, graphPt, bowl, hb₂, hb₂', Complex.ext_iff] <;>
        norm_num [abs_of_pos])
  have hfar : ∀ k : Fin 6, (k : ℕ) < 4 → twoArcsVtx k ∉ moveDisc := by
    intro k hk hd
    have h := (Complex.abs_re_le_norm _).trans ((mem_movePhi_closedBall _).1 hd)
    fin_cases k <;> simp at hk <;> simp [twoArcsVtx] at h <;> norm_num at h
  refine ⟨?_, ?_, ?_, ?_, reachX, reach₀, fun y hy z hz => (connX y hy z hz).trans
    (conn₀ y hy z hz).symm, ?_⟩
  · show ((bigonX b).support ∩ moveRim).ncard = 4
    rw [show (bigonX b).support ∩ moveRim = _ from rimX]
    simp only [arcEnds, ↓reduceIte, Bool.false_eq_true]
    rw [ncard_union_eq, ncard_pair, ncard_pair] <;> simp [Complex.ext_iff] <;> norm_num
  · show ((bigonX b).X ∩ moveDisc).ncard = 2
    rw [hX, inter_eq_left.2 hXd, ncard_pair]
    simp [Complex.ext_iff]
    norm_num
  · rintro _ ⟨⟨k, rfl⟩, hd⟩
    by_cases hk : (k : ℕ) < 4
    · exact absurd hd (hfar k hk)
    · refine ⟨k, ?_, rfl⟩
      show k ∈ (({4, 5} : Finset (Fin 6)) : Set (Fin 6))
      fin_cases k <;> simp at hk ⊢
  · refine eq_empty_iff_forall_notMem.2 ?_
    rintro _ ⟨⟨k, rfl⟩, hd⟩
    exact hfar (k.castLE (by norm_num)) k.isLt hd
  · exact fun p q hp hq => bigonX_joinedIn_iff b p q hp.2 hq.2

/-- RII does not reconnect: whatever the bigon becomes, the two ends of the axis stay joined. -/
theorem bigon_connects_axis (b : Bool) {D' : WithCrossings 𝓘(ℝ, ℂ) ℂ (id : Unit → Unit)}
    (m : (bigonX b).LocalMove D') (hφ : m.φ = movePhi) (hm : m.IsBigon) :
    D'.Connects moveDisc ⟨-(5 / 2), 0⟩ ⟨5 / 2, 0⟩ := by
  have hd : m.disc = moveDisc := by rw [LocalMove.disc, hφ]
  have hr : m.rim = moveRim := by rw [LocalMove.rim, hφ]
  have hrim : ∀ x : ℝ, |x| = 5 / 2 → (⟨x, 0⟩ : ℂ) ∈ moveRim := fun x hx =>
    (mem_movePhi_sphere _).2 (by
      rw [show (⟨x, 0⟩ : ℂ) = (x : ℂ) from Complex.ext rfl rfl, Complex.norm_real,
        Real.norm_eq_abs, hx])
  refine hd ▸ (hm.2.2.2.2.2.2.1 _ (hr ▸ hrim _ (by norm_num [abs_of_pos])) _
    (hr ▸ hrim _ (by norm_num [abs_of_pos]))).1 ?_
  rw [hd]
  refine ⟨bigonBase b true, ?_, ?_⟩
  · have h := bigonX_joined b 0 (x := -(5 / 2))
      (by simp [twoArcsCrossed, twoArcsVtx, lo, hi]; norm_num) (by simp [twoArcsCut]; norm_num)
    have hy : graphPt (twoArcsCrossed.height 0) (-(5 / 2)) = ⟨-(5 / 2), 0⟩ := by
      apply Complex.ext <;> simp [twoArcsCrossed, graphPt]
    exact hy ▸ reaches_pt h.symm
  · have h := bigonX_joined b 2 (x := 5 / 2)
      (by simp [twoArcsCrossed, twoArcsVtx, lo, hi]; norm_num) (by simp [twoArcsCut]; norm_num)
    have hy : graphPt (twoArcsCrossed.height 2) (5 / 2) = ⟨5 / 2, 0⟩ := by
      apply Complex.ext <;> simp [twoArcsCrossed, graphPt]
    exact hy ▸ reaches_pt h.symm

/-- The bigon is removed or made, whichever arc is on top. -/
theorem reidemeisterMove_bigon (b : Bool) :
    (bigonX b).ReidemeisterMove bigon₀ ∧ bigon₀.ReidemeisterMove (bigonX b) :=
  have h : (bigonX b).ReidemeisterMove bigon₀ :=
    ⟨_, _, Or.inl ⟨rfl, rfl⟩, bigonMove b, Or.inr (Or.inl (bigonMove_isBigon b))⟩
  ⟨h, h.symm⟩

/-- The two arcs with the axis over at the left crossing and under at the right one. -/
noncomputable def claspMarking : twoArcsCrossed.Marking where
  crossings := {4, 5}
  over p := decide (((p.1 : ℕ) < 3) ↔ twoArcsCrossed.endIdx p = 4)
  slope := (twoArcsMarking true).slope
  card_strand k hk b := by
    revert hk
    cases b <;> fin_cases k <;> decide
  hasDerivAt := (twoArcsMarking true).hasDerivAt
  same p q hpq hp hq ho := by
    refine (twoArcsMarking true).same p q hpq hp hq ?_
    show (if (q.1 : ℕ) < 3 then true else !true) = if (p.1 : ℕ) < 3 then true else !true
    simp only [decide_eq_decide, hq] at ho
    by_cases h : (p.1 : ℕ) < 3 <;> by_cases h' : (q.1 : ℕ) < 3 <;>
      simp [h, h'] at ho ⊢
  ne_slope p q hp hq ho := by
    refine (twoArcsMarking true).ne_slope p q hp hq fun h => ho ?_
    change (if (q.1 : ℕ) < 3 then true else !true) = (if (p.1 : ℕ) < 3 then true else !true) at h
    simp only [decide_eq_decide, hq]
    by_cases h₁ : (p.1 : ℕ) < 3 <;> by_cases h₂ : (q.1 : ℕ) < 3 <;> simp [h₁, h₂] at h ⊢

/-- The clasp: two arcs crossing twice, each over once. -/
noncomputable def claspX : WithCrossings 𝓘(ℝ, ℂ) ℂ (id : Unit → Unit) :=
  ofMarking claspMarking

/-- Each arc of the clasp is an invariant. -/
theorem clasp_invariant : ∀ p q : Fin 6 × Bool,
    twoArcsCrossed.endIdx p = twoArcsCrossed.endIdx q →
      (twoArcsCrossed.endIdx p ∈ claspMarking.crossings →
        claspMarking.over p = claspMarking.over q) → onAxis p.1 = onAxis q.1 := by
  show ∀ p q : Fin 6 × Bool, twoArcsCrossed.endIdx p = twoArcsCrossed.endIdx q →
    (twoArcsCrossed.endIdx p ∈ ({4, 5} : Finset (Fin 6)) →
      decide (((p.1 : ℕ) < 3) ↔ twoArcsCrossed.endIdx p = 4) =
        decide (((q.1 : ℕ) < 3) ↔ twoArcsCrossed.endIdx q = 4)) → _
  decide

/-- RII asks that one arc be over both times: a clasp is not undone by a Reidemeister move. -/
theorem not_reidemeisterMove_clasp : ¬ claspX.ReidemeisterMove bigon₀ := by
  rintro ⟨D₁, D₂, hd, m, hm⟩
  have h2 : claspX.X.ncard = 2 := by
    show (twoArcsCrossed.vtx '' (({4, 5} : Finset (Fin 6)) : Set (Fin 6))).ncard = 2
    rw [ncard_image_of_injective _ twoArcsCrossed.vtx_injective, ncard_coe_finset]
    rfl
  have h0 : bigon₀.X.ncard = 0 := by
    simp [bigon₀, ofMarking, ArcModel.Marking.points, noMarking]
  have h := m.ncard_X_add_ncard_inter_disc
  rcases hm with hm | hm | hm
  · have := LocalMove.IsRI.ncard_X m hm
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hall : claspX.X ∩ m.disc = claspX.X :=
        eq_of_subset_of_ncard_le inter_subset_left (by rw [h2, hm.2.1])
          (finite_of_ncard_ne_zero (by rw [h2]; norm_num))
      have hmem : ∀ p : Fin 6 × Bool, twoArcsCrossed.endIdx p ∈ ({4, 5} : Finset (Fin 6)) →
          claspX.endPt p ∈ claspX.X ∩ m.disc := fun p hp =>
        hall.symm.subset ((claspMarking.curve_end_mem_points p).2 hp)
      have hj := (hm.2.2.2.2.2.2.2 ((0 : Fin 6), true) ((4 : Fin 6), true)
        (hmem _ (by decide)) (hmem _ (by decide))).2 rfl
      exact absurd (strandValue_eq_of_joinedIn onAxis clasp_invariant hj)
        (show onAxis 0 ≠ onAxis 4 by decide)
    · have h1 := hm.2.1
      have : (bigon₀.X ∩ m.disc).ncard ≤ bigon₀.X.ncard :=
        ncard_le_ncard inter_subset_left (by simp [bigon₀, ofMarking, ArcModel.Marking.points, noMarking])
      omega
  · have := LocalMove.IsRIII.ncard_X m hm
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-! ### Diagrams in the plane -/

/-- In the plane a crossing is four-valent. -/
theorem plane_valence_eq_four (D : WithCrossings 𝓘(ℝ, ℂ) ℂ (id : Unit → Unit)) (x : ℂ)
    (hx : x ∈ D.X) : D.valence x = 4 :=
  D.valence_eq_four hx

/-- In the plane two ends at one crossing do not leave in one direction. -/
theorem plane_outwardTangent_ne (D : WithCrossings 𝓘(ℝ, ℂ) ℂ (id : Unit → Unit))
    (p q : Fin D.nE × Bool) (hpq : p ≠ q) (hx : D.endPt p ∈ D.X) (he : D.endPt q = D.endPt p)
    (c : ℝ) (hc : 0 < c) :
    ManifoldGraph.outwardTangent 𝓘(ℝ, ℂ) (D.edge q.1) q.2 ≠
      c • ManifoldGraph.outwardTangent 𝓘(ℝ, ℂ) (D.edge p.1) p.2 :=
  D.outwardTangent_ne_pos_smul p q hpq hx he hc

/-- In an oriented diagram in the plane no strand points to a crossing from both sides. -/
theorem plane_label_ne (D : WithCrossings 𝓘(ℝ, ℂ) ℂ (not : Bool → Bool))
    (p q : Fin D.nE × Bool) (hpq : p ≠ q) (hx : D.endPt p ∈ D.X) (he : D.endPt q = D.endPt p)
    (ho : D.over q = D.over p) : D.label (.inl p.1) p.2 ≠ D.label (.inl q.1) q.2 :=
  D.label_ne_of_sameStrand (fun l => by cases l <;> decide) p q hpq hx he ho

/-- The rim of a disc in the plane is not in its interior. -/
theorem plane_rim_notMem_ball (D D' : WithCrossings 𝓘(ℝ, ℂ) ℂ (id : Unit → Unit))
    (m : D.LocalMove D') (x : ℂ) (hx : x ∈ m.rim) : x ∉ m.φ '' ball 0 1 :=
  m.notMem_ball_of_mem_rim hx

/-- Non-example: curves that touch do not cross, whichever ends are called the upper ones. -/
theorem not_exists_touch_crossing :
    ¬ ∃ D : WithCrossings 𝓘(ℝ, ℂ) ℂ (id : Unit → Unit),
      D.toLabeledManifoldGraph = touch.toGraph ∧ D.X = {0} := by
  rintro ⟨⟨G, X, hsub, ov, hcard, hopp, htr⟩, he, hX⟩
  simp only at he hX
  subst he
  subst hX
  let D : WithCrossings 𝓘(ℝ, ℂ) ℂ (id : Unit → Unit) :=
    ⟨touch.toGraph, {0}, hsub, ov, hcard, hopp, htr⟩
  have h0 : D.endPt ((0 : Fin 4), true) = 0 := touch.curve_end ((0 : Fin 4), true)
  have h2 : D.endPt ((2 : Fin 4), true) = 0 := touch.curve_end ((2 : Fin 4), true)
  refine D.outwardTangent_ne_pos_smul ((2 : Fin 4), true) ((0 : Fin 4), true)
    (show ((2 : Fin 4), true) ≠ ((0 : Fin 4), true) by decide) (h2 ▸ rfl) (h0.trans h2.symm)
    (c := 3) (by norm_num) ?_
  show KinkModel.outTangent (touch.curve 0) true = (3 : ℝ) • KinkModel.outTangent (touch.curve 2) true
  rw [touch_tangents.1, touch_tangents.2, smul_smul]
  norm_num

end LabeledManifoldGraph.WithCrossings.MoveExamples

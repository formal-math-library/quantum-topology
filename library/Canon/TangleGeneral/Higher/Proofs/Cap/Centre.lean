import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.TangleGeneral.Higher.Proofs.Cap.Horizontal

/-!
# One horizontal point in each member gives a centred step

The horizontal points of a family of tangles form a closed set of points between the innermost
ends of the intervals, so over a compact set of parameters they form a compact set.  When each
member has at most one of them and they persist along the parameter, a family with one has one in
every member, continuously: so such a class is a centred step over the families without any.

## Main results

* `TangleGeneral.Higher.isClosed_horizontal`: horizontality is closed on a family.
* `TangleGeneral.Higher.isCompact_horizontal_points`: horizontal points over compact parameters.
* `TangleGeneral.Higher.exists_centre_of_atMostOne`: the centre.
* `TangleGeneral.Higher.isCentredStep_of_atMostOne`: the centred step.
-/

open CategoryTheory Simplicial Opposite Set Filter Metric HigherBord HigherTangle
open TangleGeneral.Local (Sub)
open TangleGeneral.Labels (Labelled LabelledSimplex)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {r n d l : ℕ} {K : Fin d → ℕ}

/-- **Horizontality for a coordinate is closed on a family.** -/
theorem isClosed_horizontal (σ : PBordSimplex r n d K l) (i : Fin d) :
    IsClosed {x : σ.M | ∀ v ∈ verticalSpace σ.M x.1, v.2 i = 0} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun ⟨x, hx⟩ hne ↦ ?_)
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (verticalSpace σ.M x).subtype
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hq : Function.Bijective
      (((LinearMap.toContinuousLinearMap p)).toLinearMap.domRestrict (verticalSpace σ.M x)) := by
    rw [show (LinearMap.toContinuousLinearMap p).toLinearMap.domRestrict (verticalSpace σ.M x) =
      LinearMap.id from LinearMap.ext fun v ↦ LinearMap.congr_fun hp v]
    exact Function.bijective_id
  obtain ⟨δ, ε, g, h⟩ := exists_isSheetChart σ hx (LinearMap.toContinuousLinearMap p) hq
  set q := LinearMap.toContinuousLinearMap p
  have hG : Module.finrank ℝ (verticalSpace σ.M x) = n := σ.finrank_verticalSpace hx
  let π : σ.M → verticalSpace σ.M x × (Fin (l + 1) → ℝ) :=
    fun y ↦ (q (y.1.1, y.1.2.1), y.1.2.2.1)
  have hπ : Continuous π :=
    (q.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp
          (continuous_snd.comp continuous_subtype_val)))
  have hon : ∀ᶠ y : σ.M in 𝓝 ⟨x, hx⟩, π y ∈ ball (q (x.1, x.2.1), x.2.2.1) ε ∧
      ((∀ v ∈ verticalSpace σ.M y.1, v.2 i = 0) ↔ chartSlope g i (π y) = 0) := by
    have hd : Continuous fun y : σ.M ↦ dist (y.1.1, y.1.2.1) (x.1, x.2.1) :=
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).dist continuous_const
    filter_upwards [hπ.continuousAt.preimage_mem_nhds (ball_mem_nhds _ h.pos),
      hd.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (show dist (x.1, x.2.1) (x.1, x.2.1) < δ by
          simpa using h.pos.trans_le h.le))] with y hy hy'
    refine ⟨hy, ?_⟩
    have he := (h.mem_iff y.1 hy hy').1 y.2
    rw [← h.horizontal_iff hG hy i, ← he]
  have h0 : chartSlope g i (π ⟨x, hx⟩) ≠ 0 := fun e ↦ hne ((hon.self_of_nhds.2).2 e)
  have hcont : ContinuousAt (fun y ↦ chartSlope g i (π y)) ⟨x, hx⟩ :=
    ContinuousAt.comp (f := π) (x := (⟨x, hx⟩ : σ.M)) (g := chartSlope g i)
      ((h.contDiffOn_chartSlope i).continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self h.pos))) hπ.continuousAt
  filter_upwards [hon, hcont.eventually (isOpen_ne.mem_nhds h0)] with y hy hy'
  exact fun hh ↦ hy' (hy.2.1 hh)

variable {k : ℕ} {L : Type} [TopologicalSpace L]
  {a : C(L, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))}
  {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {m : SimplexCategoryᵒᵖ}

/-- A marked point lies between the innermost ends of the intervals. -/
theorem horizontalMarking_isPoint_mem (z : ((Labelled (r := 0) a).obj J).obj m)
    {y : Fin (k + (n + 1)) → ℝ} {s : ExtSimplex m.unop.len}
    (h : (horizontalMarking a).IsPoint z y s) (i : Fin (k + (n + 1))) :
    ((horizontalMarking a).intervals z i).b 0 s ≤ y i ∧
      y i ≤ ((horizontalMarking a).intervals z i).a (Fin.last _) s := by
  have hb := (horizontalMarking a).mem_box h i
  exact ⟨le_of_not_ge fun e ↦ (horizontalMarking a).isBetween h i 0 ⟨hb.1.le, e⟩,
    le_of_not_ge fun e ↦ (horizontalMarking a).isBetween h i (Fin.last _) ⟨e, hb.2.le⟩⟩

/-- **The horizontal points over a compact set of parameters form a compact set.** -/
theorem isCompact_horizontal_points (z : ((Labelled (r := 0) a).obj J).obj m)
    {B : Set (ExtSimplex m.unop.len)} (hB : IsCompact B) :
    IsCompact {x : (LabelledSimplex.toPBordSimplex z).M | x.1.2.2 ∈ B ∧
      ∀ v ∈ verticalSpace (LabelledSimplex.toPBordSimplex z).M x.1,
        v.2 (Fin.last (k + n)) = 0} := by
  let σ : PBordSimplex 0 (n + 1) (k + (n + 1)) _ m.unop.len := LabelledSimplex.toPBordSimplex z
  let C : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex m.unop.len) :=
    {p | p.2 ∈ B ∧ ∀ i, (σ.I i).b 0 p.2 ≤ p.1 i ∧ p.1 i ≤ (σ.I i).a (Fin.last _) p.2}
  have hCbox : C ⊆ boxFamily σ.I := fun p hp i ↦
    ⟨((σ.I i).lt 0 p.2).trans_le (hp.2 i).1, (hp.2 i).2.trans_lt ((σ.I i).lt _ p.2)⟩
  have hbd : ∀ i, ∃ r : ℝ, ∀ t ∈ B, |(σ.I i).b 0 t| ≤ r ∧ |(σ.I i).a (Fin.last _) t| ≤ r :=
    fun i ↦ by
      obtain ⟨r, hr⟩ := hB.exists_bound_of_continuousOn
        ((IntSimplex.continuous_b (σ.I i) 0).continuousOn)
      obtain ⟨r', hr'⟩ := hB.exists_bound_of_continuousOn
        ((IntSimplex.continuous_a (σ.I i) (Fin.last _)).continuousOn)
      exact ⟨max r r', fun t ht ↦
        ⟨(hr t ht).trans (le_max_left _ _), (hr' t ht).trans (le_max_right _ _)⟩⟩
  choose r hr using hbd
  have hC : IsCompact C := by
    refine ((isCompact_univ_pi fun i ↦ isCompact_Icc (a := -r i) (b := r i)).prod hB
      ).of_isClosed_subset ?_ fun p hp ↦ ⟨fun i _ ↦ ?_, hp.1⟩
    · refine (hB.isClosed.preimage continuous_snd).inter ?_
      show IsClosed {p : (Fin (k + (n + 1)) → ℝ) × ExtSimplex m.unop.len |
        ∀ i, (σ.I i).b 0 p.2 ≤ p.1 i ∧ p.1 i ≤ (σ.I i).a (Fin.last _) p.2}
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun i ↦ ?_
      exact (isClosed_le ((IntSimplex.continuous_b _ _).comp continuous_snd)
        ((continuous_apply i).comp continuous_fst)).inter
          (isClosed_le ((continuous_apply i).comp continuous_fst)
            ((IntSimplex.continuous_a _ _).comp continuous_snd))
    · exact ⟨(abs_le.1 (hr i p.2 hp.1).1).1.trans (hp.2 i).1,
        (hp.2 i).2.trans (abs_le.1 (hr i p.2 hp.1).2).2⟩
  have hset : {x : σ.M | x.1.2.2 ∈ B ∧ ∀ v ∈ verticalSpace σ.M x.1, v.2 (Fin.last (k + n)) = 0} =
      {x : σ.M | x.1.2 ∈ C} ∩
        {x : σ.M | ∀ v ∈ verticalSpace σ.M x.1, v.2 (Fin.last (k + n)) = 0} := by
    ext ⟨⟨x₀, y, t⟩, hx⟩
    obtain rfl : x₀ = 0 := Subsingleton.elim _ _
    exact ⟨fun h ↦ ⟨⟨h.1, horizontalMarking_isPoint_mem z ⟨hx, h.2⟩⟩, h.2⟩,
      fun h ↦ ⟨h.1.1, h.2⟩⟩
  show IsCompact {x : σ.M | x.1.2.2 ∈ B ∧ ∀ v ∈ verticalSpace σ.M x.1, v.2 (Fin.last (k + n)) = 0}
  rw [hset]
  have hK : IsCompact {x : σ.M | x.1.2 ∈ C} := by
    rw [Subtype.isCompact_iff]
    convert σ.proper C hCbox hC using 1
    exact Set.ext fun x ↦
      ⟨fun ⟨w, hw, e⟩ ↦ e ▸ ⟨w.2, hw⟩, fun hx ↦ ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
  exact hK.inter_right (isClosed_horizontal σ _)

/-- **The centre**: when each member has at most one horizontal point and these persist along the
parameter, a family with one has one in each member, continuously. -/
theorem exists_centre_of_atMostOne (z : ((Labelled (r := 0) a).obj J).obj m)
    (hone : ∀ y y' s, (horizontalMarking a).IsPoint z y s →
      (horizontalMarking a).IsPoint z y' s → y = y')
    (hpersist : ∀ y s, (horizontalMarking a).IsPoint z y s →
      ∃ p : ExtSimplex m.unop.len → Fin (k + (n + 1)) → ℝ, ContinuousAt p s ∧ p s = y ∧
        ∀ᶠ t in 𝓝 s, (horizontalMarking a).IsPoint z (p t) t)
    {y₀ : Fin (k + (n + 1)) → ℝ} {s₀ : ExtSimplex m.unop.len}
    (h₀ : (horizontalMarking a).IsPoint z y₀ s₀) :
    ∃ c : ExtSimplex m.unop.len → Fin (k + (n + 1)) → ℝ, Continuous c ∧
      ∀ y s, (horizontalMarking a).IsPoint z y s ↔ y = c s := by
  let σ : PBordSimplex 0 (n + 1) (k + (n + 1)) _ m.unop.len := LabelledSimplex.toPBordSimplex z
  let E : Set (ExtSimplex m.unop.len) := {s | ∃ y, (horizontalMarking a).IsPoint z y s}
  have hopen : IsOpen E := isOpen_iff_mem_nhds.2 fun s ⟨y, hy⟩ ↦ by
    obtain ⟨p, -, -, hp⟩ := hpersist y s hy
    exact hp.mono fun t ht ↦ ⟨p t, ht⟩
  have hclosed : IsClosed E := by
    refine isClosed_of_closure_subset fun s hs ↦ ?_
    let B : Set (ExtSimplex m.unop.len) := Subtype.val ⁻¹' closedBall s.1 1
    have hB : IsCompact B :=
      (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i)
        continuous_const).isClosedEmbedding_subtypeVal.isCompact_preimage
          (isCompact_closedBall _ _)
    have him : IsClosed ((fun x : σ.M ↦ x.1.2.2) '' {x : σ.M | x.1.2.2 ∈ B ∧
        ∀ v ∈ verticalSpace σ.M x.1, v.2 (Fin.last (k + n)) = 0}) :=
      ((isCompact_horizontal_points z hB).image
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))).isClosed
    have hsub : E ∩ B ⊆ (fun x : σ.M ↦ x.1.2.2) '' {x : σ.M | x.1.2.2 ∈ B ∧
        ∀ v ∈ verticalSpace σ.M x.1, v.2 (Fin.last (k + n)) = 0} :=
      fun t ⟨⟨y, hy⟩, htB⟩ ↦ ⟨⟨((0 : Fin 0 → ℝ), y, t), hy.1⟩, ⟨htB, hy.2⟩, rfl⟩
    obtain ⟨⟨⟨x₀, y, t⟩, hx⟩, ⟨-, hh⟩, rfl⟩ := him.closure_subset (closure_mono hsub
      (mem_closure_iff_nhds.2 fun U hU ↦ by
        obtain ⟨t, ⟨htU, htB⟩, htE⟩ := mem_closure_iff_nhds.1 hs (U ∩ B) (inter_mem hU
          (continuous_subtype_val.continuousAt.preimage_mem_nhds
            (closedBall_mem_nhds _ one_pos)))
        exact ⟨t, htU, htE, htB⟩))
    obtain rfl : x₀ = 0 := Subsingleton.elim _ _
    exact ⟨y, hx, hh⟩
  have := ExtSimplex.preconnectedSpace m.unop.len
  have hE : ∀ s, ∃ y, (horizontalMarking a).IsPoint z y s :=
    eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨s₀, y₀, h₀⟩)
  choose c hc using hE
  refine ⟨c, continuous_iff_continuousAt.2 fun s ↦ ?_,
    fun y s ↦ ⟨fun hy ↦ hone _ _ _ hy (hc s), fun e ↦ e ▸ hc s⟩⟩
  obtain ⟨p, hp, -, hev⟩ := hpersist _ s (hc s)
  exact hp.congr (hev.mono fun t ht ↦ hone _ _ _ ht (hc t))

/-- **A class with at most one horizontal point in each member is a centred step**, when these
points persist along the parameter. -/
theorem isCentredStep_of_atMostOne {W : Sub (Labelled (r := 0) a)}
    (hle : (horizontalMarking a).unmarked ≤ W)
    (hone : ∀ {J m} (z : ((Labelled (r := 0) a).obj J).obj m), W.Mem z → ∀ y y' s,
      (horizontalMarking a).IsPoint z y s → (horizontalMarking a).IsPoint z y' s → y = y')
    (hpersist : ∀ {J m} (z : ((Labelled (r := 0) a).obj J).obj m), W.Mem z → ∀ y s,
      (horizontalMarking a).IsPoint z y s →
      ∃ p : ExtSimplex m.unop.len → Fin (k + (n + 1)) → ℝ, ContinuousAt p s ∧ p s = y ∧
        ∀ᶠ t in 𝓝 s, (horizontalMarking a).IsPoint z (p t) t) :
    IsCentredStep (horizontalMarking a) W where
  le := hle
  exists_centre z _ _ hz hp := exists_centre_of_atMostOne z (hone z hz) (hpersist z hz) hp

end TangleGeneral.Higher

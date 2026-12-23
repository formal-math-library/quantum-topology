import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossAgain
import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossRoom
import Canon.TangleGeneral.Higher.Proofs.Birth.ScaleMargins

/-!
# The setting of the numbers of a new leg

The numbers of a new leg are chosen for the families reached by a first map, which are about star
folds and have charts of their members.  They read the squeezed span of the axis, the length of
the last time and the closed boxes a twelfth of the end intervals inside, which contain the axis
over the span and meet each family compactly.

## Main definitions

* `TangleGeneral.Higher.legCore I`: the closed boxes.
* `TangleGeneral.Higher.spanStart`, `TangleGeneral.Higher.spanEnd`: the squeezed span.
* `TangleGeneral.Higher.legSetting`: the families with their spans and boxes.

## Main results

* `TangleGeneral.Higher.exists_nhds_isCompact_legCore`: the boxes meet the families compactly.
* `TangleGeneral.Higher.span_subset_foldSet`: the span lies in the fold.
* `TangleGeneral.Higher.foldPoint_mem_legCore`: the axis over the span is in the boxes.
-/

open CategoryTheory Opposite Set Filter HigherBord HigherTangle
open CobordismLow.Sites (lowerLevel upperLevel isLevel_lowerLevel isLevel_upperLevel)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous (Plane markProj)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}

/-- The closed boxes a twelfth of the end intervals inside the boxes. -/
def legCore (I : ∀ i, IntSimplex (K i) l) :
    Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l) :=
  {q | ∀ i, q.1 i ∈ Icc ((I i).a 0 q.2 + 1 / 12 * ((I i).b 0 q.2 - (I i).a 0 q.2))
    ((I i).b (Fin.last _) q.2 -
      1 / 12 * ((I i).b (Fin.last _) q.2 - (I i).a (Fin.last _) q.2))}

/-- They lie in the open boxes. -/
theorem legCore_subset (I : ∀ i, IntSimplex (K i) l) : legCore I ⊆ boxFamily I :=
  fun q hq i ↦ ⟨by linarith [(hq i).1, (I i).lt 0 q.2],
    by linarith [(hq i).2, (I i).lt (Fin.last _) q.2]⟩

variable (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)

/-- **They meet the family compactly near each parameter.** -/
theorem exists_nhds_isCompact_legCore (s : ExtSimplex l) :
    ∃ O ∈ 𝓝 s, IsCompact (σ.M ∩ Prod.snd ⁻¹' (legCore σ.I ∩ univ ×ˢ O)) := by
  have : LocallyCompactSpace (ExtSimplex l) :=
    (ExtSimplex.chart l).isClosedEmbedding.locallyCompactSpace
  obtain ⟨O, hO, hs⟩ := exists_compact_mem_nhds s
  refine ⟨O, hs, σ.proper _ (inter_subset_left.trans (legCore_subset σ.I)) ?_⟩
  let lo : ExtSimplex l → Fin (k + (n + 1)) → ℝ := fun t i ↦
    (σ.I i).a 0 t + 1 / 12 * ((σ.I i).b 0 t - (σ.I i).a 0 t)
  let hi : ExtSimplex l → Fin (k + (n + 1)) → ℝ := fun t i ↦ (σ.I i).b (Fin.last _) t -
    1 / 12 * ((σ.I i).b (Fin.last _) t - (σ.I i).a (Fin.last _) t)
  have hlo : Continuous lo := continuous_pi fun i ↦ ((σ.I i).continuous_a 0).add
    (continuous_const.mul (((σ.I i).continuous_b 0).sub ((σ.I i).continuous_a 0)))
  have hhi : Continuous hi := continuous_pi fun i ↦ ((σ.I i).continuous_b _).sub
    (continuous_const.mul (((σ.I i).continuous_b _).sub ((σ.I i).continuous_a _)))
  obtain ⟨R, hR⟩ := (hO.image hlo).isBounded.exists_norm_le
  obtain ⟨R', hR'⟩ := (hO.image hhi).isBounded.exists_norm_le
  refine IsCompact.of_isClosed_subset
    ((isCompact_closedBall (0 : Fin (k + (n + 1)) → ℝ) (max R R')).prod hO) ?_ fun q ⟨hq, _, hqO⟩ ↦
      ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans
        ((hR _ ⟨_, hqO, rfl⟩).trans (le_max_left R R')))).2 fun i ↦ ?_), hqO⟩
  · have e : legCore σ.I = {q | lo q.2 ≤ q.1} ∩ {q | q.1 ≤ hi q.2} :=
      Set.ext fun q ↦ forall_and
    rw [e]
    exact ((isClosed_le (hlo.comp continuous_snd) continuous_fst).inter
      (isClosed_le continuous_fst (hhi.comp continuous_snd))).inter (isClosed_univ.prod hO.isClosed)
  · have h₀ := (norm_le_pi_norm (lo q.2) i).trans (hR _ ⟨_, hqO, rfl⟩)
    have h₁ := (norm_le_pi_norm (hi q.2) i).trans (hR' _ ⟨_, hqO, rfl⟩)
    rw [Real.norm_eq_abs, abs_le] at h₀ h₁ ⊢
    simp only [lo, hi] at h₀ h₁
    exact ⟨by linarith [(hq i).1, le_max_left R R', h₀.1],
      by linarith [(hq i).2, le_max_right R R', h₁.2]⟩

variable {σ}

/-- **The axis over the squeezed span is in them.** -/
theorem foldPoint_mem_legCore (hn : 1 ≤ n) (hc : HasMemberCharts σ p) (C : FoldStar σ)
    {s : ExtSimplex l} {X : ℝ}
    (hX : X ∈ Icc ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).a 0 s)
      ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).b (Fin.last _) s))
    {y : Fin (k + (n + 1)) → ℝ} (hy : y ∈ foldPoints σ (X, s)) : (y, s) ∈ legCore σ.I := by
  intro i
  obtain ⟨hb₀, hb₁⟩ := σ.subset_box _ hy.1 i
  dsimp only at hb₀ hb₁ ⊢
  rcases eq_or_ne i (Fin.last (k + n)) with rfl | hi
  · -- the value is between the levels at the ends of the span
    obtain ⟨hXC, -⟩ := foldSet_of_mem_squeezed C.toProfile C.isSmooth hn hX
    obtain ⟨⟨a, z, t⟩, hz, rfl, rfl, hf⟩ := C.onFold _ X hXC
    dsimp only at hX hy hXC ⊢
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl := hc.foldPoints_eq hn hy ⟨hz, hf, rfl⟩
    rw [show y (Fin.last (k + n)) = _ from (C.isFold _ hz hf).2]
    change _ ∈ Icc ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (lastTwoDir k n 0)).a 0 t)
      ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (lastTwoDir k n 0)).b
        (Fin.last _) t) at hX
    rw [(foldIntervals_one C.toProfile C.isSmooth hn 0 0 t).1,
      (foldIntervals_one C.toProfile C.isSmooth hn 0 (Fin.last _) t).2,
      show C.toProfile.squeezedGrid.lo 0 0 t = C.toProfile.spanStart t from
        if_pos (C.toProfile.first_zero_last t).1,
      show C.toProfile.squeezedGrid.hi 0 (Fin.last _) t = C.toProfile.spanEnd t from
        if_neg (C.toProfile.first_zero_last t).2] at hX
    have h₀ : ¬ C.toProfile.profile (y (axisDir k n), t) <
        lowerLevel (lastTwoIntervals σ.I) (1 / 12) t := fun h ↦ by
      have := (C.toProfile.star.lt_levelPoint_iff C.toProfile.smooth
        (isLevel_lowerLevel (by norm_num) (by norm_num)) hXC).1 h
      exact this.not_ge ((C.toProfile.lowerPoint_lt (θ := 1 / 12) (θ' := 1 / 6)
        (h₀ := by norm_num) (h₁ := by norm_num) (h₀' := by norm_num) (h₁' := by norm_num)
        (by norm_num) t).le.trans hX.1)
    have h₁ : C.toProfile.profile (y (axisDir k n), t) <
        upperLevel (lastTwoIntervals σ.I) (1 / 12) t :=
      (C.toProfile.star.lt_levelPoint_iff C.toProfile.smooth
        (isLevel_upperLevel (by norm_num) (by norm_num)) hXC).2
        (hX.2.trans_lt (C.toProfile.upperPoint_lt (θ := 1 / 12) (θ' := 1 / 6)
          (h₀ := by norm_num) (h₁ := by norm_num) (h₀' := by norm_num) (h₁' := by norm_num)
          (by norm_num) t))
    exact ⟨not_lt.1 h₀, h₁.le⟩
  · -- it misses the intervals
    have h₀ := hy.2.1.notMem_interval hn hy.1 hi 0
    have h₁ := hy.2.1.notMem_interval hn hy.1 hi (Fin.last _)
    dsimp only at h₀ h₁
    have := (σ.I i).lt 0 s
    have := (σ.I i).lt (Fin.last _) s
    constructor
    · have : (σ.I i).b 0 s < y i := not_le.1 fun h ↦ h₀ ⟨hb₀.le, h⟩
      linarith
    · have : y i < (σ.I i).a (Fin.last _) s := not_le.1 fun h ↦ h₁ ⟨h, hb₁.le⟩
      linarith

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d)
  (hfold : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    Nonempty (FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))))
  (hn : 0 < n)
  (hcharts : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    HasMemberCharts (LabelledSimplex.toPBordSimplex (r.app L z)) p)

/-- The family which the map takes a simplex to. -/
abbrev reachedFamily {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))
      (fun i ↦ (d.unop i).len) L.unop.len :=
  r.app L z

/-- Its squeezed intervals. -/
abbrev reachedEnd {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    ∀ i, IntSimplex (d.unop i).len L.unop.len :=
  squeezedEnd (reachedFamily r z) (hfold z).some

/-- The start of the squeezed span. -/
def spanStart : NaturalFunction (Z : SSet) where
  value _ z := ⟨fun s ↦ (reachedEnd r hfold z (axisDir k n)).a 0 s,
    (reachedEnd r hfold z (axisDir k n)).continuous_a 0⟩
  value_map _ _ f z s := by
    simp only [ContinuousMap.coe_mk, reachedEnd, reachedFamily, squeezedEnd_map r hn hfold f z]
    rfl

/-- The end of the squeezed span. -/
def spanEnd : NaturalFunction (Z : SSet) where
  value _ z := ⟨fun s ↦ (reachedEnd r hfold z (axisDir k n)).b (Fin.last _) s,
    (reachedEnd r hfold z (axisDir k n)).continuous_b _⟩
  value_map _ _ f z s := by
    simp only [ContinuousMap.coe_mk, reachedEnd, reachedFamily, squeezedEnd_map r hn hfold f z]
    rfl

/-- The span is one. -/
theorem spanStart_le_spanEnd {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) :
    (spanStart r hfold hn).value z s ≤ (spanEnd r hfold hn).value z s :=
  ((reachedEnd r hfold z _).lt 0 s).le.trans
    ((reachedEnd r hfold z _).b_mono 0 _ (Fin.zero_le _) s)

/-- **The span lies in the fold.** -/
theorem span_subset_foldSet {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) :
    Icc ((spanStart r hfold hn).value z s) ((spanEnd r hfold hn).value z s) ⊆
      foldSet (reachedFamily r z).toPBordSimplex s := fun Y hY ↦ by
  obtain ⟨⟨x₀, y, t⟩, hy, ht, hyY, hf⟩ := (hfold z).some.onFold s Y
    (foldSet_of_mem_squeezed (hfold z).some.toProfile (hfold z).some.isSmooth hn hY).1
  obtain rfl := Subsingleton.elim x₀ 0
  obtain rfl : t = s := ht
  exact ⟨y, hy, hf, hyY⟩

/-- **The setting of the numbers of a leg after the first map.** -/
def legSetting : SteepSetting p (Z : SSet) fun i ↦ (d.unop i).len where
  family _ z := (reachedFamily r z).toPBordSimplex
  family_map _ _ f z := congrArg (fun σ ↦ σ.M) (ConcreteCategory.congr_hom (r.naturality f) z)
  hasMemberCharts _ z := hcharts z
  core _ z := legCore (reachedFamily r z).I
  core_map _ _ f z := by
    simp only [reachedFamily, show r.app _ ((Z : SSet).map f z) = _ from
      ConcreteCategory.congr_hom (r.naturality f) z]
    rfl
  isCompact_core _ z s := exists_nhds_isCompact_legCore _ s
  lo := spanStart r hfold hn
  hi := spanEnd r hfold hn
  width :=
    { value := fun _ z ↦ ⟨fun s ↦ ((reachedFamily r z).I (Fin.last (k + n))).b (Fin.last _) s -
          ((reachedFamily r z).I (Fin.last (k + n))).a 0 s,
        (((reachedFamily r z).I _).continuous_b _).sub (((reachedFamily r z).I _).continuous_a 0)⟩
      value_map := fun _ _ f z _ ↦ by
        simp only [reachedFamily, show r.app _ ((Z : SSet).map f z) = _ from
          ConcreteCategory.congr_hom (r.naturality f) z]
        rfl }
  width_nonneg _ z s := sub_nonneg.2
    (((((reachedFamily r z).I _).lt 0 s).le).trans
      (((reachedFamily r z).I _).b_mono 0 _ (Fin.zero_le _) s))

end TangleGeneral.Higher

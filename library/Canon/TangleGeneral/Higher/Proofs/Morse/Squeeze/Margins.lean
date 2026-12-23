import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.Centres
import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.Cut
import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.FromPatch
import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.NewFamily
import Canon.TangleGeneral.Smoothing.Proofs.SmoothMargins

/-!
# Smooth rates for the squeeze of the families of a slot

For simplices over the new families of a slot of the step of Morse points and, naturally in
them, open sets around the centres, the shares of the intervals with patches, then the rates of
the rows which keep the low points inside, then those of the last time which also make the fold
narrow, are open, convex and never empty.  So they can be chosen smoothly and naturally, up to
weak equivalence, and give rates at which the fold is narrow and the low points are inside the
open set.

## Main definitions

* `TangleGeneral.Higher.SqueezeTarget`: open sets around the centres of the families of a slot.
* `TangleGeneral.Higher.trimMargins`, `rowMargins`, `squeezeMargins`: the three choices.
* `TangleGeneral.Higher.targetRates`: the rates of a family with the three choices.

## Main results

* `TangleGeneral.Higher.isLowInside_targetRates`: they keep the low points inside.
* `TangleGeneral.Higher.targetRates_map`: they are natural.
-/

open CategoryTheory Opposite Set Filter HigherBord HigherTangle
open CobordismGeneral.Generation (rowCount kernelSign)
open TangleGeneral.Generation (OffBoundary newPart slotPart)
open TangleGeneral.Continuous
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {G G₀ : MarkCondition k (n + 1) V} (h₀ : IsGoodOffHorizontal π G₀)
  (hle : ∀ {U e v}, G₀.Good U e v → G.Good U e v) (j : ℕ)
  {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  (t : OffBoundary (HigherCat.cellIndex (k + (n + 1)) (k + (n + 1))) J)

/-- The families of a slot of the step of Morse points. -/
abbrev morseSlot : SSet.{0} :=
  slotPart (isCentredStep_morseChartSub (π := π) h₀ hle j).mem_of_simplicial
    (isCentredStep_morseChartSub (π := π) h₀ hle j).slotMap t

variable {h₀ hle j t} {Y : SSet.{0}} (q : Y ⟶ morseSlot h₀ hle j t)

/-- The family of a pulled back simplex is the pulled back family. -/
theorem app_map_val {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (y : Y.obj L) :
    (q.app L' (Y.map f y)).1 = ((morseSlot h₀ hle j t).map f (q.app L y)).1 :=
  congrArg Subtype.val (NatTrans.naturality_apply q f y)

/-- **Open sets around the centres of the families** of simplices over a slot, natural in these:
the squeeze is to end inside them. -/
structure SqueezeTarget where
  /-- The open sets of points and parameters. -/
  near : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, Y.obj L →
    Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex L.unop.len)
  /-- They are open. -/
  isOpen_near : ∀ ⦃L⦄ (y : Y.obj L), IsOpen (near y)
  /-- They pull back. -/
  near_map : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (y : Y.obj L),
    near (Y.map f y) = (fun p ↦ (p.1, ExtSimplex.map f.unop.toOrderHom p.2)) ⁻¹' near y
  /-- They hold the centres. -/
  centre_mem : ∀ ⦃L⦄ (y : Y.obj L) s, (morseCentre h₀ hle j (q.app L y).1 s, s) ∈ near y

/-- **The shares of the intervals with patches.** -/
def trimMargins : SmoothMargins Y ℝ where
  Allows L y s e := e ∈ Ioo (0 : ℝ) (1 / 2) ∧
    HasPatchAtShare (k := k) (n := n) (morseStepFamily h₀ hle j (q.app L y).1).toPBordSimplex j s e
  map_iff _ _ f y s e := and_congr_right fun _ ↦ by
    rw [app_map_val q f y]
    exact hasPatchAtShare_spatial f.unop.toOrderHom s e
  isOpen L y := isOpen_setOf_patch_trim_Ioo (morseStepFamily h₀ hle j (q.app L y).1).toPBordSimplex
      j
  convex _ _ s := (ordConnected_setOf_patch_trim s).convex
  exists_allows L y s := exists_pos_hasMorsePatchOn_trim (k := k) (n := n)
    (morseStepFamily h₀ hle j (q.app L y).1).toPBordSimplex
    (hasMorseCharts_morseFamily h₀ hle j (q.app L y).1 s)

/-- The share of the intervals of a family with one. -/
abbrev trimShare {L : SimplexCategoryᵒᵖ} (w : (trimMargins q).marked.obj L) :
    ExtSimplex L.unop.len → ℝ :=
  w.1.2

variable {q} (T : SqueezeTarget q) (hj : j ≤ n + 1)

/-- At the rates `α` of the rows and `β` of the last time the low points of a family in its
trimmed box lie in its open set. -/
def IsInTarget {L : SimplexCategoryᵒᵖ} (w : (trimMargins q).marked.obj L)
    (s : ExtSimplex L.unop.len) (α β : ℝ) : Prop :=
  IsLowInside (d := k + n) (morseStepFamily h₀ hle j (q.app _ w.1.1).1).toPBordSimplex
      (rowCount n j)
    (kernelSign n j) (morseCentre h₀ hle j (q.app _ w.1.1).1)
    (trimLower (morseStepFamily h₀ hle j (q.app _ w.1.1).1).I (trimShare q w))
    (trimUpper (morseStepFamily h₀ hle j (q.app _ w.1.1).1).I (trimShare q w)) (T.near w.1.1) s α β

variable (q) in
/-- At those rates the fold of a family is narrow. -/
def IsNarrow {L : SimplexCategoryᵒᵖ} (w : (trimMargins q).marked.obj L)
    (s : ExtSimplex L.unop.len) (α β : ℝ) : Prop :=
  IsNarrowFold (d := k + n) (morseStepFamily h₀ hle j (q.app _ w.1.1).1).toPBordSimplex
      (rowCount n j)
    (kernelSign n j) (morseCentre h₀ hle j (q.app _ w.1.1).1)
    (trimLower (morseStepFamily h₀ hle j (q.app _ w.1.1).1).I (trimShare q w))
    (trimUpper (morseStepFamily h₀ hle j (q.app _ w.1.1).1).I (trimShare q w))
    (rowGap (morseStepFamily h₀ hle j (q.app _ w.1.1).1).I
        (morseCentre h₀ hle j (q.app _ w.1.1).1)) s α β

/-- Low points inside pull back. -/
theorem isInTarget_map_iff {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (w : (trimMargins q).marked.obj L) (s : ExtSimplex L'.unop.len) (α β : ℝ) :
    IsInTarget T ((trimMargins q).marked.map f w) s α β ↔
      IsInTarget T w (ExtSimplex.map f.unop.toOrderHom s) α β := by
  refine Iff.trans (iff_of_eq ?_) (isLowInside_spatial_iff f.unop.toOrderHom s α β)
  show IsLowInside (d := k + n)
      (morseStepFamily h₀ hle j (q.app _ (Y.map f w.1.1)).1).toPBordSimplex
    (rowCount n j) (kernelSign n j) (morseCentre h₀ hle j (q.app _ (Y.map f w.1.1)).1)
    (trimLower (morseStepFamily h₀ hle j (q.app _ (Y.map f w.1.1)).1).I
      (trimShare q w ∘ ExtSimplex.map f.unop.toOrderHom))
    (trimUpper (morseStepFamily h₀ hle j (q.app _ (Y.map f w.1.1)).1).I
      (trimShare q w ∘ ExtSimplex.map f.unop.toOrderHom)) (T.near (Y.map f w.1.1)) s α β = _
  rw [app_map_val q f w.1.1]
  exact congrArg₂ (fun c U ↦ IsLowInside (d := k + n)
      ((morseStepFamily h₀ hle j (q.app _ w.1.1).1).toPBordSimplex.spatial f.unop.toOrderHom)
          (rowCount n j)
      (kernelSign n j) c
      (trimLower (morseStepFamily h₀ hle j (q.app _ w.1.1).1).I (trimShare q w) ∘
        ExtSimplex.map f.unop.toOrderHom)
      (trimUpper (morseStepFamily h₀ hle j (q.app _ w.1.1).1).I (trimShare q w) ∘
        ExtSimplex.map f.unop.toOrderHom) U s α β)
    (morseCentre_map h₀ hle j (q.app _ w.1.1).1 f) (T.near_map f w.1.1)

/-- Narrow folds pull back. -/
theorem isNarrow_map_iff {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (w : (trimMargins q).marked.obj L) (s : ExtSimplex L'.unop.len) (α β : ℝ) :
    IsNarrow q ((trimMargins q).marked.map f w) s α β ↔
      IsNarrow q w (ExtSimplex.map f.unop.toOrderHom s) α β := by
  refine Iff.trans (iff_of_eq ?_) (isNarrowFold_spatial_iff f.unop.toOrderHom s α β)
  show IsNarrowFold (d := k + n)
      (morseStepFamily h₀ hle j (q.app _ (Y.map f w.1.1)).1).toPBordSimplex
    (rowCount n j) (kernelSign n j) (morseCentre h₀ hle j (q.app _ (Y.map f w.1.1)).1)
    (trimLower (morseStepFamily h₀ hle j (q.app _ (Y.map f w.1.1)).1).I
      (trimShare q w ∘ ExtSimplex.map f.unop.toOrderHom))
    (trimUpper (morseStepFamily h₀ hle j (q.app _ (Y.map f w.1.1)).1).I
      (trimShare q w ∘ ExtSimplex.map f.unop.toOrderHom))
    (rowGap (morseStepFamily h₀ hle j (q.app _ (Y.map f w.1.1)).1).I
      (morseCentre h₀ hle j (q.app _ (Y.map f w.1.1)).1)) s α β = _
  rw [app_map_val q f w.1.1]
  exact congrArg (fun c ↦ IsNarrowFold (d := k + n)
      ((morseStepFamily h₀ hle j (q.app _ w.1.1).1).toPBordSimplex.spatial f.unop.toOrderHom)
          (rowCount n j)
      (kernelSign n j) c
      (trimLower (morseStepFamily h₀ hle j (q.app _ w.1.1).1).I (trimShare q w) ∘
        ExtSimplex.map f.unop.toOrderHom)
      (trimUpper (morseStepFamily h₀ hle j (q.app _ w.1.1).1).I (trimShare q w) ∘
        ExtSimplex.map f.unop.toOrderHom)
      (rowGap (fun i ↦ ((morseStepFamily h₀ hle j (q.app _ w.1.1).1).I i).spatial f.unop.toOrderHom)
          c) s α β)
    (morseCentre_map h₀ hle j (q.app _ w.1.1).1 f)

variable {L : SimplexCategoryᵒᵖ} (w : (trimMargins q).marked.obj L)

include hj in
/-- A family of the slot is centred. -/
theorem isCentredFamily_of_mem_morseSlot :
    IsCentredFamily (d := k + n) (morseStepFamily h₀ hle j (q.app _ w.1.1).1).toPBordSimplex
      (morseCentre h₀ hle j (q.app _ w.1.1).1) :=
  isCentredFamily_morseCentre h₀ hle j (q.app _ w.1.1).1 hj

include hj in
/-- Its centres are inside the trimmed boxes. -/
theorem morseCentre_mem_trim (s : ExtSimplex L.unop.len) (i : Fin (k + n + 1)) :
    morseCentre h₀ hle j (q.app _ w.1.1).1 s i ∈
      Ioo (trimLower (morseStepFamily h₀ hle j (q.app _ w.1.1).1).I (trimShare q w) s i)
        (trimUpper (morseStepFamily h₀ hle j (q.app _ w.1.1).1).I (trimShare q w) s i) :=
  horizontal_mem_Ioo_trim (k := k) (n := n)
      (morseStepFamily h₀ hle j (q.app _ w.1.1).1).toPBordSimplex
    (w.2.2 s).1.1 (w.2.2 s).1.2.le ((isCentredFamily_of_mem_morseSlot hj w).mem s)
    ((isCentredFamily_of_mem_morseSlot hj w).horizontal s) i

/-- The trimmed boxes move continuously inside the boxes. -/
theorem trimShare_bounds :
    Continuous (trimLower (morseStepFamily h₀ hle j (q.app _ w.1.1).1).I (trimShare q w)) ∧
      Continuous (trimUpper (morseStepFamily h₀ hle j (q.app _ w.1.1).1).I (trimShare q w)) ∧
      ∀ i s, ((morseStepFamily h₀ hle j (q.app _ w.1.1).1).I i).a 0 s <
          trimLower (morseStepFamily h₀ hle j (q.app _ w.1.1).1).I (trimShare q w) s i ∧
        trimUpper (morseStepFamily h₀ hle j (q.app _ w.1.1).1).I (trimShare q w) s i <
          ((morseStepFamily h₀ hle j (q.app _ w.1.1).1).I i).b (Fin.last _) s :=
  ⟨(continuous_trimLower_trimUpper (ExtSimplex.IsSmooth.continuous w.2.1)).1,
    (continuous_trimLower_trimUpper (ExtSimplex.IsSmooth.continuous w.2.1)).2,
    fun i s ↦ trimLower_trimUpper_mem (w.2.2 s).1.2 i⟩

include hj in
/-- The rates with low points inside form an open set. -/
theorem eventually_isInTarget {s : ExtSimplex L.unop.len} {α β : ℝ}
    (h : IsInTarget T w s α β) :
    ∀ᶠ z : ExtSimplex L.unop.len × ℝ × ℝ in 𝓝 (s, α, β), IsInTarget T w z.1 z.2.1 z.2.2 :=
  eventually_isLowInside (trimShare_bounds w).1 (trimShare_bounds w).2.1
    (isCentredFamily_of_mem_morseSlot hj w).continuous (trimShare_bounds w).2.2
    (T.isOpen_near w.1.1) h

/-- **The rates of the rows keeping the low points inside.** -/
def rowMargins : SmoothMargins (trimMargins q).marked ℝ where
  Allows _ w s α := α ∈ Ioo (0 : ℝ) 1 ∧ IsInTarget T w s α 0
  map_iff _ _ f w s α := and_congr_right fun _ ↦ isInTarget_map_iff T f w s α 0
  isOpen L w := isOpen_iff_mem_nhds.2 fun q ⟨hq, hin⟩ ↦ by
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hq,
      ((continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).tendsto q).eventually
        (eventually_isInTarget T hj w hin)] with p hp hp' using ⟨hp, hp'⟩
  convex L w s := (OrdConnected.convex ⟨fun a ha b hb c hc ↦
    ⟨⟨ha.1.1.trans_le hc.1, hc.2.trans_lt hb.1.2⟩, hb.2.mono hc.2 le_rfl fun i ↦
      Ioo_subset_Icc_self (morseCentre_mem_trim hj w s i)⟩⟩)
  exists_allows L w s := by
    obtain ⟨dom, φ, F, hF⟩ := exists_isFormAt_of_patch (k := k) (n := n) (w.2.2 s).1.1
      (w.2.2 s).1.2.le (w.2.2 s).2 ((isCentredFamily_of_mem_morseSlot hj w).mem s)
      ((isCentredFamily_of_mem_morseSlot hj w).horizontal s)
    exact hF.exists_isLowInside (T.isOpen_near w.1.1) (T.centre_mem w.1.1 s)

/-- **The rates of the last time** keeping the low points inside and the fold narrow. -/
def squeezeMargins : SmoothMargins (rowMargins T hj).marked ℝ where
  Allows _ v s β := β ∈ Ioo (0 : ℝ) 1 ∧ IsInTarget T v.1.1 s (v.1.2 s) β ∧
    IsNarrow q v.1.1 s (v.1.2 s) β
  map_iff _ _ f v s β := and_congr_right fun _ ↦
    and_congr (isInTarget_map_iff T f v.1.1 s _ β) (isNarrow_map_iff f v.1.1 s _ β)
  isOpen L v := isOpen_iff_mem_nhds.2 fun q ⟨hq, hin, hnarrow⟩ ↦ by
    have hc : Continuous fun p : ExtSimplex L.unop.len × ℝ ↦ (p.1, v.1.2 p.1, p.2) :=
      continuous_fst.prodMk
        (((ExtSimplex.IsSmooth.continuous v.2.1).comp continuous_fst).prodMk continuous_snd)
    have hcf := isCentredFamily_of_mem_morseSlot hj v.1.1
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hq,
      (hc.tendsto q).eventually (eventually_isInTarget T hj v.1.1 hin),
      (hc.tendsto q).eventually (eventually_isNarrowFold (trimShare_bounds v.1.1).1
        (trimShare_bounds v.1.1).2.1 hcf.continuous (trimShare_bounds v.1.1).2.2
        (continuous_rowGap _ _ hcf.continuous) hnarrow)] with p hp hp' hp'' using ⟨hp, hp', hp''⟩
  convex L v s := (OrdConnected.convex ⟨fun a ha b hb c hc ↦
    ⟨⟨ha.1.1.trans_le hc.1, hc.2.trans_lt hb.1.2⟩,
      hb.2.1.mono le_rfl hc.2 fun i ↦ Ioo_subset_Icc_self (morseCentre_mem_trim hj v.1.1 s i),
      hb.2.2.mono hc.2 (Ioo_subset_Icc_self (morseCentre_mem_trim hj v.1.1 s _))⟩⟩)
  exists_allows L v s := by
    have hcf := isCentredFamily_of_mem_morseSlot hj v.1.1
    obtain ⟨dom, φ, F, hF⟩ := exists_isFormAt_of_patch (k := k) (n := n) (v.1.1.2.2 s).1.1
      (v.1.1.2.2 s).1.2.le (v.1.1.2.2 s).2 (hcf.mem s) (hcf.horizontal s)
    exact hF.exists_window (T.isOpen_near v.1.1.1.1) (trimShare_bounds v.1.1).1
      (trimShare_bounds v.1.1).2.1 hcf.continuous (trimShare_bounds v.1.1).2.2
      (morseCentre_mem_trim hj v.1.1 s _) (hcf.rowGap_pos s) (v.2.2 s).1.1 (v.2.2 s).2

variable {T hj} (u : (squeezeMargins T hj).marked.obj L)

/-- **The rates of a family with the three choices.** -/
def targetRates : SqueezeRates L.unop.len where
  trim := u.1.1.1.1.1.2
  last := u.1.2
  rows := u.1.1.1.2
  smooth_trim := u.1.1.1.1.2.1
  smooth_last := u.2.1
  smooth_rows := u.1.1.2.1
  trim_mem s := ⟨(u.1.1.1.1.2.2 s).1.1, (u.1.1.1.1.2.2 s).1.2.le⟩
  last_mem s := ⟨(u.2.2 s).1.1, (u.2.2 s).1.2.le⟩
  rows_mem s := ⟨(u.1.1.2.2 s).1.1, (u.1.1.2.2 s).1.2.le⟩

/-- **They keep the low points inside** the open set. -/
theorem isLowInside_targetRates (s : ExtSimplex L.unop.len) :
    IsInTarget T u.1.1.1.1 s ((targetRates u).rows s) ((targetRates u).last s) :=
  (u.2.2 s).2.1

/-- **The rates are natural.** -/
theorem targetRates_map {L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') :
    targetRates ((squeezeMargins T hj).marked.map f u) =
      (targetRates u).comp f.unop.toOrderHom :=
  rfl

end TangleGeneral.Higher

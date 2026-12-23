import Canon.TangleGeneral.DimensionZero.Proofs.Small

/-!
# Cuts of a finite set of curves

A cut of a finite set of curves in a direction is a part lying strictly below the rest in that
direction. The cuts form a chain, so the set of curves has a finest labelled configuration: its
multi-index counts the steps of the chains, and every configuration with these curves is obtained
from it by a unique map of multi-indices, one that spans every direction.

## Main definitions and results

* `TangleGeneral.DimensionZero.cuts T i`, `cutShape T`: the cuts and their numbers of steps.
* `TangleGeneral.DimensionZero.finest T hT`: the finest configuration of the curves of `T`.
* `TangleGeneral.DimensionZero.existsUnique_reindex_finest`: every configuration with curves `T`
  is a unique relabelling of it.
* `TangleGeneral.DimensionZero.curves_reindex_finest_eq_iff`: a relabelling keeps every curve
  exactly when it spans every direction.
* `TangleGeneral.DimensionZero.two_le_cutShape`, `Labelled.IsSmall.exists_two_le_cutShape`: a
  proper cut, and so a small configuration with two or more curves, gives at least two steps.
-/

open CategoryTheory Simplicial Opposite InfinityCat
open Canon (TopologicalSimplex)

noncomputable section

namespace TangleGeneral.DimensionZero

variable {d q : ℕ} {T A B : Finset (Curve d q)} {i : Fin d}

open scoped Classical in
/-- The cuts of a set of curves in a direction: its parts that lie strictly below the rest. -/
def cuts (T : Finset (Curve d q)) (i : Fin d) : Finset (Finset (Curve d q)) :=
  T.powerset.filter (IsCut T i)

/-- Membership among the cuts. -/
theorem mem_cuts : A ∈ cuts T i ↔ IsCut T i A := by
  classical
  simp only [cuts, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  exact fun h => h.1

/-- The empty set is a cut. -/
theorem empty_mem_cuts : ∅ ∈ cuts T i :=
  mem_cuts.2 ⟨Finset.empty_subset _, by simp⟩

/-- The whole set is a cut. -/
theorem self_mem_cuts : T ∈ cuts T i :=
  mem_cuts.2 ⟨subset_rfl, fun _ _ _ h h' => absurd h h'⟩

/-- The cuts form a chain. -/
theorem cuts_total (hA : A ∈ cuts T i) (hB : B ∈ cuts T i) : A ⊆ B ∨ B ⊆ A := by
  rw [or_iff_not_imp_left, Finset.not_subset]
  rintro ⟨a, haA, haB⟩ b hbB
  by_contra hbA
  obtain ⟨hAT, hA'⟩ := mem_cuts.1 hA
  obtain ⟨hBT, hB'⟩ := mem_cuts.1 hB
  exact (hA' a haA b (hBT hbB) hbA (stdSimplex.vertex 0)).asymm
    (hB' b hbB a (hAT haA) haB (stdSimplex.vertex 0))

open scoped Classical in
/-- The number of cuts strictly inside a part. -/
def cutRank (T : Finset (Curve d q)) (i : Fin d) (A : Finset (Curve d q)) : ℕ :=
  ((cuts T i).filter fun B => B ⊂ A).card

/-- The number of steps of the chain of cuts. -/
def cutLength (T : Finset (Curve d q)) (i : Fin d) : ℕ :=
  (cuts T i).card - 1

/-- There is one more cut than steps. -/
theorem card_cuts : (cuts T i).card = cutLength T i + 1 :=
  (Nat.sub_add_cancel (Finset.card_pos.2 ⟨∅, empty_mem_cuts⟩)).symm

/-- A smaller cut has a smaller rank. -/
theorem cutRank_lt (hA : A ∈ cuts T i) (h : A ⊂ B) : cutRank T i A < cutRank T i B := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨A, ?_, ?_⟩)
  · intro C hC
    simp only [Finset.mem_filter] at hC ⊢
    exact ⟨hC.1, hC.2.trans h⟩
  · exact Finset.mem_filter.2 ⟨hA, h⟩
  · exact fun hC => (Finset.mem_filter.1 hC).2.ne rfl

/-- A cut has a rank among the steps. -/
theorem cutRank_le (hA : A ∈ cuts T i) : cutRank T i A < cutLength T i + 1 := by
  classical
  rw [← card_cuts]
  exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨A, hA, fun h => h.ne rfl⟩)

/-- The multi-index of the chains of cuts. -/
def cutShape (T : Finset (Curve d q)) : Fin d → SimplexCategory :=
  fun i => SimplexCategory.mk (cutLength T i)

/-- The cuts are numbered by their ranks. -/
def cutEquiv (T : Finset (Curve d q)) (i : Fin d) : cuts T i ≃ Fin ((cutShape T i).len + 1) :=
  Equiv.ofBijective (fun A => ⟨cutRank T i A, cutRank_le A.2⟩) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun A B h => Subtype.ext ?_,
      by rw [Fintype.card_coe, card_cuts, Fintype.card_fin]; rfl⟩
    have h' : cutRank T i A = cutRank T i B := congrArg Fin.val h
    rcases cuts_total A.2 B.2 with hAB | hAB
    · by_contra hne
      exact (cutRank_lt A.2 (hAB.ssubset_of_ne hne)).ne h'
    · by_contra hne
      exact (cutRank_lt B.2 (hAB.ssubset_of_ne (Ne.symm hne))).ne h'.symm

/-- The numbering respects inclusion. -/
theorem cutEquiv_mono (A B : cuts T i) (h : A.1 ⊆ B.1) : cutEquiv T i A ≤ cutEquiv T i B := by
  rcases eq_or_ne A.1 B.1 with e | e
  · rw [Subtype.ext e]
  · exact le_of_lt (cutRank_lt A.2 (h.ssubset_of_ne e) : cutRank T i A < cutRank T i B)

/-- The first cut is empty. -/
theorem cutEquiv_empty : cutEquiv T i ⟨∅, empty_mem_cuts⟩ = 0 := by
  classical
  refine Fin.ext (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun B _ h => ?_))
  exact Finset.not_ssubset_empty B h

/-- The last cut is everything. -/
theorem cutEquiv_self : cutEquiv T i ⟨T, self_mem_cuts⟩ = Fin.last _ := by
  refine le_antisymm (Fin.le_last _) ?_
  obtain ⟨A, hA⟩ := (cutEquiv T i).surjective (Fin.last _)
  rw [← hA]
  exact cutEquiv_mono _ _ (mem_cuts.1 A.2).1

open scoped Classical in
/-- The step of the chain at which a curve enters. -/
def gapIndex (T : Finset (Curve d q)) (i : Fin d) (a : Curve d q) : ℕ :=
  ((cuts T i).filter fun B => a ∉ B).card - 1

/-- A curve lies in a cut exactly when its step comes before the cut. -/
theorem mem_iff_gapIndex_lt (a : Curve d q) (hA : A ∈ cuts T i) :
    a ∈ A ↔ gapIndex T i a < cutRank T i A := by
  classical
  have hpos : 0 < ((cuts T i).filter fun B => a ∉ B).card :=
    Finset.card_pos.2 ⟨∅, Finset.mem_filter.2 ⟨empty_mem_cuts, Finset.notMem_empty a⟩⟩
  refine ⟨fun ha => ?_, fun h => ?_⟩
  · refine Nat.lt_of_lt_of_le (Nat.sub_lt hpos one_pos) (Finset.card_le_card fun B hB => ?_)
    obtain ⟨hB, haB⟩ := Finset.mem_filter.1 hB
    refine Finset.mem_filter.2 ⟨hB, ?_⟩
    rcases cuts_total hB hA with h' | h'
    · exact h'.ssubset_of_ne fun e => haB (e ▸ ha)
    · exact absurd (h' ha) haB
  · by_contra ha
    have : cutRank T i A < ((cuts T i).filter fun B => a ∉ B).card := by
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2
        ⟨A, Finset.mem_filter.2 ⟨hA, ha⟩, fun hA' => (Finset.mem_filter.1 hA').2.ne rfl⟩)
      intro B hB
      simp only [Finset.mem_filter] at hB ⊢
      exact ⟨hB.1, fun h' => ha (hB.2.subset h')⟩
    simp only [gapIndex] at h
    omega

/-- A curve of the set has a step. -/
theorem gapIndex_lt {a : Curve d q} (ha : a ∈ T) : gapIndex T i a < cutLength T i :=
  ((mem_iff_gapIndex_lt a self_mem_cuts).1 ha).trans_le
    (Nat.lt_succ_iff.1 (cutRank_le self_mem_cuts))

/-- The cell of a curve in the finest configuration. -/
def finestCell (a : T) : DeltaN.Cell (cutShape T) :=
  fun i => ⟨gapIndex T i a, gapIndex_lt a.2⟩

/-- A curve lies in a cut exactly when its cell ends before the cut. -/
theorem mem_iff_finestCell_succ_le (a : T) (C : cuts T i) :
    a.1 ∈ C.1 ↔ (finestCell a i).succ ≤ cutEquiv T i C :=
  mem_iff_gapIndex_lt a.1 C.2

/-- A curve lies outside a cut exactly when the cut comes before its cell. -/
theorem notMem_iff_le_finestCell (a : T) (C : cuts T i) :
    a.1 ∉ C.1 ↔ cutEquiv T i C ≤ (finestCell a i).castSucc :=
  (not_congr (mem_iff_gapIndex_lt a.1 C.2)).trans Nat.not_lt

open scoped Classical in
/-- The finest configuration of a set of curves that never meet. -/
def finest (T : Finset (Curve d q))
    (hT : ∀ a ∈ T, ∀ b ∈ T, ∀ t, a.toFun t = b.toFun t → a = b) :
    Labelled (cutShape T) q where
  points := T.attach.image fun a => (a.1, finestCell a)
  eq_of_toFun_eq := by
    rintro _ h₁ _ h₂ t h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 h₂
    obtain rfl := Subtype.ext (hT a.1 a.2 b.1 b.2 t h)
    rfl
  lt_of_cell_lt := by
    rintro _ h₁ _ h₂ i h t
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 h₂
    obtain ⟨C, hC⟩ := (cutEquiv T i).surjective (finestCell a i).succ
    refine (mem_cuts.1 C.2).2 a.1 ((mem_iff_finestCell_succ_le a C).2 hC.ge) b.1 b.2
      ((notMem_iff_le_finestCell b C).2 ?_) t
    rw [hC]
    exact Fin.succ_le_castSucc_iff.2 h

/-- The points of the finest configuration. -/
theorem mem_finest {hT : ∀ a ∈ T, ∀ b ∈ T, ∀ t, a.toFun t = b.toFun t → a = b}
    {x : Curve d q × DeltaN.Cell (cutShape T)} :
    x ∈ (finest T hT).points ↔ ∃ h : x.1 ∈ T, finestCell ⟨x.1, h⟩ = x.2 := by
  classical
  simp only [finest, Finset.mem_image]
  constructor
  · rintro ⟨a, -, rfl⟩
    exact ⟨a.2, rfl⟩
  · rintro ⟨h, e⟩
    exact ⟨⟨x.1, h⟩, Finset.mem_attach _ _, Prod.ext rfl e⟩

variable {K : Fin d → SimplexCategory}

open scoped Classical in
/-- The curves in the cells before a division point. -/
def Labelled.lower (σ : Labelled K q) (i : Fin d) (j : Fin ((K i).len + 1)) :
    Finset (Curve d q) :=
  (σ.points.filter fun x => (x.2 i).succ ≤ j).image Prod.fst

/-- Membership below a division point. -/
theorem Labelled.mem_lower {σ : Labelled K q} {j : Fin ((K i).len + 1)} {a : Curve d q}
    {p : DeltaN.Cell K} (h : (a, p) ∈ σ.points) : a ∈ σ.lower i j ↔ (p i).succ ≤ j := by
  classical
  simp only [lower, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨b, p'⟩, ⟨h', hj⟩, rfl⟩
    have e := σ.eq_of_toFun_eq _ h' _ h (stdSimplex.vertex 0) rfl
    obtain rfl : p' = p := congrArg Prod.snd e
    exact hj
  · exact fun hj => ⟨_, ⟨h, hj⟩, rfl⟩

/-- The curves before a division point form a cut. -/
theorem Labelled.lower_mem_cuts (σ : Labelled K q) (i : Fin d) (j : Fin ((K i).len + 1)) :
    σ.lower i j ∈ cuts σ.curves i := by
  classical
  refine mem_cuts.2 ⟨Finset.image_subset_image (Finset.filter_subset _ _),
    fun a ha b hb hb' t => ?_⟩
  obtain ⟨p, hp⟩ := mem_curves.1 (Finset.image_subset_image (Finset.filter_subset _ _) ha)
  obtain ⟨p', hp'⟩ := mem_curves.1 hb
  rw [mem_lower hp] at ha
  rw [mem_lower hp', not_le] at hb'
  exact σ.lt_of_cell_lt _ hp _ hp' i
    (Fin.succ_lt_succ_iff.1 (ha.trans_lt hb')) t

/-- The parts before the division points increase. -/
theorem Labelled.lower_mono (σ : Labelled K q) (i : Fin d) {j j' : Fin ((K i).len + 1)}
    (h : j ≤ j') : σ.lower i j ⊆ σ.lower i j' := by
  classical
  exact Finset.image_subset_image fun x hx =>
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2.trans h⟩

/-- The map of multi-indices by which a configuration is a relabelling of the finest one with
its curves. -/
def Labelled.cutMap (σ : Labelled K q) : K ⟶ cutShape σ.curves := fun i =>
  SimplexCategory.Hom.mk
    ⟨fun j => cutEquiv σ.curves i ⟨σ.lower i j, σ.lower_mem_cuts i j⟩,
      fun _ _ h => cutEquiv_mono _ _ (σ.lower_mono i h)⟩

/-- A curve of the finest configuration is kept in the cell `p` exactly when each coordinate of
`p` covers its cell. -/
theorem mem_reindex_finest {hT : ∀ a ∈ T, ∀ b ∈ T, ∀ t, a.toFun t = b.toFun t → a = b}
    {g : K ⟶ cutShape T} {x : Curve d q × DeltaN.Cell K} :
    x ∈ ((finest T hT).reindex g).points ↔ ∃ h : x.1 ∈ T, ∀ i,
      (g i).toOrderHom (x.2 i).castSucc ≤ (finestCell ⟨x.1, h⟩ i).castSucc ∧
        (finestCell ⟨x.1, h⟩ i).succ ≤ (g i).toOrderHom (x.2 i).succ := by
  rw [Labelled.mem_reindex]
  constructor
  · rintro ⟨p, hp, he⟩
    obtain ⟨h, e⟩ := mem_finest.1 hp
    have e' : finestCell ⟨x.1, h⟩ = p := e
    refine ⟨h, ?_⟩
    rw [e']
    exact (DeltaN.cutCell_eq_some_iff _ _ _).1 he
  · rintro ⟨h, hg⟩
    exact ⟨finestCell ⟨x.1, h⟩, mem_finest.2 ⟨h, rfl⟩,
      (DeltaN.cutCell_eq_some_iff (X := DeltaN.of.{0} K) (Y := DeltaN.of (cutShape T)) g _ _).2
        hg⟩

/-- A configuration is the relabelling of the finest one with its curves along its cut map. -/
theorem Labelled.reindex_cutMap (σ : Labelled K q) :
    (finest σ.curves fun _ ha _ hb _ => curves_eq_of_toFun_eq ha hb).reindex σ.cutMap = σ := by
  refine Labelled.ext (Finset.ext fun x => ?_)
  rw [mem_reindex_finest]
  constructor
  · rintro ⟨h, hg⟩
    obtain ⟨p, hp⟩ := mem_curves.1 h
    have hpx : p = x.2 := funext fun i => by
      have h₁ := (notMem_iff_le_finestCell ⟨x.1, h⟩
        ⟨_, σ.lower_mem_cuts i (x.2 i).castSucc⟩).2 (hg i).1
      have h₂ := (mem_iff_finestCell_succ_le ⟨x.1, h⟩
        ⟨_, σ.lower_mem_cuts i (x.2 i).succ⟩).2 (hg i).2
      rw [mem_lower hp] at h₁ h₂
      exact le_antisymm (Fin.succ_le_succ_iff.1 h₂)
        (not_lt.1 fun hlt => h₁ (Fin.succ_le_castSucc_iff.2 hlt))
    rw [hpx] at hp
    exact hp
  · intro hx
    refine ⟨mem_curves.2 ⟨x.2, hx⟩, fun i => ⟨?_, ?_⟩⟩
    · refine (notMem_iff_le_finestCell ⟨x.1, _⟩
        ⟨_, σ.lower_mem_cuts i (x.2 i).castSucc⟩).1 ?_
      rw [mem_lower (p := x.2) hx]
      exact not_le.2 Fin.castSucc_lt_succ
    · exact (mem_iff_finestCell_succ_le ⟨x.1, _⟩ ⟨_, σ.lower_mem_cuts i (x.2 i).succ⟩).1
        ((mem_lower (p := x.2) hx).2 le_rfl)

/-- A configuration with the curves of `T` is a relabelling of the finest one of `T` along
exactly one map. -/
theorem existsUnique_reindex_finest
    (hT : ∀ a ∈ T, ∀ b ∈ T, ∀ t, a.toFun t = b.toFun t → a = b) (σ : Labelled K q)
    (h : σ.curves = T) : ∃! g : K ⟶ cutShape T, (finest T hT).reindex g = σ := by
  subst h
  refine ⟨σ.cutMap, σ.reindex_cutMap, fun g hg => funext fun i => ?_⟩
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
  obtain ⟨C, hC⟩ := (cutEquiv σ.curves i).surjective ((g i).toOrderHom j)
  change (g i).toOrderHom j = cutEquiv σ.curves i ⟨σ.lower i j, σ.lower_mem_cuts i j⟩
  rw [← hC]
  refine congrArg _ (Subtype.ext (Finset.ext fun a => ?_))
  by_cases ha : a ∈ σ.curves
  · obtain ⟨p, hp⟩ := Labelled.mem_curves.1 ha
    have hp' : (a, p) ∈ ((finest σ.curves hT).reindex g).points := by rw [hg]; exact hp
    obtain ⟨_, hk⟩ := mem_reindex_finest.1 hp'
    rw [Labelled.mem_lower hp, mem_iff_finestCell_succ_le ⟨a, ha⟩ C, hC]
    refine ⟨fun hj => ?_, fun hj => (hk i).2.trans ((g i).toOrderHom.monotone hj)⟩
    by_contra hlt
    exact (Fin.castSucc_lt_succ.trans_le (hj.trans (((g i).toOrderHom.monotone
      (Fin.le_castSucc_iff.2 (not_le.1 hlt))).trans (hk i).1))).ne rfl
  · exact ⟨fun hC' => absurd ((mem_cuts.1 C.2).1 hC') ha,
      fun hl => absurd ((mem_cuts.1 (σ.lower_mem_cuts i j)).1 hl) ha⟩

/-- A map spans every direction: it hits the first and the last division points. -/
def IsSpanning {K L : Fin d → SimplexCategory} (g : K ⟶ L) : Prop :=
  ∀ i, (g i).toOrderHom 0 = 0 ∧ (g i).toOrderHom (Fin.last _) = Fin.last _

/-- A relabelling of the finest configuration keeps all curves exactly when it spans every
direction. -/
theorem curves_reindex_finest_eq_iff
    (hT : ∀ a ∈ T, ∀ b ∈ T, ∀ t, a.toFun t = b.toFun t → a = b) (g : K ⟶ cutShape T) :
    ((finest T hT).reindex g).curves = T ↔ IsSpanning g := by
  constructor
  · intro h i
    constructor
    · obtain ⟨C, hC⟩ := (cutEquiv T i).surjective ((g i).toOrderHom 0)
      rw [← hC, ← cutEquiv_empty]
      refine congrArg _ (Subtype.ext (Finset.eq_empty_of_forall_notMem fun a ha => ?_))
      have haT := (mem_cuts.1 C.2).1 ha
      obtain ⟨p, hp⟩ :=
        Labelled.mem_curves.1 (h.symm ▸ haT : a ∈ ((finest T hT).reindex g).curves)
      obtain ⟨_, hk⟩ := mem_reindex_finest.1 hp
      rw [mem_iff_finestCell_succ_le ⟨a, haT⟩ C, hC] at ha
      exact (Fin.castSucc_lt_succ.trans_le
        (ha.trans (((g i).toOrderHom.monotone (Fin.zero_le _)).trans (hk i).1))).ne rfl
    · obtain ⟨C, hC⟩ := (cutEquiv T i).surjective ((g i).toOrderHom (Fin.last _))
      rw [← hC, ← cutEquiv_self]
      refine congrArg _ (Subtype.ext (Finset.Subset.antisymm (mem_cuts.1 C.2).1 fun a haT => ?_))
      obtain ⟨p, hp⟩ :=
        Labelled.mem_curves.1 (h.symm ▸ haT : a ∈ ((finest T hT).reindex g).curves)
      obtain ⟨_, hk⟩ := mem_reindex_finest.1 hp
      rw [mem_iff_finestCell_succ_le ⟨a, haT⟩ C, hC]
      exact (hk i).2.trans ((g i).toOrderHom.monotone (Fin.le_last _))
  · intro h
    refine Finset.Subset.antisymm (fun a ha => ?_) fun a ha => ?_
    · obtain ⟨p, hp⟩ := Labelled.mem_curves.1 ha
      exact (mem_reindex_finest.1 hp).1
    · have : ∀ i, ∃ j : Fin (K i).len,
          (g i).toOrderHom j.castSucc ≤ (finestCell ⟨a, ha⟩ i).castSucc ∧
            (finestCell ⟨a, ha⟩ i).succ ≤ (g i).toOrderHom j.succ := fun i => by
        obtain ⟨j, hj, hj'⟩ : ∃ j, (finestCell ⟨a, ha⟩ i).succ ≤ (g i).toOrderHom j ∧
            ∀ j', j' < j → ¬ (finestCell ⟨a, ha⟩ i).succ ≤ (g i).toOrderHom j' := by
          obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image
            (Finset.univ.filter fun j => (finestCell ⟨a, ha⟩ i).succ ≤ (g i).toOrderHom j) id
            ⟨Fin.last _, Finset.mem_filter.2 ⟨Finset.mem_univ _, (h i).2 ▸ Fin.le_last _⟩⟩
          exact ⟨j, (Finset.mem_filter.1 hj).2, fun j' hlt hj' =>
            (hmin j' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj'⟩)).not_gt hlt⟩
        obtain ⟨j', rfl⟩ : ∃ j' : Fin (K i).len, j'.succ = j :=
          Fin.exists_succ_eq.2 fun e => absurd ((h i).1 ▸ e ▸ hj) (not_le.2 (Fin.succ_pos _))
        exact ⟨j', Fin.le_castSucc_iff.2 (not_le.1 (hj' _ Fin.castSucc_lt_succ)), hj⟩
      choose p hp using this
      exact Labelled.mem_curves.2 ⟨p, mem_reindex_finest.2 ⟨ha, hp⟩⟩

/-- A cut other than the empty one and the whole gives at least two steps. -/
theorem two_le_cutShape (hA : A ∈ cuts T i) (h₀ : A.Nonempty) (h₁ : A ≠ T) :
    2 ≤ (cutShape T i).len := by
  have h := card_cuts (T := T) (i := i)
  have h' : cutRank T i ∅ < cutRank T i A :=
    cutRank_lt empty_mem_cuts (Finset.empty_ssubset.2 h₀)
  have h'' : cutRank T i A < cutRank T i T :=
    cutRank_lt hA ((mem_cuts.1 hA).1.ssubset_of_ne h₁)
  have h''' := cutRank_le (self_mem_cuts (T := T) (i := i))
  change 2 ≤ cutLength T i
  omega

/-- A small configuration with two or more curves has two steps in some direction. -/
theorem Labelled.IsSmall.exists_two_le_cutShape {σ : Labelled K q} (h : σ.IsSmall)
    (h2 : 2 ≤ σ.points.card) : ∃ i, 2 ≤ (cutShape σ.curves i).len := by
  obtain ⟨i, A, hA, h₀, h₁⟩ :=
    Labelled.exists_isCut_of_two_le h subset_rfl (σ.card_curves.symm ▸ h2)
  exact ⟨i, two_le_cutShape (mem_cuts.2 hA) h₀ h₁⟩

end TangleGeneral.DimensionZero

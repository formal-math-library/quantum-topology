import Canon.TangleGeneral.DimensionZero.Proofs.Curves
import Canon.TangleGeneral.Local.Proofs.Subdiagram
import Canon.Lemmas.HigherCat.CellBoundary
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Configurations with at most one curve

The configuration of the origin in the one cell of the multi-index `(1, …, 1)` classifies a map
from its representable; on the boundary it is the empty configuration.  Its image together with the
empty configurations is the pushout of a point along that boundary: these are the configurations
with at most one curve, constant at the origin.  Straight lines contract curves, so in each level
these include into all configurations with at most one curve by a weak equivalence.

## Main definitions

* `TangleGeneral.DimensionZero.emptyHom`, `originHom`: the empty configuration and the origin.
* `TangleGeneral.DimensionZero.originConfigs`: at most one curve, constant at the origin.

## Main results

* `TangleGeneral.DimensionZero.isPushout_originConfigs`: they are the point with the cell glued.
* `TangleGeneral.DimensionZero.isWeakEquivalence_originConfigs`: levelwise they include by weak
  equivalences into any subdiagram made of the configurations with at most one curve.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HigherCat InfinityCat
open Canon (TopologicalSimplex)
open Canon.TopologicalSimplex (affinePoint)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionZero

variable {d q m : ℕ}

/-! ### Replacing the curve -/

/-- Shrinking pulls back. -/
theorem Curve.pull_shrink (v : Fin (q + 1) → ℝ) (g : Fin (m + 1) → Fin (q + 1))
    (c : Curve d q) :
    (c.shrink v).pull (fun j => stdSimplex.vertex (g j)) =
      (c.pull fun j => stdSimplex.vertex (g j)).shrink fun j => v (g j) :=
  Curve.ext (funext fun t =>
    congrArg (fun w : ℝ => (1 - w) • c.toFun _) (vertexInterpolation_comp g v t))

/-- Shrinking by zero changes nothing. -/
theorem Curve.shrink_zero (c : Curve d q) : c.shrink (fun _ => ((0 : ℕ) : ℝ)) = c :=
  Curve.ext (funext fun t => by
    change (1 - vertexInterpolation (fun _ => ((0 : ℕ) : ℝ)) t) • c.toFun t = _
    simp [vertexInterpolation])

/-- Shrinking by one gives the origin. -/
theorem Curve.shrink_one (c : Curve d q) :
    c.shrink (fun _ => ((1 : ℕ) : ℝ)) = Curve.const q 0 :=
  Curve.ext (funext fun t => by
    change (1 - vertexInterpolation (fun _ => ((1 : ℕ) : ℝ)) t) • c.toFun t = 0
    rw [show vertexInterpolation (fun _ => ((1 : ℕ) : ℝ)) t = 1 by
      simp only [vertexInterpolation, Nat.cast_one, mul_one]
      exact stdSimplex.sum_eq_one t]
    simp)

namespace Labelled

variable {K : Fin d → SimplexCategory}

open Classical in
/-- A configuration with at most one curve, the curve replaced. -/
def mapCurves (F : Curve d q → Curve d q) (σ : Labelled K q) (h : σ.points.card ≤ 1) :
    Labelled K q where
  points := σ.points.image fun b => (F b.1, b.2)
  eq_of_toFun_eq _ ha _ hb _ _ := Finset.card_le_one.1 (Finset.card_image_le.trans h) _ ha _ hb
  lt_of_cell_lt a ha b hb i hab := by
    rw [Finset.card_le_one.1 (Finset.card_image_le.trans h) _ ha _ hb] at hab
    exact absurd hab (lt_irrefl _)

/-- The curves after a replacement. -/
theorem mem_mapCurves {F : Curve d q → Curve d q} {σ : Labelled K q} {h : σ.points.card ≤ 1}
    {b : Curve d q × DeltaN.Cell K} :
    b ∈ (σ.mapCurves F h).points ↔ ∃ c, (c, b.2) ∈ σ.points ∧ F c = b.1 := by
  classical
  simp only [mapCurves, Finset.mem_image]
  constructor
  · rintro ⟨⟨c, p⟩, hc, rfl⟩
    exact ⟨c, hc, rfl⟩
  · rintro ⟨c, hc, e⟩
    exact ⟨(c, b.2), hc, Prod.ext e rfl⟩

/-- A replacement keeps the bound on the curves. -/
theorem card_mapCurves_le {F : Curve d q → Curve d q} {σ : Labelled K q}
    (h : σ.points.card ≤ 1) : (σ.mapCurves F h).points.card ≤ 1 := by
  classical
  exact Finset.card_image_le.trans h

/-- Replacements commute with pullbacks. -/
theorem pull_mapCurves {F : Curve d q → Curve d q} {F' : Curve d m → Curve d m}
    {x : Fin (m + 1) → TopologicalSimplex q} (hF : ∀ c, (F c).pull x = F' (c.pull x))
    (σ : Labelled K q) (h : σ.points.card ≤ 1) :
    (σ.mapCurves F h).pull x = (σ.pull x).mapCurves F' ((σ.card_pull x).trans_le h) := by
  refine Labelled.ext (Finset.ext fun b => ?_)
  simp only [mem_pull, mem_mapCurves]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, e⟩
    exact ⟨c.pull x, ⟨c, hc, rfl⟩, (hF c).symm.trans e⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, e⟩
    exact ⟨F c, ⟨c, hc, rfl⟩, (hF c).trans e⟩

/-- A replacement fixing the curves changes nothing. -/
theorem mapCurves_eq_self {F : Curve d q → Curve d q} {σ : Labelled K q}
    (h : σ.points.card ≤ 1) (hF : ∀ b ∈ σ.points, F b.1 = b.1) : σ.mapCurves F h = σ := by
  refine Labelled.ext (Finset.ext fun b => ?_)
  rw [mem_mapCurves]
  refine ⟨fun ⟨c, hc, e⟩ => ?_, fun hb => ⟨b.1, hb, hF b hb⟩⟩
  rwa [show b = (c, b.2) from Prod.ext (e.symm.trans (hF _ hc)) rfl]

end Labelled

/-! ### The origin -/

/-- A point in every level and degree. -/
def pointDiagram (d : ℕ) : Local.Diagram d :=
  (Functor.const _).obj (𝟙_ SSet.{0})

/-- The map to the point. -/
def toPointDiagram (X : Local.Diagram d) : X ⟶ pointDiagram d where
  app K := toUnit (X.obj K)
  naturality _ _ _ := toUnit_unique _ _

/-- The empty configuration. -/
def emptyHom (d : ℕ) : pointDiagram d ⟶ labelled d where
  app K :=
    { app := fun L => ↾fun _ => Labelled.empty K.unop L.unop.len
      naturality := fun L L' f => by
        ext
        refine (Labelled.ext (Finset.eq_empty_of_forall_notMem fun b hb => ?_)).symm
        obtain ⟨c, hc, -⟩ := Labelled.mem_pull.1 hb
        exact Finset.notMem_empty _ hc }
  naturality K K' g := by
    ext L
    refine (Labelled.ext (Finset.eq_empty_of_forall_notMem fun b hb => ?_)).symm
    obtain ⟨c, hc, -⟩ := Labelled.mem_reindex.1 hb
    exact Finset.notMem_empty _ hc

variable {a : Fin d → SimplexCategory}

/-- The only cell of a multi-index of ones. -/
def oneCell (ha : ∀ i, (a i).len = 1) : DeltaN.Cell a :=
  fun i => ⟨0, (ha i).symm ▸ Nat.one_pos⟩

/-- The configuration of the origin in the only cell. -/
def originVertex (ha : ∀ i, (a i).len = 1) : Labelled a 0 :=
  Labelled.single (Curve.const 0 0) (oneCell ha)

/-- The map classifying the origin. -/
def originHom (ha : ∀ i, (a i).len = 1) : representable a ⟶ labelled d :=
  representable.desc (C := labelled d) (originVertex ha)

variable {ha : ∀ i, (a i).len = 1}

/-- A map of multi-indices covers the only cell by `e`. -/
theorem cutCell_oneCell_iff {K : Fin d → SimplexCategory} (f : K ⟶ a) (e : DeltaN.Cell K) :
    DeltaN.cutCell (X := DeltaN.of.{0} K) (Y := DeltaN.of a) f (oneCell ha) = some e ↔
      ∀ i, ((f i).toOrderHom (e i).castSucc : ℕ) = 0 ∧ ((f i).toOrderHom (e i).succ : ℕ) = 1 := by
  refine (DeltaN.cutCell_eq_some_iff _ _ _).trans (forall_congr' fun i => ?_)
  have h := ((f i).toOrderHom (e i).succ).isLt
  have h1 := ha i
  change ((f i).toOrderHom (e i).castSucc : ℕ) ≤ 0 ∧ 1 ≤ ((f i).toOrderHom (e i).succ : ℕ) ↔ _
  omega

/-- A map of multi-indices covers the only cell exactly when it is surjective in each direction. -/
theorem exists_cutCell_oneCell_iff {K : Fin d → SimplexCategory} (f : K ⟶ a) :
    (∃ e, DeltaN.cutCell (X := DeltaN.of.{0} K) (Y := DeltaN.of a) f (oneCell ha) = some e) ↔
      ∀ i, Function.Surjective (f i).toOrderHom := by
  constructor
  · rintro ⟨e, he⟩ i y
    obtain ⟨h0, h1⟩ := (cutCell_oneCell_iff f e).1 he i
    have := y.isLt
    have := ha i
    rcases Nat.eq_zero_or_pos (y : ℕ) with hy | hy
    · exact ⟨(e i).castSucc, Fin.ext (h0.trans hy.symm)⟩
    · exact ⟨(e i).succ, Fin.ext (h1.trans (by omega))⟩
  · intro hf
    have hk : ∀ i, HigherCat.cutIndex (f i).toOrderHom (oneCell ha i).succ ≠ 0 := by
      intro i h0
      have := ha i
      rcases (HigherCat.cutIndex_eq_zero_iff _ _).1 h0 with h | h
      · obtain ⟨x, hx⟩ := hf i 0
        have h' : ((f i).toOrderHom 0 : ℕ) ≤ (f i).toOrderHom x :=
          (f i).toOrderHom.monotone (Fin.zero_le x)
        rw [hx, Fin.val_zero] at h'
        have h'' : 1 ≤ ((f i).toOrderHom 0 : ℕ) := h
        omega
      · obtain ⟨x, hx⟩ := hf i (Fin.last _)
        have h' : ((f i).toOrderHom x : ℕ) ≤ (f i).toOrderHom (Fin.last _) :=
          (f i).toOrderHom.monotone (Fin.le_last x)
        rw [hx, Fin.val_last] at h'
        have h'' : ((f i).toOrderHom (Fin.last _) : ℕ) < 1 := h
        omega
    exact ⟨_, dif_pos hk⟩

/-- A cell is covered by one map to a multi-index of ones. -/
theorem existsUnique_cutCell_oneCell (ha : ∀ i, (a i).len = 1) {K : Fin d → SimplexCategory}
    (e : DeltaN.Cell K) : ∃! f : K ⟶ a,
      DeltaN.cutCell (X := DeltaN.of.{0} K) (Y := DeltaN.of a) f (oneCell ha) = some e := by
  refine ⟨fun i => CubeBoundary.homOfVal (fun t => if (t : ℕ) ≤ (e i : ℕ) then 0 else 1)
    (fun s t hst => ?_) (fun t => ?_), ?_, fun f hf => ?_⟩
  · have : (s : ℕ) ≤ t := hst
    split_ifs <;> omega
  · have := ha i
    split_ifs <;> omega
  · refine (cutCell_oneCell_iff _ e).2 fun i => ⟨?_, ?_⟩
    · exact if_pos (le_refl _)
    · exact if_neg (by simp)
  · funext i
    ext t
    obtain ⟨h0, h1⟩ := (cutCell_oneCell_iff f e).1 hf i
    have := ((f i).toOrderHom t).isLt
    have := ha i
    change ((f i).toOrderHom t : ℕ) = if (t : ℕ) ≤ (e i : ℕ) then 0 else 1
    split_ifs with ht
    · have h' : ((f i).toOrderHom t : ℕ) ≤ (f i).toOrderHom (e i).castSucc :=
        (f i).toOrderHom.monotone (show (t : ℕ) ≤ _ from ht)
      omega
    · have h' : ((f i).toOrderHom (e i).succ : ℕ) ≤ (f i).toOrderHom t :=
        (f i).toOrderHom.monotone (show ((e i).succ : ℕ) ≤ _ by simp only [Fin.val_succ]; omega)
      omega

variable {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The curves of a value of the origin. -/
theorem mem_originHom (f : ((representable.{0} a).obj K).obj L)
    {b : Curve d L.unop.len × DeltaN.Cell K.unop} :
    b ∈ Labelled.points (((originHom ha).app K).app L f) ↔ b.1 = Curve.const L.unop.len 0 ∧
      DeltaN.cutCell (X := DeltaN.of.{0} K.unop) (Y := DeltaN.of a)
        (ULift.down (α := K.unop ⟶ a) f) (oneCell ha) = some b.2 := by
  change b ∈ (Labelled.pull _ (Labelled.reindex _ (originVertex ha))).points ↔ _
  simp only [Labelled.mem_pull, Labelled.mem_reindex, originVertex, Labelled.single,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨c, ⟨p, ⟨rfl, rfl⟩, he⟩, e⟩
    exact ⟨e.symm.trans (Curve.ext rfl), he⟩
  · rintro ⟨e, he⟩
    exact ⟨_, ⟨_, ⟨rfl, rfl⟩, he⟩, (Curve.ext rfl).trans e.symm⟩

/-- The configurations with at most one curve, constant at the origin. -/
def originConfigs (d : ℕ) : Local.Sub (labelled d) :=
  Local.Sub.ofMem
    (fun {_ L} z => Finset.card (Labelled.points z) ≤ 1 ∧
      ∀ b ∈ Labelled.points z, b.1 = Curve.const L.unop.len 0)
    (fun f z hz => ⟨(Labelled.card_pull _ z).trans_le hz.1, fun b hb => by
      obtain ⟨c, hc, e⟩ := Labelled.mem_pull.1 hb
      rw [← e, show c = Curve.const _ 0 from hz.2 _ hc]
      exact Curve.ext rfl⟩)
    fun g _ z hz => ⟨(Labelled.card_reindex_le g.unop z).trans hz.1, fun b hb => by
      obtain ⟨p, hp, -⟩ := Labelled.mem_reindex.1 hb
      exact hz.2 _ hp⟩

/-- The values of the origin are configurations at the origin. -/
theorem mem_originConfigs_originHom (f : ((representable.{0} a).obj K).obj L) :
    (originConfigs d).Mem (((originHom ha).app K).app L f) := by
  refine ⟨Finset.card_le_one.2 fun b hb b' hb' => ?_, fun b hb => ((mem_originHom f).1 hb).1⟩
  obtain ⟨e, he⟩ := (mem_originHom f).1 hb
  obtain ⟨e', he'⟩ := (mem_originHom f).1 hb'
  exact Prod.ext (e.trans e'.symm) (Option.some.inj (he.symm.trans he'))

/-- The empty configuration is at the origin. -/
theorem mem_originConfigs_emptyHom (z : ((pointDiagram d).obj K).obj L) :
    (originConfigs d).Mem (((emptyHom d).app K).app L z) :=
  ⟨(Finset.card_empty).trans_le zero_le_one, fun _ hb => absurd hb (Finset.notMem_empty _)⟩

/-- The value of the origin is empty exactly on the boundary. -/
theorem originHom_eq_empty_iff (f : ((representable.{0} a).obj K).obj L) :
    ((originHom ha).app K).app L f = Labelled.empty K.unop L.unop.len ↔
      f ∈ Set.range (((representableBoundaryι a).app K).app L) := by
  have hb : f ∈ Set.range (((representableBoundaryι a).app K).app L) ↔
      ∃ i, ¬ Function.Surjective (ULift.down (α := K.unop ⟶ a) f i).toOrderHom :=
    ⟨fun ⟨g, hg⟩ => hg ▸ (mem_representableBoundaryPresheaf_iff g.1).1 g.2,
      fun h => ⟨⟨f, (mem_representableBoundaryPresheaf_iff f).2 h⟩, rfl⟩⟩
  rw [hb, ← not_forall, ← exists_cutCell_oneCell_iff (ha := ha)]
  constructor
  · rintro h ⟨e, he⟩
    have := (mem_originHom (ha := ha) (b := (Curve.const _ 0, e)) f).2 ⟨rfl, he⟩
    rw [h] at this
    exact Finset.notMem_empty _ this
  · intro h
    refine Labelled.ext (Finset.eq_empty_of_forall_notMem fun b hb => ?_)
    exact h ⟨b.2, ((mem_originHom f).1 hb).2⟩

/-- A configuration at the origin is empty or a value of the origin. -/
theorem eq_empty_or_exists_originHom (ha : ∀ i, (a i).len = 1) (z : ((labelled d).obj K).obj L)
    (hz : (originConfigs d).Mem z) :
    z = Labelled.empty K.unop L.unop.len ∨
      ∃ f, ((originHom ha).app K).app L f = z := by
  rcases Finset.eq_empty_or_nonempty (Labelled.points z) with hp | ⟨⟨c, e⟩, hb⟩
  · exact Or.inl (Labelled.ext (hp : Labelled.points z = (Labelled.empty K.unop _).points))
  · obtain ⟨f, hf, -⟩ := existsUnique_cutCell_oneCell ha e
    refine Or.inr ⟨ULift.up f, Labelled.ext (Finset.ext fun b => ?_)⟩
    refine (mem_originHom _).trans ⟨fun ⟨h1, h2⟩ => ?_, fun hb' => ?_⟩
    · have hc : c = Curve.const _ 0 := hz.2 _ hb
      obtain rfl : b = (c, e) :=
        Prod.ext (h1.trans hc.symm) (Option.some.inj (h2.symm.trans hf))
      exact hb
    · obtain rfl := Finset.card_le_one.1 hz.1 _ hb' _ hb
      exact ⟨hz.2 _ hb, hf⟩

/-- Off the boundary distinct cells give distinct values of the origin. -/
theorem eq_of_originHom_eq {f f' : ((representable.{0} a).obj K).obj L}
    (hf : f ∉ Set.range (((representableBoundaryι a).app K).app L))
    (h : ((originHom ha).app K).app L f = ((originHom ha).app K).app L f') : f = f' := by
  obtain ⟨e, he⟩ : ∃ e, DeltaN.cutCell (X := DeltaN.of.{0} K.unop) (Y := DeltaN.of a)
      (ULift.down (α := K.unop ⟶ a) f) (oneCell ha) = some e := by
    by_contra hne
    exact hf ((originHom_eq_empty_iff (ha := ha) f).1 (Labelled.ext
      (Finset.eq_empty_of_forall_notMem fun b hb => hne ⟨b.2, ((mem_originHom f).1 hb).2⟩)))
  have hb := (mem_originHom (ha := ha) (b := (Curve.const _ 0, e)) f).2 ⟨rfl, he⟩
  rw [h] at hb
  exact ULift.ext _ _ ((existsUnique_cutCell_oneCell ha e).unique he
    ((mem_originHom f').1 hb).2)

/-- **The configurations at the origin are the point with the cell of the origin glued along its
boundary.** -/
theorem isPushout_originConfigs (ha : ∀ i, (a i).len = 1) :
    IsPushout (toPointDiagram (representableBoundary a)) (representableBoundaryι a)
      (Local.Sub.lift (emptyHom d) (originConfigs d) mem_originConfigs_emptyHom)
      (Local.Sub.lift (originHom ha) (originConfigs d) mem_originConfigs_originHom) := by
  have w : ∀ K L (g : ((representableBoundary.{0} a).obj K).obj L),
      ((originHom ha).app K).app L (((representableBoundaryι a).app K).app L g) =
        Labelled.empty K.unop L.unop.len :=
    fun K L g => (originHom_eq_empty_iff _).2 ⟨g, rfl⟩
  refine Local.Sub.isPushout_of_app (NatTrans.ext (funext fun K => NatTrans.ext (funext fun L =>
    ConcreteCategory.hom_ext _ _ fun g => Subtype.ext (w K L g).symm))) fun K L => ?_
  have : Subsingleton (((pointDiagram d).obj K).obj L) :=
    inferInstanceAs (Subsingleton PUnit)
  have : Mono (((Local.Sub.lift (emptyHom d) (originConfigs d)
      mem_originConfigs_emptyHom).app K).app L) :=
    (mono_iff_injective _).2 fun x y _ => Subsingleton.elim x y
  refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ fun f f' hf hf' h => ?_
  · refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, fun g g' h => ?_, fun v f h => ?_⟩
    · exact ConcreteCategory.hom_ext _ _ fun g => Subtype.ext (w K L g).symm
    · exact Subtype.ext h.2
    · obtain ⟨g, hg⟩ := (originHom_eq_empty_iff (ha := ha) f).1 (congrArg Subtype.val h).symm
      exact ⟨g, Subsingleton.elim _ _, hg⟩
  · refine Set.eq_univ_of_forall fun ⟨z, hz⟩ => ?_
    rcases eq_empty_or_exists_originHom ha z hz with rfl | ⟨f, rfl⟩
    · exact Or.inl ⟨PUnit.unit, rfl⟩
    · exact Or.inr ⟨f, rfl⟩
  · exact eq_of_originHom_eq hf (congrArg Subtype.val h)

/-! ### Contracting the curves -/

variable {S : Local.Sub (labelled d)}
  (hS : ∀ {K L} (z : ((labelled d).obj K).obj L), S.Mem z ↔ Finset.card (Labelled.points z) ≤ 1)

include hS in
/-- The configurations at the origin have at most one curve. -/
theorem originConfigs_le : originConfigs d ≤ S :=
  fun _ _ z hz => (hS z).2 hz.1

/-- The curves sent to the origin. -/
def toOrigin (K : (Fin d → SimplexCategory)ᵒᵖ) :
    S.toDiagram.obj K ⟶ (originConfigs d).toDiagram.obj K where
  app L := ↾fun z => ⟨Labelled.mapCurves (fun _ => Curve.const _ 0) z.1 ((hS z.1).1 z.2),
    Labelled.card_mapCurves_le _, fun b hb => by
      obtain ⟨c, -, e⟩ := Labelled.mem_mapCurves.1 hb
      exact e.symm⟩
  naturality L L' f := by
    ext z
    exact Subtype.ext (Labelled.pull_mapCurves
      (F := fun _ => Curve.const _ 0) (F' := fun _ => Curve.const _ 0)
      (x := fun j => stdSimplex.vertex (f.unop.toOrderHom j))
      (fun _ => Curve.ext rfl) z.1 ((hS z.1).1 z.2)).symm

/-- The vertices of the interval along a simplex of it. -/
abbrev edgeVertices {L : SimplexCategoryᵒᵖ} (θ : (Δ[1] : SSet.{0}).obj L) :
    Fin (L.unop.len + 1) → Fin 2 :=
  (SSet.stdSimplex.objEquiv θ).toOrderHom

/-- Shrinking the curves, as a homotopy. -/
def shrinkConfigs (K : (Fin d → SimplexCategory)ᵒᵖ) :
    S.toDiagram.obj K ⊗ Δ[1] ⟶ S.toDiagram.obj K where
  app L := ↾fun (z : (S.toDiagram.obj K).obj L × (Δ[1] : SSet.{0}).obj L) =>
    ⟨Labelled.mapCurves (Curve.shrink fun j => ((edgeVertices z.2 j : ℕ) : ℝ)) z.1.1
      ((hS z.1.1).1 z.1.2), (hS _).2 (Labelled.card_mapCurves_le _)⟩
  naturality L L' f := by
    ext ⟨z, θ⟩
    exact Subtype.ext (Labelled.pull_mapCurves
      (fun c => Curve.pull_shrink _ (fun j => f.unop.toOrderHom j) c) z.1
      ((hS z.1).1 z.2)).symm

include hS in
/-- **The configurations at the origin include into those with at most one curve by weak
equivalences in each level.** -/
theorem isWeakEquivalence_originConfigs (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((Local.Sub.homOfLE (originConfigs_le hS)).app K) := by
  refine isWeakEquivalence_of_homotopyInverse _ (toOrigin hS K) ?_ ?_
  · refine congrArg HomotopyClass.mk (NatTrans.ext (funext fun L =>
      ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_))
    exact Labelled.mapCurves_eq_self (F := fun _ => Curve.const _ 0) z.2.1
      fun b hb => (z.2.2 b hb).symm
  · refine (HomotopyClass.mk_eq_of_homotopy
      { h := shrinkConfigs hS K
        h₀ := ?_
        h₁ := ?_
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          exact hx.elim }).symm
    · ext L z
      exact Subtype.ext (Labelled.mapCurves_eq_self ((hS z.1).1 z.2) fun b _ => b.1.shrink_zero)
    · ext L z
      refine Subtype.ext ?_
      change Labelled.mapCurves (Curve.shrink fun _ => ((1 : ℕ) : ℝ)) z.1 ((hS z.1).1 z.2) =
        Labelled.mapCurves (fun _ => Curve.const _ 0) z.1 ((hS z.1).1 z.2)
      congr 1
      exact funext fun c => c.shrink_one

end TangleGeneral.DimensionZero

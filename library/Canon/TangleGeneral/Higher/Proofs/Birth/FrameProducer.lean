import Canon.TangleGeneral.Higher.Proofs.Birth.FrameData
import Canon.TangleGeneral.Higher.Proofs.Birth.MarkStage
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightStage

/-!
# The frames of the straight move of a natural family with inflections

For a natural family over a part with charts of its members and inflections, the points of the fold
at the inflections are sources of labels, and natural frames of straight moves over their planes
with natural intervals which keep the part are a choice of frames, with the labels of the family
with moved marks at these points.  So are the magnified frames of natural data at the inflections,
which start at the end of the contraction along the axis about the inflections.

## Main definitions

* `TangleGeneral.Higher.inflectionSource`: the points of the fold at the inflections.
* `TangleGeneral.Higher.FrameChoice.ofInflection`: **the choice of given frames over them.**
* `TangleGeneral.Higher.FrameChoice.ofFrameData`: **that of data at the inflections.**

## Main results

* `TangleGeneral.Higher.FrameChoice.ofFrameData_join`: **what joins it to the move of the marks.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (LabelledSimplex pathStart points Labelled)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))}

section Point

variable {l m : ℕ} {K : Fin (k + (n + 1)) → ℕ}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l}
  (hn : 1 ≤ n) (hc : HasMemberCharts σ.toPBordSimplex p)
  (hex : ∀ s, ∃ Y, IsFoldInflection σ.toPBordSimplex s Y)

/-- **The points of the fold at the inflections.** -/
def inflectionSource : C(ExtSimplex l, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))) :=
  ⟨fun s ↦ euclid 0 _ ((0 : Fin 0 → ℝ),
      foldPoint σ.toPBordSimplex (foldInflection σ.toPBordSimplex s, s)),
    (euclid 0 _).continuous.comp
      (continuous_const.prodMk (hc.isSmooth_foldPoint_inflection hn hex).continuous)⟩

/-- They are points of the family. -/
theorem inflectionSource_mem (s : ExtSimplex l) :
    inflectionSource hn hc hex s ∈ fibre σ.M s :=
  euclid_foldPoint_mem (fun t ↦ foldInflection_mem_foldSet (hex t)) s

/-- They are the points over any inflections. -/
theorem inflectionSource_eq {s : ExtSimplex l} {Y : ℝ}
    (hY : IsFoldInflection σ.toPBordSimplex s Y) :
    inflectionSource hn hc hex s =
      euclid 0 _ ((0 : Fin 0 → ℝ), foldPoint σ.toPBordSimplex (Y, s)) := by
  rw [← hc.foldInflection_eq hn hY]
  rfl

/-- **They commute with maps of vertices.** -/
theorem inflectionSource_spatial (f : Fin (m + 1) → Fin (l + 1))
    {σ' : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K m}
    (hσ : σ' = σ.spatial f) (hc' : HasMemberCharts σ'.toPBordSimplex p)
    (hex' : ∀ s, ∃ Y, IsFoldInflection σ'.toPBordSimplex s Y) (s : ExtSimplex m) :
    inflectionSource hn hc' hex' s = inflectionSource hn hc hex (ExtSimplex.map f s) := by
  subst hσ
  show euclid 0 _ ((0 : Fin 0 → ℝ), _) = euclid 0 _ ((0 : Fin 0 → ℝ), _)
  rw [foldInflection_map (σ := σ.toPBordSimplex) rfl fun _ ↦ rfl,
    foldPoint_map (σ := σ.toPBordSimplex) rfl]

end Point

variable {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  {ι : Type} [Fintype ι] (S : SimplexData (Z : SSet))
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d)
  (hn : 1 ≤ n)
  (hc : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    HasMemberCharts (LabelledSimplex.toPBordSimplex (r.app L z)) p)
  (hex : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
    ∃ Y, IsFoldInflection (LabelledSimplex.toPBordSimplex (r.app L z)) s Y)
  (b : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → C(ExtSimplex L.unop.len, Mark k n))
  (hb : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len),
    b ((Z : SSet).map f z) s = b z (ExtSimplex.map f.unop.toOrderHom s))
  (I : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ∀ a, IntSimplex (d.unop a).len L.unop.len)
  (hI : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L),
    I ((Z : SSet).map f z) = fun a ↦ (I z a).spatial f.unop.toOrderHom)
  (α : TwistAction k (n + 1) (Mark k n))

/-- The family with the marks moved to the given ones. -/
abbrev markedFamily {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))
      (fun a ↦ (d.unop a).len) L.unop.len :=
  moveSource (b z) (fun _ ↦ 1) (r.app L z)

section Generic

variable {ax : Fin (k + n)}
  {R : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  (F : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → StraightFrame k n i L.unop.len)
  (hF : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L), IsStraightFrame (R z) (F z))
  (hFn : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len), (F ((Z : SSet).map f z)).fixed s.1 =
      (F z).fixed (ExtSimplex.map f.unop.toOrderHom s).1)
  (hsrc : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
    IsSourcePlane ((F z).plane s.1) ax (pathStart (markProj π (Mark k n))
      ((markedFamily r b z).label
        ⟨(inflectionSource hn (hc z) (hex z) s, s), inflectionSource_mem hn (hc z) (hex z) s⟩)))
  (hplaced : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    IsPlanePlaced (F z).centre (F z).plane ((F z).timedHeight ax w) (I z))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    frameGraph (hF z) (hplaced w z) α (markedFamily r b z)
      (inflectionSource hn (hc z) (hex z)) (inflectionSource_mem hn (hc z) (hex z)) (hsrc z) ∈
        Z.obj L)

include hb hI hFn hmem in
/-- **The choice of given frames**: natural frames over the planes of the points of the fold at
the inflections, with natural intervals, take the labels of the family with moved marks at these
points. -/
def FrameChoice.ofInflection : FrameChoice S ax fun D ↦ R (S.toSimplex D) where
  frame D := F (S.toSimplex D)
  intervals D := I (S.toSimplex D)
  source D := markedFamily r b (S.toSimplex D)
  point D := inflectionSource hn (hc (S.toSimplex D)) (hex (S.toSimplex D))
  point_mem D := inflectionSource_mem hn (hc (S.toSimplex D)) (hex (S.toSimplex D))
  isStraightFrame D := hF (S.toSimplex D)
  action := α
  isSource D := hsrc (S.toSimplex D)
  placed w D := hplaced w (S.toSimplex D)
  mem w D := hmem w (S.toSimplex D)
  congr h := ⟨by rw [h], by rw [h], fun s ↦ ⟨by rw [h], by rw [h]⟩⟩
  natural {L L'} f D := by
    rw [S.toSimplex_comap]
    have hσ : r.app L' ((Z : SSet).map f (S.toSimplex D)) =
        (r.app L (S.toSimplex D) : LabelledSimplex _ _ _).spatial f.unop.toOrderHom :=
      ConcreteCategory.congr_hom (r.naturality f) _
    refine ⟨hI f _, ?_, fun s ↦ ⟨inflectionSource_spatial hn (hc _) (hex _) f.unop.toOrderHom hσ
      (hc _) (hex _) s, hFn f _ s⟩⟩
    show moveSource _ _ _ = _
    rw [hσ]
    exact moveSource_spatial _ _ f.unop.toOrderHom (fun _ ↦ 1) _ (hb f _)

end Generic

section Data

variable {ax : Fin (k + n)} {hi : i + 1 ≤ n} {A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {D : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ExtSimplex L.unop.len → BirthPoint k n}
  {g : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {μ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ExtSimplex L.unop.len → ℝ}
  (h : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    IsFrameData ax hi A p (r.app L z) (b z) (D z) (g z) (μ z))
  (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len),
    D ((Z : SSet).map f z) s = D z (ExtSimplex.map f.unop.toOrderHom s) ∧
      (∀ Y, g ((Z : SSet).map f z) (Y, s.1) =
        g z (Y, (ExtSimplex.map f.unop.toOrderHom s).1)) ∧
      μ ((Z : SSet).map f z) s = μ z (ExtSimplex.map f.unop.toOrderHom s))
  (hax : (ax : ℕ) + 1 = k + n)

variable
  (hplaced : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    let F := inflectionFrame ax hi A (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)
    IsPlanePlaced F.centre F.plane (F.timedHeight ax w) (I z))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    frameGraph ((h z).isStraightFrame hn) (hplaced w z) α (markedFamily r b z)
      (inflectionSource hn (h z).hasMemberCharts (h z).exists_inflection)
      (inflectionSource_mem hn (h z).hasMemberCharts (h z).exists_inflection)
      ((h z).isSource hn hax) ∈ Z.obj L)

include hb hI hnat hmem in
/-- **The choice of the magnified frames of data at the inflections.** -/
def FrameChoice.ofFrameData :
    FrameChoice S ax fun E ↦ birthSlopeAt ax hi (D (S.toSimplex E)) A :=
  FrameChoice.ofInflection S r hn (fun z ↦ (h z).hasMemberCharts)
    (fun z ↦ (h z).exists_inflection) b hb I hI α
    (fun z ↦
      inflectionFrame ax hi A (LabelledSimplex.toPBordSimplex (r.app _ z)) (D z) (g z) (μ z))
    (fun z ↦ (h z).isStraightFrame hn)
    (fun {L L'} f z s ↦ by
      have hσ : r.app L' ((Z : SSet).map f z) =
          (r.app L z : LabelledSimplex _ _ _).spatial f.unop.toOrderHom :=
        ConcreteCategory.congr_hom (r.naturality f) _
      exact inflectionFrame_fixed_map ax hi A (by rw [hσ]; rfl) (fun t ↦ by rw [hσ]; rfl)
        (hnat f z s).1 (hnat f z s).2.1 (hnat f z s).2.2)
    (fun z ↦ (h z).isSource hn hax) hplaced hmem

/-- **What joins it to the move of the marks**: where `ζ` are inflections and the profiles are the
values along the fold over the span, the frames start at the end of the contraction along the axis
about them, with the points of the fold there. -/
theorem FrameChoice.ofFrameData_join {L : SimplexCategoryᵒᵖ} (E : S.Data L)
    {J : ∀ a, IntSimplex (d.unop a).len L.unop.len} {ζ : (Fin (L.unop.len + 1) → ℝ) → ℝ}
    (hζ : ∀ s : ExtSimplex L.unop.len,
      IsFoldInflection (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E))) s (ζ s.1))
    (hprof : ∀ s : ExtSimplex L.unop.len,
      ∀ Y ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
        Y ∈ foldSet (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E))) s ∧
          g (S.toSimplex E) (Y, s.1) =
            foldValue (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E))) (Y, s)) :
    let C := FrameChoice.ofFrameData S r hn b hb I hI α h hnat hax hplaced hmem
    IsAlongEnd p (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E))) ζ (C.frame E).centre
        (C.frame E).plane ((C.frame E).timedHeight ax fun _ ↦ 0) J ∧
      ∀ s : ExtSimplex L.unop.len, C.point E s = euclid 0 _ ((0 : Fin 0 → ℝ),
        foldPoint (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E))) (ζ s.1, s)) :=
  ⟨(h _).isAlongEnd hn hax hζ hprof,
    fun s ↦ inflectionSource_eq hn (h _).hasMemberCharts (h _).exists_inflection (hζ s)⟩

end Data

end TangleGeneral.Higher

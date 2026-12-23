import Canon.Lemmas.Bordism.Higher.TautologicalBundle
import Canon.TangleGeneral.DimensionZero.Proofs.Forget
import Canon.TangleGeneral.Labels.Proofs.Point
import Canon.TangleGeneral.Slices.Proofs.LabelledZero.ColouredSpread

/-!
# The coloured configuration of a labelled tangle of dimension zero

In dimension zero the Grassmannian of normal planes is a point, so a tangle with labels in `P` is
a finite set of sections with a continuous map to `P` on each.  Forgetting the intervals and
restricting to the standard simplex gives a map of diagrams to coloured configurations, which
keeps empty tangles and sends a labelled point to the coloured point.  Intervals together with a
coloured spread configuration that fits them give back a labelled tangle.

## Main definitions

* `TangleGeneral.DimensionZero.underTang`: the framed tangle under a labelled one.
* `TangleGeneral.DimensionZero.toColouredSpread`: the coloured sections of a labelled tangle.
* `TangleGeneral.DimensionZero.ofColouredSpread`: a labelled tangle from fitting intervals.
* `TangleGeneral.DimensionZero.toColoured a`: the map to coloured configurations.

## Main results

* `TangleGeneral.DimensionZero.toColouredSpread_ofColouredSpread`,
  `TangleGeneral.DimensionZero.eq_of_toColouredSpread_eq`: intervals and coloured sections are
  the same as a labelled tangle.
* `TangleGeneral.DimensionZero.toColoured_empty`: the values at the empty tangles.
-/

open CategoryTheory Simplicial Opposite InfinityCat HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex emptyLabelled points)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionZero

variable {P : Type} [TopologicalSpace P] {k l m : ℕ} {K K' : Fin (k + 0) → SimplexCategory}
  {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0))))}

/-- The Grassmannian of normal planes of dimension zero is a point. -/
theorem subsingleton_normalPlanes (k : ℕ) :
    Subsingleton (RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0)))) :=
  RealGrassmannian.subsingleton_of_finrank_eq (by simp)

/-- The framed tangle under a labelled tangle of dimension zero, with its only framing. -/
def underTang (σ : LabelledSimplex a (fun i ↦ (K i).len) l) :
    TangSimplex 0 k 0 (fun i ↦ (K i).len) l where
  toPBordSimplex := σ.toPBordSimplex
  framing s :=
    { isSubmanifold := σ.isSubmanifold s
      toFun := fun _ _ ↦ basePoint 0 k 0
      continuous_toFun := continuous_const
      map_zero := fun x ↦ (congrArg RealGrassmannian.toSubmodule
        ((subsingleton_normalPlanes k).elim _ _)).trans (σ.toSubmodule_label ⟨(x.1, s), x.2⟩)
      map_one := fun _ ↦ Submodule.range_starProjection _ }
  continuous_framing := continuous_const

/-- The point of a curve over a parameter, in Euclidean space. -/
def curvePoint {d : ℕ} (p : ExtCurve d l) :
    C(ExtSimplex l, EuclideanSpace ℝ (Fin 0 ⊕ Fin d) × ExtSimplex l) where
  toFun s := (WithLp.toLp 2 (Sum.elim 0 (p.toFun s)), s)
  continuous_toFun := ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ i.rec
    (fun i ↦ i.elim0) fun j ↦ (continuous_apply j).comp p.continuous)).prodMk continuous_id

/-- A point of Euclidean space with the box coordinates of a curve is the point of the curve. -/
theorem eq_curvePoint {d : ℕ} {q : EuclideanSpace ℝ (Fin 0 ⊕ Fin d) × ExtSimplex l}
    {p : ExtCurve d l} (h : (fun j ↦ q.1 (Sum.inr j)) = p.toFun q.2) :
    q = curvePoint p q.2 := by
  refine Prod.ext ?_ rfl
  ext (i | j)
  · exact i.elim0
  · exact congrFun h j

/-- The colour of a section: the label at its points. -/
def sectionColour (σ : LabelledSimplex a (fun i ↦ (K i).len) l) (p : ExtCurve (k + 0) l)
    (hp : p ∈ sections (underTang σ)) : C(ExtSimplex l, P) :=
  σ.label.comp ⟨fun s ↦ ⟨curvePoint p s, mem_sections.1 hp s⟩,
    (curvePoint p).continuous.subtype_mk _⟩

open Classical in
/-- The coloured spread configuration of a labelled tangle: its sections with their cells and
labels. -/
def toColouredSpread (σ : LabelledSimplex a (fun i ↦ (K i).len) l) : ColouredSpread P K l where
  points := (toSpread (underTang σ)).points.attach.image fun b ↦
    (sectionColour σ b.1.1 (mem_toSpread.1 b.2).fst, b.1)
  eq_of_toFun_eq x₁ h₁ y₁ h₂ s h := by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 h₂
    rw [Subtype.ext ((toSpread (underTang σ)).eq_of_toFun_eq _ x.2 _ y.2 s h)]
  lt_of_cell_lt x₁ h₁ y₁ h₂ i h s := by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 h₂
    exact (toSpread (underTang σ)).lt_of_cell_lt _ x.2 _ y.2 i h s

/-- Without labels the coloured configuration is the spread configuration of the tangle. -/
theorem uncolour_toColouredSpread (σ : LabelledSimplex a (fun i ↦ (K i).len) l) :
    (toColouredSpread σ).uncolour = toSpread (underTang σ) := by
  classical
  refine Spread.ext ?_
  simp only [ColouredSpread.uncolour, toColouredSpread, Finset.image_image]
  exact Finset.attach_image_val

/-- The colour of a curve is the label at its points. -/
theorem colour_eq_label {σ : LabelledSimplex a (fun i ↦ (K i).len) l} {u : C(ExtSimplex l, P)}
    {b : ExtCurve (k + 0) l × DeltaN.Cell K} (h : (u, b) ∈ (toColouredSpread σ).points)
    (s : ExtSimplex l) (q : points σ.M) (hq : q.1 = curvePoint b.1 s) : u s = σ.label q := by
  classical
  obtain ⟨x, -, e⟩ := Finset.mem_image.1 h
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
  exact σ.label_congr hq.symm

/-- A labelled tangle is determined by its intervals and its coloured configuration. -/
theorem eq_of_toColouredSpread_eq {σ τ : LabelledSimplex a (fun i ↦ (K i).len) l}
    (hI : σ.I = τ.I) (h : toColouredSpread σ = toColouredSpread τ) : σ = τ := by
  have hu : underTang σ = underTang τ := eq_of_toSpread_eq hI
    (by rw [← uncolour_toColouredSpread, ← uncolour_toColouredSpread, h])
  refine LabelledSimplex.ext_label (congrArg TangSimplex.toPBordSimplex hu) fun q hq hq' ↦ ?_
  obtain ⟨p, hp, hpq⟩ := (mem_iff_exists_sections (σ := underTang σ)).1 hq
  have hb : (p, sectionCell ⟨p, hp⟩) ∈ (toColouredSpread σ).uncolour.points := by
    rw [uncolour_toColouredSpread]
    exact mem_toSpread.2 ⟨hp, rfl⟩
  obtain ⟨u, hu⟩ := ColouredSpread.mem_uncolour.1 hb
  exact (colour_eq_label hu q.2 ⟨q, hq⟩ (eq_curvePoint hpq)).symm.trans
    (colour_eq_label (h ▸ hu) q.2 ⟨q, hq'⟩ (eq_curvePoint hpq))

section OfColouredSpread

variable (I : ∀ i, IntSimplex (K i).len l) (τ : ColouredSpread P K l) (hτ : τ.uncolour.Fits I)

/-- Every point of the tangle of a coloured configuration is on one of its curves. -/
theorem exists_curve (q : points (ofSpread I τ.uncolour hτ).M) :
    ∃ x ∈ τ.points, (fun j ↦ q.1.1 (Sum.inr j)) = x.2.1.toFun q.1.2 := by
  classical
  obtain ⟨p, hp, hpq⟩ := q.2
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨u, hu⟩ := ColouredSpread.mem_uncolour.1 hb
  exact ⟨_, hu, hpq⟩

/-- The label of a point of the tangle: the colour of its curve at its parameter. -/
def curveColour (q : points (ofSpread I τ.uncolour hτ).M) : P :=
  (exists_curve I τ hτ q).choose.1 q.1.2

/-- On a curve the label is the colour of this curve. -/
theorem curveColour_eq {x : C(ExtSimplex l, P) × (ExtCurve (k + 0) l × DeltaN.Cell K)}
    (hx : x ∈ τ.points) (q : points (ofSpread I τ.uncolour hτ).M)
    (hq : (fun j ↦ q.1.1 (Sum.inr j)) = x.2.1.toFun q.1.2) :
    curveColour I τ hτ q = x.1 q.1.2 := by
  obtain ⟨hmem, he⟩ := (exists_curve I τ hτ q).choose_spec
  rw [curveColour, τ.eq_of_toFun_eq _ hmem _ hx q.1.2 (he.symm.trans hq)]

/-- The label is continuous: it is the colour on each of finitely many closed sheets. -/
theorem continuous_curveColour : Continuous (curveColour I τ hτ) := by
  refine LocallyFinite.continuous
    (f := fun x : τ.points ↦
      {q | (fun j ↦ q.1.1 (Sum.inr j)) = x.1.2.1.toFun q.1.2})
    (locallyFinite_of_finite _) (Set.eq_univ_of_forall fun q ↦ ?_) (fun x ↦ ?_) fun x ↦ ?_
  · obtain ⟨x, hx, e⟩ := exists_curve I τ hτ q
    exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, e⟩
  · exact isClosed_eq (continuous_pi fun j ↦ (continuous_apply (Sum.inr j)).comp
      ((PiLp.continuous_ofLp 2 _).comp (continuous_fst.comp continuous_subtype_val)))
      (x.1.2.1.continuous.comp (continuous_snd.comp continuous_subtype_val))
  · exact (x.1.1.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn.congr
      fun q hq ↦ curveColour_eq I τ hτ x.2 q hq

variable (a) in
/-- The labelled tangle with given intervals and the coloured curves of a configuration that
fits them. -/
def ofColouredSpread : LabelledSimplex a (fun i ↦ (K i).len) l where
  toPBordSimplex := (ofSpread I τ.uncolour hτ).toPBordSimplex
  isSubmanifold s := ((ofSpread I τ.uncolour hτ).framing s).isSubmanifold
  label := ⟨curveColour I τ hτ, continuous_curveColour I τ hτ⟩
  toSubmodule_label q :=
    (congrArg RealGrassmannian.toSubmodule ((subsingleton_normalPlanes k).elim _ _)).trans
      (((ofSpread I τ.uncolour hτ).framing q.1.2).map_zero ⟨q.1.1, q.2⟩)

/-- The labelled tangle of fitting intervals and a coloured configuration has this
configuration. -/
theorem toColouredSpread_ofColouredSpread :
    toColouredSpread (ofColouredSpread a I τ hτ) = τ := by
  have hu : (toColouredSpread (ofColouredSpread a I τ hτ)).uncolour = τ.uncolour := by
    rw [uncolour_toColouredSpread, show underTang (ofColouredSpread a I τ hτ) =
      ofSpread I τ.uncolour hτ from TangSimplex.eq_of_toPBordSimplex_eq rfl]
    exact toSpread_ofSpread I τ.uncolour hτ
  refine ColouredSpread.ext_uncolour hu fun b u v hu' hv ↦ ContinuousMap.ext fun s ↦ ?_
  have hp : b.1 ∈ sections (underTang (ofColouredSpread a I τ hτ)) :=
    (mem_toSpread.1 (uncolour_toColouredSpread (ofColouredSpread a I τ hτ) ▸
      ColouredSpread.mem_uncolour.2 ⟨u, hu'⟩)).fst
  exact (colour_eq_label hu' s ⟨curvePoint b.1 s, mem_sections.1 hp s⟩ rfl).trans
    (curveColour_eq I τ hτ hv ⟨curvePoint b.1 s, mem_sections.1 hp s⟩ rfl)

end OfColouredSpread

/-- Forgetting the intervals commutes with restriction along maps of simplices. -/
theorem toColouredSpread_spatial (σ : LabelledSimplex a (fun i ↦ (K i).len) l)
    (f : Fin (m + 1) → Fin (l + 1)) :
    toColouredSpread (σ.spatial f) = (toColouredSpread σ).spatial f := by
  refine ColouredSpread.ext_uncolour ?_ fun b u v hu hv ↦ ContinuousMap.ext fun s ↦ ?_
  · rw [ColouredSpread.uncolour_spatial, uncolour_toColouredSpread, uncolour_toColouredSpread,
      ← toSpread_spatial]
    exact congrArg toSpread (TangSimplex.eq_of_toPBordSimplex_eq rfl)
  · obtain ⟨⟨w, c, p⟩, hc, e⟩ := ColouredSpread.mem_spatial.1 hv
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    have hp : c.spatial f ∈ sections (underTang (σ.spatial f)) :=
      (mem_toSpread.1 (uncolour_toColouredSpread (σ.spatial f) ▸
        ColouredSpread.mem_uncolour.2 ⟨u, hu⟩)).fst
    refine (colour_eq_label hu s ⟨curvePoint (c.spatial f) s, mem_sections.1 hp s⟩ rfl).trans ?_
    exact (colour_eq_label hc (ExtSimplex.map f s)
      ⟨((curvePoint (c.spatial f) s).1, ExtSimplex.map f s), mem_sections.1 hp s⟩ rfl).symm

/-- Forgetting the intervals and restricting to the standard simplex turns a choice of intervals
into the relabelling of cells. -/
theorem restrict_toColouredSpread_reindex (g : K' ⟶ K)
    (σ : LabelledSimplex a (fun i ↦ (K i).len) l) :
    (toColouredSpread (σ.reindex fun i ↦ (g i).toOrderHom :
        LabelledSimplex a (fun i ↦ (K' i).len) l)).restrict =
      (toColouredSpread σ).restrict.reindex g := by
  let σ' : LabelledSimplex a (fun i ↦ (K' i).len) l := σ.reindex fun i ↦ (g i).toOrderHom
  refine Coloured.ext_uncolour ?_ fun b u v hu hv ↦ ContinuousMap.ext fun t ↦ ?_
  · rw [Coloured.uncolour_reindex, ColouredSpread.uncolour_restrict,
      ColouredSpread.uncolour_restrict, uncolour_toColouredSpread, uncolour_toColouredSpread,
      ← restrict_toSpread_reindex g]
    exact congrArg (fun T ↦ (toSpread T).restrict) (TangSimplex.eq_of_toPBordSimplex_eq rfl)
  · obtain ⟨⟨u', c', p'⟩, hc', e'⟩ := ColouredSpread.mem_restrict.1 (show (u, b) ∈
      (toColouredSpread σ').restrict.points from hu)
    obtain ⟨q, hq, -⟩ := Coloured.mem_reindex.1 hv
    obtain ⟨⟨v', c, p⟩, hc, e⟩ := ColouredSpread.mem_restrict.1 hq
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e'
    obtain ⟨rfl, e⟩ := Prod.ext_iff.1 e
    have hp : c' ∈ sections (underTang σ') :=
      (mem_toSpread.1 (uncolour_toColouredSpread σ' ▸
        ColouredSpread.mem_uncolour.2 ⟨u', hc'⟩)).fst
    let s := ExtCurve.extPoint t
    have hcc : c.toFun s = c'.toFun s :=
      congrArg (fun γ : Curve (k + 0) l ↦ γ.toFun t) (congrArg Prod.fst e)
    refine (colour_eq_label hc' s ⟨curvePoint c' s, mem_sections.1 hp s⟩ rfl).trans
      (colour_eq_label hc s ⟨curvePoint c' s, (mem_sections.1 hp s).1⟩ ?_).symm
    exact eq_curvePoint (q := curvePoint c' s) hcc.symm

variable (a) in
/-- Forgetting intervals, as a map of simplicial sets at a multi-index. -/
def toColouredSpreadHom (K : Fin (k + 0) → SimplexCategory) :
    (Labels.Labelled a).obj (op K) ⟶ colouredSpread P K where
  app L := TypeCat.ofHom fun σ ↦ toColouredSpread σ
  naturality L L' f := by
    ext σ : 3
    exact toColouredSpread_spatial σ f.unop.toOrderHom

variable (a) in
/-- **The map from labelled tangles of dimension zero to coloured configurations**: forget the
intervals and restrict to the standard simplex. -/
def toColoured : Labels.Labelled a ⟶ coloured P (k + 0) where
  app K := toColouredSpreadHom a K.unop ≫ colouredRestrict P K.unop
  naturality K K' g := by
    ext L σ : 4
    exact restrict_toColouredSpread_reindex g.unop σ

/-- The empty tangles go to the configuration without points. -/
theorem toColoured_empty (K : (Fin (k + 0) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (I : ((IntN (k + 0)).obj K).obj L) :
    ((toColoured a).app K).app L (((emptyLabelled a).app K).app L I) =
      Coloured.empty P K.unop L.unop.len := by
  refine Coloured.ext (Finset.eq_empty_of_forall_notMem fun x hx ↦ ?_)
  obtain ⟨⟨u, b⟩, hu, -⟩ := ColouredSpread.mem_restrict.1 hx
  let σ : LabelledSimplex a (fun i ↦ (K.unop i).len) L.unop.len := LabelledSimplex.empty a I
  have hp : b.1 ∈ sections (underTang σ) :=
    (mem_toSpread.1 (uncolour_toColouredSpread σ ▸
      ColouredSpread.mem_uncolour.2 ⟨u, hu⟩)).fst
  exact (mem_sections.1 hp (ExtSimplex.vertex 0)).elim

end TangleGeneral.DimensionZero

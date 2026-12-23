import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.BoundaryChart
import Canon.Other.Proofs.Lemmas.Skein.Stated.Circle
import Canon.Other.Proofs.Lemmas.Skein.TangleMap
import Canon.Other.Proofs.Lemmas.Skein.TangleSupport

/-!
# Inserting tangles of the half plane into a free column at a boundary edge

Let a positive half plane chart and an interval of heights be such that a stated tangle stays away
from the column over the range of the chart and has no end over that edge at these heights. Then
every stated tangle over the half plane can be moved into the column and added to the tangle.
Isotopies and the relations over the half plane give such over the surface.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The union of two tangles of which the first avoids a set containing the second, provided ends
over one boundary edge differ in height. -/
lemma IsTangleBand.append_of_disjoint {n m n' m' : ℕ} {loop : Fin n → ℝ → FramedPoint F}
    {arc : Fin m → ℝ → FramedPoint F} {loop' : Fin n' → ℝ → FramedPoint F}
    {arc' : Fin m' → ℝ → FramedPoint F} (h : IsTangleBand loop arc)
    (h' : IsTangleBand loop' arc') (U : Set (F × ℝ)) (hl : ∀ i t, (loop i t).proj ∉ U)
    (ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (arc i t).proj ∉ U)
    (hl' : ∀ i t, (loop' i t).proj ∈ U) (ha' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (arc' i t).proj ∈ U)
    (he : ∀ p q i b, SameBoundaryEdge (arc' p (endTime q)).proj.1 (arc i (endTime b)).proj.1 →
        (arc' p (endTime q)).height ≠ (arc i (endTime b)).height) :
    IsTangleBand (Fin.append loop loop') (Fin.append arc arc') := by
  have ne : ∀ {x y : F × ℝ}, x ∉ U → y ∈ U → x ≠ y := fun hx hy e => hx (e ▸ hy)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ((⟨n, loop, h.loops⟩ : FramedLink thickeningModel (F × ℝ)).union ⟨n', loop', h'.loops⟩
      (Set.disjoint_left.2 fun x hx hx' => ?_)).isFramedLinkBand
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    obtain ⟨j, u, e⟩ := FramedLink.mem_image.1 hx'
    exact ne (hl i t) (hl' j u) e.symm
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      simp only [Fin.append_left, Fin.append_right]
    exacts [h.smooth i, h'.smooth i]
  · intro i j s hs t ht e
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] at e
    · obtain ⟨rfl, rfl⟩ := h.injective _ _ s hs t ht e
      exact ⟨rfl, rfl⟩
    · exact absurd e (ne (ha _ s hs) (ha' _ t ht))
    · exact absurd e.symm (ne (ha _ t ht) (ha' _ s hs))
    · obtain ⟨rfl, rfl⟩ := h'.injective _ _ s hs t ht e
      exact ⟨rfl, rfl⟩
  · intro i j s t ht e
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] at e
    · exact h.disjoint _ _ s t ht e
    · exact ne (hl _ s) (ha' _ t ht) e
    · exact ne (ha _ t ht) (hl' _ s) e.symm
    · exact h'.disjoint _ _ s t ht e
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      simp only [Fin.append_left, Fin.append_right]
    exacts [h.loop_height i, h'.loop_height i]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      simp only [Fin.append_left, Fin.append_right]
    exacts [h.arc_height i, h'.arc_height i]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      simp only [Fin.append_left, Fin.append_right]
    exacts [h.loop_interior i, h'.loop_interior i]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      simp only [Fin.append_left, Fin.append_right]
    exacts [h.arc_interior i, h'.arc_interior i]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      simp only [Fin.append_left, Fin.append_right]
    exacts [h.end_boundary i, h'.end_boundary i]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      simp only [Fin.append_left, Fin.append_right]
    exacts [h.transverse i, h'.transverse i]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      simp only [Fin.append_left, Fin.append_right]
    exacts [h.independent i, h'.independent i]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      simp only [Fin.append_left, Fin.append_right]
    exacts [h.vertical i, h'.vertical i]
  · rintro ⟨i, b⟩ ⟨j, b'⟩ hpq hedge
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] at hedge ⊢
    · exact h.heights_ne (_, b) (_, b') (fun e => hpq (by cases e; rfl)) hedge
    · exact (he _ b' _ b
        ((connectedComponentIn_eq hedge).subset
            (mem_connectedComponentIn (h.end_boundary _ b)))).symm
    · exact he _ b _ b' hedge
    · exact h'.heights_ne (_, b) (_, b') (fun e => hpq (by cases e; rfl)) hedge

namespace IsPositiveHalfPlaneChart

variable {o : ManifoldOrientation (𝓡∂ 2) F} {f : EuclideanHalfSpace 2 → F}

/-- A positive half plane chart preserves orientations. -/
lemma isOrientationPreserving (hf : IsPositiveHalfPlaneChart o f) :
    IsOrientationPreserving (ManifoldOrientation.halfSpace 2) o f := fun p => by
  refine (preservesOrientationAt_or_neg (hf.bijective_differential p)).resolve_right fun h => ?_
  obtain ⟨h', hiff⟩ := h
  exact (hf.2.2 p).not_neg ((hiff _).1
    ((isPositiveFrame_pair (g := fun j => EuclideanSpace.single j (1 : ℝ)) rfl rfl).2
      (by simp [SmoothDisc.cross])))

/-- A map into the half plane followed by a positive chart carries positive frames to positive
frames. -/
lemma isPositiveFrame_comp (hf : IsPositiveHalfPlaneChart o f) {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] {g : M → EuclideanHalfSpace 2} {p : M}
    (hg : MDifferentiableAt J (𝓡∂ 2) g p)
    {v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) → E}
    (h : IsPositiveFrame ((ManifoldOrientation.halfSpace 2).orient (g p))
      fun i => differential J (𝓡∂ 2) g p (v i)) :
    IsPositiveFrame (o.orient (f (g p))) fun i => differential J (𝓡∂ 2) (f ∘ g) p (v i) := by
  obtain ⟨h', hiff⟩ := hf.isOrientationPreserving (g p)
  refine (congrArg (IsPositiveFrame (o.orient (f (g p)))) (funext fun i => ?_)).mp ((hiff _).1 h)
  exact (congrArg (fun L => L (v i))
    (mfderiv_comp p (hf.2.1.mdifferentiableAt (by simp)) hg)).symm

/-- A chart of the half plane in itself followed by a chart is a chart. -/
lemma comp {g : EuclideanHalfSpace 2 → EuclideanHalfSpace 2} (hf : IsPositiveHalfPlaneChart o f)
    (hg : IsPositiveHalfPlaneChart (ManifoldOrientation.halfSpace 2) g) :
    IsPositiveHalfPlaneChart o (f ∘ g) :=
  ⟨hf.1.comp hg.1, hf.2.1.comp hg.2.1,
    fun p => hf.isPositiveFrame_comp (hg.2.1.mdifferentiableAt (by simp)) (hg.2.2 p)⟩

/-- A plane chart of the half plane followed by a chart is a plane chart. -/
lemma comp_planeChart {g : EuclideanSpace ℝ (Fin 2) → EuclideanHalfSpace 2}
    (hf : IsPositiveHalfPlaneChart o f)
    (hg : IsPositivePlaneChart (ManifoldOrientation.halfSpace 2) g) :
    IsPositivePlaneChart o (f ∘ g) :=
  ⟨hf.1.comp hg.1, hf.2.1.comp hg.2.1,
    fun p => hf.isPositiveFrame_comp (hg.2.1.mdifferentiableAt (by simp)) (hg.2.2 p)⟩

/-- A chart carries interior points to interior points. -/
lemma isInteriorPoint (hf : IsPositiveHalfPlaneChart o f) {p : EuclideanHalfSpace 2}
    (hp : (𝓡∂ 2).IsInteriorPoint p) : (𝓡∂ 2).IsInteriorPoint (f p) :=
  StatedCharacter.isInteriorPoint_of_isPositiveFrame (hf.2.1.mdifferentiableAt (by simp))
    (hf.2.2 p) hp

/-- The boundary points in the range of a chart come from the edge. -/
lemma isBoundaryPoint_iff (hf : IsPositiveHalfPlaneChart o f) {p : EuclideanHalfSpace 2} :
    (𝓡∂ 2).IsBoundaryPoint (f p) ↔ (𝓡∂ 2).IsBoundaryPoint p := by
  refine ⟨fun h => ?_, fun h => hf.isBoundaryPoint ((isBoundaryPoint_halfPlane p).1 h)⟩
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint] at h ⊢
  exact fun hi => h (hf.isInteriorPoint hi)

/-- A vector across the edge stays across the boundary. -/
lemma apply_zero_ne_zero (hf : IsPositiveHalfPlaneChart o f) {p : EuclideanHalfSpace 2}
    (hp : (𝓡∂ 2).IsBoundaryPoint p) {v : EuclideanSpace ℝ (Fin 2)} (hv : v 0 ≠ 0) :
    (differential (𝓡∂ 2) (𝓡∂ 2) f p v : EuclideanSpace ℝ (Fin 2)) 0 ≠ 0 := by
  intro h0
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    differential (𝓡∂ 2) (𝓡∂ 2) f p
  set w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hw0 : w 0 = 0 := by simp [w]
  have hw : D w 0 = 0 := mfderiv_apply_zero_of_isBoundaryPoint
    (hf.2.1.mdifferentiableAt (by simp)) hp (hf.isBoundaryPoint_iff.2 hp) w hw0
  have hw1 : D w 1 ≠ 0 := fun h1 => by
    have : D w = D 0 := by
      rw [map_zero]
      ext i
      fin_cases i <;> assumption
    simpa [w] using congrArg (· 1) ((hf.bijective_differential p).injective this)
  have e : D v = D ((D v 1 / D w 1) • w) := by
    rw [map_smul]
    ext i
    fin_cases i <;> simp [h0, hw, hw1]
  exact hv (by simpa [hw0] using congrArg (· 0) ((hf.bijective_differential p).injective e))

end IsPositiveHalfPlaneChart

/-- The map of the thickened half plane into the column over a chart at the heights between
`c - r` and `c + r`. -/
def insertMap (f : EuclideanHalfSpace 2 → F) (c r : ℝ) (y : EuclideanHalfSpace 2 × ℝ) : F × ℝ :=
  (f y.1, 2 * r * y.2 + (c - r))

/-- A framed point moved into a column. -/
def insertPoint (f : EuclideanHalfSpace 2 → F) (c r : ℝ) :
    FramedPoint (EuclideanHalfSpace 2) → FramedPoint F :=
  tangentMap thickeningModel thickeningModel (insertMap f c r)

/-- A positive half plane chart and an interval of heights such that the tangle `β` avoids the
column over the range of the chart and has no end over its edge at these heights. -/
structure IsFreeColumn (o : ManifoldOrientation (𝓡∂ 2) F) (f : EuclideanHalfSpace 2 → F)
    (c r : ℝ) (β : StatedTangle F) : Prop where
  chart : IsPositiveHalfPlaneChart o f
  pos : 0 < r
  low : 0 ≤ c - r
  high : c + r ≤ 1
  free : ∀ p, ∀ z ∈ Ioo (c - r) (c + r), (f p, z) ∉ β.image
  gap : IsHeightGap (f (halfPlanePoint 0)) c r β.support

namespace IsFreeColumn

variable {o : ManifoldOrientation (𝓡∂ 2) F} {f : EuclideanHalfSpace 2 → F} {c r : ℝ}
  {β : StatedTangle F}

lemma contMDiff_insertMap (h : IsFreeColumn o f c r β) :
    ContMDiff thickeningModel thickeningModel ∞ (insertMap f c r) :=
  (h.chart.2.1.comp contMDiff_fst).prodMk
    (((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff.comp contMDiff_snd)

lemma mfderiv_insertMap (h : IsFreeColumn o f c r β) (y : EuclideanHalfSpace 2 × ℝ)
    (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    mfderiv thickeningModel thickeningModel (insertMap f c r) y v =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) f y.1 v.1, 2 * r * v.2) := by
  have hz : HasFDerivAt (fun z : ℝ => 2 * r * z + (c - r)) ((2 * r) • ContinuousLinearMap.id ℝ ℝ)
      y.2 := ((hasFDerivAt_id y.2).const_mul (2 * r)).add_const (c - r)
  have hd : HasMFDerivAt thickeningModel thickeningModel (insertMap f c r) y _ :=
    (HasMFDerivAt.comp y (h.chart.2.1.mdifferentiableAt (by simp)).hasMFDerivAt
      (hasMFDerivAt_fst y)).prodMk (HasMFDerivAt.comp y hz.hasMFDerivAt (hasMFDerivAt_snd y))
  rw [hd.mfderiv]
  rfl

lemma vector_insertPoint (h : IsFreeColumn o f c r β) (q : FramedPoint (EuclideanHalfSpace 2)) :
    (insertPoint f c r q).vector =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) f q.proj.1 q.vector.1, 2 * r * q.vector.2) :=
  h.mfderiv_insertMap q.proj q.vector

omit [IsManifold (𝓡∂ 2) ∞ F] in
lemma proj_insertPoint (f : EuclideanHalfSpace 2 → F) (c r : ℝ)
    (q : FramedPoint (EuclideanHalfSpace 2)) :
    (insertPoint f c r q).proj = insertMap f c r q.proj := rfl

lemma injective_insertMap (h : IsFreeColumn o f c r β) : Injective (insertMap f c r) := by
  rintro ⟨p, z⟩ ⟨p', z'⟩ e
  obtain ⟨e₁, e₂⟩ := Prod.mk_inj.1 e
  have e₃ : 2 * r * z = 2 * r * z' := add_right_cancel e₂
  exact Prod.ext (h.chart.1.injective e₁) (mul_left_cancel₀ (by linarith [h.pos]) e₃)

lemma height_mem (h : IsFreeColumn o f c r β) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    2 * r * z + (c - r) ∈ Ioo (c - r) (c + r) := by
  constructor <;> nlinarith [h.pos, hz.1, hz.2]

/-- The image of a tangle over the half plane in the column is a tangle. -/
lemma isTangleBand_insertPoint (h : IsFreeColumn o f c r β) {n m : ℕ}
    {l : Fin n → ℝ → FramedPoint (EuclideanHalfSpace 2)}
    {a : Fin m → ℝ → FramedPoint (EuclideanHalfSpace 2)} (hb : IsTangleBand l a) :
    IsTangleBand (fun i t => insertPoint f c r (l i t)) fun i t => insertPoint f c r (a i t) := by
  have hinj := h.injective_insertMap
  have himm : ∀ y, Injective (mfderiv thickeningModel thickeningModel (insertMap f c r) y) := by
    intro y v w e
    replace e : (mfderiv (𝓡∂ 2) (𝓡∂ 2) f y.1 v.1, 2 * r * v.2) =
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) f y.1 w.1, 2 * r * w.2) :=
      (h.mfderiv_insertMap y v).symm.trans (e.trans (h.mfderiv_insertMap y w))
    obtain ⟨e₁, e₂⟩ := Prod.mk_inj.1 e
    exact Prod.ext ((h.chart.bijective_differential y.1).injective e₁)
      (mul_left_cancel₀ (by linarith [h.pos]) e₂)
  have hmem : ∀ z ∈ Ioo (0 : ℝ) 1, 2 * r * z + (c - r) ∈ Ioo (0 : ℝ) 1 := fun z hz =>
    Ioo_subset_Ioo h.low h.high (h.height_mem hz)
  have hvel : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      arcVelocity (fun u => (insertPoint f c r (a i u)).proj) t =
        mfderiv thickeningModel thickeningModel (insertMap f c r) (a i t).proj
          (arcVelocity (fun u => (a i u).proj) t) := by
    intro i t ht
    have hcurve : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel (fun u => (a i u).proj)
        (Icc 0 1) t :=
      (((Bundle.contMDiff_proj (IB := thickeningModel)
        (TangentSpace thickeningModel : EuclideanHalfSpace 2 × ℝ → Type _)).comp_contMDiffOn
          (hb.smooth i)) t ht).mdifferentiableWithinAt (by simp)
    show mfderivWithin 𝓘(ℝ) thickeningModel (insertMap f c r ∘ fun u => (a i u).proj)
      (Icc 0 1) t (1 : ℝ) = _
    rw [mfderiv_comp_mfderivWithin t (h.contMDiff_insertMap.mdifferentiableAt (by simp)) hcurve
      ((uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt)]
    rfl
  refine ⟨hb.loops.map h.contMDiff_insertMap hinj himm,
    fun i => (h.contMDiff_insertMap.contMDiff_tangentMap (by simp)).comp_contMDiffOn (hb.smooth i),
    fun i j s hs t ht e => hb.injective i j s hs t ht (hinj e),
    fun i j s t ht e => hb.disjoint i j s t ht (hinj e),
    fun i t => hmem _ (hb.loop_height i t), fun i t ht => hmem _ (hb.arc_height i t ht),
    fun i t => h.chart.isInteriorPoint (hb.loop_interior i t),
    fun i t ht => h.chart.isInteriorPoint (hb.arc_interior i t ht),
    fun i b => h.chart.isBoundaryPoint_iff.2 (hb.end_boundary i b),
    fun i b => ?_, fun i t ht => ?_, fun i b => ?_, fun p q hpq he e => ?_⟩
  · rw [hvel i _ (endTime_mem b), h.mfderiv_insertMap]
    exact h.chart.apply_zero_ne_zero (hb.end_boundary i b) (hb.transverse i b)
  · rw [hvel i t ht]
    refine LinearIndependent.pair_iff.2 fun x y hxy =>
      LinearIndependent.pair_iff.1 (hb.independent i t ht) x y (himm (a i t).proj ?_)
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) (map_smul _ x _) (map_smul _ y _)).trans
      (hxy.trans (map_zero _).symm))
  · obtain ⟨d, hd, e⟩ := hb.vertical i b
    refine ⟨2 * r * d, mul_pos (mul_pos two_pos h.pos) hd, ?_⟩
    rw [h.vector_insertPoint, e]
    exact Prod.ext (map_zero _) rfl
  · refine hb.heights_ne p q hpq ?_ ?_
    · exact sameBoundaryEdge_halfPlane ((isBoundaryPoint_halfPlane _).1 (hb.end_boundary p.1 p.2))
        ((isBoundaryPoint_halfPlane _).1 (hb.end_boundary q.1 q.2))
    · exact mul_left_cancel₀ (by linarith [h.pos]) (add_right_cancel (e : 2 * r * _ + (c - r) =
        2 * r * _ + (c - r)))

/-- The union of `β` and a tangle moved into the column is a tangle. -/
lemma isTangleBand_append (h : IsFreeColumn o f c r β) {n m : ℕ}
    {l : Fin n → ℝ → FramedPoint (EuclideanHalfSpace 2)}
    {a : Fin m → ℝ → FramedPoint (EuclideanHalfSpace 2)} (hb : IsTangleBand l a) :
    IsTangleBand (Fin.append β.loop fun i t => insertPoint f c r (l i t))
      (Fin.append β.arc fun i t => insertPoint f c r (a i t)) := by
  refine β.isTangleBand.append_of_disjoint (h.isTangleBand_insertPoint hb)
    {y | y.1 ∈ range f ∧ y.2 ∈ Ioo (c - r) (c + r)} ?_ ?_
    (fun i t => ⟨⟨_, rfl⟩, h.height_mem (hb.loop_height i t)⟩)
    (fun i t ht => ⟨⟨_, rfl⟩, h.height_mem (hb.arc_height i t ht)⟩)
    fun p q i b hedge e => ?_
  · rintro i t ⟨⟨p, hp⟩, hz⟩
    refine h.free p _ hz ?_
    rw [hp]
    exact ⟨β.loop i t, .inl (mem_iUnion.2 ⟨i, t, rfl⟩), rfl⟩
  · rintro i t ht ⟨⟨p, hp⟩, hz⟩
    refine h.free p _ hz ?_
    rw [hp]
    exact ⟨β.arc i t, .inr (mem_iUnion.2 ⟨i, t, ht, rfl⟩), rfl⟩
  · refine h.gap _ (β.toTangle.endPoint_mem_support (i, b)) ?_
      (e ▸ h.height_mem (hb.arc_height p _ (endTime_mem q)))
    have h0 : SameBoundaryEdge (f (halfPlanePoint 0)) (f (a p (endTime q)).proj.1) :=
      h.chart.sameBoundaryEdge (by simp [halfPlanePoint])
        ((isBoundaryPoint_halfPlane _).1 (hb.end_boundary p q))
    exact (connectedComponentIn_eq h0).symm.subset hedge

/-- The tangle `β` with a tangle over the half plane added in the column. -/
@[reducible] def insert (h : IsFreeColumn o f c r β) (γ : StatedTangle (EuclideanHalfSpace 2)) :
    StatedTangle F where
  numLoops := β.numLoops + γ.numLoops
  numArcs := β.numArcs + γ.numArcs
  loop := Fin.append β.loop fun i t => insertPoint f c r (γ.loop i t)
  arc := Fin.append β.arc fun i t => insertPoint f c r (γ.arc i t)
  isTangleBand := h.isTangleBand_append γ.isTangleBand
  state p := Fin.append (fun i b => β.state (i, b)) (fun i b => γ.state (i, b)) p.1 p.2

lemma support_insert (h : IsFreeColumn o f c r β) (γ : StatedTangle (EuclideanHalfSpace 2)) :
    (h.insert γ).support = β.support ∪ insertPoint f c r '' γ.support := by
  simp only [Tangle.support, image_union, image_iUnion, ← range_comp, image_image]
  have hl : ∀ i, range (Fin.append β.loop (fun i t => insertPoint f c r (γ.loop i t)) i) =
      Fin.append (fun i => range (β.loop i))
        (fun i => range fun t => insertPoint f c r (γ.loop i t)) i := by
    intro i
    induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
  have ha : ∀ i, Fin.append β.arc (fun i t => insertPoint f c r (γ.arc i t)) i '' Icc 0 1 =
      Fin.append (fun i => β.arc i '' Icc 0 1)
        (fun i => (fun t => insertPoint f c r (γ.arc i t)) '' Icc 0 1) i := by
    intro i
    induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
  simp only [hl, ha, StatedTangle.iUnion_fin_append, comp_def]
  rw [union_union_union_comm]

lemma statedEnds_insert (h : IsFreeColumn o f c r β) (γ : StatedTangle (EuclideanHalfSpace 2)) :
    (h.insert γ).statedEnds =
      β.statedEnds ∪ (fun q => (insertMap f c r q.1, q.2)) '' γ.statedEnds := by
  ext q
  simp only [StatedTangle.statedEnds, ← range_comp, mem_union, mem_range]
  constructor
  · rintro ⟨⟨i, b⟩, rfl⟩
    induction i using Fin.addCases with
    | left i => exact .inl ⟨(i, b), by simp only [Tangle.endPoint, Fin.append_left]⟩
    | right i => exact .inr ⟨(i, b), by simp only [Tangle.endPoint, Fin.append_right]; rfl⟩
  · rintro (⟨⟨i, b⟩, rfl⟩ | ⟨⟨i, b⟩, rfl⟩)
    · exact ⟨(Fin.castAdd _ i, b), by simp only [Tangle.endPoint, Fin.append_left]⟩
    · exact ⟨(Fin.natAdd _ i, b), by simp only [Tangle.endPoint, Fin.append_right]; rfl⟩

lemma insert_isotopyStep (h : IsFreeColumn o f c r β) {γ γ' : StatedTangle (EuclideanHalfSpace 2)}
    (hγ : γ.IsotopyStep γ') : (h.insert γ).IsotopyStep (h.insert γ') := by
  obtain ⟨e, w, ⟨l, q, Φ, Ψ, sΦ, sΨ, hb, zΦ, zΨ, oΦ, oΨ⟩, st⟩ := hγ
  have hm := h.contMDiff_insertMap.contMDiff_tangentMap (m := ∞) (by simp)
  refine ⟨finSumFinEquiv.symm.trans (((Equiv.refl _).sumCongr e).trans finSumFinEquiv),
    Fin.append (fun _ => false) w,
    ⟨finSumFinEquiv.symm.trans (((Equiv.refl _).sumCongr l).trans finSumFinEquiv),
      Fin.append (fun _ => false) q,
      Fin.append (fun i p => β.loop i p.2) (fun i p => insertPoint f c r (Φ i p)),
      Fin.append (fun i p => β.arc i p.2) (fun i p => insertPoint f c r (Ψ i p)),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      simp only [Fin.append_left, Fin.append_right]
    exacts [(β.isTangleBand.loops.smooth i).comp contDiff_snd.contMDiff, hm.comp (sΦ i)]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      simp only [Fin.append_left, Fin.append_right]
    exacts [(β.isTangleBand.smooth i).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2,
      hm.comp_contMDiffOn (sΨ i)]
  · intro s
    rw [append_comp _ _ (fun t : ℝ => (s, t)), append_comp _ _ (fun t : ℝ => (s, t))]
    exact h.isTangleBand_append (hb s)
  all_goals
    intro i
    induction i using Fin.addCases <;>
      simp +contextual [insert, Fin.append_left, Fin.append_right,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, zΦ, zΨ, oΦ, oΨ, st]

lemma insert_isIsotopic (h : IsFreeColumn o f c r β) {γ γ' : StatedTangle (EuclideanHalfSpace 2)}
    (hγ : γ.IsIsotopic γ') : (h.insert γ).IsIsotopic (h.insert γ') := by
  induction hγ with
  | rel _ _ h' => exact .rel _ _ (h.insert_isotopyStep h')
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

section Columns

variable {π : EuclideanSpace ℝ (Fin 3) → EuclideanHalfSpace 2}
  {box : Set (EuclideanSpace ℝ (Fin 3))} {c' r' : ℝ}

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
lemma column_insert (π : EuclideanSpace ℝ (Fin 3) → EuclideanHalfSpace 2) (c' r' : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    column (f ∘ π) (2 * r * c' + (c - r)) (2 * r * r') p = insertMap f c r (column π c' r' p) :=
  Prod.ext rfl (by simp only [column, insertMap]; ring)

lemma isColumn_insert (h : IsFreeColumn o f c r β) {K : Set (FramedPoint (EuclideanHalfSpace 2))}
    (hc : IsColumn π box c' r' K) (hbox : ∀ p ∈ box, |p 2| < 1) :
    IsColumn (f ∘ π) box (2 * r * c' + (c - r)) (2 * r * r')
      (β.support ∪ insertPoint f c r '' K) := by
  obtain ⟨hr', h0, h1, hd⟩ := hc
  have hr := h.pos
  refine ⟨by positivity, by nlinarith [h.low], by nlinarith [h.high], ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨k, hk, rfl⟩ ⟨p, hp, e⟩
  rw [column_insert] at e
  rcases hk with hk | ⟨k', hk', rfl⟩
  · obtain ⟨hp₁, hp₂⟩ := abs_lt.1 (hbox p hp)
    have hz : c' + r' * p 2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨by nlinarith [mul_pos hr' (neg_lt_iff_pos_add.1 hp₁)],
        by nlinarith [mul_pos hr' (sub_pos.2 hp₂)]⟩
    exact h.free (π p) _ (h.height_mem hz) ⟨k, hk, e.symm⟩
  · exact Set.disjoint_left.1 hd ⟨k', hk', rfl⟩ ⟨p, hp, h.injective_insertMap e⟩

lemma agreesInColumn_insert (h : IsFreeColumn o f c r β)
    {K : Set (FramedPoint (EuclideanHalfSpace 2))} {E : Set ((EuclideanHalfSpace 2 × ℝ) × ℤˣ)}
    {S : Set (EuclideanSpace ℝ (Fin 3))} {e : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)}
    {γ : StatedTangle (EuclideanHalfSpace 2)} (hγ : AgreesInColumn π box c' r' K E S e γ) :
    AgreesInColumn (f ∘ π) box (2 * r * c' + (c - r)) (2 * r * r')
      (β.support ∪ insertPoint f c r '' K)
      (β.statedEnds ∪ (fun q => (insertMap f c r q.1, q.2)) '' E) S e (h.insert γ) := by
  constructor
  · rw [h.support_insert, hγ.1, image_union, columnPiece, columnPiece, image_image, union_assoc]
    congr 2
    refine image_congr fun p _ => framedPoint_ext (column_insert π c' r' p).symm ?_
    rw [h.vector_insertPoint]
    exact Prod.ext (map_zero _) rfl
  · rw [h.statedEnds_insert, hγ.2, image_union, columnEnds, columnEnds, image_image, union_assoc]
    congr 2
    exact image_congr fun q _ => Prod.ext (column_insert π c' r' q.1).symm rfl

/-- A trivial loop over the half plane gives a trivial loop over the surface. -/
lemma isStatedTrivialLoop_insert (h : IsFreeColumn o f c r β)
    {b a : StatedTangle (EuclideanHalfSpace 2)}
    (hl : IsStatedTrivialLoop (ManifoldOrientation.halfSpace 2) b a) :
    IsStatedTrivialLoop o (h.insert b) (h.insert a) := by
  obtain ⟨g, c', r', hg, hc, ha⟩ := hl
  refine ⟨f ∘ g, 2 * r * c' + (c - r), 2 * r * r', h.chart.comp_planeChart hg, ?_, ?_⟩
  · rw [h.support_insert]
    exact h.isColumn_insert hc abs_lt_of_mem_modelBox
  · rw [h.support_insert, h.statedEnds_insert]
    exact h.agreesInColumn_insert ha

/-- A gap of heights over the edge of a chart of the half plane is a gap over the surface. -/
lemma isHeightGap_insert (h : IsFreeColumn o f c r β)
    {g : EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    (hg : IsPositiveHalfPlaneChart (ManifoldOrientation.halfSpace 2) g)
    {K : Set (FramedPoint (EuclideanHalfSpace 2))}
    (hc : IsColumn (g ∘ halfPlanePoint) halfBox c' r' K)
    (hgap : IsHeightGap (g (halfPlanePoint 0)) c' r' K) :
    IsHeightGap ((f ∘ g) (halfPlanePoint 0)) (2 * r * c' + (c - r)) (2 * r * r')
      (β.support ∪ insertPoint f c r '' K) := by
  obtain ⟨hr', h0, h1, -⟩ := hc
  have hg0 : (𝓡∂ 2).IsBoundaryPoint (g (halfPlanePoint 0)) :=
    hg.isBoundaryPoint (by simp [halfPlanePoint])
  rintro k hk hx ⟨hlo, hhi⟩
  rcases hk with hk | ⟨k', hk', rfl⟩
  · refine h.gap k hk ?_ ⟨by nlinarith [h.pos], by nlinarith [h.pos]⟩
    have h0' : SameBoundaryEdge (f (halfPlanePoint 0)) (f (g (halfPlanePoint 0))) :=
      h.chart.sameBoundaryEdge (by simp [halfPlanePoint])
        ((isBoundaryPoint_halfPlane _).1 hg0)
    exact (connectedComponentIn_eq h0').symm.subset hx
  · have hb' : (𝓡∂ 2).IsBoundaryPoint k'.proj.1 := h.chart.isBoundaryPoint_iff.1
      (connectedComponentIn_subset ((𝓡∂ 2).boundary F) _ hx)
    refine hgap k' hk' (sameBoundaryEdge_halfPlane ((isBoundaryPoint_halfPlane _).1 hg0)
      ((isBoundaryPoint_halfPlane _).1 hb')) ?_
    change 2 * r * c' + (c - r) - 2 * r * r' < 2 * r * k'.proj.2 + (c - r) at hlo
    change 2 * r * k'.proj.2 + (c - r) < 2 * r * c' + (c - r) + 2 * r * r' at hhi
    have hr := h.pos
    exact ⟨show c' - r' < k'.proj.2 by nlinarith, show k'.proj.2 < c' + r' by nlinarith⟩

/-- A boundary triple over the half plane gives one over the surface. -/
lemma isBoundaryTriple_insert (h : IsFreeColumn o f c r β)
    {a a' b : StatedTangle (EuclideanHalfSpace 2)}
    (ht : IsBoundaryTriple (ManifoldOrientation.halfSpace 2) a a' b) :
    IsBoundaryTriple o (h.insert a) (h.insert a') (h.insert b) := by
  obtain ⟨g, c', r', K, E, hg, hc, hgap, ha, ha', hb⟩ := ht
  exact ⟨f ∘ g, 2 * r * c' + (c - r), 2 * r * r', _, _, h.chart.comp hg,
    h.isColumn_insert hc abs_lt_of_mem_halfBox, h.isHeightGap_insert hg hc hgap,
    h.agreesInColumn_insert ha, h.agreesInColumn_insert ha', h.agreesInColumn_insert hb⟩

/-- A small arc added over the half plane gives one added over the surface. -/
lemma isCapExtension_insert (h : IsFreeColumn o f c r β) {ε ε' : ℤˣ}
    {b a : StatedTangle (EuclideanHalfSpace 2)}
    (hl : IsCapExtension (ManifoldOrientation.halfSpace 2) ε ε' b a) :
    IsCapExtension o ε ε' (h.insert b) (h.insert a) := by
  obtain ⟨g, c', r', hg, hc, hgap, ha⟩ := hl
  refine ⟨f ∘ g, 2 * r * c' + (c - r), 2 * r * r', h.chart.comp hg, ?_, ?_, ?_⟩
  · rw [h.support_insert]
    exact h.isColumn_insert hc abs_lt_of_mem_halfBox
  · rw [h.support_insert]
    exact h.isHeightGap_insert hg hc hgap
  · rw [h.support_insert, h.statedEnds_insert]
    exact h.agreesInColumn_insert ha

/-- A Kauffman triple over the half plane gives one over the surface. -/
lemma isStatedKauffmanTriple_insert (h : IsFreeColumn o f c r β)
    {a a' b : StatedTangle (EuclideanHalfSpace 2)}
    (ht : IsStatedKauffmanTriple (ManifoldOrientation.halfSpace 2) a a' b) :
    IsStatedKauffmanTriple o (h.insert a) (h.insert a') (h.insert b) := by
  obtain ⟨g, c', r', K, E, hg, hc, ha, ha', hb⟩ := ht
  exact ⟨f ∘ g, 2 * r * c' + (c - r), 2 * r * r', _, _, h.chart.comp_planeChart hg,
    h.isColumn_insert hc abs_lt_of_mem_modelBox, h.agreesInColumn_insert ha,
    h.agreesInColumn_insert ha', h.agreesInColumn_insert hb⟩

end Columns

end IsFreeColumn

end Canon.Skein

end

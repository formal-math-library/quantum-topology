import Canon.TangleGeneral.Higher.Proofs.Birth.BirthFrame
import Canon.TangleGeneral.Higher.Proofs.Birth.GraphStage
import Canon.TangleGeneral.Higher.Proofs.Birth.NormaliseAgain
import Canon.TangleGeneral.Higher.Proofs.Birth.PlaneGraphZoom

/-!
# Zooms of chosen graphs over planes

Zooming graphs with labels moves their values by the differentials everywhere, while graphs over
planes take all their values from their source points.  So shifts and sizes chosen for data deform
the ends of chosen graphs through such graphs: the planes, centres and heights are zoomed, and so
is the source, about its point, its values following by given maps.  These start at the ends of
the chosen graphs and, as all ingredients are explicit, join any graphs with the zoomed ones.

## Main definitions

* `TangleGeneral.Higher.GraphZoom C`: shifts, sizes and maps of values for chosen graphs.
* `TangleGeneral.Higher.GraphZoom.toGraphChoice`: **the zoomed graphs.**

## Main results

* `TangleGeneral.Higher.GraphZoom.graph_eq_graph_one`: where they start.
* `TangleGeneral.Higher.SimplexData.Stage.IsReached.graphZoom`: **they are reached.**
* `TangleGeneral.Higher.GraphChoice.graph_eq_graph`: **the join with other graphs.**
* `TangleGeneral.Higher.GraphZoom.apply_pathStart_source_eq_zero_iff_slopeLift`: the plane of the
  zoomed source.
-/

open CategoryTheory Opposite Set Matrix HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Generation (AmbientMove)
open TangleGeneral.Labels (LabelledSimplex pathStart points Labelled)
open scoped ContDiff InnerProductSpace Matrix

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

section Plane

variable {k n l : ℕ} {a : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {P : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)} {u : Fin (l + 1) → ℝ}
  {Q : Plane k (n + 1)}
  {L : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) →L[ℝ]
    EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))}

/-- The kernel of a pushed plane is the image of the kernel. -/
theorem apply_pushPlane_eq_zero_iff (hL : ∀ v, Q.1 v = 0 → L v = 0 → v = 0)
    (t : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))) :
    (pushPlane L Q hL).1 t = 0 ↔ ∃ v, Q.1 v = 0 ∧ L v = t := by
  rw [← mem_orthogonal_toSubmodule_iff, toSubmodule_pushPlane, Submodule.orthogonal_orthogonal]
  exact ⟨fun ⟨v, hv, e⟩ ↦ ⟨v, (mem_orthogonal_toSubmodule_iff Q).1 hv, e⟩,
    fun ⟨v, hv, e⟩ ↦ ⟨v, (mem_orthogonal_toSubmodule_iff Q).2 hv, e⟩⟩

/-- **Zoomed source planes lie over zoomed planes.** -/
theorem IsSourcePlane.zoomed {r : Fin (k + n)} (hQ : IsSourcePlane (P u) r Q)
    (hpos : ∀ w i, 0 < a w i) (hL : ∀ v i, L v (Sum.inr i) = v (Sum.inr i) / a u i)
    (hinj : ∀ v, Q.1 v = 0 → L v = 0 → v = 0) :
    IsSourcePlane (zoomedPlane a P u) r (pushPlane L Q hinj) where
  apply_vertical h₀ := by
    obtain ⟨v, hv, e⟩ := (apply_pushPlane_eq_zero_iff hinj _).1 h₀
    have hv' : v = a u (Fin.last (k + n)) • verticalVector k n := by
      ext (i | i)
      · exact i.elim0
      · have hi := congrArg (fun x : EuclideanSpace ℝ _ ↦ x (Sum.inr i)) e
        simp only [hL, div_eq_iff (hpos u i).ne'] at hi
        induction i using Fin.lastCases with
        | last => simpa [verticalVector, lastUnit] using hi
        | cast i => simpa [verticalVector, lastUnit, Fin.castSucc_ne_last] using hi
    rw [hv', map_smul, smul_eq_zero] at hv
    exact hQ.apply_vertical (hv.resolve_left (hpos u _).ne')
  axis_ne h₀ := hQ.axis_ne <| by
    have hm : horizontalVector r ∈ (pushPlane L Q hinj).toSubmodule := by
      rw [RealGrassmannian.toSubmodule]
      exact ⟨_, h₀⟩
    have hm' : horizontalVector r ∈ Q.toSubmoduleᗮᗮ :=
      (Submodule.mem_orthogonal _ _).2 fun v hv ↦ by
        have ht : L v ∈ (pushPlane L Q hinj).toSubmoduleᗮ :=
          (mem_orthogonal_toSubmodule_iff _).2 ((apply_pushPlane_eq_zero_iff hinj _).2
            ⟨v, (mem_orthogonal_toSubmodule_iff Q).1 hv, rfl⟩)
        have e := (Submodule.mem_orthogonal _ _).1 ht _ hm
        rw [inner_horizontalVector, hL, div_eq_zero_iff] at e
        rw [real_inner_comm, inner_horizontalVector]
        exact e.resolve_right (hpos u _).ne'
    rw [Submodule.orthogonal_orthogonal, RealGrassmannian.toSubmodule] at hm'
    obtain ⟨y, hy⟩ := hm'
    rw [← hy]
    exact DFunLike.congr_fun Q.2.1.isIdempotentElem.eq y
  axis_mem := by
    obtain ⟨v, hv, hvr⟩ := hQ.axis_mem
    refine ⟨fun i ↦ v i / a u i.castSucc, (zoomedPlane_eq_self_iff hpos u _).2 ?_,
      div_ne_zero hvr (hpos u _).ne'⟩
    rw [show (fun i ↦ a u i.castSucc * (v i / a u i.castSucc)) = v from
      funext fun i ↦ mul_div_cancel₀ _ (hpos u _).ne']
    exact hv
  over t ht htr := by
    obtain ⟨v, hv, rfl⟩ := (apply_pushPlane_eq_zero_iff hinj _).1 ht
    rw [inner_horizontalVector, hL, div_eq_zero_iff] at htr
    have h := hQ.over v hv ((inner_horizontalVector _ _).trans (htr.resolve_right (hpos u _).ne'))
    refine (zoomedPlane_eq_self_iff hpos u _).2 ?_
    rw [show (fun i ↦ a u i.castSucc * horizontal k n (fun j ↦ L v (Sum.inr j)) i) =
        horizontal k n fun j ↦ v (Sum.inr j) from funext fun i ↦ by
      simp [horizontal, hL, mul_div_cancel₀ _ (hpos u i.castSucc).ne']]
    exact h

end Plane

section Valued

variable {k n l : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X] {π : C(X, Plane k n)}
  {K : Fin (k + n) → ℕ} {b b' a a' : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ}
  (hb : ContDiff ℝ ∞ b) (ha : ContDiff ℝ ∞ a) (hpos : ∀ w i, 0 < a w i)

/-- Equal moves pull one family back to one. -/
private theorem moveValued_congr {φ φ' : AmbientMove 0 (k + n) l}
    {ρ : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l}
    {J J' : ∀ i, IntSimplex (K i) l}
    {act : C((EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) × ExtSimplex l) × V, V)} (hφ : φ = φ')
    (hJJ : J = J') (hJ : ∀ x : Total 0 (k + n) l, x.2 ∈ boxFamily J →
      (φ.pullback x).2 ∈ boxFamily ρ.I)
    (hcut : φ.IsCutInto ρ.toPBordSimplex J)
    (hJ' : ∀ x : Total 0 (k + n) l, x.2 ∈ boxFamily J' → (φ'.pullback x).2 ∈ boxFamily ρ.I)
    (hcut' : φ'.IsCutInto ρ.toPBordSimplex J') :
    φ.moveLabelled ρ J hJ hcut act = φ'.moveLabelled ρ J' hJ' hcut' act := by
  subst hφ hJJ
  rfl

/-- **Zooms depend on the numbers over the simplex, the family and the map of values.** -/
theorem zoomValued_congr (hb' : ContDiff ℝ ∞ b') (ha' : ContDiff ℝ ∞ a')
    (hpos' : ∀ w i, 0 < a' w i) (eb : ∀ s : ExtSimplex l, b s.1 = b' s.1)
    (ea : ∀ s : ExtSimplex l, a s.1 = a' s.1)
    {act act' : C((EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) × ExtSimplex l) × V, V)}
    (eact : act = act')
    {ρ ρ' : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l}
    (eρ : ρ = ρ') : zoomValued hb ha hpos act ρ = zoomValued hb' ha' hpos' act' ρ' := by
  subst eact eρ
  obtain ⟨e₁, e₂⟩ := zoomMove_congr hb ha hpos hb' ha' hpos' eb ea (rfl : ρ.I = ρ.I)
  exact moveValued_congr e₁ e₂ _ _ _ _

/-- Zooms with given values commute with maps of vertices. -/
theorem zoomValued_spatial {m : ℕ} (f : Fin (m + 1) → Fin (l + 1))
    (act : C((EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) × ExtSimplex l) × V, V))
    (ρ : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l) :
    (zoomValued hb ha hpos act ρ).spatial f =
      zoomValued (hb.comp (ExtSimplex.pushforward f).contDiff)
        (ha.comp (ExtSimplex.pushforward f).contDiff) (fun _ ↦ hpos _)
        (act.comp ⟨fun q ↦ ((q.1.1, ExtSimplex.map f q.1.2), q.2),
          ((continuous_fst.comp continuous_fst).prodMk ((ExtSimplex.continuous_map f).comp
            (continuous_snd.comp continuous_fst))).prodMk continuous_snd⟩) (ρ.spatial f) :=
  (AmbientMove.moveLabelled_spatial _ ρ _ _ _ _ f
    (AmbientMove.IsCutInto.spatial
      (fun x ↦ (mem_boxFamily_zoomIntervals hb ha hpos ρ.I x).1)
      (isCutInto_zoomMove hb ha hpos ρ.toPBordSimplex) f)).trans
    (moveValued_congr (zoomMove_spatial hb ha hpos f) rfl _ _ _ _)

/-- With nothing shifted or rescaled and the values kept the zoom is the identity. -/
theorem zoomValued_eq_self (α : TwistAction k n V)
    (act : C((EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) × ExtSimplex l) × V, V))
    (ρ : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l)
    (h : ∀ s : ExtSimplex l, b s.1 = 0 ∧ a s.1 = 1) (hact : ∀ q, act q = q.2) :
    zoomValued hb ha hpos act ρ = ρ := by
  rw [show act = (zoomMove hb ha hpos).followValue α from ContinuousMap.ext fun q ↦ by
    rw [hact]
    show q.2 = α.act ((zoomMove hb ha hpos).backMaps q.1.2 q.1.1 0) _
    rw [(zoomMove hb ha hpos).backMaps_of_forall_eq
      (fun s t v ↦ zoomMove_toFun_of_eq hb ha hpos (h s).1 (h s).2 t v), α.act_one]]
  exact zoomLabelled_eq_self hb ha hpos α ρ h

end Valued

variable {k n : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)} {r : Fin (k + n)}

/-- **Graphs with equal ingredients are equal**, whichever the choices. -/
theorem GraphChoice.graph_eq_graph {C C' : GraphChoice S r} {L : SimplexCategoryᵒᵖ}
    {w w' : Fin (L.unop.len + 1) → ℝ} {D D' : S.Data L}
    (hI : C.intervals w D = C'.intervals w' D') (hρ : C.source w D = C'.source w' D')
    (hα : C.action = C'.action) (hshare : C.share w D = C'.share w' D')
    (h : ∀ s : ExtSimplex L.unop.len, C.point D s = C'.point D' s ∧
      C.centre w D s.1 = C'.centre w' D' s.1 ∧ C.plane w D s.1 = C'.plane w' D' s.1 ∧
      ∀ y, C.height w D (y, s.1) = C'.height w' D' (y, s.1)) :
    C.graph w D = C'.graph w' D' :=
  Subtype.ext <| (planeGraphLabelled_congr (hU := fun q ↦ C.isSource w D q.1.2)
    (hU' := fun q ↦ C'.isSource w' D' q.1.2)
    (planeGraphBordism_congr _ _ _ _ _ _ _ _ (fun s ↦ (h s).2.1) (fun s ↦ (h s).2.2.1)
      (fun y s ↦ (h s).2.2.2 y) hI) hρ (ContinuousMap.ext fun s ↦ (h s).1) hshare).trans
    (congrArg (fun α ↦ planeGraphLabelled (C'.isPlaneField w' D') (C'.contDiff_centre w' D')
      (C'.contDiff_height w' D') (C'.placed w' D') α (C'.share w' D') (C'.source w' D')
      (sectionPoints _ (C'.point D') (C'.point_mem w' D')) fun q ↦ C'.isSource w' D' q.1.2) hα)

/-- Shifts and sizes at given times for chosen graphs with smooth source points, and maps which
move the values of the sources, depending on the simplices alone and natural. -/
structure GraphZoom (C : GraphChoice S r) where
  /-- The shifts. -/
  shift : ∀ {L}, (Fin (L.unop.len + 1) → ℝ) → S.Data L →
    (Fin (L.unop.len + 1) → ℝ) → Fin (k + (n + 1)) → ℝ
  /-- The sizes. -/
  size : ∀ {L}, (Fin (L.unop.len + 1) → ℝ) → S.Data L →
    (Fin (L.unop.len + 1) → ℝ) → Fin (k + (n + 1)) → ℝ
  /-- The positions of the source points. -/
  base : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (n + 1)) → ℝ
  /-- The maps of the values. -/
  follow : ∀ {L}, (Fin (L.unop.len + 1) → ℝ) → S.Data L →
    C((EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) × ExtSimplex L.unop.len) × V, V)
  /-- The shifts are smooth. -/
  contDiff_shift : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L), ContDiff ℝ ∞ (shift w D)
  /-- So are the sizes. -/
  contDiff_size : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L), ContDiff ℝ ∞ (size w D)
  /-- The sizes are positive. -/
  size_pos : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) u i, 0 < size w D u i
  /-- The positions are smooth. -/
  contDiff_base : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (base D)
  /-- They are those of the source points. -/
  point_eq : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
    C.point D s = euclidVectorL (k + (n + 1)) (base D s.1)
  /-- The choices depend on the simplices alone. -/
  congr : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) {D D' : S.Data L},
    S.toSimplex D = S.toSimplex D' → follow w D = follow w D' ∧ ∀ s : ExtSimplex L.unop.len,
      shift w D s.1 = shift w D' s.1 ∧ size w D s.1 = size w D' s.1
  /-- They commute with maps of vertices. -/
  natural : ∀ {L L'} (f : L ⟶ L') (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    (∀ q, follow (w ∘ f.unop.toOrderHom) (S.comap f D) q =
      follow w D ((q.1.1, ExtSimplex.map f.unop.toOrderHom q.1.2), q.2)) ∧
    ∀ s : ExtSimplex L'.unop.len,
      shift (w ∘ f.unop.toOrderHom) (S.comap f D) s.1 =
          shift w D (ExtSimplex.map f.unop.toOrderHom s).1 ∧
        size (w ∘ f.unop.toOrderHom) (S.comap f D) s.1 =
          size w D (ExtSimplex.map f.unop.toOrderHom s).1

namespace GraphZoom

variable {C : GraphChoice S r} (G : GraphZoom C) {L : SimplexCategoryᵒᵖ}
  (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)

/-- The shift about the source point. -/
def sourceShift (u : Fin (L.unop.len + 1) → ℝ) (i : Fin (k + (n + 1))) : ℝ :=
  G.base D u i - G.size w D u i * G.base D u i

/-- It is smooth. -/
theorem contDiff_sourceShift : ContDiff ℝ ∞ (G.sourceShift w D) :=
  (G.contDiff_base D).sub (contDiff_pi.2 fun i ↦
    (contDiff_pi.1 (G.contDiff_size w D) i).mul (contDiff_pi.1 (G.contDiff_base D) i))

/-- **The zoomed source.** -/
def source : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))
    (fun i ↦ (d.unop i).len) L.unop.len :=
  zoomValued (G.contDiff_sourceShift w D) (G.contDiff_size w D) (G.size_pos w D) (G.follow w D)
    (C.source (fun _ ↦ 1) D)

/-- The source point by its positions. -/
theorem point_eq_symm (s : ExtSimplex L.unop.len) :
    C.point D s = (Generation.positionCoords 0 (k + (n + 1))).symm (0, G.base D s.1) :=
  (G.point_eq D s).trans (AmbientMove.symm_snd_positionCoords _).symm

/-- The zoom about the source point fixes it. -/
theorem timesAt_base (s : ExtSimplex L.unop.len) :
    (zoomMove (G.contDiff_sourceShift w D) (G.contDiff_size w D) (G.size_pos w D)).timesAt s
      (G.base D s.1) = G.base D s.1 :=
  (timesAt_zoomMove _ _ _ s _).trans (funext fun _ ↦ sub_add_cancel _ _)

/-- So it fixes the point. -/
theorem toFun_point (s : ExtSimplex L.unop.len) :
    (zoomMove (G.contDiff_sourceShift w D) (G.contDiff_size w D) (G.size_pos w D)).toFun s 1
      (C.point D s) = C.point D s := by
  refine (Generation.positionCoords 0 _).injective (Prod.ext (Subsingleton.elim _ _) ?_)
  rw [G.point_eq_symm, ContinuousLinearEquiv.apply_symm_apply]
  exact G.timesAt_base w D s

/-- **It is a point of the zoomed source.** -/
theorem point_mem (s : ExtSimplex L.unop.len) : C.point D s ∈ fibre (G.source w D).M s := by
  let φ := zoomMove (G.contDiff_sourceShift w D) (G.contDiff_size w D) (G.size_pos w D)
  let x : Total 0 (k + (n + 1)) L.unop.len := ((0 : Fin 0 → ℝ), G.base D s.1, s)
  have e : ((fun i ↦ C.point D s (Sum.inl i), fun i ↦ C.point D s (Sum.inr i), s) :
      Total 0 (k + (n + 1)) L.unop.len) = x :=
    Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext fun i ↦ by
      rw [G.point_eq]; rfl) rfl)
  have hx : φ.pullback x = x := by
    rw [φ.pullback_eq_timesAt, G.timesAt_base]
  have hM : x ∈ (C.source (fun _ ↦ 1) D).M := e ▸ C.point_mem (fun _ ↦ 1) D s
  show ((fun i ↦ C.point D s (Sum.inl i), fun i ↦ C.point D s (Sum.inr i), s) :
    Total 0 (k + (n + 1)) L.unop.len) ∈ (G.source w D).M
  rw [e]
  refine ⟨?_, ?_⟩
  · show φ.pullback x ∈ (C.source (fun _ ↦ 1) D).M
    rw [hx]; exact hM
  · show x.2 ∈ boxFamily _
    rw [mem_boxFamily_zoomIntervals, hx]
    exact (C.source (fun _ ↦ 1) D).subset_box x hM

/-- The label at the point is the label of the point carried. -/
theorem label_source (s : ExtSimplex L.unop.len) :
    (G.source w D).label ⟨(C.point D s, s), G.point_mem w D s⟩ =
      (zoomMove (G.contDiff_sourceShift w D) (G.contDiff_size w D) (G.size_pos w D)).carriedLabel
        (G.follow w D) (C.point D s, s)
        ((C.source (fun _ ↦ 1) D).label ⟨(C.point D s, s), C.point_mem _ D s⟩) :=
  congrArg (AmbientMove.carriedLabel _ _ _)
    ((C.source (fun _ ↦ 1) D).label_congr (Prod.ext (G.toFun_point w D s) rfl))

/-- The differential at the point divides by the sizes. -/
theorem backMaps_apply (s : ExtSimplex L.unop.len)
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))) (i : Fin (k + (n + 1))) :
    (zoomMove (G.contDiff_sourceShift w D) (G.contDiff_size w D) (G.size_pos w D)).backMaps s
      (C.point D s) 0 v (Sum.inr i) = v (Sum.inr i) / G.size w D s.1 i := by
  rw [apply_eq_timesMatrix_mulVec, G.point_eq_symm, AmbientMove.timesMatrix_backMaps_mulVec,
    fderiv_invTimesAt_zoomMove]

/-- **Its plane lies over the zoomed plane.** -/
theorem isSourcePlane (s : ExtSimplex L.unop.len) :
    IsSourcePlane (zoomedPlane (G.size w D) (C.plane (fun _ ↦ 1) D) s.1) r
      (pathStart (markProj π V) ((G.source w D).label ⟨(C.point D s, s), G.point_mem w D s⟩)) := by
  rw [G.label_source]
  exact (C.isSource (fun _ ↦ 1) D s).zoomed (G.size_pos w D) (G.backMaps_apply w D s)
    fun v _ ↦ AmbientMove.eq_zero_of_backMaps_eq_zero _ _ _ _ v

/-- **The plane of the zoomed source** over lifts along a slope: lifts along the zoomed slope. -/
theorem apply_pathStart_source_eq_zero_iff_slopeLift (s : ExtSimplex L.unop.len) {c : ℝ}
    (hc : ∀ v, (pathStart (markProj π V)
        ((C.source (fun _ ↦ 1) D).label ⟨(C.point D s, s), C.point_mem _ D s⟩)).1 v = 0 ↔
      ∃ x, C.plane (fun _ ↦ 1) D s.1 x = x ∧
        euclidVectorL (k + (n + 1)) (slopeLift r c *ᵥ x) = v)
    (t : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))) :
    (pathStart (markProj π V)
        ((G.source w D).label ⟨(C.point D s, s), G.point_mem w D s⟩)).1 t = 0 ↔
      ∃ x, zoomedPlane (G.size w D) (C.plane (fun _ ↦ 1) D) s.1 x = x ∧
        euclidVectorL (k + (n + 1)) (slopeLift r
          (c * G.size w D s.1 r.castSucc / G.size w D s.1 (Fin.last (k + n))) *ᵥ x) = t := by
  rw [G.label_source]
  refine (apply_pushPlane_eq_zero_iff
    (Q := pathStart (markProj π V)
      ((C.source (fun _ ↦ 1) D).label ⟨(C.point D s, s), C.point_mem _ D s⟩))
    (L := (zoomMove (G.contDiff_sourceShift w D) (G.contDiff_size w D) (G.size_pos w D)).backMaps s
      (C.point D s) 0) (fun v _ ↦ AmbientMove.eq_zero_of_backMaps_eq_zero _ _ _ _ v) t).trans ?_
  have hp := fun i ↦ (G.size_pos w D s.1 i).ne'
  set a := G.size w D s.1
  set c' := c * a r.castSucc / a (Fin.last (k + n))
  have key : ∀ x : Fin (k + n) → ℝ, (zoomMove (G.contDiff_sourceShift w D) (G.contDiff_size w D)
      (G.size_pos w D)).backMaps s (C.point D s) 0
        (euclidVectorL (k + (n + 1)) (slopeLift r c *ᵥ fun j ↦ a j.castSucc * x j)) =
      euclidVectorL (k + (n + 1)) (slopeLift r c' *ᵥ x) := fun x ↦ by
    ext (i | i)
    · exact i.elim0
    · rw [G.backMaps_apply, euclidVectorL_inr, euclidVectorL_inr, slopeLift_mulVec,
        slopeLift_mulVec]
      induction i using Fin.lastCases with
      | last =>
        simp [horizontalIncl, lastUnit, c', a]
        field_simp
      | cast i => simp [horizontalIncl, lastUnit, Fin.castSucc_ne_last, a, hp]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (hc v).1 hv
    have e : (fun j ↦ a j.castSucc * (x j / a j.castSucc)) = x :=
      funext fun j ↦ mul_div_cancel₀ _ (hp _)
    refine ⟨fun j ↦ x j / a j.castSucc,
      (zoomedPlane_eq_self_iff (G.size_pos w D) _ _).2 (by rw [e]; exact hx), ?_⟩
    rw [← key, e]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, (hc _).2 ⟨_, (zoomedPlane_eq_self_iff (G.size_pos w D) _ _).1 hx, rfl⟩, key x⟩

/-- The zoomed graphs are placed. -/
theorem isPlanePlaced_zoomed :
    IsPlanePlaced (zoomedCentre (G.shift w D) (G.size w D) (C.centre (fun _ ↦ 1) D))
      (zoomedPlane (G.size w D) (C.plane (fun _ ↦ 1) D))
      (zoomedHeight (G.shift w D) (G.size w D) (C.height (fun _ ↦ 1) D))
      (zoomIntervals (G.contDiff_shift w D) (G.contDiff_size w D) (G.size_pos w D)
        (C.intervals (fun _ ↦ 1) D)) :=
  IsPlanePlaced.zoomed (G.contDiff_shift w D) (G.contDiff_size w D) (G.size_pos w D)
    (C.contDiff_height (fun _ ↦ 1) D) (C.placed (fun _ ↦ 1) D)

/-- **A zoomed graph** with the labels of the zoomed source. -/
def labelled : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))
    (fun i ↦ (d.unop i).len) L.unop.len :=
  planeGraphLabelled ((C.isPlaneField (fun _ ↦ 1) D).zoomed (G.contDiff_size w D) (G.size_pos w D))
    (contDiff_zoomedCentre (G.contDiff_shift w D) (G.contDiff_size w D) (G.size_pos w D)
      (C.contDiff_centre (fun _ ↦ 1) D))
    (contDiff_zoomedHeight (G.contDiff_shift w D) (G.contDiff_size w D) (G.size_pos w D)
      (C.contDiff_height (fun _ ↦ 1) D))
    (G.isPlanePlaced_zoomed w D) C.action (C.share (fun _ ↦ 1) D) (G.source w D)
    (sectionPoints _ (C.point D) (G.point_mem w D)) (fun q ↦ G.isSourcePlane w D q.1.2)

variable (hmem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L), G.labelled w D ∈ Z.obj L)

/-- **The zoomed graphs.** -/
def toGraphChoice : GraphChoice S r where
  intervals w D := zoomIntervals (G.contDiff_shift w D) (G.contDiff_size w D) (G.size_pos w D)
    (C.intervals (fun _ ↦ 1) D)
  centre w D := zoomedCentre (G.shift w D) (G.size w D) (C.centre (fun _ ↦ 1) D)
  plane w D := zoomedPlane (G.size w D) (C.plane (fun _ ↦ 1) D)
  height w D := zoomedHeight (G.shift w D) (G.size w D) (C.height (fun _ ↦ 1) D)
  source := G.source
  point := C.point
  point_mem := G.point_mem
  isPlaneField w D := (C.isPlaneField (fun _ ↦ 1) D).zoomed (G.contDiff_size w D) (G.size_pos w D)
  contDiff_centre w D := contDiff_zoomedCentre (G.contDiff_shift w D) (G.contDiff_size w D)
    (G.size_pos w D) (C.contDiff_centre (fun _ ↦ 1) D)
  contDiff_height w D := contDiff_zoomedHeight (G.contDiff_shift w D) (G.contDiff_size w D)
    (G.size_pos w D) (C.contDiff_height (fun _ ↦ 1) D)
  placed := G.isPlanePlaced_zoomed
  action := C.action
  share _ D := C.share (fun _ ↦ 1) D
  isSource := G.isSourcePlane
  mem := hmem
  share_congr _ _ _ h := C.share_congr _ h
  share_natural f _ D s := C.share_natural f (fun _ ↦ 1) D s
  congr := fun {L} w {D D'} h ↦ by
    obtain ⟨hI, hρ, hp⟩ := C.congr (fun _ ↦ 1) h
    obtain ⟨hact, hs⟩ := G.congr w h
    have hbase : ∀ s : ExtSimplex L.unop.len, G.base D s.1 = G.base D' s.1 := fun s ↦
      euclidVectorL_injective _ (by rw [← G.point_eq, ← G.point_eq, (hp s).1])
    refine ⟨(zoomMove_congr _ _ _ _ _ _ (fun s ↦ (hs s).1) (fun s ↦ (hs s).2) hI).2,
      zoomValued_congr _ _ _ _ _ _
        (fun s ↦ funext fun i ↦ by
          simp only [sourceShift]
          rw [hbase s, (hs s).2]) (fun s ↦ (hs s).2)
        hact hρ, fun s ↦ ⟨(hp s).1, ?_, ?_, fun y ↦ ?_⟩⟩
    · funext i
      simp only [zoomedCentre]
      rw [(hp s).2.1, (hs s).1, (hs s).2]
    · simp only [zoomedPlane]
      rw [(hp s).2.2.1, (hs s).2]
    · simp only [zoomedHeight]
      rw [(hp s).2.2.2, (hs s).1, (hs s).2]
  natural := fun {L L'} f w D ↦ by
    obtain ⟨hI, hρ, hp⟩ : (C.intervals (fun _ ↦ 1) (S.comap f D) =
        fun i ↦ (C.intervals (fun _ ↦ 1) D i).spatial f.unop.toOrderHom) ∧
      C.source (fun _ ↦ 1) (S.comap f D) =
          (C.source (fun _ ↦ 1) D).spatial f.unop.toOrderHom ∧
        ∀ s : ExtSimplex L'.unop.len,
          C.point (S.comap f D) s = C.point D (ExtSimplex.map f.unop.toOrderHom s) ∧
            C.centre (fun _ ↦ 1) (S.comap f D) s.1 =
              C.centre (fun _ ↦ 1) D (ExtSimplex.map f.unop.toOrderHom s).1 ∧
            C.plane (fun _ ↦ 1) (S.comap f D) s.1 =
              C.plane (fun _ ↦ 1) D (ExtSimplex.map f.unop.toOrderHom s).1 ∧
            ∀ y, C.height (fun _ ↦ 1) (S.comap f D) (y, s.1) =
              C.height (fun _ ↦ 1) D (y, (ExtSimplex.map f.unop.toOrderHom s).1) :=
      C.natural f (fun _ ↦ 1) D
    obtain ⟨hact, hs⟩ := G.natural f w D
    have hbase : ∀ s : ExtSimplex L'.unop.len, G.base (S.comap f D) s.1 =
        G.base D (ExtSimplex.map f.unop.toOrderHom s).1 := fun s ↦
      euclidVectorL_injective _ (by rw [← G.point_eq, ← G.point_eq, (hp s).1])
    refine ⟨((zoomMove_congr _ _ _
        ((G.contDiff_shift w D).comp (ExtSimplex.pushforward f.unop.toOrderHom).contDiff)
        ((G.contDiff_size w D).comp (ExtSimplex.pushforward f.unop.toOrderHom).contDiff)
        (fun _ ↦ G.size_pos w D _) (fun s ↦ (hs s).1) (fun s ↦ (hs s).2) hI).2).trans
          (funext fun _ ↦ rfl),
      (zoomValued_congr _ _ _
        ((G.contDiff_sourceShift w D).comp (ExtSimplex.pushforward f.unop.toOrderHom).contDiff)
        ((G.contDiff_size w D).comp (ExtSimplex.pushforward f.unop.toOrderHom).contDiff)
        (fun _ ↦ G.size_pos w D _) (fun s ↦ funext fun i ↦ ?_) (fun s ↦ (hs s).2)
        (ContinuousMap.ext hact) hρ).trans (zoomValued_spatial _ _ _ _ _ _).symm,
      fun s ↦ ⟨(hp s).1, ?_, ?_, fun y ↦ ?_⟩⟩
    · simp only [sourceShift]
      rw [hbase s, (hs s).2]
      rfl
    · funext i
      simp only [zoomedCentre]
      rw [(hp s).2.1, (hs s).1, (hs s).2]
    · simp only [zoomedPlane]
      rw [(hp s).2.2.1, (hs s).2]
    · simp only [zoomedHeight]
      rw [(hp s).2.2.2, (hs s).1, (hs s).2]

/-- **Where nothing is shifted, rescaled or moved the graphs are the chosen ones.** -/
theorem graph_eq_graph_one
    (h : ∀ s : ExtSimplex L.unop.len, G.shift w D s.1 = 0 ∧ G.size w D s.1 = 1)
    (hfollow : ∀ q, G.follow w D q = q.2) :
    (G.toGraphChoice hmem).graph w D = C.graph (fun _ ↦ 1) D :=
  GraphChoice.graph_eq_graph
    (funext fun i ↦ IntSimplex.ext
      (funext₂ fun j s ↦ by
        simp [toGraphChoice, (zoomIntervals_eq _ _ _ (C.intervals (fun _ ↦ 1) D) i j s).1,
          (h s).1, (h s).2])
      (funext₂ fun j s ↦ by
        simp [toGraphChoice, (zoomIntervals_eq _ _ _ (C.intervals (fun _ ↦ 1) D) i j s).2,
          (h s).1, (h s).2]))
    (zoomValued_eq_self (G.contDiff_sourceShift w D) (G.contDiff_size w D) (G.size_pos w D)
      C.action (G.follow w D) (C.source (fun _ ↦ 1) D)
      (fun s ↦ ⟨funext fun i ↦ by simp [sourceShift, (h s).2], (h s).2⟩) hfollow)
    rfl rfl fun s ↦ by
      refine ⟨rfl, funext fun i ↦ ?_, ?_, fun y ↦ ?_⟩
      · simp [toGraphChoice, zoomedCentre, (h s).1, (h s).2]
      · ext v i
        simp [toGraphChoice, zoomedPlane, (h s).2,
          show (fun _ : Fin (k + n) ↦ (1 : ℝ)) = 1 from rfl]
      · simp [toGraphChoice, zoomedHeight, (h s).1, (h s).2]

end GraphZoom

/-- **The zoomed graphs are reached** from a deformation ending on the chosen ones. -/
theorem SimplexData.Stage.IsReached.graphZoom {f₀ last : S.Stage}
    (hreach : SimplexData.Stage.IsReached f₀ last) {C : GraphChoice S r} (G : GraphZoom C)
    (hmem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L), G.labelled w D ∈ Z.obj L)
    (hlast : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      S.toSimplex (last.deform (fun _ ↦ 1) D) = C.graph (fun _ ↦ 1) D)
    (h : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L) (s : ExtSimplex L.unop.len),
      G.shift (fun _ ↦ 0) D s.1 = 0 ∧ G.size (fun _ ↦ 0) D s.1 = 1)
    (hfollow : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L) q, G.follow (fun _ ↦ 0) D q = q.2) :
    SimplexData.Stage.IsReached f₀ (G.toGraphChoice hmem).stage :=
  hreach.step fun L D ↦ (hlast L D).trans <|
    ((G.graph_eq_graph_one _ D hmem (h L D) (hfollow L D)).symm).trans
      ((G.toGraphChoice hmem).toSimplex_stage _ D).symm

end TangleGeneral.Higher

end

import Canon.Lemmas.Bordism.Higher.Box
import Canon.Lemmas.Tangle.Higher.TangSimplex
import Canon.TangleGeneral.Higher.Proofs.SheetPatch

/-!
# Framed families of parametrised sheets

A smooth family of maps of `ℝ^n` into the coordinates of a box, with a continuous inverse, cuts a
family of tangles of dimension `n` out of the boxes as soon as, over the intervals of every
direction, it is submersive to the coordinates from that direction on.  A continuous family of
injective linear maps, from its differential to a parametrisation of the plane of the last `n`
coordinates, frames it by the planes orthogonal to their images.

## Main definitions

* `TangleGeneral.Higher.Sheet`: the framed families of sheets.
* `TangleGeneral.Higher.Sheet.IsPlaced`: the condition on the intervals.
* `TangleGeneral.Higher.Sheet.tangle`: the families of tangles.

## Main results

* `TangleGeneral.Higher.Sheet.tangle_reindex`, `tangle_spatial`: naturality.
-/

open Set Function HigherBord HigherTangle Module
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ}

/-- A framed family of sheets in `k + n` box coordinates over the extended simplex: the sheets
with their coordinates as continuous functions of the points, and injective maps turning the
differentials to parametrisations of the plane of the last `n` coordinates. -/
structure Sheet (k n l : ℕ) where
  /-- The sheets, with the coordinates of the sheet first. -/
  path : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ
  /-- The coordinates of a point. -/
  coord : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → Fin n → ℝ
  /-- The turning maps. -/
  frame : ((Fin n → ℝ) × ExtSimplex l) × unitInterval → (Fin n → ℝ) →L[ℝ] Fin (k + n) → ℝ
  /-- The sheets are smooth. -/
  smooth_path : ContDiff ℝ ∞ path
  /-- The coordinates are continuous. -/
  continuous_coord : Continuous coord
  /-- They are left inverse to the sheets. -/
  coord_path : ∀ τ (s : ExtSimplex l), coord (path (τ, s.1), s.1) = τ
  /-- The turning maps are continuous. -/
  continuous_frame : Continuous frame
  /-- They are injective. -/
  frame_injective : ∀ q, Injective (frame q)
  /-- They start at the differential. -/
  frame_zero : ∀ τ (s : ExtSimplex l) v, frame ((τ, s), 0) v = fderiv ℝ path (τ, s.1) (v, 0)
  /-- They end in the plane of the last `n` coordinates. -/
  frame_one : ∀ q v (i : Fin k), frame (q, 1) v (Fin.castAdd n i) = 0

namespace Sheet

variable (C : Sheet k n l) {kk : Fin (k + n) → ℕ} {I : ∀ i, IntSimplex (kk i) l}

/-- The points of the sheets in the boxes. -/
def carrier (I : ∀ i, IntSimplex (kk i) l) : Set (Total 0 (k + n) l) :=
  {x | x.2 ∈ boxFamily I ∧ x.2.1 = C.path (C.coord (x.2.1, x.2.2.1), x.2.2.1)}

/-- A point is on a sheet when it is a value of it. -/
theorem mem_carrier_iff {x : Total 0 (k + n) l} :
    x ∈ C.carrier I ↔ x.2 ∈ boxFamily I ∧ ∃ τ, x.2.1 = C.path (τ, x.2.2.1) := by
  refine ⟨fun h ↦ ⟨h.1, _, h.2⟩, fun ⟨h, τ, hτ⟩ ↦ ⟨h, ?_⟩⟩
  rw [hτ, C.coord_path]

/-- The condition on the intervals: over those of a direction the sheets in the boxes are
submersive to the coordinates from that direction on. -/
def IsPlaced (I : ∀ i, IntSimplex (kk i) l) : Prop :=
  ∀ (τ : Fin n → ℝ) (s : ExtSimplex l), (C.path (τ, s.1), s) ∈ boxFamily I →
    ∀ i j, (I i).a j s ≤ C.path (τ, s.1) i → C.path (τ, s.1) i ≤ (I i).b j s →
      Surjective fun v (r : {r : Fin (k + n) // i ≤ r}) ↦ fderiv ℝ C.path (τ, s.1) (v, 0) r.1

/-- The families of sheets are closed in the boxes. -/
theorem isClosed_eqOn_path :
    IsClosed {x : Total 0 (k + n) l | x.2.1 = C.path (C.coord (x.2.1, x.2.2.1), x.2.2.1)} := by
  have h₁ : Continuous fun x : Total 0 (k + n) l ↦ (x.2.1, x.2.2.1) := by fun_prop
  exact isClosed_eq (continuous_fst.comp continuous_snd)
    (C.smooth_path.continuous.comp ((C.continuous_coord.comp h₁).prodMk
      (continuous_snd.comp h₁)))

variable (I) in
/-- The whole family is one patch of sheets over an open set cutting out the boxes. -/
theorem exists_isSheetPatch : ∃ W,
    IsSheetPatch (C.carrier I) W univ C.path (fun q ↦ C.coord (q.1, q.2.1)) ∧
      ∀ x : Total 0 (k + n) l, x.toAmbient ∈ W ↔ x.2 ∈ boxFamily I := by
  obtain ⟨W, hW, hWI⟩ := exists_isOpen_ambient_box 0 I
  refine ⟨W, ⟨hW, isOpen_univ, C.smooth_path.contDiffOn,
    fun τ s _ _ v w e ↦ C.frame_injective ((τ, s), 0) (by rwa [C.frame_zero, C.frame_zero]),
    fun x hx ↦ ?_, fun τ s _ _ ↦ C.coord_path τ s, ?_⟩, hWI⟩
  · rw [C.mem_carrier_iff]
    exact ⟨fun h ↦ h.2.imp fun _ hτ ↦ ⟨trivial, hτ⟩,
      fun h ↦ ⟨(hWI x).1 hx, h.imp fun _ hτ ↦ hτ.2⟩⟩
  · exact (C.continuous_coord.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).continuousOn

/-- **The bordisms of a placed family of sheets.** -/
def bordism (hI : C.IsPlaced I) : PBordSimplex 0 n (k + n) kk l :=
  patchBordism I (fun _ hx ↦ hx.1)
    (fun _ hK hKc ↦ isCompact_inter_preimage_of_isBounded
      (Set.toFinite (Prod.fst '' C.carrier I)).isBounded
      (fun _ hx hbox ↦ ⟨hbox, C.isClosed_eqOn_path.closure_subset_iff.2 (fun _ hy ↦ hy.2) hx⟩)
      hK hKc)
    (fun x hx ↦ by
      obtain ⟨W, h, hWI⟩ := C.exists_isSheetPatch I
      exact ⟨W, _, _, _, h, (hWI x).2 hx.1⟩)
    fun i j x hx h₁ h₂ ↦ by
      obtain ⟨W, h, hWI⟩ := C.exists_isSheetPatch I
      refine ⟨W, _, _, _, h, (hWI x).2 hx.1, hI _ x.2.2 ?_ i j ?_ ?_⟩
      · rw [← hx.2]
        exact hx.1
      · rwa [← hx.2]
      · rwa [← hx.2]

/-- Near a point of a member in Euclidean coordinates the member is a sheet, whose tangent space
is the image of the differential. -/
theorem fibre_isLocalEquation {s : ExtSimplex l} {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))}
    (hv : v ∈ HigherTangle.fibre (C.carrier I) s) :
    (∃ F, IsLocalEquation (HigherTangle.fibre (C.carrier I) s) v
      (F : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) → Fin (0 + k) → ℝ)) ∧
    tangentSpace (HigherTangle.fibre (C.carrier I) s) v = LinearMap.range
      ((euclidVectorL (k + n)).comp
        (C.frame ((C.coord (fun i ↦ v (Sum.inr i), s.1), s), 0))).toLinearMap := by
  obtain ⟨W, h, hWI⟩ := C.exists_isSheetPatch I
  obtain ⟨hF, hT⟩ := h.fibre_isLocalEquation hv ((hWI (0, fun i ↦ v (Sum.inr i), s)).2 hv.1)
  refine ⟨hF, hT.trans ?_⟩
  congr 3
  exact ContinuousLinearMap.ext fun w ↦ (C.frame_zero _ s w).symm

/-- The turning maps at the points, the parameters and the times. -/
theorem continuous_frameAt :
    Continuous fun p : (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) × ExtSimplex l) × unitInterval ↦
      C.frame ((C.coord (fun i ↦ p.1.1 (Sum.inr i), p.1.2.1), p.1.2), p.2) := by
  have h₁ : Continuous fun p : (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) × ExtSimplex l) ×
      unitInterval ↦ ((fun i ↦ p.1.1 (Sum.inr i), p.1.2.1) :
        (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ)) := by
    fun_prop
  exact C.continuous_frame.comp (((C.continuous_coord.comp h₁).prodMk
    (continuous_snd.comp continuous_fst)).prodMk continuous_snd)

/-- The framing of a member. -/
def framing (I : ∀ i, IntSimplex (kk i) l) (s : ExtSimplex l) :
    Framing (StableFraming.self _) (0 + k) (HigherTangle.fibre (C.carrier I) s) (basePlane 0 k n) :=
  Framing.ofEuclidean (fun _ hv ↦ (C.fibre_isLocalEquation hv).1)
    (fun v t ↦ normalPlaneOf
      (C.frame_injective ((C.coord (fun i ↦ v.1 (Sum.inr i), s.1), s), t)))
    (continuous_normalPlaneOf (C.continuous_frameAt.comp
      (((continuous_subtype_val.comp continuous_fst).prodMk (continuous_const (y := s))).prodMk
        continuous_snd)) fun _ ↦ C.frame_injective _)
    (fun v ↦ by rw [toSubmodule_normalPlaneOf, (C.fibre_isLocalEquation v.2).2])
    fun v ↦ by
      set q := (C.coord (fun i ↦ v.1 (Sum.inr i), s.1), s)
      have hle : LinearMap.range ((euclidVectorL (k + n)).comp (C.frame (q, 1))).toLinearMap ≤
          (basePlane 0 k n)ᗮ := by
        rintro _ ⟨w, rfl⟩
        exact mem_orthogonal_basePlane.2 fun i ↦ by simpa using C.frame_one q w i
      have hrank : finrank ℝ (LinearMap.range
          ((euclidVectorL (k + n)).comp (C.frame (q, 1))).toLinearMap) =
          finrank ℝ ((basePlane 0 k n)ᗮ : Submodule ℝ _) := by
        have h := (basePlane 0 k n).finrank_add_finrank_orthogonal
        simp only [finrank_basePlane, finrank_euclideanSpace, Fintype.card_sum,
          Fintype.card_fin] at h
        have hinj : Injective
            ((euclidVectorL (k + n)).comp (C.frame (q, 1))).toLinearMap :=
          (euclidVectorL_injective _).comp (C.frame_injective _)
        rw [LinearMap.finrank_range_of_inj hinj, finrank_fin_fun]
        omega
      rw [toSubmodule_normalPlaneOf, Submodule.eq_of_le_of_finrank_eq hle hrank,
        Submodule.orthogonal_orthogonal]

/-- **The tangles of a placed family of sheets.** -/
def tangle (hI : C.IsPlaced I) : TangSimplex 0 k n kk l where
  toPBordSimplex := C.bordism hI
  framing := C.framing I
  continuous_framing := continuous_normalPlaneOf (C.continuous_frameAt.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      fun _ ↦ C.frame_injective _

/-- Placed families stay placed over selected intervals. -/
theorem IsPlaced.reindex (hI : C.IsPlaced I) {kk' : Fin (k + n) → ℕ}
    (g : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1)) : C.IsPlaced fun i ↦ (I i).reindex (g i) :=
  fun τ s hbox i j h h' ↦ hI τ s (boxFamily_reindex_subset I g hbox) i (g i j) h h'

/-- Selecting intervals of the tangles of sheets. -/
theorem tangle_reindex (hI : C.IsPlaced I) {kk' : Fin (k + n) → ℕ}
    (g : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1)) :
    (C.tangle hI).reindex g = C.tangle (hI.reindex C g) :=
  TangSimplex.ext_framing (PBordSimplex.ext rfl (Set.ext fun _ ↦
    ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨boxFamily_reindex_subset I g h.1, h.2⟩, h.1⟩⟩))
    fun _ _ _ _ _ ↦ rfl

/-- The sheets over a map of vertices. -/
def spatial {m : ℕ} (C : Sheet k n l) (f : Fin (m + 1) → Fin (l + 1)) : Sheet k n m where
  path q := C.path (q.1, ExtSimplex.pushforward f q.2)
  coord p := C.coord (p.1, ExtSimplex.pushforward f p.2)
  frame q := C.frame ((q.1.1, ExtSimplex.map f q.1.2), q.2)
  smooth_path := C.smooth_path.comp
    (contDiff_fst.prodMk ((ExtSimplex.pushforward f).contDiff.comp contDiff_snd))
  continuous_coord := C.continuous_coord.comp
    (continuous_fst.prodMk ((ExtSimplex.pushforward f).continuous.comp continuous_snd))
  coord_path τ s := C.coord_path τ (ExtSimplex.map f s)
  continuous_frame := C.continuous_frame.comp
    (((continuous_fst.comp continuous_fst).prodMk
      ((ExtSimplex.continuous_map f).comp (continuous_snd.comp continuous_fst))).prodMk
        continuous_snd)
  frame_injective _ := C.frame_injective _
  frame_zero τ s v := by
    have h : HasFDerivAt (fun q : (Fin n → ℝ) × (Fin (m + 1) → ℝ) ↦
        C.path (q.1, ExtSimplex.pushforward f q.2))
        ((fderiv ℝ C.path (τ, ExtSimplex.pushforward f s.1)).comp
          ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prodMap (ExtSimplex.pushforward f))) (τ, s.1) :=
      (C.smooth_path.differentiable (by simp) _).hasFDerivAt.comp (τ, s.1)
        ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prodMap (ExtSimplex.pushforward f)).hasFDerivAt
    rw [h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap',
      Prod.map_apply, map_zero]
    exact C.frame_zero τ (ExtSimplex.map f s) v
  frame_one _ v i := C.frame_one _ v i

/-- Placed families stay placed over a map of vertices. -/
theorem IsPlaced.spatial (hI : C.IsPlaced I) {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) :
    (C.spatial f).IsPlaced fun i ↦ (I i).spatial f := fun τ s hbox i j h h' ↦ by
  have hv : ∀ v, fderiv ℝ (C.spatial f).path (τ, s.1) (v, 0) =
      fderiv ℝ C.path (τ, (ExtSimplex.map f s).1) (v, 0) := fun v ↦
    ((C.spatial f).frame_zero τ s v).symm.trans (C.frame_zero τ (ExtSimplex.map f s) v)
  simp_rw [hv]
  exact hI τ (ExtSimplex.map f s) hbox i j h h'

/-- The tangles of sheets over a map of vertices. -/
theorem tangle_spatial (hI : C.IsPlaced I) {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) :
    (C.tangle hI).spatial f = (C.spatial f).tangle (hI.spatial C f) :=
  TangSimplex.ext_framing (PBordSimplex.ext rfl rfl) fun _ _ _ _ _ ↦ rfl

/-- Families with the same sheets over the simplex and the same turning maps have the same
tangles: the coordinates do not matter. -/
theorem tangle_congr {C' : Sheet k n l}
    (hp : ∀ τ (s : ExtSimplex l), C.path (τ, s.1) = C'.path (τ, s.1)) (hl : C.frame = C'.frame)
    (hI : C.IsPlaced I) (hI' : C'.IsPlaced I) : C.tangle hI = C'.tangle hI' :=
  TangSimplex.ext_framing (PBordSimplex.ext rfl (Set.ext fun x ↦ by
    change x ∈ C.carrier I ↔ x ∈ C'.carrier I
    simp_rw [mem_carrier_iff, hp])) fun s v hv _ t ↦ by
    have e : C'.coord (fun i ↦ v (Sum.inr i), s.1) = C.coord (fun i ↦ v (Sum.inr i), s.1) := by
      obtain ⟨-, τ, hτ⟩ := (C.mem_carrier_iff).1 hv
      replace hτ : (fun i ↦ v (Sum.inr i)) = C.path (τ, s.1) := hτ
      rw [hτ, C.coord_path, hp, C'.coord_path]
    refine normalPlaneOf_congr (hL := C.frame_injective _) (hL' := C'.frame_injective _) ?_
    show C.frame ((C.coord _, s), t) = C'.frame ((C'.coord _, s), t)
    rw [hl, e]

end Sheet

end TangleGeneral.Higher

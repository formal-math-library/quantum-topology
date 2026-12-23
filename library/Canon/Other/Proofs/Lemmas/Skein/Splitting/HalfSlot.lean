import Canon.Other.Proofs.Lemmas.Skein.LocalModel.HalfPlaneCharts
import Canon.Other.Proofs.Lemmas.Skein.Splitting.SlotPair

/-!
# The half of a slot next to the edge

The part of a slot at distance at most one half from the edge is a slot. For two slots whose parts
beyond that are given, these parts go to the outside, and a filling of the two slots fills the two
halves.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff TensorProduct

namespace Canon.Skein.Splitting

/-- Coordinates in the half as coordinates in the slot. -/
def halfCoord (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (q.1 / 2, q.2.1, q.2.2)

/-- The contraction to the half of the half plane next to its edge. -/
def halfMap (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := !₂[v 0 / 2, v 1]

/-- The contraction is a positive chart of the half plane. -/
lemma isPositiveHalfPlaneChart_halfMap :
    IsPositiveHalfPlaneChart (ManifoldOrientation.halfSpace 2)
      fun p => planeCoords (halfMap p.1 0) (halfMap p.1 1) := by
  have hd : ∀ v e, fderiv ℝ halfMap v e = !₂[e 0 / 2, e 1] := fun v e => by
    set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi
        ![(2⁻¹ : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)])
    have : halfMap = L := by
      funext v
      ext i
      fin_cases i <;> simp [halfMap, L, div_eq_inv_mul]
    rw [this, L.fderiv]
    ext i
    fin_cases i <;> simp [L, div_eq_inv_mul]
  refine isPositiveHalfPlaneChart_planeCoords (contDiff_euclidean.2 fun i => ?_) (fun v w e => ?_)
    (fun v => ?_) fun v => ?_
  · fin_cases i <;> simp [halfMap] <;> fun_prop
  · refine PiLp.ext fun i => ?_
    fin_cases i
    exacts [(div_left_inj' two_ne_zero).1 (congrArg (· 0) e), congrArg (· 1) e]
  · show 0 ≤ halfMap v 0 ↔ 0 ≤ v 0
    simp [halfMap]
    constructor <;> intro h <;> linarith
  · simp [hd, SmoothDisc.cross]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F}

/-- The half of a slot next to the edge. -/
def Slot.half (W : Slot o) : Slot o where
  chart := W.chart ∘ fun p => planeCoords (halfMap p.1 0) (halfMap p.1 1)
  center := W.center
  size := W.size
  positive := W.positive.comp isPositiveHalfPlaneChart_halfMap
  size_pos := W.size_pos
  bottom := W.bottom
  top := W.top

/-- Points of the half are points of the slot. -/
lemma Slot.half_point (W : Slot o) {q : ℝ × ℝ × ℝ} (h : 0 ≤ q.1) :
    W.half.point q = W.point (halfCoord q) := by
  refine Prod.ext ?_ rfl
  show W.chart (planeCoords _ _) = W.chart (planeCoords _ _)
  simp [halfMap, halfCoord, planeCoords_zero h, planeCoords_one h]

/-- Framed points of the half are framed points of the slot. -/
lemma Slot.half_frame (W : Slot o) {q : ℝ × ℝ × ℝ} (h : 0 ≤ q.1) :
    W.half.frame q = W.frame (halfCoord q) := by
  have e := W.half_point h
  show vertPoint (W.half.surf q.1 q.2.1) (W.half.height q.2.2) (W.half.size / 4) = _
  rw [show W.half.surf q.1 q.2.1 = (W.half.point q).1 from rfl, e]
  rfl

namespace SlotPair

variable {κ : Type*} {M : κ → Type*} [∀ k, TopologicalSpace (M k)]
  [∀ k, ChartedSpace (EuclideanHalfSpace 2) (M k)] [∀ k, IsManifold (𝓡∂ 2) ∞ (M k)]
  {o : ∀ k, ManifoldOrientation (𝓡∂ 2) (M k)}

/-- The halves of two slots, given parts beyond them outside. -/
def half (D : SlotPair o) (Q : Bool → Set (ℝ × ℝ × ℝ)) (hQ : ∀ s, ∀ q ∈ Q s, 1 / 2 ≤ q.1) :
    SlotPair o where
  place := D.place
  slot s := (D.slot s).half
  rest k := D.rest k ∪ D.points ⟨Q true, ∅⟩ true k ∪ D.points ⟨Q false, ∅⟩ false k
  restEnds := D.restEnds
  avoids := by
    intro s p hp ⟨q, ⟨⟨hq0, hq1⟩, hz⟩, e⟩
    rw [Slot.half_point _ hq0] at e
    have hin : p.proj ∈ (D.slot s).inner := e ▸ ⟨halfCoord q, ⟨⟨show 0 ≤ q.1 / 2 by linarith,
      show q.1 / 2 < 1 by linarith⟩, hz⟩, rfl⟩
    have hown : ∀ t, p ∈ D.points ⟨Q t, ∅⟩ t (D.place s) → False := by
      intro t ht
      by_cases hts : t = s
      · subst hts
        rw [points, sigmaPart_self] at ht
        obtain ⟨c, hc, rfl⟩ := ht
        have hc1 := hQ t c hc
        have h1 : (halfCoord q).1 = c.1 := congrArg Prod.fst
          ((D.slot t).point_injOn (show 0 ≤ (halfCoord q).1 from show 0 ≤ q.1 / 2 by linarith)
            (show 0 ≤ c.1 by linarith) e)
        change q.1 / 2 = c.1 at h1
        linarith
      · obtain rfl : t = !s := by cases s <;> cases t <;> simp_all
        obtain ⟨x, -, hx⟩ := hin
        exact D.notMem_range_of_mem_points ht ⟨_, congrArg Prod.fst hx⟩
    rcases hp with (hp | hp) | hp
    exacts [D.avoids s p hp hin, hown true hp, hown false hp]
  avoids_ends := by
    intro s e he ⟨q, ⟨⟨hq0, hq1⟩, hz⟩, eq⟩
    rw [Slot.half_point _ hq0] at eq
    exact D.avoids_ends s e he (eq ▸ ⟨halfCoord q, ⟨⟨show 0 ≤ q.1 / 2 by linarith,
      show q.1 / 2 < 1 by linarith⟩, hz⟩, rfl⟩)
  gap := by
    have notBoundary : ∀ {k t} (p : FramedPoint (M k)), p ∈ D.points ⟨Q t, ∅⟩ t k →
        ¬(𝓡∂ 2).IsBoundaryPoint p.proj.1 := by
      rintro k t p ⟨_, ⟨c, hc, rfl⟩, e⟩
      obtain ⟨rfl, e⟩ := Sigma.mk.inj e
      obtain rfl := eq_of_heq e
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        ((D.slot t).isInteriorPoint_surf (by linarith [hQ t c hc]) _)
    intro s p hp hs
    have h0 : ((D.slot s).half.surf 0 0) = (D.slot s).surf 0 0 :=
      congrArg Prod.fst ((D.slot s).half_point (q := (0, 0, 0)) le_rfl) |>.trans
        (by simp [Slot.point, halfCoord])
    rw [h0] at hs
    rcases hp with (hp | hp) | hp
    · exact D.gap s p hp hs
    all_goals
      have hb : (𝓡∂ 2).IsBoundaryPoint p.proj.1 :=
        connectedComponentIn_subset ((𝓡∂ 2).boundary _) _ hs
      exact absurd hb (notBoundary p hp)
  apart s x y := D.apart s _ _
  edge := by
    intro s z h
    rw [show (D.slot s).half.surf 0 0 = (D.slot s).surf 0 0 from
      congrArg Prod.fst ((D.slot s).half_point (q := (0, 0, 0)) le_rfl) |>.trans
        (by simp [Slot.point, halfCoord])] at h
    obtain ⟨p, rfl⟩ := D.edge s z h
    refine ⟨planeCoords (2 * p.1 0) (p.1 1), congrArg (D.slot s).chart (Subtype.ext ?_)⟩
    have hp := p.2
    simp [halfMap, planeCoords_zero (mul_nonneg zero_le_two hp),
      planeCoords_one (mul_nonneg zero_le_two hp), val_planeCoords hp]

variable {D : SlotPair o} {Q : Bool → Set (ℝ × ℝ × ℝ)} {hQ : ∀ s, ∀ q ∈ Q s, 1 / 2 ≤ q.1}
  {P P' : Bool → Part} {T : ∀ k, StatedTangle (M k)}

/-- A filling of the slots fills the halves. -/
theorem IsFilled.half (h : D.IsFilled P T)
    (hc : ∀ s, (P s).coords = halfCoord '' (P' s).coords ∪ Q s)
    (he : ∀ s, (P s).ends = Prod.map halfCoord id '' (P' s).ends)
    (h0 : ∀ s, ∀ q ∈ (P' s).coords, 0 ≤ q.1) (h0' : ∀ s, ∀ e ∈ (P' s).ends, 0 ≤ e.1.1) :
    (D.half Q hQ).IsFilled P' T := by
  have hp : ∀ s k, D.points (P s) s k =
      (D.half Q hQ).points (P' s) s k ∪ D.points ⟨Q s, ∅⟩ s k := fun s k => by
    simp only [points, sigmaPart, hc s, image_union, preimage_union]
    refine congrArg (· ∪ _) ?_
    rw [← image_comp (D.slot s).frame]
    have hI : ((D.slot s).frame ∘ halfCoord) '' (P' s).coords =
        (D.slot s).half.frame '' (P' s).coords :=
      image_congr fun q hq => ((D.slot s).half_frame (h0 s q hq)).symm
    rw [hI]
    rfl
  have hend : ∀ s k, D.endsOf (P s) s k = (D.half Q hQ).endsOf (P' s) s k := fun s k => by
    simp only [endsOf, sigmaPart, he s, ← image_comp (Prod.map (D.slot s).point id)]
    exact congrArg (fun X => Sigma.mk k ⁻¹' (Sigma.mk (D.place s) '' X))
      (image_congr fun e he' => Prod.ext ((D.slot s).half_point (h0' s e he')).symm rfl)
  intro k
  obtain ⟨h1, h2⟩ := h k
  refine ⟨?_, by rw [h2, hend, hend]; rfl⟩
  rw [h1, hp, hp]
  show _ = D.rest k ∪ _ ∪ _ ∪ _ ∪ _
  ac_rfl

end SlotPair

end Canon.Skein.Splitting

end

/-
The position of a truncation triangle of a lift in the plane of its cusp.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Holonomy.CornerChart
import Canon.ThreeDIndex.Invariance.Proofs.Holonomy.CuspShift

/-!
# Positions of truncation triangles

In the coordinate of its ideal vertex a truncation triangle of a lift has a position in the plane.
The position does not depend on the chart at the corner, glued lifts have equal positions along
their common side, and a translate has the position moved by the shift of the element.

## Main definitions

* `SpineCalculus.CornerChart.position`: the position read in a chart.
* `SpineCalculus.cornerVector`: the position of a corner of a lift, in the component of its cusp.

## Main results

* `SpineCalculus.cornerVector_gluing`: glued lifts agree along the common side.
* `SpineCalculus.cornerVector_smul`: translates differ by the shift.
-/

noncomputable section

open Set Filter TuraevViro TuraevViro.GluedTetrahedra Hyperbolic Hyperbolic.CompleteStructure
open scoped MatrixGroups Manifold OnePoint Topology

namespace SpineCalculus

open Canon.UpperHalfSpace3 (Gaussian.torusExp Gaussian.exists_eq_add_of_torusExp_eq)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)} {k : ℕ}
  {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ} (hS : S.IsOriented)
  (h : S.IsCuspCoordinates m l g a b)

/-- The translate of the centre of a cusp. -/
def translatedCentre (γ : S.Γ) (i : Fin k) : S.Cusp :=
  ⟨moebiusAtInfinity ((lift hS).toFun γ * g i) ∞,
    h.isParabolicFixedPoint_centre hS (by rw [moebius_lift]; exact γ.2) i⟩

/-- The vector between the translated coordinate of a cusp and that of the translated centre. -/
def frameVector (γ : S.Γ) (i : Fin k) : ℂ :=
  ((h.coord hS (translatedCentre hS h γ i))⁻¹ •
    (γ • (g i • UpperHalfSpace.mk 0 1 one_pos))).z

/-- The translated coordinate is that of the translated centre, moved by the vector. -/
theorem smul_smul_eq_coord_shift (γ : S.Γ) (i : Fin k) :
    cuspIndex hS h (translatedCentre hS h γ i) = i ∧ ∀ x, γ • (g i • x) =
      h.coord hS (translatedCentre hS h γ i) • UpperHalfSpace.shift (frameVector hS h γ i) x := by
  obtain ⟨hi, w, hw⟩ := exists_smul_eq_coord_shift hS h (p := translatedCentre hS h γ i)
    (A := (lift hS).toFun γ) (i := i) (by rw [moebius_lift]; exact γ.2) rfl
  have key : ∀ x, γ • (g i • x) =
      h.coord hS (translatedCentre hS h γ i) • UpperHalfSpace.shift w x := fun x => by
    rw [← hw, mul_smul, show γ • (g i • x) = γ.1 (g i • x) from rfl, ← moebius_lift hS γ]
    rfl
  have e : frameVector hS h γ i = w := by
    rw [frameVector, key, inv_smul_smul]
    exact zero_add w
  exact ⟨hi, fun x => by rw [e, key]⟩

/-- Translating further adds the shift. -/
theorem frameVector_mul (δ γ : S.Γ) (i : Fin k) :
    (letI := cuspAction hS; translatedCentre hS h (δ * γ) i = δ • translatedCentre hS h γ i) ∧
      frameVector hS h (δ * γ) i =
        shiftVector hS h δ (translatedCentre hS h γ i) + frameVector hS h γ i := by
  let := cuspAction hS
  have hc : translatedCentre hS h (δ * γ) i = δ • translatedCentre hS h γ i := Subtype.ext <| by
    show moebiusAtInfinity _ ∞ = moebiusAtInfinity _ (moebiusAtInfinity _ ∞)
    rw [← moebiusAtInfinity_mul, ← mul_assoc]
    exact SiteCells.moebiusAtInfinity_eq_of_moebius_eq (by
      rw [map_mul, map_mul, map_mul, moebius_lift, moebius_lift, moebius_lift]; rfl) _
  refine ⟨hc, ?_⟩
  have h1 := (smul_smul_eq_coord_shift hS h γ i).2 (UpperHalfSpace.mk 0 1 one_pos)
  rw [frameVector, mul_smul, h1, (smul_coord_smul hS h δ _).2, ← hc, inv_smul_smul]
  show 0 + frameVector hS h γ i + shiftVector hS h δ _ = _
  ring

variable {C : CuspCover S g}

/-- The position of a point near a corner, read in a chart. -/
def CornerChart.positionAt {L : T.Lift S} {d : Fin 4} (c : CornerChart C L d)
    (x : cornerNhd d c.width) : ℂ :=
  C.vec c.idx (c.plane x) + frameVector hS h c.deck c.idx

/-- The position of the truncation triangle, read in a chart. -/
def CornerChart.position {L : T.Lift S} {d : Fin 4} (c : CornerChart C L d)
    (y : trianglePoints d) : ℂ :=
  c.positionAt hS h ⟨y.1, trianglePoints_subset_cornerNhd c.width_pos y.2⟩

/-- The position in a chart is continuous. -/
theorem CornerChart.continuous_positionAt {L : T.Lift S} {d : Fin 4} (c : CornerChart C L d) :
    Continuous (c.positionAt hS h) :=
  ((C.vec c.idx).continuous.comp c.plane.continuous).add continuous_const

variable [T2Space M] [CompactSpace M]

/-- Where two lifts agree, their charts give one translated centre and one position. -/
theorem CornerChart.positionAt_eq {L L' : T.Lift S} {d d' : Fin 4} (c : CornerChart C L d)
    (c' : CornerChart C L' d') (x : cornerNhd d c.width) (x' : cornerNhd d' c'.width)
    (hx : x.1 ∈ puncturedTetrahedron) (hx' : x'.1 ∈ puncturedTetrahedron)
    (he : L'.map ⟨x'.1, hx'⟩ = L.map ⟨x.1, hx⟩) :
    translatedCentre hS h c'.deck c'.idx = translatedCentre hS h c.deck c.idx ∧
      c'.positionAt hS h x' = c.positionAt hS h x := by
  have hM : cutPoint T L'.tet ⟨x'.1, x'.2.1⟩ = cutPoint T L.tet ⟨x.1, x.2.1⟩ :=
    ((L'.proj_map ⟨x'.1, hx'⟩).symm.trans (by rw [he])).trans (L.proj_map ⟨x.1, hx⟩)
  have ht := c.coord_lt C x hx
  have hmap := c.map_eq x hx
  have hv := c.torusExp_plane x
  have hmap' := c'.map_eq x' hx'
  have hv' := c'.torusExp_plane x'
  obtain ⟨i, γ, ε, hε, hε', P, hmem, hP, hmapP⟩ := c
  obtain ⟨i', γ', ε', hε0', hεle', P', hmem', hP', hmapP'⟩ := c'
  obtain rfl : i' = i := by_contra fun hii =>
    Set.disjoint_left.1 (C.disjoint_band hii) (hmem' x') (hM ▸ hmem x)
  have hco : C.coord i' ⟨_, hmem' x'⟩ = C.coord i' ⟨_, hmem x⟩ :=
    congrArg (C.coord i') (Subtype.ext hM)
  rw [hco] at hmap' hv'
  set t := (C.coord i' ⟨_, hmem x⟩).2
  obtain ⟨n₁, n₂, hn⟩ := Gaussian.exists_eq_add_of_torusExp_eq (hv'.trans hv.symm)
  obtain ⟨τ, hτ, hlift⟩ := C.lift_add i' n₁ n₂
  have hlo : C.low i' < t := (C.coord_mem _ _).1
  have hP'x : P' x' = P x + ((n₁ : ℝ), (n₂ : ℝ)) := by assumption
  rw [hP'x, hlift _ _ hlo ht, he, hmap, ← mul_smul] at hmap'
  obtain rfl : γ = γ' * τ := Lift.eq_of_apply_eq (p := C.lift i' (P x, t)) hmap'
  set w := C.vec i' ((n₁ : ℝ), (n₂ : ℝ))
  have hframe : ∀ z, (γ' * τ) • (g i' • z) = γ' • (g i' • UpperHalfSpace.shift w z) := fun z => by
    rw [mul_smul, hτ]
  have hc : translatedCentre hS h γ' i' = translatedCentre hS h (γ' * τ) i' := Subtype.ext <| by
    show moebiusAtInfinity _ ∞ = moebiusAtInfinity _ ∞
    rw [SiteCells.moebiusAtInfinity_eq_of_moebius_eq (A := (lift hS).toFun (γ' * τ) * g i')
      (A' := (lift hS).toFun γ' * g i' * translationMatrix w) ?_ ∞,
      moebiusAtInfinity_mul ((lift hS).toFun γ' * g i') (translationMatrix w) ∞]
    · rw [show moebiusAtInfinity (translationMatrix w) ∞ = ∞ from
        OnePoint.smul_infty_eq_self_iff.2 (by
          simp [translationMatrix, Matrix.SpecialLinearGroup.toGL])]
    · refine IsometryEquiv.ext fun z => ?_
      rw [map_mul, map_mul, map_mul, moebius_lift, moebius_lift,
        moebius_translationMatrix]
      exact hframe z
  refine ⟨hc, ?_⟩
  have h1 := (smul_smul_eq_coord_shift hS h (γ' * τ) i').2 (UpperHalfSpace.mk 0 1 one_pos)
  rw [hframe, (smul_smul_eq_coord_shift hS h γ' i').2, hc] at h1
  have h2 : 0 + w + frameVector hS h γ' i' = 0 + frameVector hS h (γ' * τ) i' :=
    congrArg UpperHalfSpace.z (smul_left_cancel _ h1)
  show C.vec i' (P' x') + frameVector hS h γ' i' =
    C.vec i' (P x) + frameVector hS h (γ' * τ) i'
  rw [hP'x, map_add, add_assoc]
  congr 1
  simpa using h2

/-- Where two lifts agree along a segment into a triangle, they have one translated centre and one
position at its end. -/
theorem CornerChart.position_eq {L L' : T.Lift S} {d d' : Fin 4} (c : CornerChart C L d)
    (c' : CornerChart C L' d') (σ : Equiv.Perm (Fin 4)) (y : trianglePoints d)
    (y' : trianglePoints d') (hy : y'.1 = y.1 ∘ σ) (u : puncturedTetrahedron)
    (he : ∀ (s : ℝ) (x : puncturedTetrahedron), x.1 = (1 - s) • y.1 + s • u.1 →
      L'.map (renamePunctured σ x) = L.map x) :
    translatedCentre hS h c'.deck c'.idx = translatedCentre hS h c.deck c.idx ∧
      c'.position hS h y' = c.position hS h y := by
  let x : ℕ → Fin 4 → ℝ := fun n =>
    (1 - 1 / ((n : ℝ) + 1)) • y.1 + (1 / ((n : ℝ) + 1)) • u.1
  have hycut : ∀ e, y.1 e ≤ 2 / 3 := (trianglePoints_subset_cornerNhd one_pos y.2).1.2
  have hxp : ∀ n, x n ∈ puncturedTetrahedron := fun n => by
    have h0 : (0 : ℝ) < 1 / (n + 1) := by positivity
    have h1 : (1 : ℝ) / (n + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
    refine ⟨convex_stdSimplex ℝ (Fin 4) y.2.1 u.2.1 (by linarith) h0.le (by ring), fun e => ?_⟩
    have := u.2.2 e
    have := hycut e
    simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  have hlim : Tendsto x atTop (𝓝 y.1) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [x] using (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).smul_const y.1).add
      (h0.smul_const u.1)
  have hlim' : Tendsto (fun n => x n ∘ σ) atTop (𝓝 y'.1) := by
    rw [hy]
    exact tendsto_pi_nhds.2 fun e => tendsto_pi_nhds.1 hlim (σ e)
  have hev : ∀ᶠ n in atTop, x n ∈ cornerNhd d c.width ∧ x n ∘ σ ∈ cornerNhd d' c'.width := by
    filter_upwards [(tendsto_pi_nhds.1 hlim d).eventually
        (lt_mem_nhds (show 2 / 3 - c.width < y.1 d by rw [y.2.2]; linarith [c.width_pos])),
      (tendsto_pi_nhds.1 hlim' d').eventually
        (lt_mem_nhds (show 2 / 3 - c'.width < y'.1 d' by rw [y'.2.2]; linarith [c'.width_pos]))]
      with n h1 h2
    exact ⟨⟨⟨(hxp n).1, fun e => ((hxp n).2 e).le⟩, h1⟩,
      ⟨(comp_mem_puncturedTetrahedron σ (hxp n)).1,
        fun e => ((comp_mem_puncturedTetrahedron σ (hxp n)).2 e).le⟩, h2⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hagree := fun n : ℕ => c.positionAt_eq hS h c' ⟨_, (hN _ (Nat.le_add_left N n)).1⟩
    ⟨_, (hN _ (Nat.le_add_left N n)).2⟩ (hxp _) (comp_mem_puncturedTetrahedron σ (hxp _))
    (he _ ⟨_, hxp (n + N)⟩ rfl)
  refine ⟨(hagree 0).1, tendsto_nhds_unique
    (((c'.continuous_positionAt hS h).tendsto _).comp (tendsto_subtype_rng.2
      (hlim'.comp (tendsto_add_atTop_nat N))))
    ((((c.continuous_positionAt hS h).tendsto _).comp (tendsto_subtype_rng.2
      (hlim.comp (tendsto_add_atTop_nat N)))).congr fun n => (hagree n).2.symm)⟩

/-- The position in a chart, in the component of its cusp. -/
def CornerChart.vector {L : T.Lift S} {d : Fin 4} (c : CornerChart C L d) (y : trianglePoints d) :
    Fin k → ℂ :=
  Pi.single c.idx (c.position hS h y)

/-- Where two lifts agree along a segment into a triangle, they have one vector at its end. -/
theorem CornerChart.vector_eq {L L' : T.Lift S} {d d' : Fin 4} (c : CornerChart C L d)
    (c' : CornerChart C L' d') (σ : Equiv.Perm (Fin 4)) (y : trianglePoints d)
    (y' : trianglePoints d') (hy : y'.1 = y.1 ∘ σ) (u : puncturedTetrahedron)
    (he : ∀ (s : ℝ) (x : puncturedTetrahedron), x.1 = (1 - s) • y.1 + s • u.1 →
      L'.map (renamePunctured σ x) = L.map x) : c'.vector hS h y' = c.vector hS h y := by
  obtain ⟨h1, h2⟩ := c.position_eq hS h c' σ y y' hy u he
  rw [CornerChart.vector, CornerChart.vector, h2,
    ← (smul_smul_eq_coord_shift hS h c'.deck c'.idx).1, h1,
    (smul_smul_eq_coord_shift hS h c.deck c.idx).1]

variable (C) (hI : ∀ t e, T.ideal t e)

/-- The position of a truncation triangle of a lift in the coordinate of its vertex, in the
component of its cusp. -/
def cornerVector (L : T.Lift S) (d : Fin 4) (y : trianglePoints d) : Fin k → ℂ :=
  (nonempty_cornerChart C hI L d).some.vector hS h y

/-- The vector is read in every chart. -/
theorem cornerVector_eq {L : T.Lift S} {d : Fin 4} (c : CornerChart C L d)
    (y : trianglePoints d) : cornerVector hS h C hI L d y = c.vector hS h y :=
  c.vector_eq hS h (nonempty_cornerChart C hI L d).some 1 y y rfl centre fun _ _ _ => rfl

/-- **Glued lifts have equal positions along the common side.** -/
theorem cornerVector_gluing {L L' : T.Lift S} {e d : Fin 4} (hg : L.IsGlued e L') (hd : d ≠ e)
    (y : trianglePoints d) (hy : y.1 e = 0) (y' : trianglePoints (T.gluingPerm L.tet e d))
    (hy' : y'.1 = y.1 ∘ (T.gluingPerm L.tet e).symm) :
    cornerVector hS h C hI L' _ y' = cornerVector hS h C hI L d y := by
  refine CornerChart.vector_eq hS h _ _ (T.gluingPerm L.tet e).symm y y' hy'
    (⟨fun i => if i = e then 0 else 1 / 3,
      ⟨fun i => by dsimp only; split_ifs <;> norm_num, by
        fin_cases e <;> simp [Fin.sum_univ_four] <;> norm_num⟩,
      fun i => by dsimp only; split_ifs <;> norm_num⟩) fun s x hx => ?_
  exact hg.2 x _ (by rw [hx]; simp [hy]) rfl

/-- **A translate has the position moved by the shift.** -/
theorem cornerVector_smul {v : Fin 4 → OnePoint ℂ} (δ : S.Γ) (L : T.Lift S)
    (hv : L.HasIdealVertices v) (d : Fin 4) {p : S.Cusp} (hp : p.1 = v d) (y : trianglePoints d) :
    cornerVector hS h C hI (Lift.smul δ L) d y = cornerVector hS h C hI L d y +
      (letI := cuspAction hS; (cuspShift hS h).shift δ p) := by
  set c := (nonempty_cornerChart C hI L d).some with hc
  let c' : CornerChart C (Lift.smul δ L) d :=
    { idx := c.idx
      deck := δ * c.deck
      width := c.width
      width_pos := c.width_pos
      width_le := c.width_le
      plane := c.plane
      mem_band := c.mem_band
      torusExp_plane := c.torusExp_plane
      map_eq := fun x hx => by
        rw [Lift.smul_map, c.map_eq x hx, mul_smul]
        rfl }
  obtain rfl : p = translatedCentre hS h c.deck c.idx := Subtype.ext <| hp.trans <|
    (c.vertex_eq hI hS hv).trans (moebiusAtInfinity_mul _ _ _).symm
  rw [cornerVector_eq hS h C hI c', cornerVector, ← hc, cuspShift_apply,
    (smul_smul_eq_coord_shift hS h c.deck c.idx).1, CornerChart.vector, CornerChart.vector,
    ← Pi.single_add]
  congr 1
  show C.vec c.idx (c.plane _) + frameVector hS h (δ * c.deck) c.idx =
    C.vec c.idx (c.plane _) + frameVector hS h c.deck c.idx + _
  rw [(frameVector_mul hS h δ c.deck c.idx).2]
  ring

end SpineCalculus

end

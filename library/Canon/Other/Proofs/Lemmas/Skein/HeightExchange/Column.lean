import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.Reframe
import Canon.Other.Proofs.Lemmas.Skein.Splitting.EdgeExchange
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.Column

/-!
# An outlet in a column with two straight strands

A stated tangle that agrees in a column at a boundary edge with two straight strands of different
heights, the framing halved, fills an outlet with two chords. The slot is the column with the
plane squeezed into the box, so that the strands keep their positions `± 1/4`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Real

namespace Canon.Skein

open Splitting
open Bigon (StripCurve coordSet graphCurve pairChordHeight IsGraphPair)

/-- The plane squeezed into the box, the points `(0, ± 1/4)` staying. -/
def squeezeMap (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.arctan (v 0) / π, Real.arctan (4 * v 1) / π]

/-- The place in the column of a point with coordinates in the slot. -/
def squeezePoint (q : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.arctan q.1 / π, Real.arctan (4 * q.2.1) / π, 2 * q.2.2 - 1]

lemma contDiff_squeezeMap : ContDiff ℝ ∞ squeezeMap :=
  contDiff_euclidean.2 fun i => by
    fin_cases i
    · exact (Real.contDiff_arctan.comp (contDiff_piLp_apply 2)).div_const _
    · exact (Real.contDiff_arctan.comp (contDiff_const.mul (contDiff_piLp_apply 2))).div_const _

lemma injective_squeezeMap : Injective squeezeMap := fun v w e => by
  have e0 : Real.arctan (v 0) / π = Real.arctan (w 0) / π := congrArg (· 0) e
  have e1 : Real.arctan (4 * v 1) / π = Real.arctan (4 * w 1) / π := congrArg (· 1) e
  rw [div_left_inj' Real.pi_ne_zero] at e0 e1
  ext i
  fin_cases i
  · exact Real.arctan_injective e0
  · exact mul_left_cancel₀ four_ne_zero (Real.arctan_injective e1)

lemma arctan_div_pi_nonneg {x : ℝ} : 0 ≤ Real.arctan x / π ↔ 0 ≤ x := by
  rw [le_div_iff₀ Real.pi_pos, zero_mul]
  simp

lemma cross_fderiv_squeezeMap_pos (v : EuclideanSpace ℝ (Fin 2)) :
    0 < SmoothDisc.cross (fderiv ℝ squeezeMap v (EuclideanSpace.single 0 1))
      (fderiv ℝ squeezeMap v (EuclideanSpace.single 1 1)) := by
  have key : ∀ e : EuclideanSpace ℝ (Fin 2), fderiv ℝ squeezeMap v e =
      !₂[1 / (1 + v 0 ^ 2) * e 0 / π, 1 / (1 + (4 * v 1) ^ 2) * (4 * e 1) / π] := by
    intro e
    have hl : HasDerivAt (fun s : ℝ => v + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add v
    have hi : ∀ i, HasDerivAt (fun s : ℝ => (v + s • e) i) (e i) 0 := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hl
    have h1 := ((Real.hasDerivAt_arctan _).comp (0 : ℝ) (hi 0)).div_const π
    have h2 := ((Real.hasDerivAt_arctan _).comp (0 : ℝ) ((hi 1).const_mul 4)).div_const π
    have hP := (contDiff_squeezeMap.differentiable (by simp) v).hasFDerivAt
    refine PiLp.ext fun i => ?_
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp v hP).comp_hasDerivAt_of_eq
      (0 : ℝ) hl (by simp)
    fin_cases i
    · exact h.unique (h1.congr_deriv (by simp))
    · exact h.unique (h2.congr_deriv (by simp))
  simp only [key, SmoothDisc.cross]
  have := Real.pi_pos
  simp
  positivity

lemma squeezePoint_mem {q : ℝ × ℝ × ℝ} (h : 0 ≤ q.1) (hz : q.2.2 ∈ Ioo (0 : ℝ) 1) :
    squeezePoint q ∈ halfBox := by
  have := Real.pi_pos
  refine ⟨arctan_div_pi_nonneg.2 h, fun i => abs_lt.2 ?_⟩
  have b := fun x => Real.neg_pi_div_two_lt_arctan x
  have b' := fun x => Real.arctan_lt_pi_div_two x
  fin_cases i <;> simp [squeezePoint]
  · constructor
    · rw [lt_div_iff₀ this]; linarith [b q.1]
    · rw [div_lt_iff₀ this]; linarith [b' q.1]
  · constructor
    · rw [lt_div_iff₀ this]; linarith [b (4 * q.2.1)]
    · rw [div_lt_iff₀ this]; linarith [b' (4 * q.2.1)]
  · constructor <;> linarith [hz.1, hz.2]

/-- Two chords at the constant heights `1/2 ∓ σ/8`. -/
def straightChords (σ : ℝ) : Fin 2 → StripCurve := fun i =>
  graphCurve (![fun _ => -(1 / 4), fun _ => 1 / 4] i)
    (![pairChordHeight (1 / 2 - σ / 8) (1 / 2 - σ / 8),
      pairChordHeight (1 / 2 + σ / 8) (1 / 2 + σ / 8)] i)

lemma isGraphPair_straightChords {σ : ℝ} (h0 : σ ≠ 0) (hσ : |σ| < 2) :
    IsGraphPair (1 / 2 - σ / 8) (1 / 2 + σ / 8) ![fun _ => -(1 / 4), fun _ => 1 / 4]
      ![pairChordHeight (1 / 2 - σ / 8) (1 / 2 - σ / 8),
        pairChordHeight (1 / 2 + σ / 8) (1 / 2 + σ / 8)] := by
  obtain ⟨a, b⟩ := abs_lt.1 hσ
  exact Bigon.isGraphPair_chords ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ fun e => h0 (by linarith)

lemma mem_coordSet_straightChords {σ : ℝ} {q : ℝ × ℝ × ℝ} :
    q ∈ coordSet (fun i : Fin 0 => i.elim0) (straightChords σ) ↔ q.1 ∈ Icc (0 : ℝ) 1 ∧
      ((q.2.1 = -(1 / 4) ∧ q.2.2 = 1 / 2 - σ / 8) ∨
        (q.2.1 = 1 / 4 ∧ q.2.2 = 1 / 2 + σ / 8)) := by
  rw [Bigon.mem_coordSet_arcs, Fin.exists_fin_two]
  obtain ⟨x, y, z⟩ := q
  simp [straightChords, StripCurve.coord, graphCurve, pairChordHeight, Prod.ext_iff]
  aesop

lemma edgeEnds_straightChords (σ : ℝ) (l h μ μ' : ℤˣ) :
    edgeEnds (straightChords σ) ![l, h] ![μ, μ'] =
      {((0, -(1 / 4), 1 / 2 - σ / 8), l), ((0, 1 / 4, 1 / 2 + σ / 8), h)} := by
  rw [edgeEnds, Bigon.endSet_two]
  ext q
  norm_num [straightChords, StripCurve.coord, graphCurve, pairChordHeight]
  aesop

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F} {ψ : EuclideanHalfSpace 2 → F}
  {c r : ℝ}

namespace Splitting

variable (W : Slot o) {n m : ℕ} {loop : Fin n → StripCurve} {arc : Fin m → StripCurve}
  {ν μ : Fin m → ℤˣ} (T : StatedTangle F)

/-- The outlet at a slot with all of a tangle outside the inner part of the slot as outside. -/
def Outlet.around (h : IsHeightGap (W.surf 0 0) W.center (W.size / 4)
    {k ∈ T.support | k.proj ∉ W.inner}) : Outlet o where
  toSlot := W
  rest := {k ∈ T.support | k.proj ∉ W.inner}
  restEnds := {e ∈ T.statedEnds | e.1 ∉ W.inner}
  avoids _ h := h.2
  avoids_ends _ h := h.2
  gap := h

variable {W T}

lemma Outlet.isFilled_around {h : IsHeightGap (W.surf 0 0) W.center (W.size / 4)
      {k ∈ T.support | k.proj ∉ W.inner}}
    (hsub : ∀ q ∈ coordSet loop arc, W.frame q ∈ T.support)
    (hin : ∀ k ∈ T.support, k.proj ∈ W.inner → ∃ q ∈ coordSet loop arc, k.proj = W.point q)
    (hE : Prod.map W.point id '' edgeEnds arc ν μ ⊆ T.statedEnds)
    (hE' : ∀ e ∈ T.statedEnds, e.1 ∈ W.inner →
      ∃ e' ∈ edgeEnds arc ν μ, e.1 = W.point e'.1) :
    (Outlet.around W T h).IsFilled loop arc ν μ T := by
  constructor
  · refine Subset.antisymm (fun k hk => ?_) ?_
    · by_cases hi : k.proj ∈ W.inner
      · obtain ⟨q, hq, e⟩ := hin k hk hi
        exact .inr ⟨q, hq, T.eq_of_mem_support (hsub q hq) hk e.symm⟩
      · exact .inl ⟨hk, hi⟩
    · rintro k (⟨hk, -⟩ | ⟨q, hq, rfl⟩)
      exacts [hk, hsub q hq]
  · refine Subset.antisymm (fun e he => ?_) ?_
    · by_cases hi : e.1 ∈ W.inner
      · obtain ⟨e', he', h1⟩ := hE' e he hi
        refine .inr ⟨e', he', ?_⟩
        obtain ⟨p, hp⟩ := hE ⟨e', he', rfl⟩
        obtain ⟨p', rfl⟩ := he
        obtain rfl := T.endPoint_injective ((congrArg Prod.fst hp).trans h1.symm :)
        exact hp.symm
      · exact .inl ⟨he, hi⟩
    · rintro e (⟨he, -⟩ | he)
      exacts [he, hE he]

end Splitting

/-- The column as a slot, its plane squeezed into the box. -/
def columnSlot (hψ : IsPositiveHalfPlaneChart o ψ) (hr : 0 < r) (h0 : 0 ≤ c - r)
    (h1 : c + r ≤ 1) : Slot o where
  chart := ψ ∘ fun p => planeCoords (squeezeMap p.1 0) (squeezeMap p.1 1)
  center := c
  size := 2 * r
  positive := hψ.comp (isPositiveHalfPlaneChart_planeCoords contDiff_squeezeMap
    injective_squeezeMap (fun _ => arctan_div_pi_nonneg) cross_fderiv_squeezeMap_pos)
  size_pos := by linarith
  bottom := by linarith
  top := by linarith

lemma point_columnSlot (hψ : IsPositiveHalfPlaneChart o ψ) (hr : 0 < r) (h0 : 0 ≤ c - r)
    (h1 : c + r ≤ 1) {q : ℝ × ℝ × ℝ} (hq : 0 ≤ q.1) :
    (columnSlot hψ hr h0 h1).point q = column (ψ ∘ halfPlanePoint) c r (squeezePoint q) := by
  refine Prod.ext ?_ ?_
  · show ψ (planeCoords _ _) = ψ (halfPlanePoint _)
    simp only [squeezeMap, planeCoords_zero hq, planeCoords_one hq]
    exact congrArg ψ (Subtype.ext (PiLp.ext fun i => by
      fin_cases i <;> simp [planeCoords, halfPlanePoint, squeezePoint]))
  · show c + 2 * r * (q.2.2 - 1 / 2) = c + r * (squeezePoint q) 2
    simp [squeezePoint]
    ring

variable {K : Set (FramedPoint F)} {E : Set ((F × ℝ) × ℤˣ)} {α : StatedTangle F}
  {σ : ℝ} {l h : ℤˣ}

/-- A tangle that agrees in a column with two straight strands, the framing halved, fills an
outlet with straight chords. -/
theorem exists_isFilled_straightChords (hψ : IsPositiveHalfPlaneChart o ψ)
    (hc : IsColumn (ψ ∘ halfPlanePoint) halfBox c r K)
    (hgap : IsHeightGap (ψ (halfPlanePoint 0)) c r K) (hσ : |σ| < 2)
    (hα : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E
      {p | p 1 ^ 2 = 1 / 16 ∧ p 2 = σ * p 1}
      {(!₂[0, -1 / 4, -(σ / 4)], l), (!₂[0, 1 / 4, σ / 4], h)} α) :
    ∃ O : Outlet o, O.center = c ∧ O.size = 2 * r ∧
      (∀ q : ℝ × ℝ × ℝ, 0 ≤ q.1 →
        O.point q = column (ψ ∘ halfPlanePoint) c r (squeezePoint q)) ∧
      O.IsFilled (fun i : Fin 0 => i.elim0) (straightChords σ) ![l, h] ![1, 1]
        (α.scale one_half_pos) := by
  obtain ⟨hr, h0, h1, hd⟩ := hc
  set W := columnSlot hψ hr h0 h1 with hW
  have hπ := Real.pi_pos
  have hpt : ∀ q : ℝ × ℝ × ℝ, 0 ≤ q.1 →
      W.point q = column (ψ ∘ halfPlanePoint) c r (squeezePoint q) := fun q hq =>
    point_columnSlot hψ hr h0 h1 hq
  set S : Set (EuclideanSpace ℝ (Fin 3)) := {p | p 1 ^ 2 = 1 / 16 ∧ p 2 = σ * p 1}
  obtain ⟨a, b⟩ := abs_lt.1 hσ
  have hz : ∀ q ∈ coordSet (fun i : Fin 0 => i.elim0) (straightChords σ),
      q.2.2 ∈ Ioo (0 : ℝ) 1 := fun q hq => by
    obtain ⟨-, ⟨-, e⟩ | ⟨-, e⟩⟩ := mem_coordSet_straightChords.1 hq <;> rw [e] <;>
      constructor <;> linarith
  have ha : Real.arctan (4 * (1 / 4)) / π = 1 / 4 := by
    rw [show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.arctan_one]
    field_simp
  have ha' : Real.arctan (4 * -(1 / 4)) / π = -(1 / 4) := by
    rw [mul_neg, Real.arctan_neg, neg_div, ha]
  -- the coordinates of the strands in the inner part
  have hmodel : ∀ q : ℝ × ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) 1 →
      (squeezePoint q ∈ S ↔ q ∈ coordSet (fun i : Fin 0 => i.elim0) (straightChords σ)) := by
    intro q hq
    rw [mem_coordSet_straightChords, and_iff_right hq]
    constructor
    · rintro ⟨e1, e2⟩
      simp [squeezePoint] at e1 e2
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (e1.trans (by norm_num : (16 : ℝ)⁻¹ = (1 / 4) ^ 2))
        with e | e
      · right
        rw [e] at e2
        refine ⟨mul_left_cancel₀ four_ne_zero (Real.arctan_injective ?_), by linarith⟩
        exact (div_left_inj' hπ.ne').1 (e.trans ha.symm)
      · left
        rw [e] at e2
        refine ⟨mul_left_cancel₀ four_ne_zero (Real.arctan_injective ?_), by linarith⟩
        exact (div_left_inj' hπ.ne').1 (e.trans ha'.symm)
    · rintro (⟨e1, e2⟩ | ⟨e1, e2⟩) <;>
        simp only [S, mem_ofPred_eq, squeezePoint, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons, e1, e2, ha, ha'] <;>
        constructor <;> ring
  have hinner : ∀ {x : F × ℝ}, x ∈ W.inner → ∃ q : ℝ × ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) 1 ∧
      x = W.point q ∧ x = column (ψ ∘ halfPlanePoint) c r (squeezePoint q) ∧
      squeezePoint q ∈ halfBox := by
    rintro _ ⟨q, ⟨hq, hqz⟩, rfl⟩
    exact ⟨q, Ico_subset_Icc_self hq, rfl, hpt q hq.1, squeezePoint_mem hq.1 hqz⟩
  have hsupp : (α.scale one_half_pos).support = scalePoint (1 / 2) '' K ∪ scalePoint (1 / 2) ''
      columnPiece (ψ ∘ halfPlanePoint) c r (S ∩ halfBox) := by
    rw [StatedTangle.support_scale, hα.1, image_union]
  have hinj := (StatedCharacter.isGoodColumn_halfPlane (c := c) hψ.1 hr).injOn
  have hin : ∀ k ∈ (α.scale one_half_pos).support, k.proj ∈ W.inner →
      ∃ q ∈ coordSet (fun i : Fin 0 => i.elim0) (straightChords σ), k.proj = W.point q := by
    intro k hk hi
    obtain ⟨q, hq, e, e', hbox⟩ := hinner hi
    rw [hsupp] at hk
    rcases hk with ⟨k', hk', rfl⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    · exact absurd ⟨k', hk', rfl⟩ fun hn => disjoint_left.1 hd hn ⟨_, hbox, e'.symm⟩
    · have := hinj hp.2.1 hbox.1 (e' :)
      exact ⟨q, (hmodel q hq).1 (this ▸ hp.1), e⟩
  have hsurf : W.surf 0 0 = ψ (halfPlanePoint 0) := by
    have := congrArg Prod.fst (hpt (0, 0, 1 / 2) le_rfl)
    refine this.trans (congrArg ψ (congrArg halfPlanePoint (PiLp.ext fun i => ?_)))
    fin_cases i <;> simp [squeezePoint, Real.arctan_zero]
  have hedge : ∀ p ∈ S ∩ halfBox, p 0 = 0 →
      column (ψ ∘ halfPlanePoint) c r p ∈ W.inner := by
    intro p hp h0'
    have hy : Real.arctan (4 * p 1) / π = p 1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hp.1.1.trans (by norm_num : (1 / 16 : ℝ) = (1 / 4) ^ 2))
        with e | e <;> rw [e]
      exacts [ha, ha']
    refine ⟨(0, p 1, (p 2 + 1) / 2), ⟨⟨le_rfl, zero_lt_one⟩, ?_⟩, ?_⟩
    · obtain ⟨u, v⟩ := abs_lt.1 (hp.2.2 2)
      constructor <;> linarith
    · rw [hpt _ le_rfl]
      refine congrArg _ (PiLp.ext fun i => ?_)
      fin_cases i
      · simp [squeezePoint, Real.arctan_zero, h0']
      · simpa [squeezePoint] using hy
      · show 2 * ((p 2 + 1) / 2) - 1 = p 2
        ring
  have hg : IsHeightGap (W.surf 0 0) W.center (W.size / 4)
      {k ∈ (α.scale one_half_pos).support | k.proj ∉ W.inner} := by
    rintro k ⟨hk, hn⟩ hb hh
    rw [hsupp] at hk
    rcases hk with ⟨k', hk', rfl⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    · refine hgap k' hk' (hsurf ▸ hb) ?_
      change k'.height ∈ Ioo (c - 2 * r / 4) (c + 2 * r / 4) at hh
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
    · have hb' : (𝓡∂ 2).IsBoundaryPoint (ψ (halfPlanePoint p)) :=
        (connectedComponentIn_subset ((𝓡∂ 2).boundary F) _ hb :)
      rw [hψ.isBoundaryPoint_iff, isBoundaryPoint_halfPlane, val_halfPlanePoint hp.2.1] at hb'
      exact hn (hedge p hp (by simpa using hb'))
  refine ⟨Outlet.around W _ hg, rfl, rfl, hpt, Outlet.isFilled_around (fun q hq => ?_) hin ?_
    fun e he hi => ?_⟩
  · obtain ⟨hx, -⟩ := mem_coordSet_straightChords.1 hq
    rw [hsupp]
    refine .inr ⟨_, ⟨squeezePoint q, ⟨(hmodel q hx).2 hq, squeezePoint_mem hx.1 (hz q hq)⟩,
      rfl⟩, framedPoint_ext (hpt q hx.1).symm (Prod.ext ?_ ?_)⟩
    · show (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) = 0
      rw [smul_zero]
    · show (1 / 2 : ℝ) * r = 2 * r / 4
      ring
  · rw [edgeEnds_straightChords, image_pair, StatedTangle.statedEnds_scale, hα.2]
    rintro x (rfl | rfl)
    · refine .inr ⟨(!₂[0, -1 / 4, -(σ / 4)], l), .inl rfl,
        Prod.ext ((congrArg _ (PiLp.ext fun i => ?_)).trans (hpt _ le_rfl).symm) rfl⟩
      fin_cases i <;> simp [squeezePoint, Real.arctan_zero] <;> field_simp
      ring
    · refine .inr ⟨(!₂[0, 1 / 4, σ / 4], h), .inr rfl,
        Prod.ext ((congrArg _ (PiLp.ext fun i => ?_)).trans (hpt _ le_rfl).symm) rfl⟩
      fin_cases i <;> simp [squeezePoint, Real.arctan_zero] <;> field_simp
      ring
  · obtain ⟨p, rfl⟩ := he
    obtain ⟨q, hq, e⟩ := hin _ ((α.scale one_half_pos).endPoint_mem_support p) hi
    have hb := (α.scale one_half_pos).isTangleBand.end_boundary p.1 p.2
    obtain ⟨hx, hy⟩ := mem_coordSet_straightChords.1 hq
    have hx0 : q.1 = 0 := by
      by_contra hne
      refine ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (W.isInteriorPoint_surf (lt_of_le_of_ne hx.1 (Ne.symm hne)) q.2.1)) ?_
      rw [show W.surf q.1 q.2.1 = (W.point q).1 from rfl, ← e]
      exact hb
    rw [edgeEnds_straightChords]
    rcases hy with ⟨y, z⟩ | ⟨y, z⟩
    · exact ⟨_, .inl rfl, e.trans (congrArg W.point (Prod.ext hx0 (Prod.ext y z)))⟩
    · exact ⟨_, .inr rfl, e.trans (congrArg W.point (Prod.ext hx0 (Prod.ext y z)))⟩

end Canon.Skein

end

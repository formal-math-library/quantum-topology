import Canon.Other.Proofs.Lemmas.Skein.EndColumn.Straight
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.HalfPlaneCharts
import Canon.Other.Proofs.Lemmas.Skein.Stated.HalfPlane
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.EndOrder
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.EndSlide
import Canon.Other.Proofs.Skein.Stated.Relations

/-!
# Two consecutive ends in one column

If two ends of a tangle lie over one boundary edge with no end of that edge between their heights,
an isotopy brings them into one column as two straight strands, with the higher end later or
earlier on the edge, as asked.

## Main definitions

* `Canon.Skein.orientedStrands`

## Main results

* `Canon.Skein.Tangle.exists_agreesInColumn_of_consecutive`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- Two straight strands at the edge in the plane `x₂ = -ε x₁`: for `ε = 1` the higher one is the
later one, for `ε = -1` the earlier one. -/
def orientedStrands (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 1 ^ 2 = 1 / 16 ∧ x 2 = -(ε * x 1)}

/-- The higher end of the oriented strands. -/
def orientedHighEnd (ε : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[0, -ε / 4, 1 / 4]

/-- The lower end of the oriented strands. -/
def orientedLowEnd (ε : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[0, ε / 4, -1 / 4]

lemma orientedStrands_one : orientedStrands 1 = strandsModel := by
  simp [orientedStrands, strandsModel]

lemma orientedHighEnd_one : orientedHighEnd 1 = strandHighEnd := rfl

lemma orientedLowEnd_one : orientedLowEnd 1 = strandLowEnd := rfl

/-- The affine map of the plane that scales the distance from the edge by `ρ` and puts the points
`±1/4` of the edge at `m ± 1/2`. -/
def columnMap (ρ m : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[ρ * v 0, m + 2 * v 1]

lemma isPositiveHalfPlaneChart_columnMap {ρ : ℝ} (hρ : 0 < ρ) (m : ℝ) :
    IsPositiveHalfPlaneChart (ManifoldOrientation.halfSpace 2)
      fun p => planeCoords (columnMap ρ m p.1 0) (columnMap ρ m p.1 1) := by
  have hc : ContDiff ℝ ∞ (columnMap ρ m) := contDiff_euclidean.2 fun l => by
    fin_cases l
    · simpa [columnMap] using contDiff_const.mul (contDiff_piLp_apply 2)
    · simpa [columnMap] using contDiff_const.add (contDiff_const.mul (contDiff_piLp_apply 2))
  refine isPositiveHalfPlaneChart_planeCoords hc (fun v w e => ?_) (fun v => ?_) fun v => ?_
  · ext l
    fin_cases l
    · simpa [columnMap, hρ.ne'] using congrArg (· 0) e
    · simpa [columnMap] using congrArg (· 1) e
  · simp [columnMap, mul_nonneg_iff_of_pos_left hρ]
  · have key : ∀ e : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ (columnMap ρ m) v e = !₂[ρ * e 0, 2 * e 1] := by
      intro e
      have hl : HasDerivAt (fun s : ℝ => v + s • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add v
      have hi : ∀ l, HasDerivAt (fun s : ℝ => (v + s • e) l) (e l) 0 := fun l =>
        (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt 0 hl
      have hP := (hc.differentiable (by simp) v).hasFDerivAt
      refine PiLp.ext fun l => ?_
      have h := ((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp v hP).comp_hasDerivAt_of_eq
        (0 : ℝ) hl (by simp)
      fin_cases l
      · exact h.unique ((hi 0).const_mul ρ)
      · exact h.unique (((hi 1).const_mul 2).const_add m)
    simp [key, SmoothDisc.cross]
    positivity

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- An end straight up to some time is straight up to any shorter one. -/
lemma IsStraightEnd.exists_le {ψ : EuclideanHalfSpace 2 → F} {m : ℕ}
    {arc : Fin m → ℝ → FramedPoint F} {i : Fin m} {b : Bool} {a h k : ℝ}
    (hs : IsStraightEnd ψ arc i b a h k) :
    ∃ η ∈ Ioc (0 : ℝ) (1 / 2), ∃ κ > 0, ∀ t ∈ Icc (0 : ℝ) 1, endParam b t ≤ η →
      arc i t = halfChartFrame ψ !₂[κ * endParam b t, a] h (0, k) := by
  obtain ⟨η, hη, κ, hκ, h⟩ := hs
  exact ⟨min η (1 / 2), ⟨lt_min hη.1 one_half_pos, min_le_right _ _⟩, κ, hκ,
    fun t ht htη => h t ht (htη.trans (min_le_left _ _))⟩

namespace Tangle

/-- An order preserving correspondence of ends keeps the heights if the ends have the same heights
over every edge. -/
lemma height_endEquiv {T T' : Tangle F} (f : T.End ≃ T'.End)
    (hf : ∀ x, SameBoundaryEdge (T.endPoint x).proj.1 (T'.endPoint (f x)).proj.1)
    (hab : ∀ x y, T.IsAbove x y ↔ T'.IsAbove (f x) (f y))
    (hset : ∀ x : T.End, ∃ y : T'.End,
      SameBoundaryEdge (T.endPoint x).proj.1 (T'.endPoint y).proj.1 ∧
        (T'.endPoint y).height = (T.endPoint x).height)
    (hset' : ∀ y : T'.End, ∃ x : T.End,
      SameBoundaryEdge (T.endPoint x).proj.1 (T'.endPoint y).proj.1 ∧
        (T'.endPoint y).height = (T.endPoint x).height) (x : T.End) :
    (T'.endPoint (f x)).height = (T.endPoint x).height := by
  induction hn : T.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rcases lt_trichotomy (T'.endPoint (f x)).height (T.endPoint x).height with hlt | heq | hgt
    · obtain ⟨y, hy, hyh⟩ := hset x
      obtain ⟨x', rfl⟩ := f.surjective y
      have habove : T.IsAbove x x' := (hab x x').2 ⟨(hf x).symm.trans hy, hyh ▸ hlt⟩
      have := ih _ (hn ▸ rank_lt habove) x' rfl
      linarith [habove.2]
    · exact heq
    · obtain ⟨x', hx', hxh⟩ := hset' (f x)
      have hedge : SameBoundaryEdge (T.endPoint x).proj.1 (T.endPoint x').proj.1 :=
        (hf x).trans hx'.symm
      have habove : T.IsAbove x x' := ⟨hedge, hxh ▸ hgt⟩
      have := ih _ (hn ▸ rank_lt habove) x' rfl
      have h1 := ((hab x x').1 habove).2
      linarith

/-- Two consecutive ends are brought by an isotopy into one column as two straight strands. -/
theorem exists_agreesInColumn_of_consecutive [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F)
    (T₀ : Tangle F) {p q : T₀.End} (hpq : T₀.IsAbove p q)
    (hgap : ∀ r, T₀.IsAbove p r → ¬T₀.IsAbove r q) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ (T : Tangle F) (f : T₀.End ≃ T.End) (ψ : EuclideanHalfSpace 2 → F) (c r : ℝ)
      (K : Set (FramedPoint F)),
      IsPositiveHalfPlaneChart o ψ ∧ IsColumn (ψ ∘ halfPlanePoint) halfBox c r K ∧
      IsHeightGap (ψ (halfPlanePoint 0)) c r K ∧
      (∀ x, SameBoundaryEdge (T₀.endPoint x).proj.1 (T.endPoint (f x)).proj.1) ∧
      (∀ σ : T.End → ℤˣ,
        StatedTangle.IsIsotopic (⟨T₀, fun x => σ (f x)⟩ : StatedTangle F) ⟨T, σ⟩) ∧
      ∀ σ : T.End → ℤˣ, AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K
        ((fun x => ((T.endPoint x).proj, σ x)) '' {x | x ≠ f p ∧ x ≠ f q})
        (orientedStrands ε) {(orientedHighEnd ε, σ (f q)), (orientedLowEnd ε, σ (f p))}
        (⟨T, σ⟩ : StatedTangle F) := by
  set x₀ := (T₀.endPoint p).proj.1 with hx₀
  set hp := (T₀.endPoint p).height with hhp
  set hq := (T₀.endPoint q).height with hhq
  have hlt : hp < hq := hpq.2
  have hbp : (𝓡∂ 2).IsBoundaryPoint x₀ := T₀.isTangleBand.end_boundary p.1 p.2
  obtain ⟨ψ₀, hψ₀, hψ₀0, -⟩ := exists_isPositiveHalfPlaneChart (o := o) hbp univ_mem
  have hpc : planeCoords 0 0 = halfPlanePoint 0 := Subtype.ext (by
    rw [planeCoords, val_halfPlanePoint (by simp), val_halfPlanePoint (by simp)]
    simp)
  have hψx : ψ₀ (planeCoords 0 0) = x₀ := by rw [hpc, hψ₀0]
  have hline : ∀ a, SameBoundaryEdge x₀ (ψ₀ (planeCoords 0 a)) := fun a => by
    rw [← hψx]
    exact hψ₀.sameBoundaryEdge (planeCoords_zero le_rfl) (planeCoords_zero le_rfl)
  -- slide the higher end next to the lower one
  set y := ψ₀ (planeCoords 0 (-ε))
  obtain ⟨β, hαβ, hβ⟩ := exists_slide o (⟨T₀, fun _ => 1⟩ : StatedTangle F)
    (z := (T₀.endPoint q).proj) ⟨q, rfl⟩ (y := y) (hpq.1.symm.trans (hline _))
  set T₁ := β.toTangle
  obtain ⟨f, hf, hab, hiso⟩ := Tangle.IsIsotopic.exists_endEquiv_isAbove
    (T := T₀) (T' := T₁) hαβ.toTangle
  have hends : ∀ w, (∃ x, (T₁.endPoint x).proj = w) ↔
      w ∈ insert (y, hq) (range (fun x => (T₀.endPoint x).proj) \ {(T₀.endPoint q).proj}) :=
    fun w => Set.ext_iff.1 hβ w
  have hht : ∀ x, (T₁.endPoint (f x)).height = (T₀.endPoint x).height := by
    refine height_endEquiv f hf hab (fun x => ?_) fun z => ?_
    · by_cases hx : x = q
      · obtain ⟨z, hz⟩ := (hends (y, hq)).2 (mem_insert _ _)
        refine ⟨z, ?_, ?_⟩
        · rw [hz, hx]
          exact hpq.1.symm.trans (hline _)
        · rw [hx]
          exact (congrArg Prod.snd hz :)
      · obtain ⟨z, hz⟩ := (hends (T₀.endPoint x).proj).2
          (mem_insert_of_mem _ ⟨⟨x, rfl⟩, fun e => hx (T₀.endPoint_injective e)⟩)
        exact ⟨z, by rw [hz]; exact T₀.sameBoundaryEdge_endPoint x, congrArg Prod.snd hz⟩
    · rcases (hends _).1 ⟨z, rfl⟩ with e | ⟨⟨x, e⟩, -⟩
      · exact ⟨q, by rw [e]; exact hpq.1.symm.trans (hline _), (congrArg Prod.snd e :)⟩
      · exact ⟨x, by rw [← e]; exact T₀.sameBoundaryEdge_endPoint x, congrArg Prod.snd e.symm⟩
  have huniq : ∀ z x, SameBoundaryEdge (T₁.endPoint z).proj.1 (T₁.endPoint (f x)).proj.1 →
      (T₁.endPoint z).height = (T₀.endPoint x).height → z = f x := fun z x he hh =>
    by_contra fun hne => T₁.isTangleBand.heights_ne z (f x) hne he (hh.trans (hht x).symm)
  have hfp : (T₁.endPoint (f p)).proj = (x₀, hp) := by
    obtain ⟨z, hz⟩ := (hends (x₀, hp)).2 (mem_insert_of_mem _
      ⟨⟨p, rfl⟩, fun e => hlt.ne (congrArg Prod.snd e)⟩)
    have e := huniq z p (by rw [hz]; exact hf p) (congrArg Prod.snd hz :)
    rw [← e, hz]
  have hfq : (T₁.endPoint (f q)).proj = (y, hq) := by
    obtain ⟨z, hz⟩ := (hends (y, hq)).2 (mem_insert _ _)
    have e := huniq z q (by rw [hz]; exact (hpq.1.symm.trans (hline _)).symm.trans (hf q))
      (congrArg Prod.snd hz :)
    rw [← e, hz]
  have hne : f p ≠ f q := fun e => hlt.ne (congrArg (fun x => (T₀.endPoint x).height)
    (f.injective e))
  have hother : ∀ z, z ≠ f p → z ≠ f q → SameBoundaryEdge x₀ (T₁.endPoint z).proj.1 →
      (T₁.endPoint z).height ∉ Icc hp hq := by
    intro z hzp hzq he hm
    obtain ⟨x, rfl⟩ := f.surjective z
    have he₀ : SameBoundaryEdge x₀ (T₀.endPoint x).proj.1 := he.trans (hf x).symm
    have h1 : (T₀.endPoint x).height ≠ hp := T₀.isTangleBand.heights_ne x p
      (fun e => hzp (e ▸ rfl)) he₀.symm
    have h2 : (T₀.endPoint x).height ≠ hq := T₀.isTangleBand.heights_ne x q
      (fun e => hzq (e ▸ rfl)) (he₀.symm.trans hpq.1)
    rw [hht] at hm
    exact hgap x ⟨he₀, lt_of_le_of_ne hm.1 h1.symm⟩
      ⟨he₀.symm.trans hpq.1, lt_of_le_of_ne hm.2 h2⟩
  -- a height just above the lower end
  set S : Set ℝ := (fun z => (T₁.endPoint z).height) ''
    {z | z ≠ f p ∧ z ≠ f q ∧ SameBoundaryEdge x₀ (T₁.endPoint z).proj.1}
  have hS : hp ∉ S := fun ⟨z, ⟨h1, h2, h3⟩, e⟩ => hother z h1 h2 h3 ⟨e.ge, e.le.trans hlt.le⟩
  obtain ⟨e₀, he₀, hball⟩ := Metric.isOpen_iff.1
    ((((toFinite _).image _).isClosed.isOpen_compl (X := ℝ)).inter isOpen_Ioo) hp
    (show hp ∈ Sᶜ ∩ Ioo 0 1 from ⟨hS, T₀.isTangleBand.arc_height p.1 _ (endTime_mem p.2)⟩)
  set e := min ((hq - hp) / 2) (e₀ / 4)
  have he : 0 < e := lt_min (by linarith) (by linarith)
  have heq : hp + e ≤ hq := by linarith [min_le_left ((hq - hp) / 2) (e₀ / 4)]
  have hIcc : ∀ z ∈ Icc (hp - 3 / 2 * e) (hp + 5 / 2 * e), z ∈ Sᶜ ∩ Ioo (0 : ℝ) 1 := fun z hz =>
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hz.1, hz.2, min_le_right ((hq - hp) / 2) (e₀ / 4)])
  -- straighten the higher end at the new height, then the lower one
  obtain ⟨arc₂, hb₂, hiso₂, hkeep₂, hst₂⟩ := exists_isStraightEnd hψ₀ T₁ (f q).1 (f q).2
    (h := hq) (h' := hp + e) (k := 2 * e) hfq
    (hIcc _ ⟨by linarith, by linarith⟩).2 (by linarith) one_half_pos fun z hz hze hm => by
      rw [uIcc_of_ge heq, mem_Icc] at hm
      by_cases hzp : z = f p
      · rw [hzp, show (T₁.endPoint (f p)).height = hp from congrArg Prod.snd hfp] at hm
        linarith
      · exact hother z hzp hz ((hline _).trans hze) ⟨by linarith, hm.2⟩
  obtain ⟨ηq, hηq, κq, hκq, hstq⟩ := hst₂.exists_le
  let T₂ : Tangle F := ⟨T₁.numLoops, T₁.numArcs, T₁.loop, arc₂, hb₂⟩
  have hend₂ : ∀ z : T₁.End, z ≠ f q → T₂.endPoint z = T₁.endPoint z := fun z hz =>
    hkeep₂ z.1 _ (endTime_mem z.2) fun e => by
      have hb' : z.2 = !(f q).2 := Bool.eq_not_iff.2 fun e' => hz (Prod.ext e e')
      rw [hb', endParam_endTime_not]
      norm_num
  have hend₂q : (T₂.endPoint (f q)).proj = (y, hp + e) := by
    show (arc₂ (f q).1 (endTime (f q).2)).proj = _
    rw [hstq _ (endTime_mem _) (by rw [endParam_endTime]; exact hηq.1.le), endParam_endTime,
      proj_halfChartFrame]
    simp [y]
  obtain ⟨arc₃, hb₃, hiso₃, hkeep₃, hst₃⟩ := exists_isStraightEnd hψ₀ T₂ (f p).1 (f p).2
    (a := 0) (h := hp) (h' := hp) (k := 2 * e) (η₀ := 1 / 2)
    (by rw [Prod.mk.eta, hend₂ _ hne, hfp, hψx])
    (T₀.isTangleBand.arc_height p.1 _ (endTime_mem p.2)) (by linarith) one_half_pos
    fun z hz hze hm => by
      rw [uIcc_self, mem_singleton_iff] at hm
      by_cases hzq : z = f q
      · rw [hzq, show (T₂.endPoint (f q)).height = hp + e from congrArg Prod.snd hend₂q] at hm
        linarith
      · rw [hend₂ z hzq] at hm hze
        exact hother z hz hzq ((hline _).trans hze) ⟨hm.ge, hm.le.trans hlt.le⟩
  obtain ⟨ηp, hηp, κp, hκp, hstp⟩ := hst₃.exists_le
  let T₃ : Tangle F := ⟨T₁.numLoops, T₁.numArcs, T₁.loop, arc₃, hb₃⟩
  have hstq₃ : ∀ t ∈ Icc (0 : ℝ) 1, endParam (f q).2 t ≤ ηq →
      arc₃ (f q).1 t = halfChartFrame ψ₀ !₂[κq * endParam (f q).2 t, -ε] (hp + e) (0, 2 * e) := by
    intro t ht htη
    rw [hkeep₃ _ t ht fun e' => ?_]
    · exact hstq t ht htη
    have hb' : (f q).2 = !(f p).2 := Bool.eq_not_iff.2 fun e'' => hne.symm (Prod.ext e' e'')
    rw [hb'] at htη
    cases hbp : (f p).2 <;> simp [endParam, hbp] at htη ⊢ <;> linarith [hηq.2]
  have hend₃ : ∀ z : T₁.End, z ≠ f p → T₃.endPoint z = T₂.endPoint z := fun z hz =>
    hkeep₃ z.1 _ (endTime_mem z.2) fun e => by
      have hb' : z.2 = !(f p).2 := Bool.eq_not_iff.2 fun e' => hz (Prod.ext e e')
      rw [hb', endParam_endTime_not]
      norm_num
  have hend₃p : (T₃.endPoint (f p)).proj = (x₀, hp) := by
    show (arc₃ (f p).1 (endTime (f p).2)).proj = _
    rw [hstp _ (endTime_mem _) (by rw [endParam_endTime]; exact hηp.1.le), endParam_endTime,
      proj_halfChartFrame]
    simpa using hψx
  have hend₃q : (T₃.endPoint (f q)).proj = (y, hp + e) := by rw [hend₃ _ hne.symm, hend₂q]
  have hend₃o : ∀ z : T₁.End, z ≠ f p → z ≠ f q → T₃.endPoint z = T₁.endPoint z :=
    fun z h1 h2 => (hend₃ z h1).trans (hend₂ z h2)
  -- the box short of the other times
  set η := min ηp ηq
  have hη : 0 < η := lt_min hηp.1 hηq.1
  set m := -ε / 2
  set c := hp + e / 2 with hc
  set r := 2 * e with hr
  have hcl : ∀ (j i : Fin T₁.numArcs) (b : Bool), IsClosed {u : ℝ | j = i → η ≤ endParam b u} :=
    fun j i b => by
      by_cases hj : j = i
      · simp only [hj, forall_true_left]
        exact isClosed_le continuous_const (continuous_endParam b)
      · simp [hj]
  obtain ⟨ρ₀, hρ₀, hclear⟩ := exists_clearance T₃ hψ₀
    (J := fun j => {u | (j = (f p).1 → η ≤ endParam (f p).2 u) ∧
      (j = (f q).1 → η ≤ endParam (f q).2 u)})
    (fun j => (hcl j (f p).1 (f p).2).inter (hcl j (f q).1 (f q).2))
    (C := ((fun a => (!₂[0, a] : EuclideanSpace ℝ (Fin 2))) '' Icc (m - 2) (m + 2)) ×ˢ
      Icc (c - r) (c + r))
    ((isCompact_Icc.image (by fun_prop)).prod isCompact_Icc)
    (fun x hx => by obtain ⟨a, -, ha⟩ := hx.1; rw [← ha]; simp)
    (fun z hz x hx ez => by
      obtain ⟨⟨h1, h2⟩, hx1, hx2⟩ := (⟨hz, hx⟩ : _ ∧ _)
      have hzp : z ≠ f p := fun e' => by
        subst e'
        have := h1 rfl
        rw [endParam_endTime] at this
        linarith
      have hzq : z ≠ f q := fun e' => by
        subst e'
        have := h2 rfl
        rw [endParam_endTime] at this
        linarith
      rw [hend₃o z hzp hzq] at ez
      have := (hIcc x.2 ⟨by linarith [hx2.1, hc, hr], by linarith [hx2.2, hc, hr]⟩).1
      refine this ⟨z, ⟨hzp, hzq, ?_⟩, congrArg Prod.snd ez⟩
      rw [ez]
      exact hline _)
  set ρ := min ρ₀ (min (κp * η) (κq * η))
  have hρ : 0 < ρ := lt_min hρ₀ (lt_min (by positivity) (by positivity))
  set ψ : EuclideanHalfSpace 2 → F :=
    ψ₀ ∘ fun v => planeCoords (columnMap ρ m v.1 0) (columnMap ρ m v.1 1)
  have hψ : IsPositiveHalfPlaneChart o ψ := hψ₀.comp (isPositiveHalfPlaneChart_columnMap hρ m)
  have hcol : ∀ x : EuclideanSpace ℝ (Fin 3), 0 ≤ x 0 →
      column (ψ ∘ halfPlanePoint) c r x =
        (ψ₀ (planeCoords (ρ * x 0) (m + 2 * x 1)), c + r * x 2) := fun x hx => by
    simp [column, ψ, columnMap, val_halfPlanePoint hx]
  have hbox : ∀ x ∈ halfBox, (x : EuclideanSpace ℝ (Fin 3)) 0 < 1 := fun x hx =>
    (le_abs_self _).trans_lt (hx.2 0)
  -- the straight strands
  have hstrand : ∀ x ∈ orientedStrands ε ∩ halfBox,
      (⟨column (ψ ∘ halfPlanePoint) c r x, ((0 : EuclideanSpace ℝ (Fin 2)), r)⟩ : FramedPoint F)
        ∈ T₃.support := by
    rintro x ⟨⟨hx1, hx2⟩, hx0, hxi⟩
    have hρx : ρ * x 0 ≤ ρ := mul_le_of_le_one_right hρ.le (hbox x ⟨hx0, hxi⟩).le
    have hone : ∀ (z : T₁.End) (κ a h : ℝ), 0 < κ → ρ ≤ κ * η →
        (∀ t ∈ Icc (0 : ℝ) 1, endParam z.2 t ≤ η →
          arc₃ z.1 t = halfChartFrame ψ₀ !₂[κ * endParam z.2 t, a] h (0, r)) →
        a = m + 2 * x 1 → h = c + r * x 2 →
        (⟨column (ψ ∘ halfPlanePoint) c r x, ((0 : EuclideanSpace ℝ (Fin 2)), r)⟩ :
          FramedPoint F) ∈ T₃.support := by
      intro z κ a h hκ hρκ hst ha hh
      have hu : ρ * x 0 / κ ≤ η := by
        rw [div_le_iff₀ hκ]
        linarith
      have hu01 : ρ * x 0 / κ ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
        hu.trans ((min_le_left _ _).trans (hηp.2.trans (by norm_num)))⟩
      refine .inr (mem_iUnion.2 ⟨z.1, endParam z.2 (ρ * x 0 / κ), endParam_mem hu01, ?_⟩)
      show arc₃ z.1 _ = _
      rw [hst _ (endParam_mem hu01) (by rwa [endParam_endParam]), endParam_endParam,
        mul_div_cancel₀ _ hκ.ne']
      refine framedPoint_ext ?_ ?_
      · rw [proj_halfChartFrame, hcol x hx0, ha, hh]
        simp
      · rw [vector_halfChartFrame hψ₀]
        exact Prod.ext (map_zero _) rfl
    rcases (sq_eq_sq_iff_eq_or_eq_neg (a := x 1) (b := ε / 4)).1 (by
      rcases hε with rfl | rfl <;> rw [hx1] <;> norm_num) with h1 | h1
    · refine hone (f p) κp 0 hp hκp ((min_le_right _ _).trans (min_le_left _ _))
        (fun t ht htη => hstp t ht (htη.trans (min_le_left _ _))) ?_ ?_ <;>
      rcases hε with rfl | rfl <;> simp only [hx2, h1, m, c, r] <;> ring
    · refine hone (f q) κq (-ε) (hp + e) hκq ((min_le_right _ _).trans (min_le_right _ _))
        (fun t ht htη => hstq₃ t ht (htη.trans (min_le_right _ _))) ?_ ?_ <;>
      rcases hε with rfl | rfl <;> simp only [hx2, h1, m, c, r] <;> ring
  set K : Set (FramedPoint F) :=
    T₃.support \ columnPiece (ψ ∘ halfPlanePoint) c r (orientedStrands ε ∩ halfBox)
  have hpiece : columnPiece (ψ ∘ halfPlanePoint) c r (orientedStrands ε ∩ halfBox) ⊆ T₃.support :=
    image_subset_iff.2 hstrand
  have hhigh : orientedHighEnd ε ∈ orientedStrands ε ∩ halfBox := by
    rcases hε with rfl | rfl <;>
      refine ⟨⟨by simp [orientedHighEnd] <;> norm_num, by simp [orientedHighEnd] <;> norm_num⟩,
        by simp [orientedHighEnd], fun l => ?_⟩ <;>
      fin_cases l <;> simp [orientedHighEnd] <;> norm_num
  have hlow : orientedLowEnd ε ∈ orientedStrands ε ∩ halfBox := by
    rcases hε with rfl | rfl <;>
      refine ⟨⟨by simp [orientedLowEnd] <;> norm_num, by simp [orientedLowEnd] <;> norm_num⟩,
        by simp [orientedLowEnd], fun l => ?_⟩ <;>
      fin_cases l <;> simp [orientedLowEnd] <;> norm_num
  have hcolhigh : column (ψ ∘ halfPlanePoint) c r (orientedHighEnd ε) = (y, hp + e) := by
    rw [hcol _ (by simp [orientedHighEnd])]
    refine Prod.ext ?_ ?_
    · simp only [orientedHighEnd, y, m]
      congr 2 <;> simp <;> ring
    · simp [orientedHighEnd, c, r]
      ring
  have hcollow : column (ψ ∘ halfPlanePoint) c r (orientedLowEnd ε) = (x₀, hp) := by
    rw [hcol _ (by simp [orientedLowEnd])]
    refine Prod.ext ?_ ?_
    · rw [← hψx]
      simp only [orientedLowEnd, m]
      congr 2 <;> simp <;> ring
    · simp [orientedLowEnd, c, r]
      ring
  have hψ00 : SameBoundaryEdge x₀ (ψ (halfPlanePoint 0)) := by
    have := hline m
    have h00 : (halfPlanePoint 0).1 = (0 : EuclideanSpace ℝ (Fin 2)) := by
      rw [val_halfPlanePoint (by simp)]
      ext l
      fin_cases l <;> simp
    simpa [ψ, columnMap, h00] using this
  refine ⟨T₃, f, ψ, c, r, K, hψ, ⟨by linarith, ?_, ?_, ?_⟩, ?_, fun x => ?_,
    fun σ => ?_, fun σ => ⟨?_, ?_⟩⟩
  · linarith [(hIcc (hp - 3 / 2 * e) ⟨le_rfl, by linarith⟩).2.1, hc, hr]
  · linarith [(hIcc (hp + 5 / 2 * e) ⟨by linarith, le_rfl⟩).2.2, hc, hr]
  · -- nothing outside the strands is over the box
    rw [Set.disjoint_left]
    rintro _ ⟨k, ⟨hk, hkp⟩, rfl⟩ ⟨x, ⟨hx0, hxi⟩, hx⟩
    rw [hcol x hx0] at hx
    have hxh := abs_lt.1 (hxi 2)
    have hxy := abs_lt.1 (hxi 1)
    have hnear : ∃ y ∈ ((fun a => (!₂[0, a] : EuclideanSpace ℝ (Fin 2))) '' Icc (m - 2) (m + 2)) ×ˢ
        Icc (c - r) (c + r), dist (!₂[ρ * x 0, m + 2 * x 1] : EuclideanSpace ℝ (Fin 2)) y.1 < ρ₀ ∧
        dist (c + r * x 2) y.2 < ρ₀ := by
      refine ⟨(!₂[0, m + 2 * x 1], c + r * x 2), ⟨⟨_, ⟨by linarith, by linarith⟩, rfl⟩,
        ⟨by nlinarith, by nlinarith⟩⟩, ?_, by rw [dist_self]; exact hρ₀⟩
      rw [dist_eq_norm, show (!₂[ρ * x 0, m + 2 * x 1] : EuclideanSpace ℝ (Fin 2)) -
        !₂[0, m + 2 * x 1] = (ρ * x 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) by
          ext l; fin_cases l <;> simp, norm_smul]
      simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg hρ.le hx0)]
      exact (mul_lt_of_lt_one_right hρ (hbox x ⟨hx0, hxi⟩)).trans_le (min_le_left _ _)
    obtain ⟨harc, hloop⟩ := hclear _ _ hnear
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at harc hloop
    -- a point of a straight part over the box belongs to a strand
    have hzone : ∀ (z : T₁.End) (κ a h : ℝ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        k = halfChartFrame ψ₀ !₂[κ * endParam z.2 t, a] h (0, r) → 0 ≤ κ →
        ((a = 0 ∧ h = hp) ∨ (a = -ε ∧ h = hp + e)) → False := by
      intro z κ a h t ht hk' hκ hah
      rw [hk', proj_halfChartFrame] at hx
      obtain ⟨hxp, hxz⟩ := Prod.mk_inj.1 hx
      obtain ⟨e1, e2⟩ := planeCoords_inj (mul_nonneg hρ.le hx0)
        (by simpa using mul_nonneg hκ (endParam_nonneg (b := z.2) ht)) (hψ₀.1.injective hxp)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at e1 e2
      refine hkp ⟨x, ⟨?_, hx0, hxi⟩, ?_⟩
      · simp only [m, c, r] at e2 hxz
        obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ : (x 1 = ε / 4 ∧ x 2 = -1 / 4) ∨
            (x 1 = -ε / 4 ∧ x 2 = 1 / 4) := by
          rcases hah with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .inl ⟨by linarith, mul_left_cancel₀ he.ne' (by linarith)⟩
          · exact .inr ⟨by linarith, mul_left_cancel₀ he.ne' (by linarith)⟩
        all_goals
          rcases hε with rfl | rfl <;> exact ⟨by rw [h1]; norm_num, by rw [h1, h2]; norm_num⟩
      · rw [hk']
        refine framedPoint_ext ?_ ?_
        · show column _ c r x = _
          rw [proj_halfChartFrame, hcol x hx0, e1, e2, hxz]
          simp
        · rw [vector_halfChartFrame hψ₀]
          exact Prod.ext (map_zero _).symm rfl
    rcases hk with hk | hk
    · obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hk
      exact hloop j u hx
    · obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.1 hk
      by_cases hjp : j = (f p).1 ∧ endParam (f p).2 u < η
      · obtain ⟨rfl, hlt'⟩ := hjp
        exact hzone (f p) κp 0 hp u hu (hstp u hu (hlt'.le.trans (min_le_left _ _))) hκp.le
          (.inl ⟨rfl, rfl⟩)
      by_cases hjq : j = (f q).1 ∧ endParam (f q).2 u < η
      · obtain ⟨rfl, hlt'⟩ := hjq
        exact hzone (f q) κq (-ε) (hp + e) u hu (hstq₃ u hu (hlt'.le.trans (min_le_right _ _)))
          hκq.le (.inr ⟨rfl, rfl⟩)
      exact harc j u hu ⟨fun h' => not_lt.1 fun h'' => hjp ⟨h', h''⟩,
        fun h' => not_lt.1 fun h'' => hjq ⟨h', h''⟩⟩ hx
  · -- the gap
    rintro k ⟨hk, hkp⟩ hedge hh
    obtain ⟨z, rfl⟩ := T₃.exists_endPoint_of_mem_support hk
      (connectedComponentIn_subset ((𝓡∂ 2).boundary F) _ hedge)
    refine hkp ?_
    by_cases hzp : z = f p
    · refine ⟨_, hlow, framedPoint_ext ?_ ?_⟩
      · show column _ c r _ = _
        rw [hzp, hcollow, hend₃p]
      · subst hzp
        show _ = (arc₃ (f p).1 (endTime (f p).2)).vector
        rw [hstp _ (endTime_mem _) (by rw [endParam_endTime]; exact hηp.1.le),
          vector_halfChartFrame hψ₀]
        exact Prod.ext (map_zero _).symm rfl
    by_cases hzq : z = f q
    · refine ⟨_, hhigh, framedPoint_ext ?_ ?_⟩
      · show column _ c r _ = _
        rw [hzq, hcolhigh, hend₃q]
      · subst hzq
        show _ = (arc₃ (f q).1 (endTime (f q).2)).vector
        rw [hstq₃ _ (endTime_mem _) (by rw [endParam_endTime]; exact hηq.1.le),
          vector_halfChartFrame hψ₀]
        exact Prod.ext (map_zero _).symm rfl
    rw [hend₃o z hzp hzq] at hedge hh
    exact absurd ⟨z, ⟨hzp, hzq, hψ00.trans hedge⟩, rfl⟩
      (hIcc _ ⟨by linarith [hh.1, hc, hr], by linarith [hh.2, hc, hr]⟩).1
  · by_cases hxp : f x = f p
    · rw [f.injective hxp, hend₃p]
      exact T₀.sameBoundaryEdge_endPoint p
    by_cases hxq : f x = f q
    · rw [f.injective hxq, hend₃q]
      exact hpq.1.symm.trans (hline _)
    rw [hend₃o _ hxp hxq]
    exact hf x
  · exact (hiso σ).trans _ _ _ ((hiso₂ σ).trans _ _ _ (hiso₃ σ))
  · exact (sdiff_union_of_subset hpiece).symm
  · rw [StatedTangle.statedEnds, columnEnds, image_pair, hcolhigh, hcollow, ← hend₃q, ← hend₃p]
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      by_cases hzp : z = f p
      · exact .inr (.inr (by rw [hzp]; rfl))
      by_cases hzq : z = f q
      · exact .inr (.inl (by rw [hzq]))
      exact .inl ⟨z, ⟨hzp, hzq⟩, rfl⟩
    · rintro (⟨z, -, rfl⟩ | rfl | rfl)
      exacts [⟨z, rfl⟩, ⟨f q, rfl⟩, ⟨f p, rfl⟩]

end Tangle

end Canon.Skein

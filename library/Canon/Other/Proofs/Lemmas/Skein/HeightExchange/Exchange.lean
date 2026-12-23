import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.Column
import Canon.Other.Proofs.Lemmas.Skein.MarkedArcCount
import Canon.Other.Proofs.Lemmas.Skein.Splitting.EdgeSwap

/-!
# Exchanging heights and signs of two strands at a boundary edge

For two straight strands with consecutive ends in a column at a boundary edge there are the rule
that exchanges their signs at the cost of a tangle with one arc less and, when the higher end
comes first on the edge, the rules that exchange their heights.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff

namespace Canon.Skein

open Splitting
open Bigon (StripCurve coordSet graphCurve pairChordHeight IsGraphPair risingChords edgeChords
  turnedArc)
open StatedSkeinAlgebra (mk mk_congr)
open BigonSkeinAlgebra (capValue)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : ManifoldOrientation (𝓡∂ 2) F} {R : Type*} [CommRing R]
  {u : Rˣ} {ψ : EuclideanHalfSpace 2 → F} {c r : ℝ} {K : Set (FramedPoint F)}
  {E : Set ((F × ℝ) × ℤˣ)} {α : StatedTangle F}

namespace Splitting

/-- Chords to the same right ends and in the same height order at the edge are isotopic. -/
lemma Outlet.IsFilled.exists_isotopic_chords {O : Outlet o} {T : StatedTangle F}
    {ν μ : Fin 2 → ℤˣ} {a a' e e' bl bt : ℝ} (hl : bl ∈ Ioo (0 : ℝ) 1)
    (ht : bt ∈ Ioo (0 : ℝ) 1) (hne : bl ≠ bt) (ha : a ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    (ha' : a' ∈ Ioo (1 / 4 : ℝ) (3 / 4)) (he : e ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    (he' : e' ∈ Ioo (1 / 4 : ℝ) (3 / 4)) (hord : (a < a' ∧ e < e') ∨ (a' < a ∧ e' < e))
    (h : O.IsFilled (fun i : Fin 0 => i.elim0)
      (fun i => graphCurve (![fun _ => -(1 / 4), fun _ => 1 / 4] i)
        (![pairChordHeight a bl, pairChordHeight a' bt] i)) ν μ T) :
    ∃ T', O.IsFilled (fun i : Fin 0 => i.elim0)
      (fun i => graphCurve (![fun _ => -(1 / 4), fun _ => 1 / 4] i)
        (![pairChordHeight e bl, pairChordHeight e' bt] i)) ν μ T' ∧ T.IsIsotopic T' := by
  have hna : a ≠ a' := by rcases hord with h | h <;> linarith [h.1]
  have hne' : e ≠ e' := by rcases hord with h | h <;> linarith [h.2]
  have h1 := Bigon.isGraphPair_chords hl ht ha ha' hna
  have h2 := Bigon.isGraphPair_chords hl ht he he' hne'
  refine exists_isotopic (isMove_graph hne h1 h2
    (fun i t e => by fin_cases i <;> simp [pairChordHeight_of_ge e])
    fun i t e => by fin_cases i <;> simp [pairChordHeight_of_ge e]) (fun p hp => ?_) h
  have hm := h1.mix h2 hp (fun t _ => .inl ⟨by norm_num, by norm_num⟩)
    (by simpa [pairChordHeight, Bigon.isProfile_lateRamp.zero] using hord)
  convert IsSlotPart.of_isPairPart (hm.isPairPart hne) using 1
  funext i
  simp only [StripCurve.mix, graphCurve, StripCurve.mk.injEq]
  exact ⟨funext fun t => by simp only [id_eq]; ring, trivial, trivial⟩

omit [T2Space F] in
/-- An end of a filled outlet is outside or has one of the places of the configuration. -/
lemma Outlet.IsFilled.state_eq {O : Outlet o} {T : StatedTangle F} {m : ℕ}
    {arc : Fin m → StripCurve} {ν μ : Fin m → ℤˣ} {loop : Fin 0 → StripCurve}
    (h : O.IsFilled loop arc ν μ T) (p : T.End) :
    (T.endPoint p).proj ∉ O.inner ∧ ((T.endPoint p).proj, T.state p) ∈ O.restEnds ∨
      ∃ e ∈ edgeEnds arc ν μ, (T.endPoint p).proj = O.point e.1 ∧ T.state p = e.2 := by
  rcases h.statedEnds_eq.subset ⟨p, rfl⟩ with hr | ⟨e, he, hpe⟩
  · exact .inl ⟨O.avoids_ends _ hr, hr⟩
  · exact .inr ⟨e, he, (congrArg Prod.fst hpe).symm, (congrArg Prod.snd hpe).symm⟩

end Splitting

/-- Two strands in a column, the higher end later on the edge, with the signs `-` above and `+`
below: a combination of the tangle with these two signs exchanged and a tangle without the two
ends. -/
theorem exists_mk_swap_of_strands (hψ : IsPositiveHalfPlaneChart o ψ)
    (hc : IsColumn (ψ ∘ halfPlanePoint) halfBox c r K)
    (hgap : IsHeightGap (ψ (halfPlanePoint 0)) c r K)
    (hα : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E strandsModel
      {(strandHighEnd, -1), (strandLowEnd, 1)} α) :
    ∃ (st : α.End → ℤˣ) (β : StatedTangle F),
      (∀ p, ((α.endPoint p).proj ∈ ({column (ψ ∘ halfPlanePoint) c r strandHighEnd,
          column (ψ ∘ halfPlanePoint) c r strandLowEnd} : Set (F × ℝ)) → st p = -α.state p) ∧
        ((α.endPoint p).proj ∉ ({column (ψ ∘ halfPlanePoint) c r strandHighEnd,
          column (ψ ∘ halfPlanePoint) c r strandLowEnd} : Set (F × ℝ)) → st p = α.state p)) ∧
      β.numArcs + 1 = α.numArcs ∧
      β.statedEnds = {e ∈ α.statedEnds | e.1 ∉ ({column (ψ ∘ halfPlanePoint) c r strandHighEnd,
          column (ψ ∘ halfPlanePoint) c r strandLowEnd} : Set (F × ℝ))} ∧
      mk o u α = (u : R) ^ 4 • mk o u ⟨α.toTangle, st⟩ + (↑u⁻¹ : R) • mk o u β := by
  have hmodel : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E
      {p | p 1 ^ 2 = 1 / 16 ∧ p 2 = (-1 : ℝ) * p 1}
      {(!₂[0, -1 / 4, -((-1 : ℝ) / 4)], -1), (!₂[0, 1 / 4, (-1 : ℝ) / 4], 1)} α := by
    convert hα using 1
    · simp [strandsModel]
    · norm_num [strandHighEnd, strandLowEnd]
  obtain ⟨O, hcO, hsO, hpt, hf⟩ := exists_isFilled_straightChords hψ hc hgap (by norm_num) hmodel
  set P := column (ψ ∘ halfPlanePoint) c r strandHighEnd with hP
  set Q := column (ψ ∘ halfPlanePoint) c r strandLowEnd with hQ
  have hP' : O.point (0, -(1 / 4), 1 / 2 - (-1) / 8) = P := by
    rw [hpt _ le_rfl, hP]
    refine congrArg _ (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [squeezePoint, strandHighEnd, Real.arctan_zero] <;> field_simp
    ring
  have hQ' : O.point (0, 1 / 4, 1 / 2 + (-1) / 8) = Q := by
    rw [hpt _ le_rfl, hQ]
    refine congrArg _ (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [squeezePoint, strandLowEnd, Real.arctan_zero] <;> field_simp
    ring
  have hin : P ∈ O.inner ∧ Q ∈ O.inner :=
    ⟨hP' ▸ ⟨_, ⟨⟨le_rfl, zero_lt_one⟩, by norm_num⟩, rfl⟩,
      hQ' ▸ ⟨_, ⟨⟨le_rfl, zero_lt_one⟩, by norm_num⟩, rfl⟩⟩
  have hPQ : P ≠ Q := fun e => by
    have : O.point (0, -(1 / 4), 1 / 2 - (-1) / 8) = O.point (0, 1 / 4, 1 / 2 + (-1) / 8) :=
      hP'.trans (e.trans hQ'.symm)
    have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1)
      (O.point_injOn (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) this)
    norm_num at this
  obtain ⟨⟨tt, st⟩, hf', htt⟩ := hf.exists_restate
    ((isGraphPair_straightChords (σ := -1) (by norm_num) (by norm_num)).isPairPart
      (by norm_num)).isStripTangle ![1, -1] ![1, 1]
  obtain rfl : tt = (α.scale one_half_pos).toTangle := htt
  have hl : (1 / 2 - (-1) / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have ht : (1 / 2 + (-1) / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hne : (1 / 2 - (-1) / 8 : ℝ) ≠ 1 / 2 + (-1) / 8 := by norm_num
  obtain ⟨α₁, h₁, i₁⟩ := Outlet.IsFilled.exists_isotopic_chords (e := 9 / 16) (e' := 7 / 16) hl ht
    hne (by norm_num) (by norm_num) (by norm_num) (by norm_num) (.inr (by norm_num)) hf
  obtain ⟨α₂, h₂, i₂⟩ := Outlet.IsFilled.exists_isotopic_chords (e := 9 / 16) (e' := 7 / 16) hl ht
    hne (by norm_num) (by norm_num) (by norm_num) (by norm_num) (.inr (by norm_num)) hf'
  obtain ⟨β, hβ, hmk⟩ := Outlet.IsFilled.exists_mk_edgeChords (u := u) hl ht hne h₁ h₂
  have hstate : ∀ p : α.End,
      ((α.endPoint p).proj ∈ ({P, Q} : Set (F × ℝ)) → st p = -α.state p) ∧
      ((α.endPoint p).proj ∉ ({P, Q} : Set (F × ℝ)) → st p = α.state p ∧
        ((α.endPoint p).proj, α.state p) ∈ O.restEnds) := by
    intro p
    have hinj : ∀ {q q' : ℝ × ℝ × ℝ}, q.1 = 0 → q'.1 = 0 → O.point q = O.point q' → q = q' :=
      fun h h' e => O.point_injOn h.ge h'.ge e
    rcases hf.state_eq p with ⟨hn, hr⟩ | ⟨e, he, hp, hs⟩ <;>
      rcases hf'.state_eq p with ⟨hn', hr'⟩ | ⟨e', he', hp', hs'⟩
    · refine ⟨fun h => absurd ?_ hn, fun _ => ⟨?_, hr⟩⟩
      · show (α.endPoint p).proj ∈ O.inner
        rcases h with h | h <;> rw [show (α.endPoint p).proj = _ from h]
        exacts [hin.1, hin.2]
      · obtain ⟨p', hp'⟩ : ((α.endPoint p).proj, st p) ∈ (α.scale one_half_pos).statedEnds :=
          hf.statedEnds_eq ▸ .inl hr'
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hp'
        obtain rfl := (α.scale one_half_pos).endPoint_injective (q := p) e1
        exact e2.symm
    · refine absurd (hp' ▸ ⟨e'.1, ⟨?_, ?_⟩, rfl⟩) hn
      all_goals
        rw [edgeEnds_straightChords] at he'
        rcases he' with rfl | rfl <;> norm_num
    · refine absurd (hp ▸ ⟨e.1, ⟨?_, ?_⟩, rfl⟩) hn'
      all_goals
        rw [edgeEnds_straightChords] at he
        rcases he with rfl | rfl <;> norm_num
    · rw [edgeEnds_straightChords] at he he'
      have hee : e.1 = e'.1 := hinj (by rcases he with rfl | rfl <;> rfl)
        (by rcases he' with rfl | rfl <;> rfl) (hp.symm.trans hp')
      refine ⟨fun _ => ?_, fun h => absurd ?_ h⟩
      · change st p = _ at hs'
        change α.state p = _ at hs
        rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
          first
          | (exfalso; norm_num [Prod.ext_iff] at hee; done)
          | simp [hs, hs']
      · rcases he with rfl | rfl
        exacts [.inl (hp.trans hP'), .inr (hp.trans hQ')]
  have hβe : β.statedEnds = {e ∈ α.statedEnds | e.1 ∉ ({P, Q} : Set (F × ℝ))} := by
    rw [hβ.statedEnds_eq, edgeEnds_turnedArc, image_empty, union_empty]
    refine Subset.antisymm (fun e he => ⟨hf.statedEnds_eq ▸ .inl he, fun h => ?_⟩) ?_
    · refine O.avoids_ends _ he ?_
      rcases h with h | h <;> rw [show e.1 = _ from h]
      exacts [hin.1, hin.2]
    · rintro _ ⟨⟨p, rfl⟩, hn⟩
      exact ((hstate p).2 hn).2
  refine ⟨st, β, fun p => ⟨(hstate p).1, fun h => ((hstate p).2 h).1⟩, ?_, hβe, ?_⟩
  · have hfin : α.statedEnds.Finite := finite_range _
    have hu : α.statedEnds = β.statedEnds ∪ {(P, -1), (Q, 1)} := by
      rw [hβe]
      refine Subset.antisymm (fun e he => ?_) (union_subset (fun e he => he.1) ?_)
      · by_cases hm : e.1 ∈ ({P, Q} : Set (F × ℝ))
        · obtain ⟨p, rfl⟩ := he
          rcases hf.state_eq p with ⟨hn, -⟩ | ⟨e', he', hp, hs⟩
          · refine absurd ?_ hn
            show (α.endPoint p).proj ∈ O.inner
            rcases hm with h | h <;> rw [show (α.endPoint p).proj = _ from h]
            exacts [hin.1, hin.2]
          · rw [edgeEnds_straightChords] at he'
            rcases he' with rfl | rfl
            exacts [.inr (.inl (Prod.ext (hp.trans hP') hs)),
              .inr (.inr (Prod.ext (hp.trans hQ') hs))]
        · exact .inl ⟨he, hm⟩
      · rw [hα.2, hP, hQ]
        rintro e (rfl | rfl)
        exacts [.inr ⟨(strandHighEnd, -1), .inl rfl, rfl⟩, .inr ⟨(strandLowEnd, 1), .inr rfl, rfl⟩]
    have hd : Disjoint β.statedEnds {(P, -1), (Q, 1)} := by
      rw [hβe, disjoint_left]
      rintro e ⟨-, hn⟩ (rfl | rfl)
      exacts [hn (.inl rfl), hn (.inr rfl)]
    have hn := congrArg ncard hu
    rw [ncard_union_eq hd (finite_range _) (toFinite _), ncard_pair (by simp [hPQ]),
      MarkedSurface.ncard_statedEnds, MarkedSurface.ncard_statedEnds] at hn
    omega
  · rw [mk_congr (α.isIsotopic_scale one_half_pos), mk_congr i₁, hmk, ← mk_congr i₂]
    exact congrArg (fun z => (u : R) ^ 4 • z + (↑u⁻¹ : R) • mk o u β)
      (mk_congr (StatedTangle.isIsotopic_scale ⟨α.toTangle, st⟩ one_half_pos)).symm

/-- Two strands in a column, the higher end earlier on the edge, with the signs `l` below and `h`
above: a tangle with the same shadow and signs and the two heights exchanged, which keeps the
heights outside the column, and the factor. -/
theorem exists_mk_exchange_of_strands {l h : ℤˣ} (hψ : IsPositiveHalfPlaneChart o ψ)
    (hc : IsColumn (ψ ∘ halfPlanePoint) halfBox c r K)
    (hgap : IsHeightGap (ψ (halfPlanePoint 0)) c r K)
    (hα : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E
      {p | p 1 ^ 2 = 1 / 16 ∧ p 2 = p 1}
      {(!₂[0, -1 / 4, -(1 / 4)], l), (!₂[0, 1 / 4, 1 / 4], h)} α) :
    ∃ (loop : Fin α.numLoops → ℝ → FramedPoint F) (arc : Fin α.numArcs → ℝ → FramedPoint F)
      (hT : IsTangleBand loop arc),
      (∀ i t, (loop i t).proj.1 = (α.loop i t).proj.1 ∧
        ((α.loop i t).vector.1 = 0 ∧ 0 < (α.loop i t).vector.2 →
          (loop i t).vector.1 = 0 ∧ 0 < (loop i t).vector.2) ∧
        ((α.loop i t).proj ∉ column (ψ ∘ halfPlanePoint) c r '' halfBox →
          (loop i t).height = (α.loop i t).height)) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (arc i t).proj.1 = (α.arc i t).proj.1 ∧
        ((α.arc i t).vector.1 = 0 ∧ 0 < (α.arc i t).vector.2 →
          (arc i t).vector.1 = 0 ∧ 0 < (arc i t).vector.2) ∧
        ((α.arc i t).proj ∉ column (ψ ∘ halfPlanePoint) c r '' halfBox →
          (arc i t).height = (α.arc i t).height)) ∧
      (∀ p : α.End,
        ((α.endPoint p).proj ∈ ({column (ψ ∘ halfPlanePoint) c r !₂[0, -1 / 4, -(1 / 4)],
            column (ψ ∘ halfPlanePoint) c r !₂[0, 1 / 4, 1 / 4]} : Set (F × ℝ)) →
          (arc p.1 (endTime p.2)).height = 2 * c - (α.endPoint p).height) ∧
        ((α.endPoint p).proj ∉ ({column (ψ ∘ halfPlanePoint) c r !₂[0, -1 / 4, -(1 / 4)],
            column (ψ ∘ halfPlanePoint) c r !₂[0, 1 / 4, 1 / 4]} : Set (F × ℝ)) →
          (arc p.1 (endTime p.2)).height = (α.endPoint p).height)) ∧
      (l = h → mk o u α = (↑(u ^ 2)⁻¹ : R) •
        mk o u ⟨⟨α.numLoops, α.numArcs, loop, arc, hT⟩, α.state⟩) ∧
      (l = 1 → h = -1 → mk o u α = ((u ^ 2 : Rˣ) : R) •
        mk o u ⟨⟨α.numLoops, α.numArcs, loop, arc, hT⟩, α.state⟩) ∧
      (u = 1 → mk o u α = mk o u ⟨⟨α.numLoops, α.numArcs, loop, arc, hT⟩, α.state⟩) ∧
      (l = -1 → h = 1 → ∀ st : α.End → ℤˣ,
        (∀ p : α.End,
          ((α.endPoint p).proj ∈ ({column (ψ ∘ halfPlanePoint) c r !₂[0, -1 / 4, -(1 / 4)],
              column (ψ ∘ halfPlanePoint) c r !₂[0, 1 / 4, 1 / 4]} : Set (F × ℝ)) →
            st p = -α.state p) ∧
          ((α.endPoint p).proj ∉ ({column (ψ ∘ halfPlanePoint) c r !₂[0, -1 / 4, -(1 / 4)],
              column (ψ ∘ halfPlanePoint) c r !₂[0, 1 / 4, 1 / 4]} : Set (F × ℝ)) →
            st p = α.state p)) →
        ∃ b : R, mk o u α =
          ((u ^ 2 : Rˣ) : R) • mk o u ⟨⟨α.numLoops, α.numArcs, loop, arc, hT⟩, α.state⟩ +
          b • mk o u ⟨⟨α.numLoops, α.numArcs, loop, arc, hT⟩, st⟩) := by
  have hmodel : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E
      {p | p 1 ^ 2 = 1 / 16 ∧ p 2 = (1 : ℝ) * p 1}
      {(!₂[0, -1 / 4, -((1 : ℝ) / 4)], l), (!₂[0, 1 / 4, (1 : ℝ) / 4], h)} α := by
    simpa using hα
  obtain ⟨O, hcO, hsO, hpt, hf⟩ := exists_isFilled_straightChords hψ hc hgap (by norm_num) hmodel
  set P := column (ψ ∘ halfPlanePoint) c r !₂[0, -1 / 4, -(1 / 4)] with hP
  set Q := column (ψ ∘ halfPlanePoint) c r !₂[0, 1 / 4, 1 / 4] with hQ
  have hP' : O.point (0, -(1 / 4), 1 / 2 - 1 / 8) = P := by
    rw [hpt _ le_rfl, hP]
    refine congrArg _ (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [squeezePoint, Real.arctan_zero] <;> field_simp
    ring
  have hQ' : O.point (0, 1 / 4, 1 / 2 + 1 / 8) = Q := by
    rw [hpt _ le_rfl, hQ]
    refine congrArg _ (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [squeezePoint, Real.arctan_zero] <;> field_simp
    ring
  have hl : (1 / 2 - 1 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have ht : (1 / 2 + 1 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hne : (1 / 2 - 1 / 8 : ℝ) ≠ 1 / 2 + 1 / 8 := by norm_num
  have hsrc := isGraphPair_straightChords (σ := 1) one_ne_zero (by norm_num)
  have htgt := Bigon.isGraphPair_chords (a := 1 / 2 + 1 / 8) (a' := 1 / 2 - 1 / 8) hl ht
    (by norm_num) (by norm_num) (by norm_num)
  set tgt : Fin 2 → StripCurve := fun i => graphCurve (![fun _ => -(1 / 4), fun _ => 1 / 4] i)
    (![pairChordHeight (1 / 2 + 1 / 8) (1 / 2 - 1 / 8),
      pairChordHeight (1 / 2 - 1 / 8) (1 / 2 + 1 / 8)] i) with htgtdef
  have hm : IsMove (fun i : Fin 0 => i.elim0) (straightChords 1) (fun i : Fin 0 => i.elim0) tgt :=
    isMove_graph hne hsrc htgt
      (fun i t e => by fin_cases i <;> simp [pairChordHeight_of_ge e])
      fun i t e => by fin_cases i <;> simp [pairChordHeight_of_ge e]
  have hs := hm.source.isStripTangle
  have hs' := hm.target.isStripTangle
  set s : FramedPoint F → FramedPoint F := fun q =>
    O.slide (fun i : Fin 0 => i.elim0) (straightChords 1) (fun i : Fin 0 => i.elim0) tgt
      (scalePoint (1 / 2) q) with hsdef
  have hshadow : ∀ q : FramedPoint F, (s q).proj.1 = q.proj.1 ∧
      (q.vector.1 = 0 ∧ 0 < q.vector.2 → (s q).vector.1 = 0 ∧ 0 < (s q).vector.2) ∧
      (q.proj ∉ column (ψ ∘ halfPlanePoint) c r '' halfBox → (s q).height = q.height) := by
    intro q
    by_cases hq : scalePoint (1 / 2) q ∈
        O.frame '' coordSet (fun i : Fin 0 => i.elim0) (straightChords 1)
    · obtain ⟨x, hx, e⟩ := hq
      obtain ⟨k, w, hw, rfl⟩ := (mem_coordSet_iff_curves hs).1 hx
      rcases k with i | i
      · exact i.elim0
      have hsq : s q = _ := (congrArg (O.slide _ _ _ _) e.symm).trans
        (Slot.slide_frame (W := O.toSlot) (k := .inr i) hs hs' hw)
      rw [hsq]
      refine ⟨?_, fun _ => ⟨rfl, div_pos O.size_pos four_pos⟩, fun hn => absurd ?_ hn⟩
      rw [← proj_scalePoint (1 / 2) q, ← e]
      · fin_cases i <;> rfl
      · obtain ⟨hx0, hy⟩ := mem_coordSet_straightChords.1 hx
        refine ⟨_, squeezePoint_mem hx0.1 ?_, (hpt _ hx0.1).symm.trans ?_⟩
        · rcases hy with ⟨-, hz⟩ | ⟨-, hz⟩ <;> rw [hz] <;> norm_num
        · rw [← proj_scalePoint (1 / 2) q, ← e]
          rfl
    · rw [show s q = scalePoint (1 / 2) q from Slot.slide_of_notMem hs hq]
      refine ⟨rfl, fun hv => ⟨?_, ?_⟩, fun _ => rfl⟩ <;> rw [vector_scalePoint]
      · rw [Prod.smul_fst, hv.1, smul_zero]
      · rw [Prod.smul_snd, smul_eq_mul]
        linarith [hv.2]
  refine ⟨fun i t => s (α.loop i t), fun i t => s (α.arc i t), (hf.slid hm).isTangleBand,
    fun i t => hshadow _, fun i t _ => hshadow _, fun p => ?_, ?_⟩
  · set T := α.scale one_half_pos
    have hsupp : T.endPoint p ∈ T.support := T.endPoint_mem_support p
    have hmem : ∀ i : Fin 2, O.frame ((straightChords 1 i).coord (endTime false)) ∈ T.support :=
      fun i => hf.frame_mem (Configuration.coord_mem hs (k := .inr i) (endTime_mem false))
    have hcase : ∀ i : Fin 2,
        (α.endPoint p).proj = O.point ((straightChords 1 i).coord (endTime false)) →
        (s (α.endPoint p)).height = 2 * c - (α.endPoint p).height := fun i hi => by
      have e : scalePoint (1 / 2) (α.endPoint p) = _ := T.eq_of_mem_support hsupp (hmem i) hi
      have hsq : s (α.endPoint p) = _ := (congrArg (O.slide _ _ _ _) e).trans
        (Slot.slide_frame (W := O.toSlot) (k := .inr i) hs hs' (endTime_mem false))
      rw [hsq]
      show O.height _ = 2 * c - (α.endPoint p).proj.2
      rw [hi]
      show O.height _ = 2 * c - O.height _
      fin_cases i <;>
        simp [Slot.height, curves, tgt, straightChords, StripCurve.coord, graphCurve, endTime,
          pairChordHeight, Bigon.isProfile_lateRamp.zero, hcO] <;> ring
    constructor
    · rintro (e | e)
      · refine hcase 0 (e.trans (hP'.symm.trans (congrArg O.point ?_)))
        simp [straightChords, StripCurve.coord, graphCurve, endTime, pairChordHeight]
      · refine hcase 1 (e.trans (hQ'.symm.trans (congrArg O.point ?_)))
        simp [straightChords, StripCurve.coord, graphCurve, endTime, pairChordHeight]
    · intro hn
      show (s (α.endPoint p)).height = _
      have : scalePoint (1 / 2) (α.endPoint p) ∉
          O.frame '' coordSet (fun i : Fin 0 => i.elim0) (straightChords 1) := by
        rintro ⟨x, hx, e⟩
        have e' : O.point x = (α.endPoint p).proj := congrArg Bundle.TotalSpace.proj e
        obtain ⟨hx0, hy⟩ := mem_coordSet_straightChords.1 hx
        have hb := α.isTangleBand.end_boundary p.1 p.2
        have h0 : x.1 = 0 := by
          by_contra hne'
          refine ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
            (O.isInteriorPoint_surf (lt_of_le_of_ne hx0.1 (Ne.symm hne')) x.2.1)) ?_
          rw [show O.surf x.1 x.2.1 = (O.point x).1 from rfl, e']
          exact hb
        rcases hy with ⟨y, z⟩ | ⟨y, z⟩
        · exact hn (.inl (e'.symm.trans (hP' ▸ congrArg O.point (Prod.ext h0 (Prod.ext y z)))))
        · exact hn (.inr (e'.symm.trans (hQ' ▸ congrArg O.point (Prod.ext h0 (Prod.ext y z)))))
      rw [show s (α.endPoint p) = scalePoint (1 / 2) (α.endPoint p) from
        Slot.slide_of_notMem hs this]
      rfl
  obtain ⟨α₁, h₁, i₁⟩ := Outlet.IsFilled.exists_isotopic_chords (e := 7 / 16) (e' := 9 / 16) hl ht
    hne (by norm_num) (by norm_num) (by norm_num) (by norm_num) (.inl (by norm_num)) hf
  obtain ⟨α₂, h₂, i₂⟩ := Outlet.IsFilled.exists_isotopic_chords (e := 9 / 16) (e' := 7 / 16) hl ht
    hne (by norm_num) (by norm_num) (by norm_num) (by norm_num) (.inr (by norm_num))
    (hf.slid_isFilled hm)
  obtain ⟨β, γ, hβ, hγ, hR⟩ := Outlet.IsFilled.exists_mk_risingChords (u := u) hl ht hne h₁
  have hαmk : mk o u α = (↑(u ^ 2)⁻¹ : R) • mk o u β +
      (((u ^ 2 : Rˣ) : R) * capValue u h l) • mk o u γ := by
    rw [mk_congr (α.isIsotopic_scale one_half_pos), mk_congr i₁, hR]
  have h2mk : mk o u ⟨⟨α.numLoops, α.numArcs, fun i t => s (α.loop i t),
      fun i t => s (α.arc i t), (hf.slid hm).isTangleBand⟩, α.state⟩ = mk o u α₂ := mk_congr i₂
  rw [h2mk]
  have hopp : l = 1 → h = -1 → mk o u α = ((u ^ 2 : Rˣ) : R) • mk o u α₂ := by
    rintro rfl rfl
    obtain ⟨γ', hγ', hT⟩ := Outlet.IsFilled.exists_mk_edgeChords (u := u) hl ht hne hβ h₂
    rw [hαmk, hT, mk_congr (hγ'.isIsotopic hγ), smul_add, smul_smul, smul_smul, add_assoc,
      ← add_smul]
    have e : (↑(u ^ 2)⁻¹ : R) * ↑u⁻¹ + ((u ^ 2 : Rˣ) : R) * capValue u (-1) 1 = 0 := by
      simp only [capValue]
      norm_num
      have := u.mul_inv
      linear_combination (-(↑u⁻¹ : R) ^ 3 * ((u : R) * ↑u⁻¹ + 1)) * this
    have e' : (↑(u ^ 2)⁻¹ : R) * (u : R) ^ 4 = ((u ^ 2 : Rˣ) : R) := by
      rw [← Units.val_pow_eq_pow_val u 4, ← Units.val_mul,
        show (u ^ 2)⁻¹ * u ^ 4 = u ^ 2 by rw [inv_mul_eq_iff_eq_mul, ← pow_add]]
    rw [e, e', zero_smul, add_zero]
  have hsame : l = h → mk o u α = (↑(u ^ 2)⁻¹ : R) • mk o u α₂ := by
    rintro rfl
    rw [hαmk, mk_congr (hβ.isIsotopic h₂), capValue, if_pos rfl, mul_zero, zero_smul, add_zero]
  refine ⟨hsame, hopp, fun hu => ?_, fun hl' hh' st hst => ?_⟩
  rcases eq_or_ne l h with e | e
  · rw [hsame e, hu]
    simp
  rcases Int.units_eq_one_or l with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl
  · exact absurd rfl e
  · rw [hopp rfl rfl, hu]
    simp
  · obtain ⟨γ', hγ', hT⟩ := Outlet.IsFilled.exists_mk_edgeChords (u := u) hl ht hne h₂ hβ
    rw [hαmk, hT, mk_congr (hγ'.isIsotopic hγ), hu]
    simp [capValue]
  · exact absurd rfl e
  -- the opposite signs: one more tangle, with the two signs exchanged
  subst hl' hh'
  have hin : P ∈ O.inner ∧ Q ∈ O.inner :=
    ⟨hP' ▸ ⟨_, ⟨⟨le_rfl, zero_lt_one⟩, by norm_num⟩, rfl⟩,
      hQ' ▸ ⟨_, ⟨⟨le_rfl, zero_lt_one⟩, by norm_num⟩, rfl⟩⟩
  have hfix : ∀ p : α.End, ((α.endPoint p).proj, α.state p) ∈ O.restEnds → st p = α.state p :=
    fun p hp => (hst p).2 fun hm => O.avoids_ends _ hp <| by
      rcases hm with e | e <;> rw [show (α.endPoint p).proj = _ from e]
      exacts [hin.1, hin.2]
  have hf' : O.IsFilled (fun i : Fin 0 => i.elim0) (straightChords 1) ![1, -1] ![1, 1]
      (⟨(α.scale one_half_pos).toTangle, st⟩ : StatedTangle F) := by
    refine ⟨hf.support_eq, ?_⟩
    have he := hf.statedEnds_eq
    rw [edgeEnds_straightChords, image_pair] at he ⊢
    simp only [Prod.map_apply, id_eq, hP', hQ'] at he ⊢
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      rcases he.subset ⟨p, rfl⟩ with hr | e | e
      · exact .inl (show ((α.endPoint p).proj, st p) ∈ _ by rw [hfix p hr]; exact hr)
      · refine .inr (.inl (Prod.ext (congrArg Prod.fst e :) ?_))
        show st p = 1
        rw [(hst p).1 (.inl (congrArg Prod.fst e :)), show α.state p = -1 from congrArg Prod.snd e,
          neg_neg]
      · refine .inr (.inr (Prod.ext (congrArg Prod.fst e :) ?_))
        show st p = -1
        rw [(hst p).1 (.inr (congrArg Prod.fst e :)), show α.state p = 1 from congrArg Prod.snd e]
    · rintro (hz | rfl | rfl)
      · obtain ⟨p, rfl⟩ := he.symm.subset (.inl hz)
        exact ⟨p, Prod.ext rfl (hfix p hz)⟩
      · obtain ⟨p, e⟩ := he.symm.subset (.inr (.inl rfl))
        refine ⟨p, Prod.ext (congrArg Prod.fst e :) ?_⟩
        show st p = 1
        rw [(hst p).1 (.inl (congrArg Prod.fst e :)), show α.state p = -1 from congrArg Prod.snd e,
          neg_neg]
      · obtain ⟨p, e⟩ := he.symm.subset (.inr (.inr rfl))
        refine ⟨p, Prod.ext (congrArg Prod.fst e :) ?_⟩
        show st p = -1
        rw [(hst p).1 (.inr (congrArg Prod.fst e :)), show α.state p = 1 from congrArg Prod.snd e]
  obtain ⟨α₃, h₃, i₃⟩ := Outlet.IsFilled.exists_isotopic_chords (e := 9 / 16) (e' := 7 / 16) hl ht
    hne (by norm_num) (by norm_num) (by norm_num) (by norm_num) (.inr (by norm_num))
    (hf'.slid_isFilled hm)
  obtain ⟨γ', hγ', hT⟩ := Outlet.IsFilled.exists_mk_edgeChords (u := u) hl ht hne h₂ hβ
  have h3mk : mk o u ⟨⟨α.numLoops, α.numArcs, fun i t => s (α.loop i t),
      fun i t => s (α.arc i t), (hf.slid hm).isTangleBand⟩, st⟩ = mk o u β :=
    (mk_congr i₃).trans (mk_congr (h₃.isIsotopic hβ))
  refine ⟨(↑(u ^ 2)⁻¹ : R) - (u : R) ^ 5 * (((u ^ 2 : Rˣ) : R) * capValue u 1 (-1)), ?_⟩
  have ha : ((u ^ 2 : Rˣ) : R) = (u : R) * (((u ^ 2 : Rˣ) : R) * capValue u 1 (-1)) := by
    rw [capValue, if_neg (by decide : (1 : ℤˣ) ≠ -1), if_pos rfl, mul_left_comm, Units.mul_inv,
      mul_one]
  rw [h3mk, hαmk, hT, mk_congr (hγ'.isIsotopic hγ)]
  nth_rw 2 [ha]
  simp only [smul_add, smul_smul]
  have hu' : (u : R) * (((u ^ 2 : Rˣ) : R) * capValue u 1 (-1)) * (↑u⁻¹ : R) =
      ((u ^ 2 : Rˣ) : R) * capValue u 1 (-1) := by
    rw [mul_comm (u : R), mul_assoc, Units.mul_inv, mul_one]
  rw [hu']
  module

end Canon.Skein

end

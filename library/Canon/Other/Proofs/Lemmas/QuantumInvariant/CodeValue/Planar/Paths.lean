import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.CutPlane
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Complements
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Planar.PathSign
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Planar.Quadrants
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Planar.Segments
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PlanarColour

/-!
# A colour of a surface changing across chosen segments

When the lower curves contain a maximal cut system, the segments of an even choice, seen in the
plane with paths along the further lower curves, are paths with paired ends. Their sign is a
colour of the complement of the curves that changes exactly across the chosen segments.

## Main results

* `Canon.Kuperberg.IsCrossingCode.exists_colour`
-/

noncomputable section

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff

namespace Canon

open SurfaceLink (sideSign sideSign_ne_zero)
open StringNet.PlanarWords (parity exists_pathSign IsArc)

/-- A product over the half-segments, read along the sides of the lower circles. -/
theorem CrossingCode.IsSimple.prod_univ_eq {g g' n : ℕ} {c : CrossingCode g g' n} (h : c.IsSimple)
    {M : Type*} [CommMonoid M] (f : TangleEnd (Fin n) → M) :
    ∏ a, f a = ∏ j, ∏ L, ((c.sideWord j L).map f).prod := by
  classical
  have hu : (Finset.univ : Finset (TangleEnd (Fin n))) = c.sideWords.flatten.toFinset :=
    (Finset.eq_univ_iff_forall.2 fun a => List.mem_toFinset.2 (h.mem_sideWords a)).symm
  rw [hu, List.prod_toFinset f h.nodup_flatten_sideWords]
  simp only [Fintype.prod_bool, List.map_flatten, List.prod_flatten, CrossingCode.sideWords,
    List.map_flatMap, List.map_cons, List.map_nil, Fin.prod_univ_def]
  induction List.finRange g' with
  | nil => simp
  | cons j l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.prod_append, List.prod_cons, List.prod_nil,
      ih, mul_one]

namespace Kuperberg.IsCrossingCode

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F] {o : ManifoldOrientation (𝓡 2) F}
  {m m' n : ℕ} {a : Fin m → SimpleClosedCurve (𝓡 2) F} {b : Fin m' → SimpleClosedCurve (𝓡 2) F}
  {c : CrossingCode m' m n} {tA tB : Fin n → ℝ}
  (h : IsCrossingCode o a b c.upper c.lower c.isPositive tA tB)
include h

/-- An even choice of segments gives a Boolean of the points off the curves that is constant on
connected sets missing the lower curves and the chosen segments and changes across each of these
segments. The bands `r` are any ones about the upper curves. -/
theorem exists_colour (ha : Pairwise (Disjoint on fun j => (a j).range))
    (hb : Pairwise (Disjoint on fun i => (b i).range)) (htr : ∀ i j, (a j).IsTransverse (b i))
    {g : ℕ} (y : CutVertex g F) {e : Fin g → Fin m} (hy : ∀ k, a (e k) = y.curve k)
    {r : Fin m' → ℝ × ℝ → F} (hr : ∀ i, IsAnnularBand (𝓡 2) (r i))
    (hrc : ∀ i u, r i (u, 0) = b i u) (E : Fin n → Bool)
    (hE : ∀ j L, parity E (c.sideWord j L) = false) :
    ∃ (q : F) (χ : F → Bool), (∀ j, q ∉ (a j).range) ∧ (∀ i, q ∉ (b i).range) ∧
      (∀ K : Set F, IsPreconnected K → q ∉ K → (∀ j, Disjoint K (a j).range) →
        (∀ i p, p ∈ c.upper i → E p = true →
          Disjoint K (b i '' Ioo (tB p) (c.segmentEnd tB p))) →
        ∀ x ∈ K, ∀ x' ∈ K, χ x = χ x') ∧
      ∀ i p, p ∈ c.upper i → E p = true →
        ∀ᶠ s in 𝓝[>] (0 : ℝ), χ (r i ((tB p + c.segmentEnd tB p) / 2, s)) ≠
          χ (r i ((tB p + c.segmentEnd tB p) / 2, -s)) := by
  classical
  have : Nonempty F := ConnectedSpace.toNonempty
  obtain ⟨q, hq⟩ := exists_notMem_iUnion_range (Sum.elim a b)
  have hqa : ∀ j, q ∉ (a j).range := fun j => hq (.inl j)
  have hqb : ∀ i, q ∉ (b i).range := fun i => hq (.inr i)
  set W := (⋃ k, (y.curve k).range)ᶜ with hW
  have hqW : q ∈ W := fun hq' => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hq'
    exact hqa (e k) (hy k ▸ hk)
  obtain ⟨ψ, hψi, hψd, hψe⟩ := y.exists_planeMap o hqW
  have hψc : ∀ p ∈ W \ {q}, ContinuousAt ψ p := fun p hp => (hψd p hp).contMDiffAt.continuousAt
  -- the points off the lower curves and the further lower curves are in the plane
  have hoff : ∀ p, (∀ j, p ∉ (a j).range) → p ≠ q → p ∈ W \ {q} := fun p hp hpq =>
    ⟨fun hp' => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hp'
      exact hp (e k) (hy k ▸ hk), hpq⟩
  have hrest : ∀ j, j ∉ range e → ∀ s, a j s ∈ W \ {q} := fun j hj s =>
    ⟨fun hp' => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hp'
      exact disjoint_left.1 (show Disjoint (a j).range (a (e k)).range from
        ha fun e' => hj ⟨k, e'.symm⟩) ⟨s, rfl⟩ (by rwa [hy]), fun e' => hqa j ⟨s, e'⟩⟩
  -- the bands about the lower curves and the ends of their sides
  choose f hf hfc hfs using fun j => exists_sideBand o (a j)
  choose Z hZ using fun (j : Fin m) (L : Bool) =>
    (show ∃ z, j ∈ range e → z ∉ ψ '' (W \ {q}) ∧
        Tendsto (fun v : ℝ × ℝ => ψ (f j (v.1, sideSign L * v.2))) (⊤ ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 z) from by
      by_cases hj : j ∈ range e
      · obtain ⟨k, rfl⟩ := hj
        obtain ⟨z, hz⟩ := hψe k (fun v => f (e k) (v.1, sideSign L * v.2))
          ((hf (e k)).comp_height (contDiff_const.mul contDiff_id)
            (mul_right_injective₀ (sideSign_ne_zero L)) fun s => by simpa using sideSign_ne_zero L)
          fun t => by simp [hfc, hy]
        exact ⟨z, fun _ => hz⟩
      · exact ⟨0, fun hj' => absurd hj' hj⟩)
  -- the crossing and the side of a half-segment
  let cr : TangleEnd (Fin n) → Fin n := fun d => bif d.2 then d.1 else c.nextUpper d.1
  let sd : TangleEnd (Fin n) → Bool := fun d =>
    bif d.2 then c.isPositive d.1 else !c.isPositive (c.nextUpper d.1)
  have hsd : ∀ d, c.sideEnd (sd d) (cr d) = d := fun d => by
    obtain ⟨d₁, _ | _⟩ := d <;>
      cases hp : c.isPositive d₁ <;> cases hp' : c.isPositive (c.nextUpper d₁) <;>
      simp [cr, sd, CrossingCode.sideEnd, hp, hp']
  choose jl hjl using fun p => (h.existsUnique_lower p).exists
  choose iu hiu using fun p => (h.existsUnique_upper p).exists
  have hiu' : ∀ {i p}, p ∈ c.upper i → iu p = i := fun {i p} hp =>
    (h.existsUnique_upper p).unique (hiu p) hp
  let endv : Fin n → Bool → ℂ := fun p L =>
    if jl p ∈ range e then Z (jl p) L else ψ (a (jl p) (tA p))
  let base : Fin m → Bool → ℂ := fun j L => if j ∈ range e then Z j L else ψ (a j 0)
  let len : Fin n → ℝ := fun p => c.segmentEnd tB p - tB p
  have hlen : ∀ p, 0 < len p ∧ len p ≤ 1 := fun p => by
    have := h.segment_spec (hiu p)
    exact ⟨sub_pos.2 this.2.1, by simp only [len]; linarith [this.2.2.1]⟩
  let seg : Fin n → ℝ → ℂ := fun p t =>
    if t = 0 then endv (cr (p, true)) (sd (p, true))
    else if t = 1 then endv (cr (p, false)) (sd (p, false))
    else ψ (b (iu p) (tB p + t * len p))
  let tail : TangleEnd (Fin n) → ℝ → ℂ := fun d t =>
    if jl (cr d) ∈ range e then Z (jl (cr d)) (sd d) else ψ (a (jl (cr d)) (t * tA (cr d)))
  have hin : ∀ p t, t ∈ Ioo (0 : ℝ) 1 →
      tB p + t * len p ∈ Ioo (tB p) (c.segmentEnd tB p) := fun p t ht =>
    ⟨by nlinarith [ht.1, (hlen p).1], by simp only [len]; nlinarith [ht.2, (hlen p).1]⟩
  have hinW : ∀ p t, t ∈ Ioo (0 : ℝ) 1 → b (iu p) (tB p + t * len p) ∈ W \ {q} := fun p t ht =>
    hoff _ (h.notMem_range_of_segment (hiu p) (hin p t ht)) fun e' => hqb _ ⟨_, e'⟩
  have hseg : ∀ p t, t ∈ Ioo (0 : ℝ) 1 → seg p t = ψ (b (iu p) (tB p + t * len p)) :=
    fun p t ht => by simp [seg, ht.1.ne', ht.2.ne]
  -- the curve enters its end from the side of the half-segment
  have hlim : ∀ p (σ : Bool), Tendsto (fun v => ψ (b (iu p) (tB p + sideSign σ * v))) (𝓝[>] 0)
      (𝓝 (endv p (σ == c.isPositive p))) := by
    intro p σ
    have hP : b (iu p) (tB p) = a (jl p) (tA p) := h.eq_point _ _ p (hiu p) (hjl p)
    have hcont : Tendsto (fun v => b (iu p) (tB p + sideSign σ * v)) (𝓝[>] 0)
        (𝓝 (a (jl p) (tA p))) := by
      rw [← hP]
      exact ((b (iu p)).contMDiff_toFun.continuous.comp (continuous_const.add
        (continuous_const.mul continuous_id))).tendsto' 0 _ (by simp) |>.mono_left
          nhdsWithin_le_nhds
    by_cases hj : jl p ∈ range e
    · simp only [endv, if_pos hj]
      have hsgn : Tendsto (fun v => sideSign σ * v) (𝓝[>] 0) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0
          (mul_zero _)).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun v hv =>
            mul_ne_zero (sideSign_ne_zero σ) (ne_of_gt hv)⟩
      have hev := hsgn.eventually
        (hfs (jl p) (b (iu p)) (htr _ _) (tA p) (tB p) hP.symm)
      obtain ⟨L, hL⟩ : ∃ L, (σ == c.isPositive p) = L := ⟨_, rfl⟩
      rw [hL]
      let B : ℝ × ℝ → F := fun v => f (jl p) (v.1, sideSign L * v.2)
      let Q : ℝ → ℝ × ℝ := fun v => invFun B (b (iu p) (tB p + sideSign σ * v))
      have hQ : ∀ᶠ v in 𝓝[>] (0 : ℝ), B (Q v) = b (iu p) (tB p + sideSign σ * v) ∧
          (Q v).2 = sideSign L * bandHeight (f (jl p)) (b (iu p) (tB p + sideSign σ * v)) ∧
          0 < (Q v).2 := by
        filter_upwards [hev, self_mem_nhdsWithin] with v ⟨⟨w, hw⟩, hne, hv⟩ (hv0 : 0 < v)
        have hB : B (Q v) = b (iu p) (tB p + sideSign σ * v) :=
          invFun_eq ⟨(w.1, sideSign L * w.2), by rw [← hw]; cases L <;> simp [B, sideSign]⟩
        have h2 : sideSign L * (Q v).2 =
            bandHeight (f (jl p)) (b (iu p) (tB p + sideSign σ * v)) := by
          rw [← hB, (hf _).bandHeight_apply]
        refine ⟨hB, by rw [← h2]; cases L <;> simp [sideSign], ?_⟩
        rw [← h2, ← h.isPositive_iff _ _ p (hiu p) (hjl p)] at hv
        rw [← h2] at hne
        have hv' : 0 < sideSign L * (Q v).2 ↔ L = true := hv.trans <| by
          rw [← hL]
          cases σ <;> cases c.isPositive p <;> simp [sideSign, hv0, hv0.le]
        revert hv' hne
        cases L <;> simp [sideSign]
        exact fun h₁ h₂ => lt_of_le_of_ne h₂ (Ne.symm h₁)
      have hQ2 : Tendsto (fun v => (Q v).2) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, hQ.mono fun v hv => hv.2.2⟩
        have hc : ContinuousAt (bandHeight (f (jl p))) (a (jl p) (tA p)) := by
          rw [← hfc (jl p) (tA p)]
          exact ((hf (jl p)).contMDiffAt_bandHeight _).continuousAt
        have h0 : sideSign L * bandHeight (f (jl p)) (a (jl p) (tA p)) = 0 := by
          rw [← hfc (jl p) (tA p), (hf (jl p)).bandHeight_apply, mul_zero]
        exact (h0 ▸ (hc.tendsto.comp hcont).const_mul (sideSign L)).congr'
          (hQ.mono fun v hv => hv.2.1.symm)
      exact ((hZ (jl p) L hj).2.comp (tendsto_top.prodMk hQ2)).congr'
        (hQ.mono fun v hv => congrArg ψ hv.1)
    · simp only [endv, if_neg hj]
      exact (hψc _ (hrest _ hj _)).tendsto.comp hcont
  -- a point off the lower curves is not at an end
  have hA : ∀ (j : Fin m) (L : Bool) (s : ℝ) (x : F), x ∈ W \ {q} → x ∉ (a j).range →
      (if j ∈ range e then Z j L else ψ (a j s)) ≠ ψ x := by
    intro j L s x hx hxa
    by_cases hj : j ∈ range e
    · rw [if_pos hj]
      exact fun e' => (hZ j L hj).1 ⟨x, hx, e'.symm⟩
    · rw [if_neg hj]
      exact fun e' => hxa ⟨s, hψi (hrest j hj s) hx e'⟩
  have hA' : ∀ p L x, x ∈ W \ {q} → x ∉ (a (jl p)).range → endv p L ≠ ψ x :=
    fun p L x => hA _ L _ x
  -- the segments are arcs
  have hper : ∀ p v, b (iu p) (c.segmentEnd tB p - v) =
      b (iu (c.nextUpper p)) (tB (c.nextUpper p) - v) := fun p v => by
    rw [hiu' (h.segment_spec (hiu p)).1, CrossingCode.segmentEnd]
    split_ifs
    · rw [add_zero]
    · rw [add_sub_right_comm, (b (iu p)).periodic]
  have hsegc : ∀ p, ContinuousOn (seg p) (Icc 0 1) := by
    intro p t ht
    rcases ht.1.eq_or_lt with rfl | h0
    · refine (continuousWithinAt_Ioi_iff_Ici.1 ?_).mono fun v hv => hv.1
      have hs : Tendsto (fun v => v * len p) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨((continuous_id.mul continuous_const).tendsto' (0 : ℝ) 0
          (zero_mul _)).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun v hv => mul_pos hv (hlen p).1⟩
      have e0 : seg p 0 = endv p (true == c.isPositive p) := by simp [seg, cr, sd]
      rw [ContinuousWithinAt, e0]
      refine ((hlim p true).comp hs).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with v hv
      simp [hseg p v hv, sideSign]
    rcases ht.2.eq_or_lt with rfl | h1
    · refine (continuousWithinAt_Iio_iff_Iic.1 ?_).mono fun v hv => hv.2
      have hs : Tendsto (fun v => (1 - v) * len p) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨(((continuous_const.sub continuous_id).mul
          continuous_const).tendsto' (1 : ℝ) 0 (by simp)).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun v hv => mul_pos (sub_pos.2 hv) (hlen p).1⟩
      have e1 : seg p 1 = endv (c.nextUpper p) (false == c.isPositive (c.nextUpper p)) := by
        simp [seg, cr, sd]
      rw [ContinuousWithinAt, e1]
      refine ((hlim (c.nextUpper p) false).comp hs).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with v hv
      rw [hseg p v hv, comp_apply, show tB (c.nextUpper p) + sideSign false * ((1 - v) * len p) =
        tB (c.nextUpper p) - (1 - v) * len p by simp [sideSign]; ring, ← hper,
        show c.segmentEnd tB p - (1 - v) * len p = tB p + v * len p by simp only [len]; ring]
    · refine ContinuousAt.continuousWithinAt ?_
      refine (ContinuousAt.comp (f := fun v => b (iu p) (tB p + v * len p))
        (hψc _ (hinW p t ⟨h0, h1⟩))
        ((b (iu p)).contMDiff_toFun.continuous.comp (continuous_const.add
          (continuous_id.mul continuous_const))).continuousAt).congr ?_
      filter_upwards [Ioo_mem_nhds h0 h1] with v hv
      exact (hseg p v hv).symm
  have hends : ∀ p t, t ∈ Ioo (0 : ℝ) 1 → seg p t ≠ seg p 0 ∧ seg p t ≠ seg p 1 := fun p t ht => by
    have hne : ∀ p' L, endv p' L ≠ seg p t := fun p' L => by
      rw [hseg p t ht]
      exact hA _ L _ _ (hinW p t ht) (h.notMem_range_of_segment (hiu p) (hin p t ht) _)
    rw [show seg p 0 = endv (cr (p, true)) (sd (p, true)) by simp [seg],
      show seg p 1 = endv (cr (p, false)) (sd (p, false)) by simp [seg]]
    exact ⟨(hne _ _).symm, (hne _ _).symm⟩
  have harc : ∀ p, IsArc (seg p) := fun p => ⟨hsegc p, fun v t hv hvt ht hor => by
    rcases hv.eq_or_lt with rfl | hv0
    · exact (hends p t ⟨hvt, hor.resolve_left (lt_irrefl _)⟩).1.symm
    rcases ht.eq_or_lt with rfl | ht1
    · exact (hends p v ⟨hv0, hvt⟩).2
    rw [hseg p v ⟨hv0, hvt.trans ht1⟩, hseg p t ⟨hv0.trans hvt, ht1⟩]
    intro e'
    obtain ⟨k, hk⟩ := (b (iu p)).injective_mod _ _
      (hψi (hinW p v ⟨hv0, hvt.trans ht1⟩) (hinW p t ⟨hv0.trans hvt, ht1⟩) e')
    have h0k : (0 : ℝ) < k := by nlinarith [(hlen p).1]
    have hk1 : (k : ℝ) < 1 := by nlinarith [(hlen p).1, (hlen p).2]
    norm_cast at h0k hk1
    omega⟩
  -- the paths and the root of their ends
  let P := {p // E p = true} ⊕ {d : TangleEnd (Fin n) // E d.1 = true}
  let γ : P → ℝ → ℂ := Sum.elim (fun p => seg p) fun d => tail d
  let cnt : Fin m → Bool → ℕ := fun j L => (c.sideWord j L).countP fun d => E d.1
  let N : ℂ → ℂ := fun z =>
    (∏ d : {d : TangleEnd (Fin n) // E d.1 = true}, (endv (cr d) (sd d) - z)) *
      ∏ j, ∏ L, (base j L - z) ^ (cnt j L / 2)
  have hγ : ∀ k, ContinuousOn (γ k) (Icc 0 1) := by
    rintro (p | d)
    · exact hsegc p
    · show ContinuousOn (tail d) _
      by_cases hj : jl (cr d) ∈ range e
      · simp only [tail, if_pos hj]
        exact continuousOn_const
      · simp only [tail, if_neg hj]
        exact fun t _ => (ContinuousAt.comp (f := fun v => a (jl (cr d)) (v * tA (cr d)))
          (hψc _ (hrest _ hj _)) ((a _).contMDiff_toFun.continuous.comp
            (continuous_id.mul continuous_const)).continuousAt).continuousWithinAt
  have hsq : ∀ z, N z ^ 2 = ∏ k, ((γ k 0 - z) * (γ k 1 - z)) := by
    intro z
    have hbase : ∀ j L, ((c.sideWord j L).map fun d =>
        if E d.1 = true then base (jl (cr d)) (sd d) - z else 1).prod =
          (base j L - z) ^ cnt j L := by
      intro j L
      have hd : ∀ d ∈ c.sideWord j L, jl (cr d) = j ∧ sd d = L := fun d hd => by
        obtain ⟨p, hp, he'⟩ := CrossingCode.mem_sideWord.1 hd
        obtain ⟨h1, h2⟩ := CrossingCode.sideEnd_inj.1 ((hsd d).trans he'.symm)
        exact ⟨(h.existsUnique_lower _).unique (hjl _) (h2 ▸ hp), h1⟩
      suffices ∀ l : List (TangleEnd (Fin n)), (∀ d ∈ l, jl (cr d) = j ∧ sd d = L) →
          (l.map fun d => if E d.1 = true then base (jl (cr d)) (sd d) - z else 1).prod =
            (base j L - z) ^ l.countP fun d => E d.1 from this _ hd
      intro l hd
      induction l with
      | nil => simp
      | cons d l ih =>
        rw [List.map_cons, List.prod_cons, ih fun d' hd' => hd d' (List.mem_cons_of_mem _ hd'),
          List.countP_cons, (hd d List.mem_cons_self).1, (hd d List.mem_cons_self).2]
        cases E d.1 <;> simp [pow_succ']
    have hpair : ∏ p : {p // E p = true}, ((seg p 0 - z) * (seg p 1 - z)) =
        ∏ d : {d : TangleEnd (Fin n) // E d.1 = true}, (endv (cr d) (sd d) - z) := by
      rw [← Finset.prod_subtype (Finset.univ.filter fun p => E p = true) (by simp)
          (fun p => (seg p 0 - z) * (seg p 1 - z)),
        ← Finset.prod_subtype (Finset.univ.filter fun d : TangleEnd (Fin n) => E d.1 = true)
          (by simp) (fun d => endv (cr d) (sd d) - z),
        show (Finset.univ.filter fun d : TangleEnd (Fin n) => E d.1 = true) =
          (Finset.univ.filter fun p => E p = true) ×ˢ (Finset.univ : Finset Bool) by
            ext ⟨p, σ⟩; simp,
        Finset.prod_product]
      refine Finset.prod_congr rfl fun p _ => ?_
      simp [seg]
    have hall : ∏ d : {d : TangleEnd (Fin n) // E d.1 = true}, (base (jl (cr d)) (sd d) - z) =
        (∏ j, ∏ L, (base j L - z) ^ (cnt j L / 2)) ^ 2 := by
      rw [← Finset.prod_subtype (Finset.univ.filter fun d : TangleEnd (Fin n) => E d.1 = true)
          (by simp) (fun d => base (jl (cr d)) (sd d) - z), Finset.prod_filter,
        h.isSimple.prod_univ_eq, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun L _ => ?_
      rw [hbase, ← pow_mul]
      have h2 := hE j L
      rw [StringNet.PlanarWords.Drawing.parity_eq_countP, decide_eq_false_iff_not] at h2
      congr 1
      simp only [cnt]
      omega
    have htail : ∀ d, tail d 0 = base (jl (cr d)) (sd d) ∧ tail d 1 = endv (cr d) (sd d) :=
      fun d => by simp [tail, base, endv]
    rw [Fintype.prod_sum_type]
    simp only [γ, Sum.elim_inl, Sum.elim_inr, hpair, htail, Finset.prod_mul_distrib, hall, N]
    ring
  have hN : Continuous N := by fun_prop
  obtain ⟨χ₀, hconst, hflip⟩ := exists_pathSign γ hγ hN hsq
  refine ⟨q, χ₀ ∘ ψ, hqa, hqb, fun K hK hqK hKa hKs x hx x' hx' => ?_, fun i p hp hEp => ?_⟩
  · have hKW : K ⊆ W \ {q} := fun w hw =>
      hoff w (fun j hj => disjoint_left.1 (hKa j) hw hj) (fun e' => hqK (e' ▸ hw))
    refine hconst _ (hK.image _ fun w hw => (hψc w (hKW hw)).continuousWithinAt) ?_ _
      (mem_image_of_mem ψ hx) _ (mem_image_of_mem ψ hx')
    rintro k t ht ⟨w, hw, hwt⟩
    have hwa : ∀ j, w ∉ (a j).range := fun j hj => disjoint_left.1 (hKa j) hw hj
    rcases k with p | d
    · change ψ w = seg p t at hwt
      rcases ht.1.eq_or_lt with rfl | h0
      · exact hA' _ _ w (hKW hw) (hwa _) (by simpa [seg] using hwt.symm)
      rcases ht.2.eq_or_lt with rfl | h1
      · exact hA' _ _ w (hKW hw) (hwa _) (by simpa [seg] using hwt.symm)
      rw [hseg p t ⟨h0, h1⟩] at hwt
      exact disjoint_left.1 (hKs _ p (hiu p) p.2) hw
        ⟨_, hin p t ⟨h0, h1⟩, (hψi (hKW hw) (hinW p t ⟨h0, h1⟩) hwt).symm⟩
    · exact hA _ _ _ w (hKW hw) (hwa _) hwt.symm
  · -- across a chosen segment
    have hu0 : (tB p + c.segmentEnd tB p) / 2 = tB p + 1 / 2 * len p := by simp only [len]; ring
    set u₀ := (tB p + c.segmentEnd tB p) / 2
    have hi : iu p = i := hiu' hp
    have hbu : b i u₀ ∈ W \ {q} := by
      rw [hu0, ← hi]
      exact hinW p _ ⟨by norm_num, by norm_num⟩
    have hclosed : IsClosed ((⋃ j, (a j).range) ∪ (⋃ k ∈ ({i}ᶜ : Set (Fin m')), (b k).range) ∪
        {q}) :=
      ((isClosed_iUnion_of_finite fun j => (a j).isCompact_range.isClosed).union
        ((toFinite _).isClosed_biUnion fun k _ => (b k).isCompact_range.isClosed)).union
          isClosed_singleton
    have hV : r i (u₀, 0) ∈ ((⋃ j, (a j).range) ∪
        (⋃ k ∈ ({i}ᶜ : Set (Fin m')), (b k).range) ∪ {q})ᶜ := by
      rw [hrc]
      rintro ((hm | hm) | hm)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hm
        rw [hu0, ← hi] at hj
        exact h.notMem_range_of_segment (hiu p) (hin p _ ⟨by norm_num, by norm_num⟩) j hj
      · obtain ⟨k, hk, hk'⟩ := mem_iUnion₂.1 hm
        exact disjoint_left.1 (hb hk) hk' ⟨u₀, rfl⟩
      · exact hbu.2 hm
    let T : ℂ → ℝ × ℝ := fun z => (u₀ + z.re, z.im)
    have hTc : Continuous T := by fun_prop
    obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.1
      ((hclosed.isOpen_compl.preimage ((hr i).contMDiff.continuous.comp hTc)).mem_nhds
        (show r i (T 0) ∈ _ᶜ by
          simp only [T, Complex.zero_re, Complex.zero_im, add_zero]; exact hV))
    obtain ⟨R, hR, hRρ, hRlen, hR2⟩ : ∃ R, 0 < R ∧ R < ρ ∧ R < len p / 2 ∧ R < 1 / 2 := by
      obtain ⟨R, h1, h2⟩ := exists_between (lt_min hρ (lt_min (half_pos (hlen p).1)
        (show (0 : ℝ) < 1 / 2 by norm_num)))
      simp only [lt_min_iff] at h2
      exact ⟨R, h1, h2.1, h2.2⟩
    have hmem : ∀ z ∈ closedBall (0 : ℂ) R, r i (T z) ∈ W \ {q} ∧
        (∀ j, r i (T z) ∉ (a j).range) ∧ ∀ k, k ≠ i → r i (T z) ∉ (b k).range := fun z hz => by
      have hV' : r i (T z) ∈ ((⋃ j, (a j).range) ∪
          (⋃ k ∈ ({i}ᶜ : Set (Fin m')), (b k).range) ∪ {q})ᶜ :=
        hρV (closedBall_subset_ball hRρ hz)
      simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists, mem_singleton_iff]
        at hV'
      exact ⟨hoff _ hV'.1.1 hV'.2, hV'.1.1, fun k hk => hV'.1.2 k hk⟩
    have hre : ∀ z ∈ closedBall (0 : ℂ) R, |z.re| ≤ R := fun z hz =>
      (Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz)
    have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (ψ ∘ r i) (u₀, 0) :=
      IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) ℂ ((hr i).isLocalDiffeomorph _)
        (hψd _ (by rw [hrc]; exact hbu))
    let D : (ℝ × ℝ) ≃L[ℝ] ℂ := hloc.mfderivToContinuousLinearEquiv (by simp)
    have hD : HasFDerivAt (ψ ∘ r i) (D : ℝ × ℝ →L[ℝ] ℂ) (u₀, 0) :=
      hasMFDerivAt_iff_hasFDerivAt.1 (hloc.mdifferentiableAt (by simp)).hasMFDerivAt
    have hT : HasFDerivAt T (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) 0 := by
      have := Complex.equivRealProdCLM.hasFDerivAt.const_add (x := (0 : ℂ)) ((u₀, 0) : ℝ × ℝ)
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      simp [T]
    have hD' : HasFDerivAt (ψ ∘ r i) (D : ℝ × ℝ →L[ℝ] ℂ) (T 0) := by
      rwa [show T 0 = (u₀, 0) by simp [T]]
    have hgD : HasFDerivAt (fun z => ψ (r i (T z)))
        ((Complex.equivRealProdCLM.trans D : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) 0 :=
      (hD'.comp (0 : ℂ) hT :)
    let θ : ℝ → ℝ := fun x => (u₀ + x - tB p) / len p
    have hθI : ∀ x ∈ Icc (-R) R, θ x ∈ Ioo (0 : ℝ) 1 := fun x hx => by
      simp only [θ, mem_Ioo, lt_div_iff₀ (hlen p).1, div_lt_iff₀ (hlen p).1, hu0]
      constructor <;> nlinarith [hx.1, hx.2]
    have hflip' := hflip (.inl ⟨p, hEp⟩) (harc p) (fun z => ψ (r i (T z)))
      (Complex.equivRealProdCLM.trans D) θ R hR
      (fun z hz => (ContinuousAt.comp (f := fun z => r i (T z)) (hψc _ (hmem z hz).1)
        ((hr i).contMDiff.continuous.comp hTc).continuousAt).continuousWithinAt)
      (fun z hz w hw e' => by
        obtain ⟨h2, k, hk⟩ := (hr i).injective_mod _ _ (hψi (hmem z hz).1 (hmem w hw).1 e')
        have hk1 : |(k : ℝ)| < 1 := by
          have h1 := abs_le.1 (hre z hz)
          have h3 := abs_le.1 (hre w hw)
          simp only [T] at hk
          rw [abs_lt]
          constructor <;> linarith
        obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk1)
        simp only [T, Int.cast_zero, add_zero, add_right_inj] at hk h2
        exact Complex.ext hk.symm h2)
      hgD
      (by fun_prop) (fun x _ x' _ hxx => by
        simp only [θ]
        exact div_lt_div_of_pos_right (by linarith) (hlen p).1)
      (fun x hx => Ioo_subset_Icc_self (hθI x hx))
      (fun x hx => by
        show seg p (θ x) = _
        rw [hseg p _ (hθI x hx), hi]
        simp only [θ, div_mul_cancel₀ _ (hlen p).1.ne', T, Complex.ofReal_re, Complex.ofReal_im,
          hrc, add_sub_cancel])
      ?_
    · filter_upwards [hflip'] with s hs
      simpa [T] using hs
    intro z hz k t ht e'
    obtain ⟨hzW, hza, hzb⟩ := hmem z hz
    rcases k with p' | d
    · change seg p' t = _ at e'
      rcases ht.1.eq_or_lt with rfl | h0
      · exact absurd (by simpa [seg] using e') (hA' _ _ _ hzW (hza _))
      rcases ht.2.eq_or_lt with rfl | h1
      · exact absurd (by simpa [seg] using e') (hA' _ _ _ hzW (hza _))
      rw [hseg p' t ⟨h0, h1⟩] at e'
      have hpt := hψi (hinW p' t ⟨h0, h1⟩) hzW e'
      have hi' : iu p' = i := by_contra fun hne => hzb _ hne ⟨_, hpt⟩
      rw [hi', ← hrc] at hpt
      obtain ⟨h2, k, hk⟩ := (hr i).injective_mod _ _ hpt
      simp only [T] at h2 hk
      have hu : tB p' + t * len p' + k ∈ Ioo (tB p) (c.segmentEnd tB p) := by
        rw [← hk, hu0]
        have := abs_le.1 (hre z hz)
        simp only [len, mem_Ioo] at hRlen ⊢
        constructor <;> linarith
      refine ⟨?_, h2.symm⟩
      exact congrArg Sum.inl (Subtype.ext (h.eq_of_mem_segments (hi' ▸ hiu p') hp
        (hin p' t ⟨h0, h1⟩) hu).1)
    · exact absurd e' (hA _ _ _ _ hzW (hza _))

end Kuperberg.IsCrossingCode

end Canon

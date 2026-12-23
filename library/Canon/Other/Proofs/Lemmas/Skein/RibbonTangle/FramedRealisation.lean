import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Replace
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ShowsInCube
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightArcs
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightRealisation

/-!
# Realisations with given framing along the rows

Every sliced diagram is shown in the cube by a tangle that runs straight at given places below and
above it out to its free ends, with any given framing fields along these rows that lie in the
middle plane and point to the left of the ends.

## Main results

* `Canon.Skein.exists_reframed_tangle`, `Canon.Skein.exists_framed_realisation`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open RibbonExamples (Space framedPoint)
open RibbonTangle (Tangle IsEnd HasEnds)
open RibbonLevel (lineRibbons lineFraming)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- Along straight lines a framing in the middle plane to the left of the ends makes straight
rows. -/
lemma isStraightRow_of_lines {G : Tangle κ Coupon} {s : List (TangleEnd κ)}
    {x : Fin s.length → ℝ} (hx : StrictMono x) (hxm : ∀ i, |x i| < 1) {a b : ℝ}
    {F : Space → Space → Space}
    (hmem : ∀ p : RibbonPoint κ (𝓡 3) Space, p.framed.proj 1 ∈ Icc a b →
      (p ∈ (RibbonPicture.ofGraph G).ribbons ↔ ∃ q ∈ lineRibbons s x (Icc a b),
        p = (⟨q.framed.proj, F q.framed.proj q.framed.2⟩, q.direction, q.colour)))
    (hcpn : ((RibbonPicture.ofGraph G).restrict {z | z 1 ∈ Icc a b}).coupons = ∅)
    (hF : ∀ j, ∀ y ∈ Icc a b, F !₂[x j, y, 0] (lineFraming (s.get j).2) 2 = 0 ∧
      rowSign (s.get j) * F !₂[x j, y, 0] (lineFraming (s.get j).2) 0 < 0) :
    IsStraightRow (RibbonPicture.ofGraph G) s x a b where
  strictMono := hx
  abs_lt := hxm
  coupons := subset_empty_iff.1 fun c ⟨hc, p, hp⟩ => hcpn.subset ⟨hc, p, hp.2.2⟩
  covered j y hy := by
    refine ⟨_, (hmem (⟨!₂[x j, y, 0], F !₂[x j, y, 0] (lineFraming (s.get j).2)⟩,
      framedPoint !₂[x j, y, 0]
        ((bif (s.get j).2 then 1 else -1) • EuclideanSpace.single 1 1), (s.get j).1) ?_).2
      ⟨_, ⟨j, y, hy, 1, one_pos, rfl⟩, rfl⟩, rfl⟩
    simpa [RibbonPoint.framed] using hy
  straight p hp hU := by
    obtain ⟨_, ⟨j, y, hy, r, hr, rfl⟩, rfl⟩ := (hmem p hU.2.2).1 hp
    obtain ⟨h2, h0⟩ := hF j y hy
    refine ⟨j, by simp [RibbonPoint.framed, framedPoint], by simp [RibbonPoint.framed, framedPoint],
      ⟨h2, ?_⟩, ⟨rfl, ?_⟩, ?_, ?_⟩
    · revert h0
      generalize s.get j = k
      rcases k with ⟨_, _ | _⟩ <;>
        simp [coord, RibbonPoint.framed, RibbonPoint.direction, framedPoint, rowSign] <;>
        intro h0 <;> nlinarith
    all_goals rcases (s.get j).2 <;>
      simp [coord, RibbonPoint.direction, framedPoint, hr]

/-- Rows framed to the left stay so a little into the cube. -/
lemma exists_margin {s t : List (TangleEnd κ)} {δ : ℝ} (hδ : 0 < δ)
    {W : Fin s.length → ℝ → Space} (hW : ∀ j, Continuous (W j))
    (hW0 : ∀ j, ∀ w ∈ Icc (-(1 + δ)) (-1), rowSign (s.get j) * W j w 0 < 0)
    {W' : Fin t.length → ℝ → Space} (hW' : ∀ j, Continuous (W' j))
    (hW0' : ∀ j, ∀ w ∈ Icc 1 (1 + δ), rowSign (t.get j) * W' j w 0 < 0) :
    ∃ ε, 0 < ε ∧ ε < 1 ∧
      (∀ j, ∀ w ∈ Icc (-(1 + δ)) (-1 + ε), rowSign (s.get j) * W j w 0 < 0) ∧
      ∀ j, ∀ w ∈ Icc (1 - ε) (1 + δ), rowSign (t.get j) * W' j w 0 < 0 := by
  have h1 : ∀ᶠ w in 𝓝 (-1 : ℝ), ∀ j, rowSign (s.get j) * W j w 0 < 0 :=
    eventually_all.2 fun j => (continuous_const.mul ((EuclideanSpace.proj (0 : Fin 3)).continuous
      |>.comp (hW j))).continuousAt.eventually
        (eventually_lt_nhds (hW0 j (-1) ⟨by linarith, le_rfl⟩))
  have h2 : ∀ᶠ w in 𝓝 (1 : ℝ), ∀ j, rowSign (t.get j) * W' j w 0 < 0 :=
    eventually_all.2 fun j => (continuous_const.mul ((EuclideanSpace.proj (0 : Fin 3)).continuous
      |>.comp (hW' j))).continuousAt.eventually
        (eventually_lt_nhds (hW0' j 1 ⟨le_rfl, by linarith⟩))
  obtain ⟨r, hr, hr1⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨r', hr', hr2⟩ := Metric.eventually_nhds_iff.1 h2
  have hm : 0 < min (min r r') 1 := lt_min (lt_min hr hr') one_pos
  refine ⟨min (min r r') 1 / 2, half_pos hm, by linarith [min_le_right (min r r') 1],
    fun j w hw => ?_, fun j w hw => ?_⟩
  · rcases le_or_gt w (-1) with h | h
    · exact hW0 j w ⟨hw.1, h⟩
    · exact hr1 (by rw [Real.dist_eq, abs_lt]; constructor <;>
        linarith [hw.2, min_le_left (min r r') 1, min_le_left r r']) j
  · rcases le_or_gt 1 w with h | h
    · exact hW0' j w ⟨h, hw.2⟩
    · exact hr2 (by rw [Real.dist_eq, abs_lt]; constructor <;>
        linarith [hw.1, min_le_left (min r r') 1, min_le_right r r']) j

/-- **A straight tangle is reframed along its rows**: one that shows a diagram in the middle and
vertical lines below the height `m` and above `m'` shows it with any given framings along the
rows, and is kept between the heights `m` and `m'`. -/
theorem exists_reframed_tangle {s t : List (TangleEnd κ)} (d : SlicedTangle κ Coupon s t)
    {δ : ℝ} (hδ : 0 < δ) {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ} (hx : StrictMono x)
    (hxm : ∀ i, |x i| < 1) (hx' : StrictMono x') (hxm' : ∀ i, |x' i| < 1)
    (W : Fin s.length → ℝ → Space) (hW : ∀ j, ContDiff ℝ ∞ (W j)) (hW2 : ∀ j w, W j w 2 = 0)
    (W' : Fin t.length → ℝ → Space) (hW' : ∀ j, ContDiff ℝ ∞ (W' j))
    (hW2' : ∀ j w, W' j w 2 = 0) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hsW : ∀ j, ∀ w ∈ Icc (-(1 + δ)) (-1 + ε), rowSign (s.get j) * W j w 0 < 0)
    (hsW' : ∀ j, ∀ w ∈ Icc (1 - ε) (1 + δ), rowSign (t.get j) * W' j w 0 < 0)
    {G : Tangle κ Coupon}
    (hbox : ∀ z ∈ (RibbonPicture.ofGraph G).points,
      |z 0| < 1 ∧ z 1 ∈ Icc (-(1 + δ)) (1 + δ) ∧ |z 2| < 1)
    (hfree : ∀ i b e, G.endpoint (i, b) = Sum.inr e →
      (G.edge i ((b : ℕ) : ℝ)).proj 1 ∉ Ioo (-(1 + δ)) (1 + δ))
    (hlow : (RibbonPicture.ofGraph G).restrict {z | z 1 ∈ Icc (-(1 + δ)) (-1 + ε)} =
      (lineRibbons s x (Icc (-(1 + δ)) (-1 + ε)), ∅))
    (hhigh : (RibbonPicture.ofGraph G).restrict {z | z 1 ∈ Icc (1 - ε) (1 + δ)} =
      (lineRibbons t x' (Icc (1 - ε) (1 + δ)), ∅))
    (hword : IsWordPicture (RibbonPicture.ofGraph G) d.slices s (-1 + ε) (1 - ε))
    (harcs : ((RibbonPicture.ofGraph G).restrict {z | z 1 ∈ Icc (-1 : ℝ) 1}).IsOfArcs) :
    ∃ G' : Tangle κ Coupon, ShowsInCube id G' d δ x x' (RibbonPicture.ofGraph G') ∧
      (∀ z ∈ (RibbonPicture.ofGraph G').points, |z 0| < 1 ∧ |z 1| ≤ 1 + δ ∧ |z 2| < 1) ∧
      (∀ i b k, G'.endpoint (i, b) = Sum.inr k → |(G'.edge i ((b : ℕ) : ℝ)).proj 1| = 1 + δ) ∧
      (∀ j, ∀ w ∈ Icc (-(1 + δ)) (-1), ∀ p ∈ (RibbonPicture.ofGraph G').ribbons,
        p.framed.proj = !₂[x j, w, 0] → p.framed.2 = W j w) ∧
      (∀ j, ∀ w ∈ Icc 1 (1 + δ), ∀ p ∈ (RibbonPicture.ofGraph G').ribbons,
        p.framed.proj = !₂[x' j, w, 0] → p.framed.2 = W' j w) ∧
      (RibbonPicture.ofGraph G').restrict {z | z 1 ∈ Icc (-1 + ε) (1 - ε)} =
        (RibbonPicture.ofGraph G).restrict {z | z 1 ∈ Icc (-1 + ε) (1 - ε)} ∧
      (RibbonPicture.ofGraph G').cores = (RibbonPicture.ofGraph G).cores ∧
      (RibbonPicture.ofGraph G').coupons = (RibbonPicture.ofGraph G).coupons := by
  -- the new framing as a function of the point and of the old framing
  let Ψ : ∀ {n : ℕ}, (Fin n → ℝ) → (Fin n → ℝ → Space) → Space → Space := fun y V z =>
    ∑ j, (∏ i ∈ Finset.univ.erase j, (z 0 - y i) / (y j - y i)) • V j (z 1)
  have hΨ : ∀ {n : ℕ} (y : Fin n → ℝ) (V : Fin n → ℝ → Space), Injective y → ∀ j w,
      Ψ y V !₂[y j, w, 0] = V j w := fun {n} y V hy j w => by
    simp only [Ψ]
    rw [Finset.sum_eq_single j]
    · rw [Finset.prod_eq_one fun i hi => ?_, one_smul]
      · simp
      · simpa using div_self (sub_ne_zero.2 (hy.ne (Finset.ne_of_mem_erase hi).symm))
    · intro k _ hk
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk.symm, Finset.mem_univ j⟩) (by simp),
        zero_smul]
    · simp
  have hΨs : ∀ {n : ℕ} (y : Fin n → ℝ) (V : Fin n → ℝ → Space), (∀ j, ContDiff ℝ ∞ (V j)) →
      ContDiff ℝ ∞ (Ψ y V) := fun y V hV =>
    ContDiff.sum fun j _ => (contDiff_prod fun i _ => (((EuclideanSpace.proj (0 : Fin 3) :
      Space →L[ℝ] ℝ).contDiff).sub contDiff_const).div_const _).smul
        ((hV j).comp (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).contDiff)
  let μ : ℝ → ℝ := fun y => Real.smoothTransition ((-1 + ε - y) / ε)
  let μ' : ℝ → ℝ := fun y => Real.smoothTransition ((y - (1 - ε)) / ε)
  let new : Space → Space → Space := fun z v =>
    v + (μ (z 1) • (Ψ x W z - v) + μ' (z 1) • (Ψ x' W' z - v))
  have hμ : ∀ y, -1 + ε ≤ y → μ y = 0 := fun y hy =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  have hμ' : ∀ y, y ≤ 1 - ε → μ' y = 0 := fun y hy =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  have hmid : ∀ z v, -1 + ε ≤ z 1 → z 1 ≤ 1 - ε → new z v = v := fun z v h1 h2 => by
    simp [new, hμ _ h1, hμ' _ h2]
  have hnewlow : ∀ j w, w ≤ -1 + ε → ∀ v,
      new !₂[x j, w, 0] v = v + μ w • (W j w - v) := fun j w hw v => by
    have : μ' w = 0 := hμ' w (by linarith)
    simp [new, hΨ x W hx.injective, this]
  have hnewhigh : ∀ j w, 1 - ε ≤ w → ∀ v,
      new !₂[x' j, w, 0] v = v + μ' w • (W' j w - v) := fun j w hw v => by
    have : μ w = 0 := hμ w (by linarith)
    simp [new, hΨ x' W' hx'.injective, this]
  have hconv : ∀ (e : TangleEnd κ) (V : Space) (m : ℝ), 0 ≤ m → m ≤ 1 → V 2 = 0 →
      rowSign e * V 0 < 0 → (lineFraming e.2 + m • (V - lineFraming e.2)) 2 = 0 ∧
        rowSign e * (lineFraming e.2 + m • (V - lineFraming e.2)) 0 < 0 := by
    rintro ⟨_, _ | _⟩ V m h0 h1 h2 hV <;> simp [lineFraming, rowSign, h2] at hV ⊢ <;>
      rcases h0.eq_or_lt with rfl | h <;> nlinarith
  have hFlow : ∀ j, ∀ y ∈ Icc (-(1 + δ)) (-1 + ε),
      new !₂[x j, y, 0] (lineFraming (s.get j).2) 2 = 0 ∧
        rowSign (s.get j) * new !₂[x j, y, 0] (lineFraming (s.get j).2) 0 < 0 := fun j y hy => by
    rw [hnewlow j y hy.2]
    exact hconv _ _ _ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
      (hW2 j y) (hsW j y hy)
  have hFhigh : ∀ j, ∀ y ∈ Icc (1 - ε) (1 + δ),
      new !₂[x' j, y, 0] (lineFraming (t.get j).2) 2 = 0 ∧
        rowSign (t.get j) * new !₂[x' j, y, 0] (lineFraming (t.get j).2) 0 < 0 := fun j y hy => by
    rw [hnewhigh j y hy.1]
    exact hconv _ _ _ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
      (hW2' j y) (hsW' j y hy)
  -- the strands in the straight parts
  have hpt : ∀ e, ∀ u ∈ G.domain e, ((G.band e u, ⟨G.curve e u, (1 : ℝ) • G.velocity e u⟩,
      G.strandColour e) : RibbonPoint κ (𝓡 3) Space) ∈ (RibbonPicture.ofGraph G).ribbons :=
    fun e u hu => ⟨e, u, hu, 1, one_pos, rfl⟩
  have hcurve : ∀ e, ∀ u ∈ G.domain e,
      -(1 + δ) ≤ G.curve e u 1 ∧ G.curve e u 1 ≤ 1 + δ := fun e u hu =>
    (hbox _ (.inl ⟨_, hpt e u hu, rfl⟩)).2.1
  have hind : ∀ e, ∀ u ∈ G.domain e, LinearIndependent ℝ
      ![RibbonTangle.speed G e u, new (G.curve e u) (RibbonTangle.framing G e u)] := by
    intro e u hu
    obtain ⟨hlo, hhi⟩ := hcurve e u hu
    suffices key : ∀ (l : List (TangleEnd κ)) (y : Fin l.length → ℝ) (J : Set ℝ),
        (G.band e u, (⟨G.curve e u, (1 : ℝ) • G.velocity e u⟩ : TangentBundle (𝓡 3) Space),
          G.strandColour e) ∈ lineRibbons l y J →
        (∀ j, ∀ w ∈ J, new !₂[y j, w, 0] (lineFraming (l.get j).2) 2 = 0 ∧
          rowSign (l.get j) * new !₂[y j, w, 0] (lineFraming (l.get j).2) 0 < 0) →
        LinearIndependent ℝ
          ![RibbonTangle.speed G e u, new (G.curve e u) (RibbonTangle.framing G e u)] by
      rcases le_or_gt (G.curve e u 1) (-1 + ε) with h | h
      · exact key s x _ ((congrArg RibbonPicture.ribbons hlow).subset
          ⟨hpt e u hu, ⟨hlo, h⟩⟩) hFlow
      rcases le_or_gt (1 - ε) (G.curve e u 1) with h' | h'
      · exact key t x' _ ((congrArg RibbonPicture.ribbons hhigh).subset
          ⟨hpt e u hu, ⟨h', hhi⟩⟩) hFhigh
      rw [hmid _ _ h.le h'.le]
      exact RibbonTangle.independent G e hu
    rintro l y J ⟨j, w, hw, r, hr, he⟩ hF
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    have hz : G.curve e u = !₂[y j, w, 0] :=
      congrArg (fun v : TangentBundle (𝓡 3) Space => v.proj) h1
    have hf : RibbonTangle.framing G e u = lineFraming (l.get j).2 :=
      congrArg (fun v : TangentBundle (𝓡 3) Space => (v.2 : Space)) h1
    have hv : RibbonTangle.speed G e u =
        (bif (l.get j).2 then r else -r) • EuclideanSpace.single 1 1 := by
      have := congrArg (fun v : TangentBundle (𝓡 3) Space => (v.2 : Space)) (Prod.mk.inj h2).1
      rw [one_smul] at this
      exact this
    obtain ⟨-, h0⟩ := hF j w hw
    rw [hv, hz, hf, LinearIndependent.pair_iff]
    intro a b hab
    have e0 := congrArg (fun z : Space => z 0) hab
    have e1 := congrArg (fun z : Space => z 1) hab
    simp at e0 e1
    have hb : b = 0 := e0.resolve_right fun h => by simp [h] at h0
    subst hb
    simp only [zero_mul, add_zero, mul_eq_zero] at e1
    refine ⟨e1.resolve_right ?_, rfl⟩
    generalize l[(j : ℕ)].2 = k
    cases k <;> simp [hr.ne']
  have hsm : ContDiff ℝ ∞ fun q : Space × Space => new q.1 q.2 := by
    have h1 : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
        ContDiff ℝ ∞ fun q : Space × Space => Real.smoothTransition (f (q.1 1)) := fun hf =>
      Real.smoothTransition.contDiff.comp (hf.comp
        ((EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).contDiff.comp contDiff_fst))
    exact contDiff_snd.add (((h1 ((contDiff_const.sub contDiff_id).div_const ε)).smul
      (((hΨs x W hW).comp contDiff_fst).sub contDiff_snd)).add
      ((h1 ((contDiff_id.sub contDiff_const).div_const ε)).smul
      (((hΨs x' W' hW').comp contDiff_fst).sub contDiff_snd)))
  have hatt : ∀ i (b : Fin 2), ¬RibbonTangle.IsFreeEnd G i b →
      -1 + ε < (G.edge i ((b : ℕ) : ℝ)).proj 1 ∧ (G.edge i ((b : ℕ) : ℝ)).proj 1 < 1 - ε := by
    intro i b hb
    rcases hk : G.endpoint (i, b) with ⟨c, q⟩ | k
    · have hq := (G.attached i b c q hk).2.2.1
      obtain ⟨h1, h2⟩ := (hbox (G.coupon c ((G.label c).portPoint q)) (.inr (mem_iUnion₂.2
        ⟨_, ⟨c, rfl⟩, ⟨_, RibbonLinking.portPoint_mem _ q⟩, rfl⟩))).2.1
      rw [hq]
      constructor <;> by_contra hn
      · exact notMem_empty _ ((congrArg RibbonPicture.coupons hlow).subset
          ⟨⟨c, rfl⟩, ⟨_, RibbonLinking.portPoint_mem _ q⟩, h1, not_lt.1 hn⟩)
      · exact notMem_empty _ ((congrArg RibbonPicture.coupons hhigh).subset
          ⟨⟨c, rfl⟩, ⟨_, RibbonLinking.portPoint_mem _ q⟩, not_lt.1 hn, h2⟩)
    · exact absurd ⟨k, hk⟩ hb
  have hrep : RibbonTangle.IsReplacement G G.curve
      fun e u => new (G.curve e u) (RibbonTangle.framing G e u) :=
    { smooth := RibbonTangle.contDiffOn_curve G
      smooth_field := fun e => hsm.comp_contDiffOn
        ((RibbonTangle.contDiffOn_curve G e).prodMk (RibbonTangle.contDiffOn_framing G e))
      periodic := RibbonTangle.periodic_curve G
      periodic_field := fun i u => by
        show new (G.curve _ (u + 1)) (RibbonTangle.framing G _ (u + 1)) = _
        rw [RibbonTangle.periodic_curve G i u, RibbonTangle.periodic_framing G i u]
      independent := fun e u hu => by
        rw [← RibbonTangle.speed_eq_derivWithin]
        exact hind e u hu
      injective := fun a b ha hb h => RibbonTangle.sameParam_of_curve_eq G ha hb h
      avoids := fun e u hu c => RibbonTangle.curve_notMem_coupon G e hu c
      end_eq := fun _ _ => rfl
      attached := fun i b hb => ⟨(RibbonTangle.speed_eq_derivWithin G (Sum.inr i) _).symm,
        hmid _ _ (hatt i b hb).1.le (hatt i b hb).2.le⟩ }
  set G' := RibbonTangle.replace G _ _ hrep
  let T : RibbonPoint κ (𝓡 3) Space → RibbonPoint κ (𝓡 3) Space := fun p =>
    (⟨p.framed.proj, new p.framed.proj p.framed.2⟩, p.direction, p.colour)
  have hrib : ∀ p, p ∈ (RibbonPicture.ofGraph G').ribbons ↔
      ∃ q ∈ (RibbonPicture.ofGraph G).ribbons, p = T q := by
    intro p
    constructor
    · rintro ⟨e | e, u, hu, r, hr, rfl⟩
      exacts [⟨_, ⟨Sum.inl e, u, hu, r, hr, rfl⟩, rfl⟩, ⟨_, ⟨Sum.inr e, u, hu, r, hr, rfl⟩, rfl⟩]
    · rintro ⟨_, ⟨e | e, u, hu, r, hr, rfl⟩, rfl⟩
      exacts [⟨Sum.inl e, u, hu, r, hr, rfl⟩, ⟨Sum.inr e, u, hu, r, hr, rfl⟩]
  have hcp : (RibbonPicture.ofGraph G').coupons = (RibbonPicture.ofGraph G).coupons := rfl
  have hpts : ∀ z ∈ (RibbonPicture.ofGraph G').points,
      |z 0| < 1 ∧ z 1 ∈ Icc (-(1 + δ)) (1 + δ) ∧ |z 2| < 1 := by
    rintro z (⟨p, hp, rfl⟩ | hz)
    · obtain ⟨q, hq, rfl⟩ := (hrib p).1 hp
      exact hbox _ (.inl ⟨q, hq, rfl⟩)
    · exact hbox _ (.inr hz)
  have hline : ∀ {l : List (TangleEnd κ)} {y : Fin l.length → ℝ} {a b : ℝ},
      (RibbonPicture.ofGraph G).restrict {z | z 1 ∈ Icc a b} =
        (lineRibbons l y (Icc a b), ∅) →
      (∀ p : RibbonPoint κ (𝓡 3) Space, p.framed.proj 1 ∈ Icc a b →
        (p ∈ (RibbonPicture.ofGraph G').ribbons ↔ ∃ q ∈ lineRibbons l y (Icc a b), p = T q)) ∧
      ((RibbonPicture.ofGraph G').restrict {z | z 1 ∈ Icc a b}).coupons = ∅ := by
    intro l y a b h
    refine ⟨fun p hp => (hrib p).trans ⟨?_, ?_⟩, (congrArg RibbonPicture.coupons h :)⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, (congrArg RibbonPicture.ribbons h).subset ⟨hq, hp⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, ((congrArg RibbonPicture.ribbons h).symm.subset hq).1, rfl⟩
  obtain ⟨hl, hlc⟩ := hline hlow
  obtain ⟨hh, hhc⟩ := hline hhigh
  have hlowrow := isStraightRow_of_lines hx hxm hl hlc hFlow
  have hhighrow := isStraightRow_of_lines hx' hxm' hh hhc hFhigh
  set Q := RibbonPicture.ofGraph G'
  have hcut : ∀ U V : Set Space, (∀ z ∈ Q.points, z ∈ U ↔ z ∈ V) →
      Q.restrict U = Q.restrict V := fun U V hUV =>
    Prod.ext (Set.ext fun p => and_congr_right fun hp => hUV _ (.inl ⟨p, hp, rfl⟩))
      (Set.ext fun c => and_congr_right fun hc => exists_congr fun q =>
        hUV _ (.inr (mem_iUnion₂.2 ⟨c, hc, q, rfl⟩)))
  have hQ : Q.map id = Q := by simp [RibbonPicture.map, RibbonPicture.ribbons,
    RibbonPicture.coupons, tangentMap_id]
  refine ⟨G', ⟨?_, ?_, ?_, ?_⟩, fun z hz => ⟨(hpts z hz).1, abs_le.2 (hpts z hz).2.1,
    (hpts z hz).2.2⟩, fun i b k hk => ?_, fun j w hw p hp he => ?_, fun j w hw p hp he => ?_,
    Prod.ext (Set.ext fun p => ⟨?_, ?_⟩) rfl, Set.ext fun q => ⟨?_, ?_⟩, hcp⟩
  · rw [hQ, image_id]
    exact RibbonPicture.restrict_eq_self fun z hz =>
      ⟨(hpts z hz).1.le, (hpts z hz).2.2.le, (hpts z hz).2.1⟩
  · have hbox' : Q.restrict closedBox = Q.restrict {z | z 1 ∈ Icc (-1 : ℝ) 1} :=
      hcut _ _ fun z hz => ⟨fun h => abs_le.1 (h 1), fun h k => by
        fin_cases k
        exacts [(hpts z hz).1.le, abs_le.2 h, (hpts z hz).2.2.le]⟩
    have hpcol : ∀ {a b : ℝ}, -1 ≤ a → b ≤ 1 →
        (Q.restrict closedBox).restrict {z | z 1 ∈ Icc a b} = Q.restrict (columnBox a b) := by
      intro a b ha hb
      rw [hbox', RibbonPicture.restrict_restrict _ (U := {z : Space | z 1 ∈ Icc (-1 : ℝ) 1})
        fun z hz => ⟨ha.trans hz.1, hz.2.trans hb⟩]
      exact hcut _ _ fun z hz =>
        ⟨fun h => ⟨(hpts z hz).1.le, (hpts z hz).2.2.le, h⟩, fun h => h.2.2⟩
    refine ⟨fun z hz => ?_, ?_, ?_⟩
    · obtain ⟨h0, -, h2⟩ := hpts z (RibbonPicture.points_restrict_subset Q _ hz)
      refine ⟨h0, ?_, h2⟩
      rcases hz with ⟨p, hp, rfl⟩ | hz
      · exact hp.2 1
      obtain ⟨q, ⟨hq, r, hr⟩, w, rfl⟩ := mem_iUnion₂.1 hz
      by_contra hn
      rcases lt_abs.1 (not_le.1 hn) with h | h
      · exact notMem_empty q (hhighrow.coupons.subset ⟨hq, w,
          h0.le, h2.le, by linarith, (hpts _ (.inr (mem_iUnion₂.2 ⟨q, hq, w, rfl⟩))).2.1.2⟩)
      · exact notMem_empty q (hlowrow.coupons.subset ⟨hq, w,
          h0.le, h2.le, (hpts _ (.inr (mem_iUnion₂.2 ⟨q, hq, w, rfl⟩))).2.1.1, by linarith⟩)
    · have hU : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ z : Space, z 1 = y →
          (z ∈ closedBox ↔ |z 0| ≤ 1 ∧ |z 2| ≤ 1) := fun y hy z hz =>
        ⟨fun h => ⟨h 0, h 2⟩, fun h k => by
          fin_cases k
          exacts [h.1, abs_le.2 (hz ▸ hy), h.2]⟩
      have hlw : IsWordPicture (Q.restrict closedBox) [] s (-1) (-1 + ε) := by
        show IsVertical _ _ _ _
        rw [hpcol le_rfl (by linarith)]
        exact hlowrow.isVertical (by linarith) le_rfl
      have hhw : IsWordPicture (Q.restrict closedBox) [] t (1 - ε) 1 := by
        show IsVertical _ _ _ _
        rw [hpcol (by linarith) le_rfl]
        exact hhighrow.isVertical le_rfl (by linarith)
      have hsame : ∀ z v, z 1 ∈ Icc (-1 + ε) (1 - ε) → new z v = v := fun z v h => hmid z v h.1 h.2
      have hmw : IsWordPicture (Q.restrict closedBox) d.slices s (-1 + ε) (1 - ε) := by
        rw [← isWordPicture_restrict_iff le_rfl le_rfl, hpcol (by linarith) (by linarith),
          ← hcut {z : Space | z 1 ∈ Icc (-1 + ε) (1 - ε)}
            (columnBox (-1 + ε) (1 - ε)) fun z hz =>
            ⟨fun h => ⟨(hpts z hz).1.le, (hpts z hz).2.2.le, h⟩, fun h => h.2.2⟩]
        rw [← isWordPicture_restrict_iff le_rfl le_rfl] at hword
        refine (congrArg (IsWordPicture · d.slices s _ _) ?_).mp hword
        refine Prod.ext (Set.ext fun p => ⟨?_, ?_⟩) rfl
        · rintro ⟨hp, hU⟩
          exact ⟨(hrib p).2 ⟨p, hp, Prod.ext (Bundle.TotalSpace.ext rfl
            (heq_of_eq (hsame _ _ hU).symm)) rfl⟩, hU⟩
        · rintro ⟨hp, hU⟩
          obtain ⟨q, hq, rfl⟩ := (hrib p).1 hp
          refine ⟨(?_ : q = T q) ▸ hq, hU⟩
          exact Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (hsame _ _ hU).symm)) rfl
      have hb1 := hlowrow.hasEnds (y := -1 + ε) ⟨by linarith, le_rfl⟩
        (hU _ ⟨by linarith, by linarith⟩)
      have hb2 := hhighrow.hasEnds (y := 1 - ε) ⟨le_rfl, by linarith⟩
        (hU _ ⟨by linarith, by linarith⟩)
      have h1 := hlw.append (show SlicedTangle.IsPath s [] s from rfl) hmw d.isPath (by linarith)
        (by linarith) hb1
      have h2 := h1.append (by simpa using d.isPath) hhw (show SlicedTangle.IsPath t [] t from rfl)
        (by linarith) (by linarith) hb2
      simpa using h2
    · rw [hbox']
      obtain ⟨n, b, y, hb, hu, hr⟩ := harcs
      have hproj : ContMDiff (𝓡 3).tangent (𝓡 3) ∞ fun v : TangentBundle (𝓡 3) Space => v.proj :=
        Bundle.contMDiff_proj (TangentSpace (𝓡 3) : Space → Type _)
      refine ⟨n, fun i u => ⟨(b i u).proj, new (b i u).proj (b i u).2⟩, y, fun i => ?_,
        fun i i' u hu' v hv h => ?_, Set.ext fun p => ?_⟩
      · have h1 := contMDiffOn_iff_contDiffOn.1 (hproj.comp_contMDiffOn (hb i))
        exact RibbonTangle.contMDiffOn_bundlePoint h1 (hsm.comp_contDiffOn (h1.prodMk
          (contMDiffOn_iff_contDiffOn.1
            ((contMDiff_snd_tangentBundle_modelSpace Space (𝓡 3)).comp_contMDiffOn (hb i)))))
      · exact congrArg (fun w : TangentBundle (𝓡 3) Space =>
          (⟨w.proj, new w.proj w.2⟩ : TangentBundle (𝓡 3) Space)) (hu i i' u hu' v hv h)
      constructor
      · rintro ⟨hp, hk⟩
        obtain ⟨q, hq, rfl⟩ := (hrib p).1 hp
        obtain ⟨i, u, hu', r, hr', rfl⟩ := mem_iUnion.1 (hr.subset ⟨hq, hk⟩)
        exact mem_iUnion.2 ⟨i, u, hu', r, hr', rfl⟩
      · intro hp
        obtain ⟨i, u, hu', r, hr', rfl⟩ := mem_iUnion.1 hp
        obtain ⟨hq, hk⟩ := hr.symm.subset (mem_iUnion.2 ⟨i, u, hu', r, hr', rfl⟩)
        exact ⟨(hrib _).2 ⟨_, hq, rfl⟩, hk⟩
  · exact { hlowrow with
      coupons := subset_empty_iff.1 fun q ⟨hq, w, hw⟩ =>
        hlowrow.coupons.subset ⟨hq, w, columnBox_subset le_rfl (by linarith) hw⟩
      covered := fun j y hy => hlowrow.covered j y ⟨hy.1, hy.2.trans (by linarith)⟩
      straight := fun p hp hU =>
        hlowrow.straight p hp (columnBox_subset le_rfl (by linarith) hU) }
  · exact { hhighrow with
      coupons := subset_empty_iff.1 fun q ⟨hq, w, hw⟩ =>
        hhighrow.coupons.subset ⟨hq, w, columnBox_subset (by linarith) le_rfl hw⟩
      covered := fun j y hy => hhighrow.covered j y ⟨le_trans (by linarith) hy.1, hy.2⟩
      straight := fun p hp hU =>
        hhighrow.straight p hp (columnBox_subset (by linarith) le_rfl hU) }
  · have h := hfree i b k hk
    have h' := hcurve (Sum.inr i) _ (arcEnd_mem_Icc b)
    exact le_antisymm (abs_le.2 h') (not_lt.1 fun hlt => h (abs_lt.1 hlt))
  · have h := (hl p (by rw [he]; exact ⟨by simpa using hw.1, by simp; linarith [hw.2]⟩)).1 hp
    obtain ⟨_, ⟨i, y, hy, r, hr, rfl⟩, rfl⟩ := h
    have e0 : x i = x j := by simpa [T, RibbonPoint.framed] using congrArg (fun z : Space => z 0) he
    have e1 : y = w := by simpa [T, RibbonPoint.framed] using congrArg (fun z : Space => z 1) he
    obtain rfl := hx.injective e0
    subst e1
    show new !₂[x i, y, 0] (lineFraming (s.get i).2) = W i y
    rw [hnewlow i y (by linarith [hw.2]), show μ y = 1 from
      Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (by linarith [hw.2])), one_smul,
      add_sub_cancel]
  · have h := (hh p (by rw [he]; exact ⟨by simp; linarith [hw.1], by simpa using hw.2⟩)).1 hp
    obtain ⟨_, ⟨i, y, hy, r, hr, rfl⟩, rfl⟩ := h
    have e0 : x' i = x' j := by
      simpa [T, RibbonPoint.framed] using congrArg (fun z : Space => z 0) he
    have e1 : y = w := by simpa [T, RibbonPoint.framed] using congrArg (fun z : Space => z 1) he
    obtain rfl := hx'.injective e0
    subst e1
    show new !₂[x' i, y, 0] (lineFraming (t.get i).2) = W' i y
    rw [hnewhigh i y (by linarith [hw.1]), show μ' y = 1 from
      Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (by linarith [hw.1])), one_smul,
      add_sub_cancel]
  · rintro ⟨hp, hU⟩
    obtain ⟨q, hq, rfl⟩ := (hrib p).1 hp
    refine ⟨(?_ : q = T q) ▸ hq, hU⟩
    exact Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (hmid _ _ hU.1 hU.2).symm)) rfl
  · rintro ⟨hp, hU⟩
    exact ⟨(hrib p).2 ⟨p, hp, Prod.ext (Bundle.TotalSpace.ext rfl
      (heq_of_eq (hmid _ _ hU.1 hU.2).symm)) rfl⟩, hU⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨q, hq, rfl⟩ := (hrib p).1 hp
    exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨T q, (hrib _).2 ⟨q, hq, rfl⟩, rfl⟩

/-- **Every sliced diagram is shown with given framings along straight rows** by a tangle whose
free ends are on the outer faces of the rows, with the cores and coupons of a span between them. -/
theorem exists_framed_realisation {s t : List (TangleEnd κ)} (d : SlicedTangle κ Coupon s t)
    {δ : ℝ} (hδ : 0 < δ) {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ} (hx : StrictMono x)
    (hxm : ∀ i, |x i| < 1) (hx' : StrictMono x') (hxm' : ∀ i, |x' i| < 1)
    (W : Fin s.length → ℝ → Space) (hW : ∀ j, ContDiff ℝ ∞ (W j)) (hW2 : ∀ j w, W j w 2 = 0)
    (hW0 : ∀ j, ∀ w ∈ Icc (-(1 + δ)) (-1), rowSign (s.get j) * W j w 0 < 0)
    (W' : Fin t.length → ℝ → Space) (hW' : ∀ j, ContDiff ℝ ∞ (W' j))
    (hW2' : ∀ j w, W' j w 2 = 0)
    (hW0' : ∀ j, ∀ w ∈ Icc 1 (1 + δ), rowSign (t.get j) * W' j w 0 < 0) :
    ∃ G : Tangle κ Coupon, ShowsInCube id G d δ x x' (RibbonPicture.ofGraph G) ∧
      (∀ z ∈ (RibbonPicture.ofGraph G).points, |z 0| < 1 ∧ |z 1| ≤ 1 + δ ∧ |z 2| < 1) ∧
      (∀ i b k, G.endpoint (i, b) = Sum.inr k → |(G.edge i ((b : ℕ) : ℝ)).proj 1| = 1 + δ) ∧
      (∀ j, ∀ w ∈ Icc (-(1 + δ)) (-1), ∀ p ∈ (RibbonPicture.ofGraph G).ribbons,
        p.framed.proj = !₂[x j, w, 0] → p.framed.2 = W j w) ∧
      (∀ j, ∀ w ∈ Icc 1 (1 + δ), ∀ p ∈ (RibbonPicture.ofGraph G).ribbons,
        p.framed.proj = !₂[x' j, w, 0] → p.framed.2 = W' j w) ∧
      ∃ A : RibbonArrangement κ Coupon (𝓡 3) Space,
        RibbonLevel.IsSpan A s t x x' (-(1 + δ)) (1 + δ) ∧
        (RibbonPicture.ofGraph G).cores = A.picture.cores ∧
        (RibbonPicture.ofGraph G).coupons = A.picture.coupons := by
  obtain ⟨ε, hε, hε1, hsW, hsW'⟩ : ∃ ε, 0 < ε ∧ ε < 1 ∧
      (∀ j, ∀ w ∈ Icc (-(1 + δ)) (-1 + ε), rowSign (s.get j) * W j w 0 < 0) ∧
      ∀ j, ∀ w ∈ Icc (1 - ε) (1 + δ), rowSign (t.get j) * W' j w 0 < 0 :=
    exists_margin hδ (fun j => (hW j).continuous) hW0 (fun j => (hW' j).continuous) hW0'
  obtain ⟨G, hbox, hfree, hlow, hhigh, hword, harcs, A, hA, hAp⟩ :=
    RibbonLevel.exists_straight_tangle d hx hxm hx' hxm' (c := 1 + δ) (k := 1) (m := -1 + ε)
      (m' := 1 - ε) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨G', h₁, h₂, h₃, h₄, h₅, -, hc, hcp⟩ := exists_reframed_tangle d hδ hx hxm hx' hxm' W hW
    hW2 W' hW' hW2' hε hε1 hsW hsW' hbox hfree hlow hhigh hword harcs
  exact ⟨G', h₁, h₂, h₃, h₄, h₅, A, hA, hAp ▸ hc, hAp ▸ hcp⟩

end Canon.Skein

end

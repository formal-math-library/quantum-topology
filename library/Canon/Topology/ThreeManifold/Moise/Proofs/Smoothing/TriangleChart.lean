import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Sides
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.TriangleSides
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Charts across the open triangles

Given finitely many compatible regular charts at the points of a closed triangle, there are
coordinates sided across the open triangle which near the points of given compact parts of their
domains are smooth functions of those charts: linear coordinates are blended, one chart at a time,
with the normal forms of the given charts.  Across a triangle with vertices of sign zero the first
coordinate has the sign of the height.

## Main results

* `Manifold3.VertexMaps.exists_triangleFrame`
* `Manifold3.Weights.exists_normalForm`
* `Manifold3.VertexMaps.exists_triangleChart`
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Manifold3

theorem sum_single_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι) (c : ℝ) :
    ∑ u, (c • (Pi.single x 1 - Pi.single y 1) : ι → ℝ) u = 0 := by
  simp [← Finset.mul_sum, Finset.sum_sub_distrib]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {V : Type*} [DecidableEq V] {W : Weights M V}

namespace VertexMaps

open Weights

omit [T2Space M] in
/-- A triangle is in exactly two tetrahedra, and there are linear coordinates sided across it. -/
theorem exists_triangleFrame (P : VertexMaps W) {v w i : V} (hc : ({v, w, i} : Finset V).card = 3)
    (hf : ({v, w, i} : Finset V) ∈ W.faces) :
    ∃ (a : Bool → V) (Ψ : M → (ℝ × ℝ) × ℝ), W.TriangleFrame v w i a ∧
      ∀ q, W.carrier q = {v, w, i} → W.IsSidedAt v w i a Ψ q := by
  classical
  set t := ({v, w, i} : Finset V) with htdef
  have hvt : v ∈ t := by simp [t]
  have key : ∀ x y : V, t = {x, y} → False := fun x y h => by
    have := Finset.card_le_two (a := x) (b := y)
    rw [h] at hc
    omega
  obtain ⟨hvw, hvi, hwi⟩ : v ≠ w ∧ v ≠ i ∧ w ≠ i :=
    ⟨fun h => key w i (by simp [t, h]), fun h => key i w (by ext; simp [t, h]; tauto),
      fun h => key v i (by simp [t, h])⟩
  have hsum : ∀ f : V → ℝ, ∑ u ∈ t, f u = f v + (f w + f i) := fun f => by
    simp [t, hvw, hvi, hwi]
  -- coordinates from one tetrahedron
  obtain ⟨s, hs, hts, hsc⟩ := P.exists_tetrahedron hf
  obtain ⟨c₀, hc₀s, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card (show t.card < s.card by omega)
  have hside : ∀ c, c ∉ t → insert c t ∈ W.faces → ∀ x y z : ℝ,
      x • (P.pos v w - P.pos v v) + y • (P.pos v i - P.pos v v) + z • (P.pos v c - P.pos v v) = 0 →
      x = 0 ∧ y = 0 ∧ z = 0 := by
    intro c hct hcf x y z h
    have hcv : c ≠ v := fun h => hct (by simp [t, h])
    have hcw : c ≠ w := fun h => hct (by simp [t, h])
    have hci : c ≠ i := fun h => hct (by simp [t, h])
    let d : V → ℝ := fun u =>
      if u = w then x else if u = i then y else if u = c then z else -(x + y + z)
    have hd : d w = x ∧ d i = y ∧ d c = z ∧ d v = -(x + y + z) :=
      ⟨by simp [d], by simp [d, hwi.symm], by simp [d, hcw, hci], by simp [d, hvw, hvi, hcv.symm]⟩
    have h0 := P.eq_zero_of_sum hcf (Finset.mem_insert_of_mem hvt) (d := d)
      (by rw [Finset.sum_insert hct, hsum, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]; ring)
      (by
        rw [Finset.sum_insert hct]
        simp only [t, Finset.sum_insert (show v ∉ ({w, i} : Finset V) by simp [hvw, hvi]),
          Finset.sum_pair hwi, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
        simp only [smul_sub] at h
        simp only [neg_smul, add_smul]
        rw [← h]
        abel)
    exact ⟨hd.1 ▸ h0 w (by simp [t]), hd.2.1 ▸ h0 i (by simp [t]),
      hd.2.2.1 ▸ h0 c (Finset.mem_insert_self _ _)⟩
  have hc₀f : insert c₀ t ∈ W.faces :=
    W.mono s hs _ (Finset.insert_subset hc₀s hts) (Finset.insert_nonempty _ _)
  let Lc : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x => x.1.1 • (P.pos v w - P.pos v v) + x.1.2 • (P.pos v i - P.pos v v) +
        x.2 • (P.pos v c₀ - P.pos v v)
      map_add' := fun x y => by simp [add_smul]; abel
      map_smul' := fun r x => by simp [mul_smul] }
  have hLc : Function.Injective Lc := (injective_iff_map_eq_zero Lc).2 fun x hx => by
    obtain ⟨h1, h2, h3⟩ := hside c₀ hc₀ hc₀f _ _ _ hx
    exact Prod.ext (Prod.ext h1 h2) h3
  let A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (ℝ × ℝ) × ℝ :=
    (LinearEquiv.ofInjectiveOfFinrankEq Lc hLc (by simp)).symm.toContinuousLinearEquiv
  have hA : ∀ x : (ℝ × ℝ) × ℝ, A (Lc x) = x := fun x =>
    (LinearEquiv.ofInjectiveOfFinrankEq Lc hLc (by simp)).symm_apply_apply x
  have hAw : A (P.pos v w - P.pos v v) = ((1, 0), 0) := by
    simpa [Lc] using hA ((1, 0), 0)
  have hAi : A (P.pos v i - P.pos v v) = ((0, 1), 0) := by
    simpa [Lc] using hA ((0, 1), 0)
  set H : V → ℝ := fun c => (A (P.pos v c - P.pos v v)).2
  have hH : ∀ c, c ∉ t → insert c t ∈ W.faces → H c ≠ 0 := by
    intro c hct hcf h0
    set y := A (P.pos v c - P.pos v v) with hy
    have h : A (y.1.1 • (P.pos v w - P.pos v v) + y.1.2 • (P.pos v i - P.pos v v) +
        (-1 : ℝ) • (P.pos v c - P.pos v v)) = 0 := by
      simp only [map_add, map_smul, hAw, hAi, ← hy]
      ext <;> simp
      exact h0
    exact absurd (hside c hct hcf _ _ _ (A.map_eq_zero_iff.1 h)).2.2 (by norm_num)
  set g := W.linearMapAt (P.pos v) v
  let Ψ : M → (ℝ × ℝ) × ℝ := fun p => A (g p - P.pos v v)
  have hform : ∀ c, c ∉ t → insert c t ∈ W.faces → ∀ p ∈ W.closedFace (insert c t),
      Ψ p = ((W.weight w p + W.weight c p * (A (P.pos v c - P.pos v v)).1.1,
        W.weight i p + W.weight c p * (A (P.pos v c - P.pos v v)).1.2), W.weight c p * H c) := by
    intro c hct hcf p hp
    have h1 : g p - P.pos v v = W.weight c p • (P.pos v c - P.pos v v) +
        (W.weight w p • (P.pos v w - P.pos v v) + W.weight i p • (P.pos v i - P.pos v v)) := by
      have hone := sum_eq_one hp
      rw [Finset.sum_insert hct, hsum] at hone
      have : g p = ∑ u ∈ insert c t, W.weight u p • P.pos v u :=
        linearMapAt_eq _ hcf (Finset.mem_insert_of_mem hvt) hp
      rw [this, Finset.sum_insert hct]
      simp only [t, Finset.sum_insert (show v ∉ ({w, i} : Finset V) by simp [hvw, hvi]),
        Finset.sum_pair hwi]
      rw [show W.weight v p = 1 - W.weight c p - W.weight w p - W.weight i p by linarith]
      simp only [sub_smul, one_smul, smul_sub]
      abel
    simp only [Ψ, h1, map_add, map_smul, hAw, hAi]
    ext <;> simp [H] <;> ring
  -- both signs occur
  obtain ⟨p₀, hp₀⟩ := W.exists_point t hf (fun _ => (1 / 3 : ℝ)) (fun _ _ => by norm_num)
    (by rw [hsum]; norm_num)
  have hp₀t : ∀ u ∈ t, W.weight u p₀ = 1 / 3 := fun u hu => by
    rw [hp₀ u, indicator_of_mem (Finset.mem_coe.2 hu)]
  have hp₀s : p₀ ∈ W.openStar t := mem_openStar.2 fun u hu => by rw [hp₀t u hu]; norm_num
  have hstar : W.openStar t ⊆ W.openStar {v} := fun p hp => Finset.singleton_subset_iff.2 (hp hvt)
  have hsign : ∀ σ : ℝ, σ ≠ 0 → ∃ c, c ∉ t ∧ insert c t ∈ W.faces ∧ 0 < σ * H c := by
    intro σ hσ
    have hopen := P.isOpen_image v (isOpen_openStar t) hstar
    have hlim : Tendsto (fun ε : ℝ => g p₀ + A.symm ((0, 0), ε * σ)) (𝓝 0) (𝓝 (g p₀)) := by
      have h : Continuous fun ε : ℝ => g p₀ + A.symm ((0, 0), ε * σ) := by fun_prop
      simpa [Prod.mk_zero_zero] using h.tendsto 0
    obtain ⟨ε, ⟨p, hp, hpe⟩, hε⟩ : ∃ ε : ℝ, g p₀ + A.symm ((0, 0), ε * σ) ∈ g '' W.openStar t ∧
        0 < ε := (((hlim.eventually (hopen.mem_nhds ⟨p₀, hp₀s, rfl⟩)).filter_mono
      nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi (0 : ℝ)))).exists
    have hsnd : (Ψ p).2 = ε * σ := by
      have hp₀c : p₀ ∈ W.closedFace (insert c₀ t) := fun u hu => by
        by_contra hut
        have h := W.mem_carrier.1 hu
        rw [hp₀ u, indicator_of_notMem
          (fun h => hut (Finset.mem_insert_of_mem (Finset.mem_coe.1 h)))] at h
        exact lt_irrefl _ h
      have h0 : (Ψ p₀).2 = 0 := by
        rw [hform c₀ hc₀ hc₀f p₀ hp₀c]
        simp [hp₀ c₀, hc₀]
      simp only [Ψ] at h0 ⊢
      rw [hpe, add_sub_right_comm, map_add, A.apply_symm_apply, Prod.snd_add, h0, zero_add]
    obtain ⟨s', hs', hps', hs'c⟩ := P.exists_tetrahedron (W.carrier_mem p)
    obtain ⟨c, hcs', hct⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card (show t.card < s'.card by omega)
    have heq : s' = insert c t := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hcs' (hp.trans hps')) (by
        rw [Finset.card_insert_of_notMem hct]; omega)).symm
    subst heq
    refine ⟨c, hct, hs', ?_⟩
    rw [hform c hct hs' p hps'] at hsnd
    rcases (W.weight_nonneg c p).eq_or_lt with h0 | hpos
    · exact absurd (by simpa [← h0] using hsnd.symm : ε * σ = 0) (mul_ne_zero (ne_of_gt hε) hσ)
    · have : 0 < ε * σ * σ := by
        rw [mul_assoc]
        exact mul_pos hε (mul_self_pos.2 hσ)
      rw [← hsnd] at this
      exact (pos_iff_pos_of_mul_pos (show 0 < W.weight c p * (σ * H c) by linarith)).1 hpos
  obtain ⟨c₁, hc₁, hc₁f, hH₁⟩ := hsign 1 one_ne_zero
  obtain ⟨c₂, hc₂, hc₂f, hH₂⟩ := hsign (-1) (by norm_num)
  rw [one_mul] at hH₁
  rw [neg_one_mul, neg_pos] at hH₂
  -- two tetrahedra on the same side would overlap
  have hsame : ∀ c d, c ∉ t → d ∉ t → insert c t ∈ W.faces → insert d t ∈ W.faces →
      0 < H c * H d → c = d := by
    intro c d hct hdt hcf hdf hcd
    by_contra hne
    have hpoint : ∀ c, c ∉ t → insert c t ∈ W.faces → ∀ h : ℝ, 0 ≤ h / H c →
        h / H c * (2 + 2 * |(A (P.pos v c - P.pos v v)).1.1| +
          2 * |(A (P.pos v c - P.pos v v)).1.2|) < 1 / 3 →
        ∃ p ∈ W.openStar {v}, W.weight c p = h / H c ∧ (∀ u, u ∉ insert c t → W.weight u p = 0) ∧
          Ψ p = ((1 / 3, 1 / 3), h) := by
      intro c hct hcf h hh hsmall
      set y := A (P.pos v c - P.pos v v)
      set b := h / H c
      have hcv : c ≠ v := fun h => hct (by simp [t, h])
      have hcw : c ≠ w := fun h => hct (by simp [t, h])
      have hci : c ≠ i := fun h => hct (by simp [t, h])
      let wv : V → ℝ := fun u => if u = c then b else if u = w then 1 / 3 - b * y.1.1
        else if u = i then 1 / 3 - b * y.1.2 else 1 / 3 - b + b * y.1.1 + b * y.1.2
      have hwv : wv c = b ∧ wv w = 1 / 3 - b * y.1.1 ∧ wv i = 1 / 3 - b * y.1.2 ∧
          wv v = 1 / 3 - b + b * y.1.1 + b * y.1.2 :=
        ⟨by simp [wv], by simp [wv, hcw.symm], by simp [wv, hci.symm, hwi.symm],
          by simp [wv, hcv.symm, hvw, hvi]⟩
      obtain ⟨k1, k1'⟩ := abs_le.1 (show |b * y.1.1| ≤ b * |y.1.1| by
        rw [abs_mul, abs_of_nonneg hh])
      obtain ⟨k2, k2'⟩ := abs_le.1 (show |b * y.1.2| ≤ b * |y.1.2| by
        rw [abs_mul, abs_of_nonneg hh])
      have k0 : 0 ≤ b * |y.1.1| ∧ 0 ≤ b * |y.1.2| := ⟨by positivity, by positivity⟩
      rw [mul_add, mul_add] at hsmall
      obtain ⟨p, hp⟩ := W.exists_point _ hcf wv
        (fun u hu => by
          simp only [t, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          exacts [hwv.1.symm ▸ hh, by rw [hwv.2.2.2]; linarith, by rw [hwv.2.1]; linarith,
            by rw [hwv.2.2.1]; linarith])
        (by rw [Finset.sum_insert hct, hsum, hwv.1, hwv.2.1, hwv.2.2.1, hwv.2.2.2]; ring)
      have hcar : W.carrier p ⊆ insert c t := fun u hu => by
        by_contra hut
        have h := W.mem_carrier.1 hu
        rw [hp u, indicator_of_notMem (fun h => hut (Finset.mem_coe.1 h))] at h
        exact lt_irrefl _ h
      have hval : ∀ u ∈ insert c t, W.weight u p = wv u := fun u hu => by
        rw [hp u, indicator_of_mem (Finset.mem_coe.2 hu)]
      refine ⟨p, mem_openStar_singleton.2 ?_, by rw [hval c (Finset.mem_insert_self _ _), hwv.1],
        fun u hu => weight_eq_zero fun h => hu (hcar h), ?_⟩
      · rw [hval v (by simp [t]), hwv.2.2.2]
        linarith
      · rw [hform c hct hcf p hcar, hval c (Finset.mem_insert_self _ _), hval w (by simp [t]),
          hval i (by simp [t]), hwv.1, hwv.2.1, hwv.2.2.1]
        ext <;> simp [y, b]
        exact div_mul_cancel₀ h (hH c hct hcf)
    obtain ⟨ε, hε, h1, h2⟩ : ∃ ε : ℝ, 0 < ε ∧
        ε / |H c| * (2 + 2 * |(A (P.pos v c - P.pos v v)).1.1| +
          2 * |(A (P.pos v c - P.pos v v)).1.2|) < 1 / 3 ∧
        ε / |H d| * (2 + 2 * |(A (P.pos v d - P.pos v v)).1.1| +
          2 * |(A (P.pos v d - P.pos v v)).1.2|) < 1 / 3 := by
      have hlim : ∀ k : ℝ, ∀ r : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε / r * k < 1 / 3 := fun k r =>
        (((continuous_id.div_const r).mul continuous_const).tendsto 0 |>.eventually_lt_const
          (show (0 : ℝ) / r * k < 1 / 3 by simp)).filter_mono nhdsWithin_le_nhds
      exact ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi (0 : ℝ))).and
        ((hlim _ _).and (hlim _ _))).exists
    set h := if 0 < H c then ε else -ε
    have hc' : h / H c = ε / |H c| ∧ h / H d = ε / |H d| := by
      rcases (hH c hct hcf).lt_or_gt with hneg | hpos
      · have hd' : H d < 0 := by nlinarith
        simp [h, hneg.not_gt, abs_of_neg hneg, abs_of_neg hd', neg_div, div_neg]
      · have hd' : 0 < H d := by nlinarith
        simp [h, hpos, abs_of_pos hpos, abs_of_pos hd']
    obtain ⟨p, hp, hpc, -, hpe⟩ := hpoint c hct hcf h (by rw [hc'.1]; positivity)
      (by rw [hc'.1]; exact h1)
    obtain ⟨p', hp', -, hp'0, hpe'⟩ := hpoint d hdt hdf h (by rw [hc'.2]; positivity)
      (by rw [hc'.2]; exact h2)
    have : p = p' := P.injOn v hp hp' (sub_left_injective (A.injective (hpe.trans hpe'.symm)))
    subst this
    rw [hp'0 c (by simp [hne, hct]), hc'.1] at hpc
    exact absurd hpc.symm (div_ne_zero hε.ne' (abs_ne_zero.2 (hH c hct hcf)))
  refine ⟨fun b => cond b c₁ c₂, Ψ, ⟨hc, hf, fun b => by cases b <;> assumption,
    fun b => by cases b <;> assumption, fun h => ?_, fun c hct hcf => ?_⟩,
      fun q hq => ⟨fun b => ?_, ?_⟩⟩
  · simp only [cond_true, cond_false] at h
    subst h
    linarith
  · rcases (hH c hct hcf).lt_or_gt with hneg | hpos
    · exact ⟨false, hsame c₂ c hc₂ hct hc₂f hcf (mul_pos_of_neg_of_neg hH₂ hneg)⟩
    · exact ⟨true, hsame c₁ c hc₁ hct hc₁f hcf (mul_pos hH₁ hpos)⟩
  · set c := cond b c₁ c₂
    have hct : c ∉ t := by cases b <;> assumption
    have hcf : insert c t ∈ W.faces := by cases b <;> assumption
    have hcv : c ≠ v := fun h => hct (by simp [t, h])
    let jw : ↥(side v w i c) := ⟨w, by simp [side]⟩
    let ji : ↥(side v w i c) := ⟨i, by simp [side]⟩
    let jc : ↥(side v w i c) := ⟨c, Finset.mem_insert_self _ _⟩
    let π : ↥(side v w i c) → (↥(side v w i c) → ℝ) →L[ℝ] ℝ := fun u => ContinuousLinearMap.proj u
    let G : (↥(side v w i c) → ℝ) →L[ℝ] (ℝ × ℝ) × ℝ :=
      ((π jw + (A (P.pos v c - P.pos v v)).1.1 • π jc).prod
        (π ji + (A (P.pos v c - P.pos v v)).1.2 • π jc)).prod (H c • π jc)
    refine ⟨G, Eventually.of_forall fun _ => G.contDiff.contDiffAt,
      eventually_nhdsWithin_of_forall fun p hp => ?_, ?_⟩
    · rw [hform c hct hcf p hp]
      simp [G, π, wt, jw, ji, jc, mul_comm]
    · rw [G.fderiv]
      cases b
      · have : c₂ ≠ v := hcv
        simpa [G, π, jc, inward, c, this, Pi.single_apply] using hH₂
      · have : c₁ ≠ v := hcv
        simpa [G, π, jc, inward, c, this, Pi.single_apply] using hH₁
  · refine eventually_nhdsWithin_of_forall fun p hp => ?_
    rw [hform c₀ hc₀ hc₀f p ((hp : W.carrier p ⊆ t).trans (Finset.subset_insert _ _)),
      weight_eq_zero fun h => hc₀ (hp h)]
    simp

end VertexMaps

namespace Weights

omit [T2Space M] in
/-- A chart regular at a point of a closed triangle, given on the two tetrahedra by smooth
functions of the weights, has a normal form sided across the triangle near that point. -/
theorem exists_normalForm (P : VertexMaps W) {v w i : V} {a : Bool → V}
    (hT : W.TriangleFrame v w i a) (χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (hform : ∀ b, ∃ G : (↥(side v w i (a b)) → ℝ) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ G ∧
      ∀ q ∈ W.closedFace (side v w i (a b)), χ q = G (W.wt (side v w i (a b)) q))
    (hreg : ∀ p ∈ χ.source, W.IsRegularAt χ p) {p : M} (hp : p ∈ χ.source)
    (hpt : p ∈ W.closedFace {v, w, i}) :
    ∃ (U : Set M) (Γ : EuclideanSpace ℝ (Fin 3) → (ℝ × ℝ) × ℝ), IsOpen U ∧ p ∈ U ∧
      U ⊆ χ.source ∧ (∀ q ∈ U, ContDiffAt ℝ ∞ Γ (χ q)) ∧
      ∀ q ∈ U, W.carrier q = {v, w, i} → W.IsSidedAt v w i a (fun r => Γ (χ r)) q := by
  classical
  choose G hG hGe using hform
  let jv : ∀ b, ↥(side v w i (a b)) := fun b => ⟨v, by simp [side]⟩
  let jw : ∀ b, ↥(side v w i (a b)) := fun b => ⟨w, by simp [side]⟩
  let ji : ∀ b, ↥(side v w i (a b)) := fun b => ⟨i, by simp [side]⟩
  let ja : ∀ b, ↥(side v w i (a b)) := fun b => ⟨a b, Finset.mem_insert_self _ _⟩
  have hsub : ∀ b, W.closedFace {v, w, i} ⊆ W.closedFace (side v w i (a b)) := fun b =>
    closedFace_mono (Finset.subset_insert _ _)
  have hinj : ∀ b, ∀ q ∈ χ.source, q ∈ W.closedFace {v, w, i} → ∀ d : _ → ℝ, ∑ u, d u = 0 →
      fderiv ℝ (G b) (W.wt (side v w i (a b)) q) d = 0 → d = 0 := by
    intro b q hq hqt d hd h0
    obtain ⟨G', hG', hinj', he'⟩ :=
      hreg q hq _ (hT.tetrahedron b) (hT.card_tetrahedron b) (hsub b hqt)
    refine hinj' d hd ((fderiv_eq_of_eventuallyEq (hT.tetrahedron b) subset_rfl (hsub b hqt)
      (hG'.self_of_nhds.differentiableAt (by simp)) ((hG b).differentiable (by simp) _) ?_ hd
      fun u hu => absurd u.2 hu).trans h0)
    filter_upwards [he', self_mem_nhdsWithin] with r h1 h2
    rw [← h1, hGe b r h2]
  -- the triangle in the coordinates of the first side, thickened along that side
  set T := side v w i (a true)
  set e := inward v w i (a true)
  let lin : (ℝ × ℝ) →L[ℝ] (T → ℝ) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Pi.single (jw true) 1 - Pi.single (jv true) 1)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Pi.single (ji true) 1 - Pi.single (jv true) 1)
  let bx : ℝ × ℝ → T → ℝ := fun x => Pi.single (jv true) 1 + lin x
  have hbx : ∀ x, HasFDerivAt bx lin x := fun x => lin.hasFDerivAt.const_add _
  let Θ : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3) := fun z =>
    G true (bx z.1) + z.2 • fderiv ℝ (G true) (bx z.1) e
  have hbxcd : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => bx z.1 :=
    (contDiff_const.add lin.contDiff).comp contDiff_fst
  have hΘ : ContDiff ℝ ∞ Θ := ((hG true).comp hbxcd).add
    (contDiff_snd.smul ((((hG true).fderiv_right (by simp)).comp hbxcd).clm_apply contDiff_const))
  have hΘ' : ∀ x : ℝ × ℝ, ∀ d : (ℝ × ℝ) × ℝ, fderiv ℝ Θ (x, 0) d =
      fderiv ℝ (G true) (bx x) (lin d.1 + d.2 • e) := by
    intro x d
    have h1 := ((hG true).differentiable (by simp) (bx x)).hasFDerivAt.comp ((x, 0) : (ℝ × ℝ) × ℝ)
      ((hbx x).comp ((x, 0) : (ℝ × ℝ) × ℝ) (hasFDerivAt_fst (𝕜 := ℝ)))
    have hN : DifferentiableAt ℝ (fun z : (ℝ × ℝ) × ℝ => fderiv ℝ (G true) (bx z.1) e) (x, 0) :=
      ((((hG true).fderiv_right (m := ∞) (by simp)).comp hbxcd).clm_apply
        contDiff_const).differentiable (by simp) _
    rw [HasFDerivAt.fderiv (f := Θ)
      (h1.add ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((x, 0) : (ℝ × ℝ) × ℝ))).smul hN.hasFDerivAt))]
    simp [map_add, map_smul]
  have hwtx : ∀ q ∈ W.closedFace {v, w, i}, bx (W.weight w q, W.weight i q) = W.wt T q := by
    intro q hq
    have h1 : W.weight v q + (W.weight w q + W.weight i q) = 1 := by
      have := sum_eq_one hq
      simpa [hT.ne_vw, hT.ne_vi, hT.ne_wi] using this
    funext ⟨u, hu⟩
    have hu' : u = a true ∨ u = v ∨ u = w ∨ u = i := by simpa [T, side] using hu
    have hna := hT.notMem true
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hna
    rcases hu' with rfl | rfl | rfl | rfl
    · simp [bx, lin, jv, jw, ji, wt, Subtype.ext_iff, hna.1, hna.2.1, hna.2.2,
        weight_eq_zero fun h => hT.notMem true (hq h)]
    · simp [bx, lin, jv, jw, ji, wt, Subtype.ext_iff, hT.ne_vw, hT.ne_vi]
      linarith
    · simp [bx, lin, jv, jw, ji, wt, Subtype.ext_iff, hT.ne_vw.symm, hT.ne_wi]
    · simp [bx, lin, jv, jw, ji, wt, Subtype.ext_iff, hT.ne_vi.symm,
        hT.ne_wi.symm]
  set z₀ : (ℝ × ℝ) × ℝ := ((W.weight w p, W.weight i p), 0) with hz₀
  have hinjΘ : Function.Injective (fderiv ℝ Θ z₀) := by
    refine (injective_iff_map_eq_zero _).2 fun d hd => ?_
    rw [hΘ', hwtx p hpt] at hd
    have hzero := hinj true p hp hpt _ (by
      simp only [lin, e, inward, add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Pi.add_apply,
        Finset.sum_add_distrib, sum_single_sub, add_zero]) hd
    have hna := hT.notMem true
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hna
    have ha' := congrFun hzero (ja true)
    have hw' := congrFun hzero (jw true)
    have hi' := congrFun hzero (ji true)
    simp [lin, e, inward, ja, jv, jw, ji, Subtype.ext_iff, hna.1, hna.2.1,
      hna.2.2] at ha'
    simp [lin, e, inward, jv, jw, ji, Subtype.ext_iff, hT.ne_vw.symm, hT.ne_wi,
      Ne.symm hna.2.1] at hw'
    simp [lin, e, inward, jv, jw, ji, Subtype.ext_iff, hT.ne_vi.symm,
      hT.ne_wi.symm, Ne.symm hna.2.2] at hi'
    exact Prod.ext (Prod.ext hw' hi') ha'
  let L₀ : ((ℝ × ℝ) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ Θ z₀).toLinearMap hinjΘ
      (by simp)).toContinuousLinearEquiv
  have hL₀ : (L₀ : ((ℝ × ℝ) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ Θ z₀ :=
    ContinuousLinearMap.ext fun _ => rfl
  have hΘd : HasFDerivAt Θ (L₀ : ((ℝ × ℝ) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) z₀ :=
    hL₀ ▸ (hΘ.differentiable (by simp) z₀).hasFDerivAt
  obtain ⟨O, hOeq, hO, hzO⟩ := mem_nhds_iff.1
    ((hΘ.continuous_fderiv (by simp)).continuousAt (x := z₀) |>.preimage_mem_nhds (hL₀ ▸ L₀.nhds))
  set ε := (hΘ.contDiffAt.toOpenPartialHomeomorph Θ hΘd (by simp)).restrOpen O hO
  have hεcoe : (ε : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)) = Θ := rfl
  have hz₀ε : z₀ ∈ ε.source :=
    ⟨hΘ.contDiffAt.mem_toOpenPartialHomeomorph_source hΘd (by simp), hzO⟩
  have hΓcd : ∀ y ∈ ε.target, ContDiffAt ℝ ∞ ε.symm y := by
    intro y hy
    obtain ⟨f', hf'⟩ := hOeq (ε.map_target hy).2
    exact ε.contDiffAt_symm hy (f₀' := f')
      (hεcoe ▸ hf' ▸ (hΘ.differentiable (by simp) _).hasFDerivAt) (hεcoe ▸ hΘ.contDiffAt)
  set x : M → (ℝ × ℝ) × ℝ := fun q => ((W.weight w q, W.weight i q), 0)
  have hxc : Continuous x :=
    ((W.continuous_weight w).prodMk (W.continuous_weight i)).prodMk continuous_const
  have hΘx : ∀ q ∈ W.closedFace {v, w, i}, Θ (x q) = χ q := fun q hq => by
    simp only [Θ, x, hwtx q hq, zero_smul, add_zero]
    exact (hGe true q (hsub true hq)).symm
  set U := (χ.source ∩ χ ⁻¹' ε.target) ∩ x ⁻¹' ε.source
  have hUo : IsOpen U := (χ.isOpen_inter_preimage ε.open_target).inter
    (ε.open_source.preimage hxc)
  refine ⟨U, ε.symm, hUo, ⟨⟨hp, ?_⟩, hz₀ε⟩, fun q hq => hq.1.1, fun q hq => hΓcd _ hq.1.2,
    fun q hq hqc => ?_⟩
  · show χ p ∈ ε.target
    rw [← hΘx p hpt]
    exact ε.map_source hz₀ε
  have hqt : q ∈ W.closedFace {v, w, i} := mem_closedFace.2 hqc.le
  have hflat : ∀ᶠ r in 𝓝[W.closedFace {v, w, i}] q, ε.symm (χ r) = x r := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hUo.mem_nhds hq)] with r hr hrU
    rw [← hΘx r hr]
    exact ε.left_inv hrU.2
  have hxq : ε.symm (χ q) = x q := hflat.self_of_nhdsWithin hqt
  have hmodel : ∀ b, (∀ᶠ y in 𝓝 (W.wt (side v w i (a b)) q),
        ContDiffAt ℝ ∞ (fun y => ε.symm (G b y)) y) ∧
      ∀ᶠ r in 𝓝[W.closedFace (side v w i (a b))] q,
        ε.symm (χ r) = ε.symm (G b (W.wt (side v w i (a b)) r)) := by
    intro b
    refine ⟨?_, eventually_nhdsWithin_of_forall fun r hr => by rw [hGe b r hr]⟩
    have : G b (W.wt (side v w i (a b)) q) ∈ ε.target := by
      rw [← hGe b q (hsub b hqt)]
      exact hq.1.2
    filter_upwards [(hG b).continuous.continuousAt.preimage_mem_nhds
      (ε.open_target.mem_nhds this)] with y hy
    exact (hΓcd _ hy).comp y (hG b).contDiffAt
  -- the differential of the inverse undoes the thickening
  set D := fderiv ℝ ε.symm (χ q)
  have hxθ : Θ (x q) = χ q := hΘx q hqt
  have hD : ∀ d, D (fderiv ℝ Θ (x q) d) = d := by
    intro d
    have h1 : HasFDerivAt (fun z => ε.symm (Θ z)) (D.comp (fderiv ℝ Θ (x q))) (x q) :=
      HasFDerivAt.comp (x q)
        (hxθ.symm ▸ ((hΓcd _ hq.1.2).differentiableAt (by simp)).hasFDerivAt :
          HasFDerivAt ε.symm D (Θ (x q)))
        (hΘ.differentiable (by simp) _).hasFDerivAt
    have h2 : HasFDerivAt (fun z => ε.symm (Θ z)) (ContinuousLinearMap.id ℝ _) (x q) :=
      (hasFDerivAt_id (x q)).congr_of_eventuallyEq
        (Filter.Eventually.mono (ε.open_source.mem_nhds hq.2) fun z hz => ε.left_inv hz)
    exact congrArg (fun L : ((ℝ × ℝ) × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ => L d) (h1.unique h2)
  have hchain : ∀ b d, fderiv ℝ (fun y => ε.symm (G b y)) (W.wt (side v w i (a b)) q) d =
      D (fderiv ℝ (G b) (W.wt (side v w i (a b)) q) d) := by
    intro b d
    rw [show (fun y => ε.symm (G b y)) = ε.symm ∘ G b from rfl, fderiv_comp _
      (by rw [← hGe b q (hsub b hqt)]; exact (hΓcd _ hq.1.2).differentiableAt (by simp))
      ((hG b).differentiable (by simp) _), ← hGe b q (hsub b hqt)]
    rfl
  have htrue : fderiv ℝ (fun y => ε.symm (G true y)) (W.wt T q) e = (0, 1) := by
    rw [hchain true e]
    have := hD (0, 1)
    rw [show x q = ((W.weight w q, W.weight i q), (0 : ℝ)) from rfl, hΘ', hwtx q hqt] at this
    simpa using this
  set κ := (fderiv ℝ (fun y => ε.symm (G false y)) (W.wt (side v w i (a false)) q)
    (inward v w i (a false))).2 with hκdef
  -- the second side is transverse
  have hκne : κ ≠ 0 := by
    intro h0
    set u := fderiv ℝ (fun y => ε.symm (G false y)) (W.wt (side v w i (a false)) q)
      (inward v w i (a false)) with hu
    let d₀ : ↥(side v w i (a false)) → ℝ :=
      u.1.1 • (Pi.single (jw false) 1 - Pi.single (jv false) 1) +
        u.1.2 • (Pi.single (ji false) 1 - Pi.single (jv false) 1)
    have hna := hT.notMem false
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hna
    have hd₀ : fderiv ℝ (fun y => ε.symm (G false y)) (W.wt (side v w i (a false)) q) d₀ = u := by
      let L : (↥(side v w i (a false)) → ℝ) →L[ℝ] (ℝ × ℝ) × ℝ :=
        ((ContinuousLinearMap.proj (jw false)).prod (ContinuousLinearMap.proj (ji false))).prod 0
      rw [fderiv_eq_of_eventuallyEq (hT.tetrahedron false) (Finset.subset_insert _ _) hqt
        ((hmodel false).1.self_of_nhds.differentiableAt (by simp)) L.differentiableAt ?_ ?_ ?_,
        L.fderiv]
      · refine Prod.ext (Prod.ext ?_ ?_) ?_
        · simp [L, d₀, jv, jw, ji, Pi.single_apply, Subtype.ext_iff, hT.ne_vw.symm, hT.ne_wi]
        · simp [L, d₀, jv, jw, ji, Pi.single_apply, Subtype.ext_iff, hT.ne_vi.symm, hT.ne_wi.symm]
        · simpa [L] using h0.symm
      · filter_upwards [hflat, (hmodel false).2.filter_mono (nhdsWithin_mono _ (hsub false))]
          with r h1 h2
        rw [← h2, h1]
        rfl
      · simp only [d₀, Pi.add_apply, Finset.sum_add_distrib, sum_single_sub, add_zero]
      · intro k hk
        obtain rfl : k = ja false := Subtype.ext ((Finset.mem_insert.1 k.2).resolve_right hk)
        simp [d₀, ja, jv, jw, ji, Subtype.ext_iff, hna.1, hna.2.1, hna.2.2]
    have hDinj : Function.Injective D := by
      have hsurj : Function.Surjective D := fun y => ⟨_, hD y⟩
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := D.toLinearMap) (by simp)).2 hsurj
    have hk := hinj false q hq.1.1 hqt (inward v w i (a false) - d₀) (by
        simp only [d₀, Pi.sub_apply, Pi.add_apply, Finset.sum_sub_distrib (f := inward v w i _),
          Finset.sum_add_distrib, sum_single_sub, TriangleFrame.sum_inward (hT.notMem false),
          add_zero, sub_zero]) (hDinj (by
        rw [map_zero, ← hchain, map_sub, hd₀, ← hu, sub_self]))
    have := congrFun hk (ja false)
    simp [d₀, ja, jv, jw, ji, inward, Subtype.ext_iff, hna.1, hna.2.1,
      hna.2.2] at this
  -- and lies on the other side, as the chart is open
  have hκneg : κ < 0 := by
    refine hκne.lt_or_gt.resolve_right fun hpos => ?_
    have hnonneg : ∀ᶠ r in 𝓝 q, 0 ≤ (ε.symm (χ r)).2 := by
      have hb : ∀ b, ∀ᶠ r in 𝓝[W.closedFace (side v w i (a b))] q,
          0 ≤ (ε.symm (χ r)).2 := by
        intro b
        have hd := (((hmodel b).1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.snd).fderiv
        have hp' := hT.eventually_pos hqc b (f := fun y => (ε.symm (G b y)).2)
          (hmodel b).1.self_of_nhds.snd
          (by
            filter_upwards [hflat, (hmodel b).2.filter_mono (nhdsWithin_mono _ (hsub b))]
              with r h1 h2
            rw [← h2, h1])
          (by
            rw [hd]
            cases b
            · exact hpos
            · show 0 < (fderiv ℝ (fun y => ε.symm (G true y)) (W.wt T q) e).2
              rw [htrue]
              norm_num)
        obtain ⟨N, hN, hNs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hflat
        filter_upwards [hp', (hmodel b).2, self_mem_nhdsWithin, nhdsWithin_le_nhds hN]
          with r h1 h2 h3 h4
        by_cases hw : 0 < W.weight (a b) r
        · rw [h2]
          exact (h1 hw).le
        · have hrt : r ∈ W.closedFace {v, w, i} := fun u hu =>
            (Finset.mem_insert.1 (h3 hu)).resolve_left fun h => hw (h ▸ W.mem_carrier.1 hu)
          rw [show ε.symm (χ r) = x r from hNs ⟨h4, hrt⟩]
      have hcov : W.closedFace (side v w i (a true)) ∪ W.closedFace (side v w i (a false)) ∈ 𝓝 q :=
        mem_of_superset (openStar_carrier_mem_nhds q) fun r hr => by
          obtain ⟨b, hb⟩ := hT.exists_side P (W.carrier_mem r) (hqc.symm.le.trans hr)
          cases b
          exacts [Or.inr hb, Or.inl hb]
      rw [← nhdsWithin_eq_nhds.2 hcov, nhdsWithin_union]
      exact ⟨hb true, hb false⟩
    have hmap : map (fun r => ε.symm (χ r)) (𝓝 q) = 𝓝 (x q) := by
      rw [show (fun r => ε.symm (χ r)) = ε.symm ∘ χ from rfl, ← Filter.map_map,
        χ.map_nhds_eq hq.1.1, ε.symm.map_nhds_eq hq.1.2, hxq]
    have hev : ∀ᶠ y in 𝓝 (x q), 0 ≤ y.2 := by
      rw [← hmap, eventually_map]
      exact hnonneg
    have hlim : Tendsto (fun τ : ℝ => ((W.weight w q, W.weight i q), τ)) (𝓝[<] 0) (𝓝 (x q)) :=
      ((continuous_const.prodMk continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨τ, hτ1, hτ2⟩ := ((hlim.eventually hev).and self_mem_nhdsWithin).exists
    exact absurd hτ2 (not_lt.2 hτ1)
  refine ⟨fun b => ⟨fun y => ε.symm (G b y), (hmodel b).1, (hmodel b).2, ?_⟩, hflat⟩
  cases b
  · simpa [hκdef] using hκneg
  · show 0 < (1 : ℝ) * (fderiv ℝ (fun y => ε.symm (G true y)) (W.wt T q) e).2
    rw [htrue]
    norm_num

end Weights

namespace VertexMaps

open Weights

omit [T2Space M] in
/-- The two tetrahedra on a triangle of vertices of sign zero lie on different sides. -/
theorem IsSided.exists_side_eq {P : VertexMaps W} {side : V → SignType} (hP : P.IsSided side)
    {v w i : V} {a : Bool → V} (hT : W.TriangleFrame v w i a)
    (h0 : ∀ u ∈ ({v, w, i} : Finset V), side u = 0) {τ : SignType} (hτ : τ ≠ 0) :
    ∃ b, side (a b) = τ := by
  classical
  set t : Finset V := {v, w, i}
  obtain ⟨p₀, hp₀⟩ := W.exists_point t hT.mem (fun _ => (3 : ℝ)⁻¹) (fun _ _ => by norm_num)
    (by rw [Finset.sum_const, hT.card]; norm_num)
  have hp₀s : p₀ ∈ W.openStar t := mem_openStar.2 fun u hu => by
    rw [hp₀ u, indicator_of_mem (Finset.mem_coe.2 hu)]
    norm_num
  have hvt : v ∈ t := by simp [t]
  have hstar : W.openStar t ⊆ W.openStar {v} := fun p hp => Finset.singleton_subset_iff.2 (hp hvt)
  have hplane : W.linearMapAt (P.pos v) v p₀ 0 = 0 := by
    refine sign_eq_zero_iff.1 ?_
    rw [hP.sign_linearMapAt (h0 v hvt) (hstar hp₀s), sign_eq_zero_iff, hP.height_eq_zero_iff]
    intro u hu
    refine h0 u (by_contra fun hut => ?_)
    have h := W.mem_carrier.1 hu
    rw [hp₀ u, indicator_of_notMem (fun h => hut (Finset.mem_coe.1 h))] at h
    exact lt_irrefl _ h
  set g := W.linearMapAt (P.pos v) v
  -- near the middle of the triangle the map meets both sides of the plane
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 ((τ : ℝ))
  have hlim : Tendsto (fun ε : ℝ => g p₀ + ε • e) (𝓝 0) (𝓝 (g p₀)) := by
    have h : Continuous fun ε : ℝ => g p₀ + ε • e := by fun_prop
    simpa using h.tendsto 0
  obtain ⟨ε, ⟨p, hp, hpe⟩, hε⟩ : ∃ ε : ℝ, g p₀ + ε • e ∈ g '' W.openStar t ∧ 0 < ε :=
    (((hlim.eventually ((P.isOpen_image v (isOpen_openStar t) hstar).mem_nhds
      ⟨p₀, hp₀s, rfl⟩)).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi (0 : ℝ)))).exists
  have hsign : SignType.sign (W.height side p) = τ := by
    rw [← hP.sign_linearMapAt (h0 v hvt) (hstar hp)]
    show SignType.sign (g p 0) = τ
    rw [hpe]
    simp only [e, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, hplane, zero_add, if_pos,
      smul_eq_mul]
    rw [sign_mul, sign_pos hε, one_mul]
    cases τ <;> simp
  obtain ⟨b, hb⟩ := hT.exists_side P (W.carrier_mem p) hp
  refine ⟨b, ?_⟩
  rw [height_eq side hb, Finset.sum_insert (hT.notMem b),
    Finset.sum_eq_zero (fun u hu => by simp [h0 u hu]), add_zero, sign_mul] at hsign
  rcases (W.weight_nonneg (a b) p).eq_or_lt with hz | hpos
  · rw [← hz, sign_zero, zero_mul] at hsign
    exact absurd hsign.symm hτ
  · rw [sign_pos hpos, one_mul] at hsign
    rw [← hsign]
    cases side (a b) <;> simp

/-- Across an open triangle there are coordinates which near given compact parts of the domains of
finitely many compatible charts are smooth functions of them; for a triangle of vertices of sign
zero their first has the sign of the height. -/
theorem exists_triangleChart (P : VertexMaps W) (sgn : V → SignType) {v w i : V}
    (hc : ({v, w, i} : Finset V).card = 3) (hf : ({v, w, i} : Finset V) ∈ W.faces)
    {J : Type*} (χ : J → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) {S : Set J}
    (hS : S.Finite) (C : J → Set M) (hC : ∀ j ∈ S, IsClosed (C j) ∧ C j ⊆ (χ j).source)
    (hreg : ∀ j ∈ S, ∀ p ∈ (χ j).source, W.IsRegularAt (χ j) p)
    (hform : ∀ j ∈ S, ∀ T ∈ W.faces, {v, w, i} ⊆ T →
      ∃ G : (T → ℝ) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ G ∧
        ∀ q ∈ W.closedFace T, χ j q = G (W.wt T q))
    (hcompat : ∀ j ∈ S, ∀ k ∈ S, ∀ p ∈ (χ j).source, p ∈ (χ k).source →
      ContDiffAt ℝ ∞ (χ k ∘ (χ j).symm) (χ j p)) :
    ∃ f : M → EuclideanSpace ℝ (Fin 3),
      (∀ q, W.carrier q = {v, w, i} → ∃ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
        q ∈ ψ.source ∧ ψ.source ⊆ W.openStar {v, w, i} ∧ ⇑ψ = f ∧
        (∀ r ∈ ψ.source, W.IsRegularAt ψ r) ∧
        (P.IsSided sgn → (∀ u ∈ ({v, w, i} : Finset V), sgn u = 0) →
          ∀ r ∈ ψ.source, SignType.sign (ψ r 0) = SignType.sign (W.height sgn r))) ∧
      ∀ j ∈ S, ∀ q ∈ C j, W.carrier q = {v, w, i} →
        ∃ T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
          ContDiffAt ℝ ∞ T (χ j q) ∧ ∀ᶠ r in 𝓝 q, f r = T (χ j r) := by
  classical
  obtain ⟨a, Ψ₀, hT, hΨ₀⟩ := P.exists_triangleFrame hc hf
  -- the normal forms, each blended in over a ball inside its domain
  let K : J → Set M := fun j => if j ∈ S then C j ∩ W.closedFace {v, w, i} else ∅
  have hsrc : ∀ k : Σ j, K j, k.1 ∈ S ∧ (k.2 : M) ∈ C k.1 ∧
      (k.2 : M) ∈ W.closedFace {v, w, i} := by
    rintro ⟨j, p, hp⟩
    simp only [K] at hp
    split_ifs at hp with hj
    · exact ⟨hj, hp.1, hp.2⟩
    · exact hp.elim
  choose U Γ hUo hpU hUsrc hΓ hsided using fun k : Σ j, K j =>
    exists_normalForm P hT (χ k.1)
      (fun b => hform _ (hsrc k).1 _ (hT.tetrahedron b) (Finset.subset_insert _ _))
      (hreg _ (hsrc k).1) ((hC _ (hsrc k).1).2 (hsrc k).2.1) (hsrc k).2.2
  have hball : ∀ k : Σ j, K j, ∃ r : ℝ, 0 < r ∧
      Metric.closedBall (χ k.1 k.2) r ⊆ χ k.1 '' U k := fun k =>
    Metric.nhds_basis_closedBall.mem_iff.1 (((χ k.1).isOpen_image_of_subset_source (hUo k)
      (hUsrc k)).mem_nhds (mem_image_of_mem _ (hpU k)))
  choose r hr hrU using hball
  let μ : ∀ k : Σ j, K j, ContDiffBump (χ k.1 k.2) := fun k =>
    ⟨r k / 2, r k, by linarith [hr k], by linarith [hr k]⟩
  let lam : (Σ j, K j) → M → ℝ := fun k p => if p ∈ (χ k.1).source then μ k (χ k.1 p) else 0
  let Z : (Σ j, K j) → Set M := fun k =>
    (χ k.1).symm '' Metric.closedBall (χ k.1 k.2) (r k)
  let Vn : (Σ j, K j) → Set M := fun k =>
    (χ k.1).source ∩ χ k.1 ⁻¹' Metric.ball (χ k.1 k.2) (r k / 2)
  have hball' : ∀ k, Metric.closedBall (χ k.1 k.2) (r k) ⊆ (χ k.1).target := fun k =>
    (hrU k).trans (image_subset_iff.2 fun p hp => (χ k.1).map_source (hUsrc k hp))
  have hZU : ∀ k, Z k ⊆ U k := fun k => by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hrU k hy
    rwa [(χ k.1).left_inv (hUsrc k hp)]
  have hZc : ∀ k, IsClosed (Z k) := fun k => ((isCompact_closedBall _ _).image_of_continuousOn
    ((χ k.1).continuousOn_symm.mono (hball' k))).isClosed
  have hlamZ : ∀ k p, p ∉ Z k → lam k p = 0 := by
    intro k p hp
    simp only [lam]
    split_ifs with h
    · refine (μ k).zero_of_le_dist (not_lt.1 fun hlt => hp
        ⟨χ k.1 p, Metric.mem_closedBall.2 (le_of_lt hlt), (χ k.1).left_inv h⟩)
    · rfl
  let blend : (Σ j, K j) → (M → (ℝ × ℝ) × ℝ) → M → (ℝ × ℝ) × ℝ := fun k Ψ p =>
    lam k p • Γ k (χ k.1 p) + (1 - lam k p) • Ψ p
  have hsrcnhds : ∀ k, ∀ q ∈ (χ k.1).source,
      ∀ᶠ p in 𝓝 q, lam k p = μ k (χ k.1 p) := fun k q hq => by
    filter_upwards [(χ k.1).open_source.mem_nhds hq] with p hp
    simp [lam, hp]
  -- a blend of sided coordinates is sided
  have hblend : ∀ k Ψ, (∀ q, W.carrier q = {v, w, i} → W.IsSidedAt v w i a Ψ q) →
      ∀ q, W.carrier q = {v, w, i} → W.IsSidedAt v w i a (blend k Ψ) q := by
    intro k Ψ hΨ q hq
    obtain ⟨hside, hflat⟩ := hΨ q hq
    by_cases hqZ : q ∈ Z k
    swap
    · have he : ∀ᶠ p in 𝓝 q, blend k Ψ p = Ψ p := by
        filter_upwards [(hZc k).isOpen_compl.mem_nhds hqZ] with p hp
        simp [blend, hlamZ k p hp]
      refine ⟨fun b => ?_, ?_⟩
      · obtain ⟨G, hG, hGe, hκ⟩ := hside b
        exact ⟨G, hG, ((he.filter_mono nhdsWithin_le_nhds).and hGe).mono fun p hp =>
          hp.1.trans hp.2, hκ⟩
      · exact ((he.filter_mono nhdsWithin_le_nhds).and hflat).mono fun p hp => hp.1.trans hp.2
    have hqU := hZU k hqZ
    have hqsrc := hUsrc k hqU
    obtain ⟨hside', hflat'⟩ := hsided k q hqU hq
    refine ⟨fun b => ?_, ?_⟩
    · obtain ⟨G, hG, hGe, hκ⟩ := hside b
      obtain ⟨G', hG', hGe', hκ'⟩ := hside' b
      obtain ⟨Gχ, hGχ, hGχe⟩ :=
        hform _ (hsrc k).1 _ (hT.tetrahedron b) (Finset.subset_insert _ _)
      let m : (↥(side v w i (a b)) → ℝ) → ℝ := fun y => μ k (Gχ y)
      have hm : ContDiff ℝ ∞ m := (μ k).contDiff.comp hGχ
      refine ⟨fun y => m y • G' y + (1 - m y) • G y, (hG.and hG').mono fun y hy =>
        (hm.contDiffAt.smul hy.2).add ((contDiffAt_const.sub hm.contDiffAt).smul hy.1), ?_, ?_⟩
      · filter_upwards [hGe, hGe', (hsrcnhds k q hqsrc).filter_mono nhdsWithin_le_nhds,
          self_mem_nhdsWithin] with p h1 h2 h3 h4
        simp only [blend, h3, h1, m, ← hGχe p h4, ← h2]
      · have hqT : q ∈ W.closedFace (side v w i (a b)) :=
          mem_closedFace.2 (hq.le.trans (Finset.subset_insert _ _))
        have hqt : q ∈ W.closedFace {v, w, i} := mem_closedFace.2 hq.le
        have h0 : (G (W.wt (side v w i (a b)) q)).2 = 0 := by
          rw [← hGe.self_of_nhdsWithin hqT, hflat.self_of_nhdsWithin hqt]
        have h0' : (G' (W.wt (side v w i (a b)) q)).2 = 0 := by
          rw [← hGe'.self_of_nhdsWithin hqT, hflat'.self_of_nhdsWithin hqt]
        have hd := ((((hm.differentiable (by simp) (W.wt (side v w i (a b)) q)).hasFDerivAt).smul
          (hG'.self_of_nhds.differentiableAt (by simp)).hasFDerivAt).add
          (((hm.differentiable (by simp) (W.wt (side v w i (a b)) q)).hasFDerivAt.const_sub 1).smul
            (hG.self_of_nhds.differentiableAt (by simp)).hasFDerivAt)).fderiv
        rw [show (fun y => m y • G' y + (1 - m y) • G y) =
          (m • G') + (fun y => 1 - m y) • G from rfl, hd]
        simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          Prod.snd_add, Prod.smul_snd, smul_eq_mul, h0, h0', mul_zero, add_zero]
        rw [mul_add, mul_left_comm, mul_left_comm _ (1 - m _)]
        have h01 : 0 ≤ m (W.wt (side v w i (a b)) q) ∧ m (W.wt (side v w i (a b)) q) ≤ 1 :=
          ⟨(μ k).nonneg, (μ k).le_one⟩
        rcases h01.1.eq_or_lt with hz | hz
        · simp [← hz, hκ]
        · exact add_pos_of_pos_of_nonneg (mul_pos hz hκ')
            (mul_nonneg (by linarith) hκ.le)
    · filter_upwards [hflat, hflat'] with p h1 h2
      simp only [blend, h1, h2, ← add_smul, add_sub_cancel, one_smul]
  -- coordinates smooth in each chart whose ball has been blended in
  have hind : ∀ s : Finset (Σ j, K j), ∃ Ψ : M → (ℝ × ℝ) × ℝ,
      (∀ q, W.carrier q = {v, w, i} → W.IsSidedAt v w i a Ψ q) ∧
      ∀ k ∈ s, ∀ q ∈ Vn k, ∃ T : EuclideanSpace ℝ (Fin 3) → (ℝ × ℝ) × ℝ,
        ContDiffAt ℝ ∞ T (χ k.1 q) ∧ ∀ᶠ p in 𝓝 q, Ψ p = T (χ k.1 p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Ψ₀, hΨ₀, by simp⟩
    | @insert k s _ ih =>
      obtain ⟨Ψ, hΨ, hsm⟩ := ih
      refine ⟨blend k Ψ, hblend k Ψ hΨ, fun l hl q hq => ?_⟩
      rcases Finset.mem_insert.1 hl with rfl | hl
      · have hqU : q ∈ U l := hZU l
          ⟨χ l.1 q, Metric.ball_subset_closedBall
            (Metric.ball_subset_ball (by linarith [hr l]) hq.2), (χ l.1).left_inv hq.1⟩
        refine ⟨Γ l, hΓ l q hqU, ?_⟩
        filter_upwards [hsrcnhds l q hq.1,
          ((χ l.1).continuousAt hq.1).preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hq.2)]
          with p h1 h2
        have : lam l p = 1 := by
          rw [h1]
          exact (μ l).one_of_mem_closedBall (Metric.ball_subset_closedBall h2)
        simp [blend, this]
      · obtain ⟨T, hTd, hTe⟩ := hsm l hl q hq
        by_cases hqZ : q ∈ Z k
        swap
        · refine ⟨T, hTd, ?_⟩
          filter_upwards [hTe, (hZc k).isOpen_compl.mem_nhds hqZ] with p h1 h2
          simp [blend, hlamZ k p h2, h1]
        have hqU := hZU k hqZ
        have hqk := hUsrc k hqU
        let τ := χ k.1 ∘ (χ l.1).symm
        have hτ : ContDiffAt ℝ ∞ τ (χ l.1 q) :=
          hcompat _ (hsrc l).1 _ (hsrc k).1 q hq.1 hqk
        have hτq : τ (χ l.1 q) = χ k.1 q := by simp [τ, (χ l.1).left_inv hq.1]
        refine ⟨fun y => μ k (τ y) • Γ k (τ y) + (1 - μ k (τ y)) • T y,
          (((μ k).contDiff.contDiffAt.comp _ hτ).smul ((hτq.symm ▸ hΓ k q hqU).comp _ hτ)).add
            ((contDiffAt_const.sub ((μ k).contDiff.contDiffAt.comp _ hτ)).smul hTd), ?_⟩
        filter_upwards [hTe, hsrcnhds k q hqk, (χ l.1).open_source.mem_nhds hq.1]
          with p h1 h2 h3
        simp only [blend, h2, h1, τ, Function.comp_apply, (χ l.1).left_inv h3]
  -- finitely many balls cover the given compact parts
  have hcover : ∀ j, ∃ s : Finset (K j), K j ⊆ ⋃ p ∈ s, Vn ⟨j, p⟩ := by
    intro j
    by_cases hj : j ∈ S
    · have hKc : IsCompact (K j) := by
        simp only [K, if_pos hj]
        exact (W.isCompact_face _ hf).inter_left (hC j hj).1
      refine hKc.elim_finite_subcover (fun p : K j => Vn ⟨j, p⟩)
        (fun p => (χ j).isOpen_inter_preimage Metric.isOpen_ball) fun p hp =>
        mem_iUnion.2 ⟨⟨p, hp⟩, (hC j hj).2 (hsrc ⟨j, p, hp⟩).2.1,
          Metric.mem_ball_self (by linarith [hr ⟨j, p, hp⟩])⟩
    · exact ⟨∅, by simp [K, hj]⟩
  choose s hs using hcover
  obtain ⟨Ψ, hΨ, hsm⟩ := hind (hS.toFinset.sigma s)
  -- the first coordinate grows into the positive side, if there is one
  obtain ⟨σ, hσ, hσ0⟩ : ∃ σ : ℝ, (σ = if sgn (a true) = -1 then -1 else 1) ∧ σ ≠ 0 :=
    ⟨_, rfl, by split_ifs <;> norm_num⟩
  let F : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun z => WithLp.toLp 2 ![σ * z.2, z.1.1, z.1.2]
      map_add' := fun z z' => by ext j; fin_cases j <;> simp [mul_add]
      map_smul' := fun r z => by ext j; fin_cases j <;> simp [mul_left_comm] }
  have hF : Function.Injective F := (injective_iff_map_eq_zero F).2 fun z hz => by
    have h : ∀ j, (F z) j = 0 := fun j => by rw [hz]; rfl
    exact Prod.ext (Prod.ext (by simpa [F] using h 1) (by simpa [F] using h 2))
      (by simpa [F, hσ0] using h 0)
  let e₃ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (ℝ × ℝ) × ℝ :=
    (LinearEquiv.ofInjectiveOfFinrankEq F hF (by simp)).toContinuousLinearEquiv.symm
  have he₃ : ∀ z, e₃.symm z 0 = σ * z.2 := fun z => rfl
  refine ⟨fun p => e₃.symm (Ψ p), fun q hq => ?_, fun j hj q hqC hq => ?_⟩
  · obtain ⟨N, hN, hqN, hNs, hinj, hcont, hdet, hregN⟩ := (hΨ q hq).exists_nhds hT hq P e₃
    have : Nonempty M := ⟨q⟩
    obtain ⟨ψ, hψs, hψf⟩ := Canon.PLSmoothing.exists_openPartialHomeomorph_of_injOn
      (fun x => (Canon.manifoldInterior_eq_univ_of_chartedSpace (n := 3) (M := M)).symm ▸
        mem_univ x)
      (fun y => (Canon.manifoldInterior_eq_univ_of_chartedSpace (n := 3)
        (M := EuclideanSpace ℝ (Fin 3))).symm ▸ mem_univ y)
      hN (f := fun p => e₃.symm (Ψ p)) (e₃.symm.continuous.comp_continuousOn hcont)
      fun x hx y hy h => hinj hx hy (e₃.symm.injective h)
    refine ⟨ψ, hψs ▸ hqN, hψs ▸ hNs, hψf, fun r hr => hψf ▸ hregN r (hψs ▸ hr),
      fun hP h0 r hr => ?_⟩
    rw [hψs] at hr
    obtain ⟨b, hb⟩ := hT.exists_side P (W.carrier_mem r) (hNs hr)
    obtain ⟨hle, hiff⟩ := hdet b r hr hb
    have hside : sgn (a true) = -1 ∧ sgn (a false) = 1 ∨ sgn (a true) = 1 ∧ sgn (a false) = -1 := by
      obtain ⟨b₁, h₁⟩ := hP.exists_side_eq hT h0 (τ := 1) (by decide)
      obtain ⟨b₂, h₂⟩ := hP.exists_side_eq hT h0 (τ := -1) (by decide)
      cases b₁ <;> cases b₂
      exacts [absurd (h₁.symm.trans h₂) (by decide), Or.inl ⟨h₂, h₁⟩, Or.inr ⟨h₁, h₂⟩,
        absurd (h₁.symm.trans h₂) (by decide)]
    rw [hψf, he₃, height_eq sgn hb, Finset.sum_insert (hT.notMem b),
      Finset.sum_eq_zero (fun u hu => by simp [h0 u hu]), add_zero]
    by_cases hrt : r ∈ W.closedFace {v, w, i}
    · rw [hiff.1 hrt, weight_eq_zero fun h => hT.notMem b (hrt h)]
      simp
    have hpos : 0 < W.weight (a b) r := (W.weight_nonneg _ r).lt_of_ne' fun hz => hrt fun u hu =>
      (Finset.mem_insert.1 (hb hu)).resolve_left fun h => by
        subst h
        exact (W.mem_carrier.1 hu).ne' hz
    have hlt : 0 < cond b (1 : ℝ) (-1) * (Ψ r).2 := hle.lt_of_ne' fun hz => hrt (hiff.2
      ((mul_eq_zero.1 hz).resolve_left (by cases b <;> simp)))
    rw [sign_mul, sign_mul, sign_pos hpos, one_mul, hσ]
    rcases hside with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> cases b <;> simp only [cond_true, cond_false,
      one_mul, neg_mul, neg_pos] at hlt
    all_goals simp [h₁, h₂, hlt]
  · have hqK : q ∈ K j := by
      simp only [K, if_pos hj]
      exact ⟨hqC, mem_closedFace.2 hq.le⟩
    obtain ⟨p, hp, hqV⟩ := mem_iUnion₂.1 (hs j hqK)
    obtain ⟨T, hTd, hTe⟩ :=
      hsm ⟨j, p⟩ (Finset.mem_sigma.2 ⟨hS.mem_toFinset.2 hj, hp⟩) q hqV
    exact ⟨fun y => e₃.symm (T y), e₃.symm.contDiff.contDiffAt.comp _ hTd,
      hTe.mono fun r hr => by simp only [hr]⟩

end VertexMaps

end Manifold3

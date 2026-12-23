import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Regular

/-!
# The two sides of a triangle

A triangle lies in two tetrahedra, on opposite sides in the vertex map of one of its vertices.
Coordinates of a neighbourhood that restrict to two barycentric weights on the triangle and whose
last coordinate grows into one side and decreases into the other are regular and injective near
each point of the open triangle.

## Main definitions

* `Manifold3.Weights.TriangleFrame`: a triangle with its vertices and the two opposite ones.
* `Manifold3.Weights.IsSidedAt`: coordinates sided across a triangle at one of its points.

## Main results

* `Manifold3.VertexMaps.exists_triangleFrame`
* `Manifold3.Weights.IsSidedAt.exists_nhds`
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Manifold3.Weights

variable {M : Type*} [TopologicalSpace M] {V : Type*} [DecidableEq V] (W : Weights M V)

/-- A triangle, its three vertices, and the fourth vertices of its two tetrahedra. -/
structure TriangleFrame (v w i : V) (a : Bool → V) : Prop where
  /-- The vertices are distinct. -/
  card : ({v, w, i} : Finset V).card = 3
  /-- They make a triangle. -/
  mem : ({v, w, i} : Finset V) ∈ W.faces
  /-- The opposite vertices are not on the triangle. -/
  notMem : ∀ b, a b ∉ ({v, w, i} : Finset V)
  /-- Each makes a tetrahedron with it. -/
  tetrahedron : ∀ b, insert (a b) {v, w, i} ∈ W.faces
  /-- The two are different. -/
  ne : a true ≠ a false
  /-- There is no further tetrahedron on the triangle. -/
  exhaust : ∀ c, c ∉ ({v, w, i} : Finset V) → insert c {v, w, i} ∈ W.faces → ∃ b, a b = c

/-- The tetrahedron on a triangle with the further vertex `c`. -/
abbrev side (v w i c : V) : Finset V := insert c {v, w, i}

/-- The direction from the base vertex of a triangle into the tetrahedron on the vertex `c`. -/
def inward (v w i c : V) : ↥(side v w i c) → ℝ :=
  Pi.single ⟨c, Finset.mem_insert_self c _⟩ 1 - Pi.single ⟨v, by simp⟩ 1

/-- Coordinates of space near a point of an open triangle: barycentric on the triangle, smooth on
each of the two sides, the last coordinate growing into the first and decreasing into the
second. -/
def IsSidedAt (v w i : V) (a : Bool → V) (Ψ : M → (ℝ × ℝ) × ℝ) (q : M) : Prop :=
  (∀ b, ∃ G : (↥(side v w i (a b)) → ℝ) → (ℝ × ℝ) × ℝ,
    (∀ᶠ x in 𝓝 (W.wt (side v w i (a b)) q), ContDiffAt ℝ ∞ G x) ∧
    (∀ᶠ r in 𝓝[W.closedFace (side v w i (a b))] q,
      Ψ r = G (W.wt (side v w i (a b)) r)) ∧
    0 < cond b (1 : ℝ) (-1) *
      (fderiv ℝ G (W.wt (side v w i (a b)) q) (inward v w i (a b))).2) ∧
  ∀ᶠ r in 𝓝[W.closedFace {v, w, i}] q, Ψ r = ((W.weight w r, W.weight i r), 0)

variable {W} {v w i : V} {a : Bool → V} {Ψ : M → (ℝ × ℝ) × ℝ} {q : M}

omit [DecidableEq V] in
theorem closedFace_mono {s t : Finset V} (h : s ⊆ t) : W.closedFace s ⊆ W.closedFace t :=
  fun _ hp => Finset.Subset.trans hp h

omit [DecidableEq V] in
/-- A property near a point of a closed simplex holds where the weights are near its weights. -/
theorem eventually_comap_wt {s t : Finset V} (ht : t ∈ W.faces) (hs : s ⊆ t)
    (hq : W.carrier q ⊆ s) {p : M → Prop} (hp : ∀ᶠ r in 𝓝[W.closedFace s] q, p r) :
    ∀ᶠ r in comap (W.wt t) (𝓝 (W.wt t q)) ⊓ 𝓟 (W.closedFace s), p r := by
  have hl : ∀ᶠ r in comap (W.wt t) (𝓝 (W.wt t q)) ⊓ 𝓟 (W.closedFace s), r ∈ W.closedFace s :=
    eventually_inf_principal.2 (Eventually.of_forall fun r hr => hr)
  have h := tendsto_of_wt ht (hq.trans hs) (c := id) (hl.mono fun r hr => hr.trans hs)
    (tendsto_comap.mono_left inf_le_left)
  exact (tendsto_nhdsWithin_iff.2 ⟨h.mono_right nhdsWithin_le_nhds, hl⟩).eventually hp

namespace TriangleFrame

variable (hT : W.TriangleFrame v w i a)
include hT

theorem ne_vw : v ≠ w := fun h => by
  subst h
  have := hT.card
  simp at this
  exact absurd this (by have := Finset.card_le_two (a := v) (b := i); omega)

theorem ne_vi : v ≠ i := fun h => by
  subst h
  have := hT.card
  rw [show ({v, w, v} : Finset V) = {v, w} by ext; simp; tauto] at this
  have := Finset.card_le_two (a := v) (b := w)
  omega

theorem ne_wi : w ≠ i := fun h => by
  subst h
  have := hT.card
  rw [show ({v, w, w} : Finset V) = {v, w} by ext; simp] at this
  have := Finset.card_le_two (a := v) (b := w)
  omega

theorem card_tetrahedron (b : Bool) : (side v w i (a b)).card = 4 := by
  rw [Finset.card_insert_of_notMem (hT.notMem b), hT.card]

/-- A simplex on the triangle is in one of its two tetrahedra. -/
theorem exists_side [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (P : VertexMaps W) {s : Finset V}
    (hs : s ∈ W.faces) (hts : {v, w, i} ⊆ s) : ∃ b, s ⊆ insert (a b) {v, w, i} := by
  by_cases h : s ⊆ {v, w, i}
  · exact ⟨true, h.trans (Finset.subset_insert _ _)⟩
  obtain ⟨c, hc, hct⟩ := Finset.not_subset.1 h
  have hsub : insert c {v, w, i} ⊆ s := Finset.insert_subset hc hts
  obtain ⟨b, rfl⟩ := hT.exhaust c hct (W.mono s hs _ hsub (Finset.insert_nonempty _ _))
  refine ⟨b, (Finset.eq_of_subset_of_card_le hsub ?_).ge⟩
  rw [hT.card_tetrahedron]
  exact P.card_le_four hs

omit hT in
theorem sum_inward {c : V} (hc : c ∉ ({v, w, i} : Finset V)) :
    ∑ u, inward v w i c u = 0 := by
  have : c ≠ v := fun h => hc (by simp [h])
  simp [inward, Finset.sum_sub_distrib]

/-- Where the last coordinate vanishes on the triangle and grows with positive speed into a side,
it is positive just inside that side. -/
theorem eventually_pos (hq : W.carrier q = {v, w, i}) (b : Bool)
    {f : (↥(side v w i (a b)) → ℝ) → ℝ}
    (hf : ContDiffAt ℝ ∞ f (W.wt (side v w i (a b)) q))
    (h0 : ∀ᶠ r in 𝓝[W.closedFace {v, w, i}] q, f (W.wt (side v w i (a b)) r) = 0)
    (hpos : 0 < fderiv ℝ f (W.wt (side v w i (a b)) q) (inward v w i (a b))) :
    ∀ᶠ r in 𝓝[W.closedFace (side v w i (a b))] q,
      0 < W.weight (a b) r → 0 < f (W.wt (side v w i (a b)) r) := by
  classical
  set e := inward v w i (a b)
  have hTf := hT.tetrahedron b
  have hav : a b ≠ v := fun h => hT.notMem b (by simp [h])
  -- the point below a point of the side
  have hfoot : ∀ r ∈ W.closedFace (side v w i (a b)), ∃ r₀ ∈ W.closedFace {v, w, i},
      W.wt (side v w i (a b)) r₀ = W.wt (side v w i (a b)) r - W.weight (a b) r • e := by
    intro r hr
    let wv : V → ℝ := fun u => if u = v then W.weight v r + W.weight (a b) r else W.weight u r
    obtain ⟨r₀, hr₀⟩ := W.exists_point _ hT.mem wv
      (fun u _ => by
        simp only [wv]
        split_ifs
        exacts [add_nonneg (W.weight_nonneg _ _) (W.weight_nonneg _ _), W.weight_nonneg _ _])
      (by
        have h := sum_eq_one hr
        rw [Finset.sum_insert (hT.notMem b), Finset.sum_insert (by simp [hT.ne_vw, hT.ne_vi])] at h
        rw [Finset.sum_insert (by simp [hT.ne_vw, hT.ne_vi])]
        simp only [wv, if_pos]
        rw [Finset.sum_congr rfl fun u hu => if_neg fun h' => by
          subst h'
          simp [hT.ne_vw, hT.ne_vi] at hu]
        linarith)
    refine ⟨r₀, fun u hu => ?_, funext fun ⟨u, hu⟩ => ?_⟩
    · by_contra hut
      have h := W.mem_carrier.1 hu
      rw [hr₀ u, indicator_of_notMem (fun h => hut (Finset.mem_coe.1 h))] at h
      exact lt_irrefl _ h
    · show W.weight u r₀ = W.weight u r - W.weight (a b) r * e ⟨u, hu⟩
      rcases Finset.mem_insert.1 hu with rfl | hu'
      · rw [hr₀, indicator_of_notMem (by simpa using hT.notMem b)]
        simp [e, inward, hav]
      · have hua : u ≠ a b := fun h => hT.notMem b (h ▸ hu')
        rw [hr₀, indicator_of_mem (Finset.mem_coe.2 hu')]
        by_cases huv : u = v
        · subst huv
          simp [wv, e, inward, hua]
        · simp [wv, e, inward, hua, huv]
  have hqT : q ∈ W.closedFace (side v w i (a b)) :=
      mem_closedFace.2 (hq.le.trans (Finset.subset_insert _ _))
  have hqa : W.weight (a b) q = 0 := weight_eq_zero (hq.symm ▸ hT.notMem b)
  have : Nonempty M := ⟨q⟩
  choose! foot hfs hfw using hfoot
  set l := 𝓝[W.closedFace (side v w i (a b))] q
  have hin : ∀ᶠ r in l, r ∈ W.closedFace (side v w i (a b)) := self_mem_nhdsWithin
  have hwt : Tendsto (W.wt (side v w i (a b))) l (𝓝 (W.wt (side v w i (a b)) q)) :=
    ((continuous_wt (side v w i (a b))).tendsto q).mono_left nhdsWithin_le_nhds
  have hwt₀ : Tendsto (fun r => W.wt (side v w i (a b)) (foot r)) l (𝓝 (W.wt (side v w i (a b))
      q)) := by
    have h := hwt.sub ((((W.continuous_weight (a b)).tendsto q).mono_left
      (nhdsWithin_le_nhds (s := W.closedFace (side v w i (a b))))).smul_const e)
    rw [hqa, zero_smul, sub_zero] at h
    exact h.congr' (hin.mono fun r hr => (hfw r hr).symm)
  have hzero : ∀ᶠ r in l, f (W.wt (side v w i (a b)) (foot r)) = 0 := by
    have htend : Tendsto foot l (comap (W.wt (side v w i (a b))) (𝓝 (W.wt (side v w i (a b)) q)) ⊓
        𝓟 (W.closedFace {v, w, i})) :=
      tendsto_inf.2 ⟨tendsto_comap_iff.2 hwt₀, tendsto_principal.2 (hin.mono hfs)⟩
    exact htend.eventually (eventually_comap_wt hTf (Finset.subset_insert _ _) hq.le h0)
  set κ := fderiv ℝ f (W.wt (side v w i (a b)) q) e
  have hη : 0 < κ / (‖e‖ + 1) := div_pos hpos (by positivity)
  have hstrict := (hf.hasStrictFDerivAt (by simp)).isLittleO.def hη
  filter_upwards [(hwt.prodMk_nhds hwt₀).eventually hstrict, hzero, hin] with r hr h0r hrT hra
  rw [hfw r hrT, sub_sub_cancel, map_smul, smul_eq_mul, Real.norm_eq_abs, norm_smul,
    Real.norm_eq_abs, abs_of_pos hra] at hr
  rw [← hfw r hrT, h0r, sub_zero] at hr
  have hlt : κ / (‖e‖ + 1) * (W.weight (a b) r * ‖e‖) < W.weight (a b) r * κ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hra hpos]
  linarith [(abs_le.1 hr).1]

end TriangleFrame

namespace IsSidedAt

variable (hT : W.TriangleFrame v w i a) (hΨ : W.IsSidedAt v w i a Ψ q)
  (hq : W.carrier q = {v, w, i})
include hT hΨ hq

omit hT in
/-- Just inside a side the last coordinate has the sign of that side. -/
theorem eventually_sign (hT : W.TriangleFrame v w i a) (b : Bool) :
    ∀ᶠ r in 𝓝[W.closedFace (side v w i (a b))] q,
      0 < W.weight (a b) r → 0 < cond b (1 : ℝ) (-1) * (Ψ r).2 := by
  obtain ⟨G, hG, hGe, hκ⟩ := hΨ.1 b
  have hd := ((hG.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.snd.const_mul
    (cond b (1 : ℝ) (-1))).fderiv
  have hface : ∀ᶠ r in 𝓝[W.closedFace {v, w, i}] q,
      cond b (1 : ℝ) (-1) * (G (W.wt (side v w i (a b)) r)).2 = 0 := by
    filter_upwards [hGe.filter_mono (nhdsWithin_mono _
      (closedFace_mono (Finset.subset_insert _ _))), hΨ.2] with r h1 h2
    rw [← h1, h2, mul_zero]
  have hpos := hT.eventually_pos hq b (f := fun x => cond b (1 : ℝ) (-1) * (G x).2)
    (contDiffAt_const.mul hG.self_of_nhds.snd) hface (by
      rw [hd]
      simpa using hκ)
  filter_upwards [hpos, hGe] with r h1 h2 hr
  rw [h2]
  exact h1 hr

/-- Sided coordinates have injective differential on each side. -/
theorem injective_fderiv (b : Bool) {G : (↥(side v w i (a b)) → ℝ) → (ℝ × ℝ) × ℝ}
    (hG : DifferentiableAt ℝ G (W.wt (side v w i (a b)) q))
    (hGe : ∀ᶠ r in 𝓝[W.closedFace (side v w i (a b))] q,
      Ψ r = G (W.wt (side v w i (a b)) r))
    (hκ : 0 < cond b (1 : ℝ) (-1) *
      (fderiv ℝ G (W.wt (side v w i (a b)) q) (inward v w i (a b))).2)
    {d : ↥(side v w i (a b)) → ℝ} (hd : ∑ u, d u = 0)
    (h0 : fderiv ℝ G (W.wt (side v w i (a b)) q) d = 0) : d = 0 := by
  classical
  let jw : (side v w i (a b)) := ⟨w, by simp [side]⟩
  let ji : (side v w i (a b)) := ⟨i, by simp [side]⟩
  let ja : (side v w i (a b)) := ⟨a b, Finset.mem_insert_self _ _⟩
  let jv : (side v w i (a b)) := ⟨v, by simp [side]⟩
  have hav : a b ≠ v := fun h => hT.notMem b (by simp [h])
  have haw : a b ≠ w := fun h => hT.notMem b (by simp [h])
  have hai : a b ≠ i := fun h => hT.notMem b (by simp [h])
  set d' := d - d ja • inward v w i (a b)
  let L : ((side v w i (a b)) → ℝ) →L[ℝ] (ℝ × ℝ) × ℝ :=
    ((ContinuousLinearMap.proj jw).prod (ContinuousLinearMap.proj ji)).prod 0
  have hd' : fderiv ℝ G (W.wt (side v w i (a b)) q) d' = L d' := by
    rw [fderiv_eq_of_eventuallyEq (hT.tetrahedron b) (Finset.subset_insert _ _) hq.le hG
      L.differentiableAt ?_ ?_ ?_, L.fderiv]
    · filter_upwards [hGe.filter_mono (nhdsWithin_mono _
        (closedFace_mono (Finset.subset_insert _ _))), hΨ.2] with r h1 h2
      rw [← h1, h2]
      rfl
    · simp only [d', Pi.sub_apply, Pi.smul_apply, Finset.sum_sub_distrib, ← Finset.smul_sum, hd,
        TriangleFrame.sum_inward (hT.notMem b), smul_zero, sub_zero]
    · intro u hu
      obtain rfl : u = ja := Subtype.ext ((Finset.mem_insert.1 u.2).resolve_right hu)
      simp [d', ja, inward, hav]
  have hsplit : d = d' + d ja • inward v w i (a b) := by simp [d']
  have h0' := h0
  rw [hsplit, map_add, map_smul, hd'] at h0'
  have h2 := congrArg Prod.snd h0'
  simp [L] at h2
  have hκ0 : (fderiv ℝ G (W.wt (side v w i (a b)) q) (inward v w i (a b))).2 ≠ 0 :=
      fun h => by simp [h] at hκ
  have hda : d ja = 0 := h2.resolve_right hκ0
  have h1 := congrArg Prod.fst h0'
  simp [L, hda, d', ja, jw, ji, inward] at h1
  have hT' : (Finset.univ : Finset (side v w i (a b))) = {ja, jv, jw, ji} := by
    ext ⟨u, hu⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, true_iff,
      ja, jv, jw, ji]
    simpa [side] using hu
  rw [hT', Finset.sum_insert (by simp [Subtype.ext_iff, ja, jv, jw, ji, hav, haw, hai]),
    Finset.sum_insert (by simp [Subtype.ext_iff, jv, jw, ji, hT.ne_vw, hT.ne_vi]),
    Finset.sum_pair (by simp [Subtype.ext_iff, jw, ji, hT.ne_wi])] at hd
  funext ⟨u, hu⟩
  have hu' : u = a b ∨ u = v ∨ u = w ∨ u = i := by simpa [side] using hu
  rcases hu' with rfl | rfl | rfl | rfl
  · exact hda
  · show d jv = 0
    simp only [jw, ji] at hd
    rw [hda, h1.1, h1.2] at hd
    simpa using hd
  · exact h1.1
  · exact h1.2

/-- Sided coordinates are injective and regular near the point, and their last coordinate has
there the sign of the side. -/
theorem exists_nhds [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (P : VertexMaps W)
    (e₃ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (ℝ × ℝ) × ℝ) :
    ∃ U, IsOpen U ∧ q ∈ U ∧ U ⊆ W.openStar {v, w, i} ∧ InjOn Ψ U ∧ ContinuousOn Ψ U ∧
      (∀ b, ∀ r ∈ U, r ∈ W.closedFace (side v w i (a b)) →
        0 ≤ cond b (1 : ℝ) (-1) * (Ψ r).2 ∧ (r ∈ W.closedFace {v, w, i} ↔ (Ψ r).2 = 0)) ∧
      ∀ r ∈ U, W.IsRegularAt (fun x => e₃.symm (Ψ x)) r := by
  classical
  have hreg : ∀ b, ∃ O, IsOpen O ∧ q ∈ O ∧ InjOn Ψ (O ∩ W.closedFace (side v w i (a b))) ∧
      ContinuousOn Ψ (O ∩ W.closedFace (side v w i (a b))) ∧
      ∀ r ∈ O ∩ W.closedFace (side v w i (a b)),
        (0 < W.weight (a b) r → 0 < cond b (1 : ℝ) (-1) * (Ψ r).2) ∧
        (r ∈ W.closedFace ({v, w, i} : Finset V) → (Ψ r).2 = 0) ∧
        ∃ G : (↥(side v w i (a b)) → ℝ) → EuclideanSpace ℝ (Fin 3),
          (∀ᶠ x in 𝓝 (W.wt (side v w i (a b)) r), ContDiffAt ℝ ∞ G x) ∧
          (∀ d : ↥(side v w i (a b)) → ℝ, ∑ u, d u = 0 →
            fderiv ℝ G (W.wt (side v w i (a b)) r) d = 0 → d = 0) ∧
          ∀ᶠ x in 𝓝[W.closedFace (side v w i (a b))] r,
            e₃.symm (Ψ x) = G (W.wt (side v w i (a b)) x) := by
    intro b
    obtain ⟨G, hG, hGe, hκ⟩ := hΨ.1 b
    have hqT : q ∈ W.closedFace (side v w i (a b)) :=
        mem_closedFace.2 (hq.le.trans (Finset.subset_insert _ _))
    set x₀ := W.wt (side v w i (a b)) q
    have hinj₀ := fun d hd h => hΨ.injective_fderiv hT hq b
      (hG.self_of_nhds.differentiableAt (by simp)) hGe hκ (d := d) hd h
    let σ : ((side v w i (a b)) → ℝ) →L[ℝ] ℝ := ∑ u, ContinuousLinearMap.proj u
    -- differentials near by stay injective on the directions of the tetrahedron
    have hinj : ∀ᶠ x in 𝓝 x₀, ∀ d : (side v w i (a b)) → ℝ, ∑ u, d u = 0 → fderiv ℝ G x d = 0 →
        d = 0 := by
      have hσ : ∀ d, σ d = ∑ u, d u := fun d => by simp only [σ, sum_apply,
        ContinuousLinearMap.proj_apply]
      let F : ((side v w i (a b)) → ℝ) → (((side v w i (a b)) → ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ) × ℝ) :=
          fun x => (fderiv ℝ G x).prod σ
      have hF0 : Function.Injective (F x₀) := by
        refine (injective_iff_map_eq_zero (F x₀)).2 fun d hd => ?_
        obtain ⟨h1, h2⟩ := Prod.mk.inj hd
        exact hinj₀ d ((hσ d).symm.trans h2) h1
      have hdim : Module.finrank ℝ ((side v w i (a b)) →
          ℝ) = Module.finrank ℝ (((ℝ × ℝ) × ℝ) × ℝ) := by
        simp [side, hT.card_tetrahedron b]
      let F' : ((side v w i (a b)) → ℝ) ≃L[ℝ] ((ℝ × ℝ) × ℝ) × ℝ :=
        (LinearEquiv.ofInjectiveOfFinrankEq (F x₀).toLinearMap hF0 hdim).toContinuousLinearEquiv
      obtain ⟨u, hu, hGu⟩ := hG.self_of_nhds.contDiffOn (m := 1) (by simp) (by simp)
      obtain ⟨O, hOu, hO, hxO⟩ := mem_nhds_iff.1 hu
      have hc : ContinuousAt (fun x => fderiv ℝ G x) x₀ :=
        ((hGu.mono hOu).continuousOn_fderiv_of_isOpen hO le_rfl).continuousAt (hO.mem_nhds hxO)
      have hcF : ContinuousAt F x₀ :=
        ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt).comp (hc.prodMk continuousAt_const)
      have hmem : range ((↑) : (((side v w i (a b)) → ℝ) ≃L[ℝ] ((ℝ × ℝ) × ℝ) × ℝ) →
          (((side v w i (a b)) → ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ) × ℝ)) ∈ 𝓝 (F x₀) := by
        have := F'.nhds
        rwa [show (F' : ((side v w i (a b)) → ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ) × ℝ) = F x₀ from
          ContinuousLinearMap.ext fun _ => rfl] at this
      filter_upwards [hcF.eventually_mem hmem] with x ⟨f, hf⟩ d hd h
      have : F x d = 0 := Prod.ext h ((hσ d).trans hd)
      rw [← hf] at this
      exact f.map_eq_zero_iff.1 this
    have hsign := hΨ.eventually_sign hq hT b
    have hzero : ∀ᶠ r in 𝓝[W.closedFace (side v w i (a b))] q, r ∈ W.closedFace ({v, w,
        i} : Finset V) → (Ψ r).2 = 0 := by
      obtain ⟨O, hO, hOs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hΨ.2
      filter_upwards [nhdsWithin_le_nhds hO] with r hr hrt
      rw [show Ψ r = _ from hOs ⟨hr, hrt⟩]
    have hgood : ∀ᶠ r in 𝓝[W.closedFace (side v w i (a b))] q,
        Ψ r = G (W.wt (side v w i (a b)) r) ∧
        (∀ᶠ x in 𝓝 (W.wt (side v w i (a b)) r), ContDiffAt ℝ ∞ G x) ∧
        (∀ d : (side v w i (a b)) → ℝ, ∑ u, d u = 0 →
            fderiv ℝ G (W.wt (side v w i (a b)) r) d = 0 → d = 0) ∧
        (0 < W.weight (a b) r → 0 < cond b (1 : ℝ) (-1) * (Ψ r).2) ∧
        (r ∈ W.closedFace ({v, w, i} : Finset V) → (Ψ r).2 = 0) := by
      filter_upwards [hGe, (((continuous_wt (side v w i (a b))).tendsto q).mono_left
          nhdsWithin_le_nhds).eventually
        (hG.eventually_nhds.and hinj), hsign, hzero] with r h1 h2 h3 h4
      exact ⟨h1, h2.1, h2.2, h3, h4⟩
    obtain ⟨-, Γ, -, hΓ⟩ := exists_leftInverse_model (hT.card_tetrahedron b) (sum_wt hqT)
      (e₃.symm.contDiff.contDiffAt.comp x₀ hG.self_of_nhds) (fun d hd h => by
        rw [fderiv_comp x₀ e₃.symm.differentiableAt (hG.self_of_nhds.differentiableAt (by simp)),
          e₃.symm.fderiv] at h
        exact hinj₀ d hd (e₃.symm.map_eq_zero_iff.1 h))
    have hΓ' : ∀ᶠ r in 𝓝[W.closedFace (side v w i (a b))] q,
        Γ (e₃.symm (Ψ r)) = W.wt (side v w i (a b)) r := by
      filter_upwards [hGe, (((continuous_wt (side v w i (a b))).tendsto q).mono_left
          nhdsWithin_le_nhds).eventually
        hΓ, self_mem_nhdsWithin] with r h1 h2 h3
      rw [h1]
      exact h2 (sum_wt h3)
    obtain ⟨O, hO, hqO, hOs⟩ : ∃ O, IsOpen O ∧ q ∈ O ∧ O ∩ W.closedFace (side v w i (a b)) ⊆
        {r | (Ψ r = G (W.wt (side v w i (a b)) r) ∧
          (∀ᶠ x in 𝓝 (W.wt (side v w i (a b)) r), ContDiffAt ℝ ∞ G x) ∧
          (∀ d : (side v w i (a b)) → ℝ, ∑ u, d u = 0 →
              fderiv ℝ G (W.wt (side v w i (a b)) r) d = 0 → d = 0) ∧
          (0 < W.weight (a b) r → 0 < cond b (1 : ℝ) (-1) * (Ψ r).2) ∧
          (r ∈ W.closedFace ({v, w, i} : Finset V) →
              (Ψ r).2 = 0)) ∧ Γ (e₃.symm (Ψ r)) = W.wt (side v w i (a b)) r} :=
      mem_nhdsWithin.1 (hgood.and hΓ')
    refine ⟨O, hO, hqO, fun x hx y hy he => wt_injOn (side v w i (a b)) hx.2 hy.2
      ((hOs hx).2.symm.trans ((congrArg (fun z => Γ (e₃.symm z)) he).trans (hOs hy).2)), ?_,
      fun r hr => ⟨(hOs hr).1.2.2.2.1, (hOs hr).1.2.2.2.2, fun x => e₃.symm (G x),
        (hOs hr).1.2.1.mono fun x hx => e₃.symm.contDiff.contDiffAt.comp x hx,
        fun d hd h => ?_, ?_⟩⟩
    · intro r hr
      refine (((hOs hr).1.2.1.self_of_nhds.continuousAt.comp
        (continuous_wt (side v w i (a b))).continuousAt)
        |>.continuousWithinAt).congr (fun x hx => (hOs hx).1.1) (hOs hr).1.1
    · change fderiv ℝ (e₃.symm ∘ G) _ d = 0 at h
      rw [fderiv_comp _ e₃.symm.differentiableAt
          ((hOs hr).1.2.1.self_of_nhds.differentiableAt (by simp)),
        e₃.symm.fderiv] at h
      exact (hOs hr).1.2.2.1 d hd (e₃.symm.map_eq_zero_iff.1 h)
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hO.mem_nhds hr.1)] with x hx hxO
      rw [(hOs ⟨hxO, hx⟩).1.1]
  choose O hO hqO hinjO hcontO hsideO using hreg
  set U := O true ∩ O false ∩ W.openStar ({v, w, i} : Finset V)
  have hside : ∀ r ∈ U, ∃ b, r ∈ O b ∩ W.closedFace (side v w i (a b)) := by
    rintro r ⟨⟨hr1, hr2⟩, hr3⟩
    obtain ⟨b, hb⟩ := hT.exists_side P (W.carrier_mem r) hr3
    cases b
    exacts [⟨false, hr2, hb⟩, ⟨true, hr1, hb⟩]
  have hfree : ∀ b, ∀ r ∈ U, r ∈ W.closedFace (side v w i (a b)) → r ∈ O b := fun b r hr _ => by
    cases b
    exacts [hr.1.2, hr.1.1]
  -- the side of a point is the sign of its last coordinate
  have hdet : ∀ b, ∀ r ∈ U, r ∈ W.closedFace (side v w i (a b)) →
      0 ≤ cond b (1 : ℝ) (-1) * (Ψ r).2 ∧ (r ∈ W.closedFace ({v, w, i} : Finset V) ↔
          (Ψ r).2 = 0) := by
    intro b r hr hrb
    obtain ⟨h1, h2, -⟩ := hsideO b r ⟨hfree b r hr hrb, hrb⟩
    by_cases hw : 0 < W.weight (a b) r
    · refine ⟨(h1 hw).le, fun h => absurd (h (W.mem_carrier.2 hw)) (hT.notMem b), fun h => ?_⟩
      have := h1 hw
      simp [h] at this
    · have hrt : r ∈ W.closedFace ({v, w, i} : Finset V) :=
          fun u hu => (Finset.mem_insert.1 (hrb hu)).resolve_left
        fun h => hw (h ▸ W.mem_carrier.1 hu)
      exact ⟨by rw [h2 hrt, mul_zero], fun _ => h2 hrt, fun _ => hrt⟩
  refine ⟨U, ((hO true).inter (hO false)).inter (isOpen_openStar ({v, w, i} : Finset V)),
      ⟨⟨hqO true, hqO false⟩,
    show ({v, w, i} : Finset V) ⊆ W.carrier q from hq.ge⟩, inter_subset_right, ?_, ?_, hdet, ?_⟩
  · intro x hx y hy he
    obtain ⟨b, hxb⟩ := hside x hx
    suffices hyb : y ∈ W.closedFace (side v w i (a b)) from
      hinjO b hxb ⟨hfree b y hy hyb, hyb⟩ he
    obtain ⟨c, hyc⟩ := hside y hy
    rcases eq_or_ne b c with rfl | hbc
    · exact hyc.2
    have hx' := (hdet b x hx hxb.2).1
    have hy' := hdet c y hy hyc.2
    have h0 : (Ψ y).2 = 0 := by
      rw [he] at hx'
      cases b <;> cases c <;> simp at hbc hx' hy' <;> linarith [hy'.1]
    exact (hy'.2.2 h0 : y ∈ W.closedFace ({v, w, i} : Finset V)).trans (Finset.subset_insert _ _)
  · intro r hr
    have hU : U ∈ 𝓝 r := (((hO true).inter (hO false)).inter (isOpen_openStar ({v, w,
        i} : Finset V))).mem_nhds hr
    refine ContinuousAt.continuousWithinAt ?_
    have hcov : U ⊆ O true ∩ W.closedFace (side v w i (a true)) ∪
        O false ∩ W.closedFace (side v w i (a false)) := fun x hx => by
      obtain ⟨b, hb⟩ := hside x hx
      cases b
      exacts [Or.inr hb, Or.inl hb]
    have hpart : ∀ b, ContinuousWithinAt Ψ (O b ∩ W.closedFace (side v w i (a b))) r := by
      intro b
      by_cases hrb : r ∈ W.closedFace (side v w i (a b))
      · exact hcontO b r ⟨hfree b r hr hrb, hrb⟩
      · exact continuousWithinAt_of_notMem_closure fun h =>
          hrb ((isClosed_closedFace _).closure_subset_iff.2 inter_subset_right h)
    exact ((hpart true).union (hpart false)).continuousAt (mem_of_superset hU hcov)
  · intro r hr s hs hsc hrs
    have hts : ({v, w, i} : Finset V) ⊆ s := hr.2.trans hrs
    obtain ⟨b, hb⟩ := hT.exists_side P hs hts
    obtain rfl := Finset.eq_of_subset_of_card_le hb (by rw [hsc, hT.card_tetrahedron b])
    exact (hsideO b r ⟨hfree b r hr hrs, hrs⟩).2.2

end IsSidedAt

end Manifold3.Weights

import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Slide.StaircaseCorners

/-!
# A band sum is the diagonal of the plumbing at its band

Of a framed link two components at the sides of a band move to the longitude and the meridian of
a plumbing. The same motions of the other components carry their band sum, with the second
component beside it, onto the diagonal of the plumbing above the longitude: the two caps of the
band sum turn into the corners of a staircase along the two tubes, which straightens out to the
diagonal.

## Main results

* `Canon.Skein.Slide.SlideData.exists_plumbedSum`
-/

noncomputable section

open Real Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Slide

open Torus

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A component that is the staircase, in some time, moves to the diagonal if the family between
stays clear of the other components. -/
lemma exists_diagonalMove {Ψ : punctured × openUnitInterval → E}
    (hΨ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ Ψ) (hinj : Injective Ψ)
    (himm : ∀ x, Injective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) Ψ x)) (N : Link)
    (k : Fin N.numComponents) (T : CircleReparam)
    (hk : ∀ t, N.curve k t = stairLayer Ψ (1 / 64) 1 (T.toFun t))
    (hrest : ∀ s x i, i ≠ k → ∀ y, stairLayer Ψ (1 / 64) s x ≠ N.curve i y) :
    ∃ (N' : Link) (e : Fin N.numComponents ≃ Fin N'.numComponents) (ψ : AmbientIsotopy),
      (∀ i, i ≠ k → N'.curve (e i) = N.curve i) ∧
      (∀ t, N'.curve (e k) t = layer Ψ x₃ (3 / 4) (T.toFun t - 1 / 4)) ∧
      ∀ i t, ψ.toFun 1 (N.curve i t) = N'.curve (e i) t := by
  have h64 : (0 : ℝ) < 1 / 64 := by norm_num
  have h64' : (1 / 64 : ℝ) < 1 / 8 := by norm_num
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ → E, F = stairLayer Ψ (1 / 64) := ⟨_, rfl⟩
  have hFc : ContDiff ℝ ∞ (uncurry F) := hF ▸ contDiff_stairLayer h64 h64' hΨ
  have hemb : ∀ s, Periodic (F s) 1 ∧ (∀ t, deriv (F s) t ≠ 0) ∧
      ∀ x y, F s x = F s y → ∃ n : ℤ, y = x + n :=
    hF ▸ fun s => stairLayer_embedded h64 h64' hΨ hinj himm s
  rw [← hF] at hk hrest
  obtain ⟨N', e, ψ, ho, hi, hψ⟩ := N.exists_ambientIsotopy_component k
    (C := fun s t => F (1 - s) (T.toFun t))
    (hFc.comp ((contDiff_const (c := (1 : ℝ))).sub contDiff_fst |>.prodMk
      (T.smooth.comp contDiff_snd)))
    (fun s t => by simp only [T.map_add_one, (hemb (1 - s)).1 _])
    (fun s t => by
      have hc' : ContDiff ℝ ∞ (F (1 - s)) :=
        hFc.comp ((contDiff_const (c := 1 - s)).prodMk contDiff_id)
      rw [show (fun t => F (1 - s) (T.toFun t)) = F (1 - s) ∘ T.toFun from rfl,
        ((hc'.differentiable (by simp) _).hasDerivAt.scomp t
          (T.differentiable t).hasDerivAt).deriv]
      exact smul_ne_zero (T.deriv_pos t).ne' ((hemb (1 - s)).2.1 _))
    (fun s x y h => by
      obtain ⟨n, hn⟩ := (hemb (1 - s)).2.2 _ _ h
      exact ⟨n, T.strictMono.injective (by rw [T.map_add_int, hn])⟩)
    (fun s x i hi y h => hrest (1 - s) _ i hi y h)
    (funext fun t => by simp only [sub_zero]; exact (hk t).symm)
  exact ⟨N', e, ψ, ho, fun t => by simp only [hi, sub_self, hF, stairLayer_zero], hψ⟩

namespace SlideData

variable {S : Set E} (D : SlideData S)

/-! ### The whole move -/

/-- The second component of a sum link rises to the parallel at the depth `s₀`. -/
lemma exists_raiseMove {L : SpatialFramedLink} {i j : Fin L.numComponents}
    (hS : ∀ k, k ≠ i → k ≠ j → range (L.curve k) ⊆ S) {c d : ℝ → E} (hc : IsBandCap c)
    (hd : IsBandCap d) {M : SpatialFramedLink} {g : Fin L.numComponents ≃ Fin M.numComponents}
    (hM : D.IsSumLink L i j c d M g) {s₀ : ℝ} (hs : s₀ ∈ Ioc 0 D.width) :
    ∃ (N : Link) (e : Fin L.numComponents ≃ Fin N.numComponents) (ψ : AmbientIsotopy),
      N.curve (e i) = D.sumCurve c d ∧ (N.curve (e j) = fun t => D.b t - s₀ • D.vb t) ∧
      (∀ k, k ≠ i → k ≠ j → N.curve (e k) = L.curve k) ∧
      ∀ k t, ψ.toFun 1 (M.curve (g k) t) = N.curve (e k) t := by
  have hi_ne : g i ≠ g j := g.injective.ne hM.ne
  set w : ℝ → ℝ := fun s => (1 - smoothTransition s) * D.width + smoothTransition s * s₀
    with hw
  have hwmem : ∀ s, w s ∈ Ioc 0 D.width := fun s => by
    have a := smoothTransition.nonneg s
    have b := smoothTransition.le_one s
    exact convex_Ioc 0 D.width ⟨D.width_pos, le_rfl⟩ hs (by linarith) a (by ring)
  have hmem : ∀ k, k ≠ g i → k ≠ g j → ∀ t, M.curve k t ∈ S := fun k h h' t => by
    obtain ⟨k, rfl⟩ := g.surjective k
    have hki : k ≠ i := fun e => h (congrArg g e)
    have hkj : k ≠ j := fun e => h' (congrArg g e)
    rw [hM.curve_of_ne k hki hkj]
    exact hS k hki hkj (mem_range_self t)
  obtain ⟨N₁, e₁, ψ₁, ho₁, hj₁, hψ₁⟩ := M.toLink.exists_ambientIsotopy_component (g j)
    (C := fun s t => D.b t - w s • D.vb t)
    ((D.smooth_b.comp contDiff_snd).sub
      ((((contDiff_const.sub smoothTransition.contDiff).mul contDiff_const).add
        (smoothTransition.contDiff.mul contDiff_const)).comp contDiff_fst |>.smul
        (D.smooth_vb.comp contDiff_snd)))
    (fun s t => by simp only [D.periodic_b t, D.periodic_vb t])
    (fun s t => (D.independent_b _ (Ioc_subset_Icc_self (hwmem s)) t).ne_zero 0)
    (fun s x y h => (D.injective_annulus _ (Ioc_subset_Icc_self (hwmem s)) _
      (Ioc_subset_Icc_self (hwmem s)) x y h).2)
    (fun s x k hk y h => by
      change D.b x - w s • D.vb x = M.curve k y at h
      by_cases hki : k = g i
      · rw [hki, hM.curve_sum] at h
        exact D.sumCurve_ne_annulus hc hd (hwmem s) y x h.symm
      · exact D.spectators_annulus _ (Ioc_subset_Icc_self (hwmem s)) x (h ▸ hmem k hki hk y))
    (by
      rw [hM.curve_over]
      funext t
      simp [hw, smoothTransition.zero])
  refine ⟨N₁, g.trans e₁, ψ₁, (ho₁ _ hi_ne).trans hM.curve_sum, ?_,
    fun k hki hkj => (ho₁ _ (g.injective.ne hkj)).trans (hM.curve_of_ne k hki hkj),
    fun k t => hψ₁ (g k) t⟩
  change N₁.curve (e₁ (g j)) = _
  rw [hj₁]
  simp [hw, smoothTransition.one]

/-- The link with the band sum and the parallel below at the depth `δ / 2` moves to one with the
staircase, in the time of the band sum, in the place of the band sum. -/
lemma exists_staircaseMove {c d : ℝ → E} (hc : IsBandCap c) (hd : IsBandCap d) {η δ σ : ℝ}
    (hη : η ∈ Ioc (0 : ℝ) 2) (hδ : δ ∈ Ioc (0 : ℝ) (1 / 256)) (hσ : 0 < σ)
    (hσ' : σ ≤ 1 / 256) (hσδ : 4 * σ < δ) (hδw : δ / 2 ≤ D.width) (N : Link)
    {k k' : Fin N.numComponents} (hne : k' ≠ k) (hk : N.curve k = D.sumCurve c d)
    (hk' : N.curve k' = fun t => D.b t - (δ / 2) • D.vb t)
    (hrest : ∀ i, i ≠ k → i ≠ k' → ∀ t, N.curve i t ∈ S)
    (hclear : ∀ t, ∀ q ∈ bandCube, |q 1| ≤ 19 / 10 → q 2 ∈ Icc 0 η →
      D.φ q ≠ D.b t - (δ / 2) • D.vb t) :
    ∃ (N' : Link) (e : Fin N.numComponents ≃ Fin N'.numComponents) (ψ : AmbientIsotopy),
      (∀ i, i ≠ k → N'.curve (e i) = N.curve i) ∧
      (∀ t, N'.curve (e k) t = D.plumbStair η δ σ (windowTime.toFun t)) ∧
      ∀ i t, ψ.toFun 1 (N.curve i t) = N'.curve (e i) t := by
  obtain ⟨m₀, hm₀, hslab₀⟩ := D.exists_slab ⟨half_pos hδ.1, hδw⟩
  obtain ⟨m, hm, hm'⟩ : ∃ m, m ∈ Ioc 0 η ∧ m ≤ m₀ :=
    ⟨min m₀ η, ⟨lt_min hm₀ hη.1, min_le_right _ _⟩, min_le_left _ _⟩
  have hslab : ∀ t, ∀ q ∈ bandCube, |q 2| ≤ m → D.φ q ≠ D.b t - (δ / 2) • D.vb t :=
    fun t q hq h => hslab₀ t q hq (h.trans hm')
  obtain ⟨N₂, e₂, ψ₂, ho₂, hbot₂, hout₂, hψ₂⟩ := D.exists_lowerCorner hc hd N hσ hσ'
    ⟨hm.1, hm.2.trans hη.2⟩ hk hk' hrest hslab
  have hrest₂ : ∀ i, i ≠ e₂ k → i ≠ e₂ k' → ∀ t, N₂.curve i t ∈ S := fun i h h' t => by
    obtain ⟨i, rfl⟩ := e₂.surjective i
    rw [ho₂ i fun e => h (congrArg e₂ e)]
    exact hrest i (fun e => h (congrArg e₂ e)) (fun e => h' (congrArg e₂ e)) t
  obtain ⟨N₃, e₃, ψ₃, ho₃, htop₃, hout₃, hψ₃⟩ := D.exists_upperCorner hd N₂ hσ hσ' hη hm
    hbot₂ hout₂ ((ho₂ _ hne).trans hk') hrest₂ hclear hslab
  refine ⟨N₃, e₂.trans e₃, ψ₂.trans ψ₃,
    fun i hi => (ho₃ _ (e₂.injective.ne hi)).trans (ho₂ i hi), fun t => ?_, fun i t => ?_⟩
  · change N₃.curve (e₃ (e₂ k)) t = _
    have hper : Periodic (fun t => D.plumbStair η δ σ (windowTime.toFun t)) 1 := fun x => by
      simp only [windowTime.map_add_one, D.periodic_plumbStair hη δ σ _]
    obtain ⟨τ, hτ, e⟩ := ((N₃.periodic (e₃ (e₂ k))).sub hper).exists_mem_Ioc one_pos t (1 / 30)
    refine sub_eq_zero.1 (e.trans (sub_eq_zero.2 ?_))
    change N₃.curve (e₃ (e₂ k)) τ = D.plumbStair η δ σ (windowTime.toFun τ)
    rcases lt_or_ge τ (14 / 15) with h | h
    · have h3 : N₃.curve (e₃ (e₂ k)) τ = N₂.curve (e₂ k) τ := by
        rw [← N₃.periodic (e₃ (e₂ k)) τ, ← N₂.periodic _ τ,
          show τ + 1 = 14 / 15 + (τ + 1 / 15) by ring,
          hout₃ _ ⟨by linarith [hτ.1], by linarith⟩]
      rw [h3]
      rcases lt_or_ge τ (13 / 30) with h1 | h1
      · rw [← N₂.periodic _ τ, show τ + 1 = 13 / 30 + (τ + 17 / 30) by ring,
          hout₂ _ ⟨by linarith [hτ.1], by linarith⟩,
          show 13 / 30 + (τ + 17 / 30) = τ + 1 by ring, D.periodic_sumCurve,
          D.sumCurve_left c d ⟨hτ.1.le, h1.le⟩,
          D.plumbStair_left hη hδ.1 hδ.2 hσ hσδ ⟨hτ.1.le, h1.le⟩]
      rcases le_or_gt τ (16 / 30) with h2 | h2
      · rw [show τ = 13 / 30 + (10 * τ - 13 / 3) / 10 by ring,
          hbot₂ _ ⟨by linarith, by linarith⟩,
          D.plumbStair_bottom hη hδ.1 hδ.2 hσ hσδ ⟨by linarith, by linarith⟩]
      · rw [show τ = 13 / 30 + (τ - 13 / 30) by ring, hout₂ _ ⟨by linarith, by linarith⟩,
          show 13 / 30 + (τ - 13 / 30) = τ by ring, D.sumCurve_right c d ⟨h2.le, h.le⟩,
          D.plumbStair_right hη hδ.1 hδ.2 hσ hσδ ⟨h2.le, h.le⟩]
    · rw [show τ = 14 / 15 + (10 * τ - 28 / 3) / 10 by ring,
        htop₃ _ ⟨by linarith, by linarith [hτ.2]⟩,
        D.plumbStair_top hη hδ.1 hδ.2 hσ hσδ ⟨by linarith, by linarith [hτ.2]⟩]
  · change ψ₃.toFun 1 (ψ₂.toFun 1 (N.curve i t)) = _
    rw [hψ₂, hψ₃]
    rfl

/-- **The band sum in the plumbing**: the link with the band sum in the place of the first
component and the second at the far edge of its annulus moves onto the plumbed two components
with the diagonal in the place of the meridian, component by component. -/
theorem exists_plumbedSum (L : SpatialFramedLink) {i j : Fin L.numComponents}
    (hS : ∀ k, k ≠ i → k ≠ j → range (L.curve k) ⊆ S) (ha : D.a = L.curve i)
    (hva : D.va = L.framing i) (hb : D.b = L.curve j) (hvb : D.vb = L.framing j) {c d : ℝ → E}
    (hc : IsBandCap c) (hd : IsBandCap d) {M : SpatialFramedLink}
    {g : Fin L.numComponents ≃ Fin M.numComponents} (hM : D.IsSumLink L i j c d M g) :
    ∃ (Ψ : punctured × openUnitInterval → E)
      (hΨ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ Ψ) (hinj : Injective Ψ)
      (ho : IsOrientationPreserving (thickeningOrientation puncturedOrientation)
        (standardOrientation 3) Ψ)
      (V : TopologicalSpace.Opens E) (L₂ : SpatialFramedLink)
      (f : Fin L.numComponents ≃ Fin L₂.numComponents) (ψ : AmbientIsotopy)
      (h : Fin L.numComponents → CircleReparam),
      Disjoint (range Ψ) (V : Set E) ∧ L.IsIsotopicVia L₂ f ∧
      (∀ k, k ≠ i → k ≠ j → range (L₂.curve (f k)) ⊆ V) ∧
      L₂.toFramedLink.band (f i) =
        (plumbedPair hΨ hinj ho.injective_mfderiv x₂ x₁).band (Fin.castAdd 1 (0 : Fin 1)) ∧
      L₂.toFramedLink.band (f j) =
        (plumbedPair hΨ hinj ho.injective_mfderiv x₂ x₁).band (Fin.natAdd 1 (0 : Fin 1)) ∧
      (∀ k, k ≠ i → ∀ t,
        ψ.toFun 1 (M.curve (g k) t) = L₂.curve (f k) ((h k).toFun t)) ∧
      ∀ t, ψ.toFun 1 (M.curve (g i) t) = layer Ψ x₃ (3 / 4) ((h i).toFun t) := by
  obtain ⟨η, δ, hΨ, hinj, ho, V, L₂, f, hη, hδ, hδw, ⟨θ, hθ⟩, hclear, hV, hiso, hoth, hfi, hfj⟩ :=
    D.exists_plumbedSides L hM.ne hS ha hva hb hvb
  set ρ := 4 * π * δ / 3 with hρdef
  have hρ : 0 < ρ := by have := hδ.1; positivity
  have hρδ : ρ < 16 / 3 * δ := by
    rw [hρdef]; nlinarith [pi_lt_four, hδ.1]
  have hρ' : ρ ≤ 1 := by linarith [hδ.2]
  obtain ⟨N₁, e₁, ψ₁, hi₁, hj₁, hrest₁, hψ₁⟩ :=
    D.exists_raiseMove hS hc hd hM (s₀ := δ / 2) ⟨half_pos hδ.1, hδw⟩
  obtain ⟨N₂, e₂, ψ₂, ho₂, hstair, hψ₂⟩ := D.exists_staircaseMove hc hd hη hδ
    (σ := ρ * (1 / 64)) (by positivity) (by linarith [hδ.2]) (by linarith [hδ.1]) hδw N₁
    (e₁.injective.ne hM.ne.symm) hi₁ hj₁
    (fun k h h' t => by
      obtain ⟨k, rfl⟩ := e₁.surjective k
      rw [hrest₁ k (fun e => h (congrArg e₁ e)) (fun e => h' (congrArg e₁ e))]
      exact hS k (fun e => h (congrArg e₁ e)) (fun e => h' (congrArg e₁ e)) (mem_range_self t))
    hclear
  set T := windowTime.trans (stairReparam hρ hρ').symm
  have hTtime : ∀ t, stairTime ρ (T.toFun t) = windowTime.toFun t := fun t =>
    (stairReparam hρ hρ').toFun_symm _
  have hlow : ∀ t, L₂.curve (f j) t =
      layer (plumbEmbedding D.sideTube (D.fingerTube η) δ) x₁ (1 / 4) t := fun t => by
    have e := congrFun hfj t
    rw [(plumbedPair_band hΨ hinj ho.injective_mfderiv x₂ x₁ t (coe_x₂ t) (coe_x₁ t)).2,
      tangentMap_puncturedPoint_layer hΨ (by norm_num) (coe_x₁ t)] at e
    exact congrArg Bundle.TotalSpace.proj e
  obtain ⟨N₃, e₃, ψ₃, ho₃, hi₃, hψ₃⟩ := exists_diagonalMove hΨ hinj ho.injective_mfderiv N₂
    (e₂ (e₁ i)) T
    (fun t => by rw [hstair, D.stairLayer_one hη (by norm_num) le_rfl hρ hρ' hρdef, hTtime])
    (fun s x k hk y h => by
      obtain ⟨k, rfl⟩ := e₂.surjective k
      obtain ⟨k, rfl⟩ := e₁.surjective k
      have hki : k ≠ i := fun e => hk (by rw [e])
      rw [ho₂ _ (e₁.injective.ne hki)] at h
      rcases eq_or_ne k j with rfl | hkj
      · rw [hj₁] at h
        simp only at h
        rw [← θ.toFun_symm y] at h
        exact stairLayer_ne hinj x₁ s x _ (h.trans ((hθ _).symm.trans (hlow _)))
      · rw [hrest₁ k hki hkj] at h
        exact disjoint_left.1 hV ⟨_, rfl⟩ (h ▸ (hoth k hki hkj).1 (mem_range_self y)))
  refine ⟨_, hΨ, hinj, ho, V, L₂, f, ψ₁.trans (ψ₂.trans ψ₃), fun k =>
    if k = i then T.trans (CircleReparam.shift (-(1 / 4))) else if k = j then θ.symm else .id,
    hV, hiso, fun k hki hkj => ?_, hfi, hfj, fun k hki t => ?_, fun t => ?_⟩
  · rw [(hoth k hki hkj).2.1]; exact (hoth k hki hkj).1
  · change ψ₃.toFun 1 (ψ₂.toFun 1 (ψ₁.toFun 1 (M.curve (g k) t))) = _
    have n₁ : e₁ k ≠ e₁ i := e₁.injective.ne hki
    rw [hψ₁, hψ₂, hψ₃, ho₃ _ (e₂.injective.ne n₁), ho₂ _ n₁]
    rcases eq_or_ne k j with rfl | hkj
    · rw [hj₁]
      simp only [if_neg hki, ↓reduceIte]
      rw [hθ, show θ.toFun (θ.symm.toFun t) = t from θ.toFun_symm t]
    · rw [hrest₁ k hki hkj, (hoth k hki hkj).2.1]
      simp [hki, hkj, CircleReparam.id]
  · change ψ₃.toFun 1 (ψ₂.toFun 1 (ψ₁.toFun 1 (M.curve (g i) t))) = _
    rw [hψ₁, hψ₂, hψ₃, hi₃]
    simp only [↓reduceIte]
    rfl

end SlideData

end Canon.Skein.Slide

end

import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenCongr
import Canon.TangleGeneral.Higher.Proofs.Birth.StarValues
import Canon.TangleGeneral.Higher.Proofs.Birth.FoldSet

/-!
# The last direction of flattened families

A vertical vector is sent by a flattening to one with the last time changed by the magnification,
less that of the profile.  So the flattened family is submersive to the last time where some
vertical vector keeps a nonzero last time: off the fold always, and at the fold, where the vertical
space follows the profile, when the moved profile has no critical point there.

## Main results

* `TangleGeneral.Higher.isSubmersiveOnAt_cutProj_flattenAmbient_last`: the criterion.
* `TangleGeneral.Higher.HasMemberCharts.exists_vertical_slope`: vectors along the profile.
* `TangleGeneral.Higher.exists_vertical_flattened`: such vectors in families about star folds.
-/

open Set Filter HigherBord HigherTangle
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

section Criterion

variable {m d l : ℕ} {K : Fin d → ℕ} {ax last : Fin d} {g : ℝ × (Fin (l + 1) → ℝ) → ℝ}
  {Λ : (Fin (l + 1) → ℝ) → ℝ}

/-- **A vertical vector whose flattened last time is nonzero** makes the flattened family
submersive to the last time. -/
theorem isSubmersiveOnAt_cutProj_flattenAmbient_last (hne : ax ≠ last) (hlast : ∀ i, i ≤ last)
    (hg : ContDiff ℝ ∞ g) (hΛ : ContDiff ℝ ∞ Λ) (h0 : ∀ w, 0 ≤ Λ w) (ρ : PBordSimplex 0 m d K l)
    {x : Total 0 d l} (hx : (flattenAmbient hne hg hΛ h0).pullback x ∈ ρ.M)
    {v : (Fin 0 → ℝ) × (Fin d → ℝ)}
    (hv : v ∈ verticalSpace ρ.M ((flattenAmbient hne hg hΛ h0).pullback x))
    (hv' : (1 + Λ x.2.2.1) * v.2 last -
      Λ x.2.2.1 * deriv (fun X ↦ g (X, x.2.2.1)) (x.2.1 ax) * v.2 ax ≠ 0) :
    IsSubmersiveOnAt (m + l)
      (Total.toAmbient '' ((flattenAmbient hne hg hΛ h0).pullback ⁻¹' ρ.M)) (cutProj 0 d l last)
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  set φ := flattenAmbient hne hg hΛ h0 with hφ
  have hsub := φ.isSubmersiveOnAt_pullback ρ hx
  obtain ⟨Ψ, Φ, hΨ, hΦ, hΨΦ, hΦΨ, hsimp, hval, himg⟩ := φ.exists_ambient
  have hd : ∀ u, fderiv ℝ Ψ x.toAmbient (fderiv ℝ Φ (Ψ x.toAmbient) u) = u := fun u ↦ by
    have h := fderiv_comp (Ψ x.toAmbient) ((hΨ.differentiable (by simp)) _)
      ((hΦ.differentiable (by simp)) (Ψ x.toAmbient))
    rw [hΦΨ, show Ψ ∘ Φ = id from funext hΨΦ, fderiv_id] at h
    exact (DFunLike.congr_fun h u).symm
  set e := fderiv ℝ Φ (Ψ x.toAmbient) (v.1, v.2, 0)
  have hes : e.2.2 = 0 := by
    let P : HigherBord.Ambient 0 d l →L[ℝ] (Fin (l + 1) → ℝ) :=
      (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
    have h : HasFDerivAt (P ∘ Ψ) (P.comp (fderiv ℝ Ψ x.toAmbient)) x.toAmbient :=
      P.hasFDerivAt.comp x.toAmbient (hΨ.differentiable (by simp) _).hasFDerivAt
    rw [show P ∘ Ψ = P from funext hsimp] at h
    have := DFunLike.congr_fun (h.unique P.hasFDerivAt) e
    rw [ContinuousLinearMap.comp_apply, hd] at this
    exact this.symm
  obtain ⟨hxS, c, F, hc, hF, hmaps, honto⟩ := hsub
  have hker : fderiv ℝ F x.toAmbient e = 0 := by
    have hmem : e ∈ tangentSpace (Ψ ⁻¹' (Total.toAmbient '' ρ.M)) x.toAmbient := by
      obtain ⟨hyS, c₀, F₀, -, hF₀, -, -⟩ := ρ.submersion _ hx
      rw [← hval] at hF₀ hyS
      rw [tangentSpace_preimage_of_transverse hΨ hyS hF₀
        (eq_top_iff.2 fun u _ ↦ Submodule.mem_sup_left ⟨_, hd u⟩)]
      show fderiv ℝ Ψ x.toAmbient e ∈ tangentSpace _ _
      rw [hd, hval]
      exact hv
    rw [← himg, tangentSpace_eq_ker hF hxS] at hmem
    exact hmem
  have hline : ∀ (i : Fin d) (t : ℝ), (Ψ (x.toAmbient + t • e)).2.1 i =
      ((φ.pullback (x.1 + t • e.1, x.2.1 + t • e.2.1, x.2.2)).2.1 i) := fun i t ↦ by
    rw [show x.toAmbient + t • e =
      Total.toAmbient (x.1 + t • e.1, x.2.1 + t • e.2.1, x.2.2) by
        simp [Total.toAmbient, Prod.ext_iff, hes], hval]
    rfl
  have hderiv : ∀ i, HasDerivAt (fun t : ℝ ↦ (Ψ (x.toAmbient + t • e)).2.1 i) (v.2 i) 0 := by
    intro i
    let P : HigherBord.Ambient 0 d l →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
    have h : HasDerivAt (fun t : ℝ ↦ P (Ψ (x.toAmbient + t • e)))
        (P.comp (fderiv ℝ Ψ x.toAmbient) e) 0 :=
      (P.hasFDerivAt.comp x.toAmbient
        (hΨ.differentiable (by simp) _).hasFDerivAt).hasLineDerivAt e
    rwa [ContinuousLinearMap.comp_apply, hd] at h
  have hlin : ∀ i, HasDerivAt (fun t : ℝ ↦ (x.2.1 + t • e.2.1) i) (e.2.1 i) 0 := fun i ↦ by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.2.1 i)).const_add (x.2.1 i)
  have hax : e.2.1 ax = v.2 ax := by
    refine (hlin ax).unique ((hderiv ax).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_))
    show _ = (Ψ (x.toAmbient + t • e)).2.1 ax
    rw [hline]
    simp [hφ, pullback_flattenAmbient, unflatten, hne]
  have he : e.2.1 last ≠ 0 := fun he ↦ by
    have hgd : HasDerivAt (fun X ↦ g (X, x.2.2.1)) (deriv (fun X ↦ g (X, x.2.2.1)) (x.2.1 ax))
        (x.2.1 ax) :=
      ((hg.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _).hasDerivAt
    have h := (((hlin last).add ((hgd.comp_of_eq 0 (hlin ax) (by simp)).const_mul
      (Λ x.2.2.1))).div_const (1 + Λ x.2.2.1)).unique
        ((hderiv last).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
          show _ = (Ψ (x.toAmbient + t • e)).2.1 last
          rw [hline]
          simp [hφ, pullback_flattenAmbient, unflatten]))
    have hpos : (1 + Λ x.2.2.1) ≠ 0 := by linarith [h0 x.2.2.1]
    rw [he, hax, div_eq_iff hpos] at h
    exact hv' (by linarith)
  refine ⟨hxS, c, F, hc, hF, fun u hu ↦ ⟨trivial, hmaps u hu⟩, fun w hw ↦ ?_⟩
  obtain ⟨u, hu, huw⟩ := honto w.2 hw.2
  refine ⟨u + ((w.1 ⟨last, le_rfl⟩ - u.2.1 last) / e.2.1 last) • e, by simp [hu, hker],
    Prod.ext (funext fun j ↦ ?_) ?_⟩
  · obtain ⟨j, hj⟩ := j
    obtain rfl : j = last := le_antisymm (hlast j) hj
    simp [cutProj, he]
  · have hu' : u.2.2 = w.2 := huw
    simp [cutProj, hes, hu']

end Criterion

variable {k n l : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}

/-- **At the fold a vertical vector follows the value**: one unit along the axis rises by the
derivative of the value at the fold. -/
theorem HasMemberCharts.exists_vertical_slope (hn : 1 ≤ n) (hc : HasMemberCharts σ p)
    {z : ℝ × ExtSimplex l} {y : Fin (k + (n + 1)) → ℝ} (hy : y ∈ foldPoints σ z) :
    ∃ v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), y, z.2), v.2 (axisDir k n) = 1 ∧
      v.2 (Fin.last (k + n)) = deriv (fun Y ↦ foldValue σ (Y, z.2)) z.1 := by
  obtain ⟨hyM, hfold, hyX⟩ := hy
  obtain ⟨dom, φ, F, sh, h⟩ := hc z.2
  have h' : IsBirthChart p (memberOverPoint σ.M z.2 ∩ {y | y.2.1 ∈ univ}) dom φ F sh := by
    simpa using h
  obtain ⟨V, dom', φ', F', sh', -, hyV, -, hch, -, -, -, -⟩ :=
    exists_isBirthChart_near σ isOpen_univ h' isCompact_singleton (subset_univ {y})
      fun _ e ↦ (mem_singleton_iff.1 e).symm ▸ hyM
  obtain ⟨x, hx, rfl⟩ := (hch.mem_iff y z.2).1 ⟨hyM, hyV y rfl⟩
  obtain rfl : x = Pi.single p z.1 := (hch.eq_single_of_isFoldTangent hn inter_subset_left hx
    hfold).trans (by rw [← hyX, hch.part_axisDir hn hx])
  obtain ⟨v, hv, ev⟩ : fderiv ℝ (fun q ↦ φ' (q, z.2.1)) (Pi.single p z.1) (Pi.single p 1) ∈
      verticalCoords σ.M ((0 : Fin 0 → ℝ), φ' (Pi.single p z.1, z.2.1), z.2) := by
    rw [hch.verticalCoords_eq_range inter_subset_left hx]
    exact ⟨_, rfl⟩
  have ev' : v.2 = fderiv ℝ (fun q ↦ φ' (q, z.2.1)) (Pi.single p z.1) (Pi.single p 1) := ev
  refine ⟨v, hv, ?_, ?_⟩
  · rw [ev', hch.fderiv_coord hx _ (fun q hq ↦ hch.part_axisDir hn hq)]
    exact (DFunLike.congr_fun (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (n + 1) ↦ ℝ) p).hasFDerivAt.fderiv (Pi.single p 1)).trans (by simp)
  · rw [ev', hch.fderiv_coord hx _ (fun q hq ↦ hch.last_eq _ hq),
      (hch.isAxisFunction z.2.1).fderiv_single ((hch.contDiff_height.comp
        (contDiff_id.prodMk contDiff_const)).differentiable (by simp))]
    simp only [Pi.single_eq_same, one_mul]
    refine (EventuallyEq.deriv_eq ?_).symm
    have hcont : Continuous fun Y : ℝ ↦ ((Pi.single p Y : Fin (n + 1) → ℝ), z.2.1) :=
      (contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin (n + 1) ↦ ℝ) 0 p).continuous.prodMk
        continuous_const
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hch.isOpen.mem_nhds hx)] with Y hY
    have hmem : φ' (Pi.single p Y, z.2.1) ∈ foldPoints σ (Y, z.2) :=
      ⟨inter_subset_left ((hch.mem_iff _ z.2).2 ⟨_, hY, rfl⟩),
        hch.isFoldTangent_single hn inter_subset_left hY,
        (hch.part_axisDir hn hY).trans (by simp)⟩
    exact (hc.foldValue_eq_last hn hmem).trans (hch.last_eq _ hY)

/-- **A vertical vector keeps a nonzero last time**, flattened, at a point of a family with birth
charts of its members, when at the fold the moved profile has no critical point. -/
theorem exists_vertical_flattened (hn : 0 < n) (hc : HasMemberCharts σ p) (C : FoldStar σ)
    {g : ℝ × (Fin (l + 1) → ℝ) → ℝ} {a : ℝ} (ha : 0 ≤ a)
    {x : Total 0 (k + (n + 1)) l} (hx : x ∈ σ.M)
    (hrise : IsFoldTangent σ.M x →
      (1 + a) * deriv (fun Y ↦ C.toProfile.profile (Y, x.2.2)) (x.2.1 (axisDir k n)) -
        a * deriv (fun Y ↦ g (Y, x.2.2.1)) (x.2.1 (axisDir k n)) ≠ 0) :
    ∃ v ∈ verticalSpace σ.M x, (1 + a) * v.2 (Fin.last (k + n)) -
      a * deriv (fun Y ↦ g (Y, x.2.2.1)) (x.2.1 (axisDir k n)) * v.2 (axisDir k n) ≠ 0 := by
  by_cases hfold : IsFoldTangent σ.M x
  · have hne := hrise hfold
    obtain ⟨z, y, s⟩ := x
    obtain rfl := Subsingleton.elim z 0
    have hy : y ∈ foldPoints σ (y (axisDir k n), s) := ⟨hx, hfold, rfl⟩
    obtain ⟨v, hv, hv₁, hv₂⟩ := hc.exists_vertical_slope hn hy
    refine ⟨v, hv, ?_⟩
    rw [hv₁, hv₂, mul_one, (C.foldValue_eventuallyEq hn hc ⟨y, hy⟩).deriv_eq]
    exact hne
  · simp only [IsFoldTangent, not_forall] at hfold
    obtain ⟨v, hv, w, hw, hne⟩ := hfold
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    have ev := hall v hv
    have ew := hall w hw
    refine hne (mul_left_cancel₀ (show (1 + a) ≠ 0 by linarith) ?_)
    linear_combination v.2 (axisDir k n) * ew - w.2 (axisDir k n) * ev

end TangleGeneral.Higher

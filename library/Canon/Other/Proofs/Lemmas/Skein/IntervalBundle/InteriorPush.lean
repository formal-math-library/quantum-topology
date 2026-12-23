import Canon.Other.Proofs.Lemmas.Manifold.Inward.Push
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily

/-!
# Framed links and their isotopies in the interior

An inward family pushes a compact set off the boundary. So every framed link is isotopic to one in
the interior, and an isotopy between links in the interior may be run through the interior.
-/

noncomputable section

open Set Bundle Function
open scoped Manifold ContDiff

namespace Canon.FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- An inward family starts at the identity of the tangent bundle. -/
private lemma tangentMap_inward_zero {g : ℝ → M → M} (hg : IsInwardFamily I g) {a : ℝ}
    (ha : a = 0) (x : TangentBundle I M) : tangentMap I I (g a) x = x := by
  rw [ha, show g 0 = id from funext hg.map_zero, tangentMap_id, id]

/-- Every framed link is isotopic to one in the interior. -/
theorem exists_isIsotopic_interior (L : FramedLink I M) :
    ∃ L' : FramedLink I M, L.IsIsotopic L' ∧ ∀ i t, I.IsInteriorPoint (L'.curve i t) := by
  have hK : IsCompact (⋃ i, range (L.curve i)) := isCompact_iUnion fun i =>
    Periodic.compact_of_continuous (fun t => congrArg TotalSpace.proj
      (L.isFramedLinkBand.periodic i t)) one_ne_zero
      ((FiberBundle.continuous_proj E _).comp (L.isFramedLinkBand.smooth i).continuous)
  obtain ⟨g, hg, hgK⟩ := exists_inward_family (I := I) hK
  have hfam := isSmoothFamily_map L hg.contMDiff hg.injective hg.immersed
  refine ⟨hfam.member 1, .trans _ (hfam.member 0) _ (isIsotopic_of_band_eq (Equiv.refl _) fun i =>
    funext fun t => tangentMap_inward_zero hg rfl _) hfam.isIsotopic, fun i t => ?_⟩
  exact hgK 1 one_ne_zero _ (mem_iUnion.2 ⟨i, t, rfl⟩)

/-- A family of framed links whose ends lie in the interior has the ends of one that lies in the
interior at all times. -/
theorem IsSmoothFamily.exists_interior {n : ℕ} {Φ : Fin n → ℝ × ℝ → TangentBundle I M}
    (h : IsSmoothFamily Φ) (h0 : ∀ i t, I.IsInteriorPoint (Φ i (0, t)).proj)
    (h1 : ∀ i t, I.IsInteriorPoint (Φ i (1, t)).proj) :
    ∃ Ψ : Fin n → ℝ × ℝ → TangentBundle I M, IsSmoothFamily Ψ ∧
      (∀ i t, Ψ i (0, t) = Φ i (0, t)) ∧ (∀ i t, Ψ i (1, t) = Φ i (1, t)) ∧
      ∀ i p, I.IsInteriorPoint (Ψ i p).proj := by
  obtain ⟨g, hg, hgK⟩ := exists_inward_family (I := I) (isCompact_iUnion fun i =>
    (isCompact_Icc.prod isCompact_Icc).image (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      ((FiberBundle.continuous_proj E _).comp (h.1 i).continuous))
  let τ : ℝ → ℝ := Real.smoothTransition
  let σ : ℝ → ℝ := fun u => Real.smoothTransition u * Real.smoothTransition (1 - u)
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  refine ⟨fun i p => tangentMap I I (g (σ p.1)) (Φ i (τ p.1, p.2)), ⟨fun i => ?_, fun u => ?_⟩,
    fun i t => ?_, fun i t => ?_, fun i ⟨u, t⟩ => ?_⟩
  · exact (contMDiff_tangentMap_family hg.contMDiff).comp
      (f := fun p : ℝ × ℝ => (σ p.1, Φ i (τ p.1, p.2)))
      ((hσ.comp contDiff_fst).contMDiff.prodMk ((h.1 i).comp
        ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff))
  · exact (h.2 (τ u)).map (hg.contMDiff_apply (σ u)) (hg.injective _) (hg.immersed _)
  · simp only [τ, Real.smoothTransition.zero]
    exact tangentMap_inward_zero hg (by simp [σ, Real.smoothTransition.zero]) _
  · simp only [τ, Real.smoothTransition.one]
    exact tangentMap_inward_zero hg (by simp [σ, Real.smoothTransition.zero]) _
  · show I.IsInteriorPoint (g (σ u) (Φ i (τ u, t)).proj)
    rcases le_or_gt u 0 with hu | hu
    · rw [show τ u = 0 from Real.smoothTransition.zero_of_nonpos hu]
      exact hg.isInteriorPoint _ (h0 i t)
    rcases le_or_gt 1 u with hu1 | hu1
    · rw [show τ u = 1 from Real.smoothTransition.one_of_one_le hu1]
      exact hg.isInteriorPoint _ (h1 i t)
    refine hgK _ (mul_ne_zero (Real.smoothTransition.pos_of_pos hu).ne'
      (Real.smoothTransition.pos_of_pos (sub_pos.2 hu1)).ne') _ (mem_iUnion.2 ⟨i,
        (τ u, Int.fract t), ⟨⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩,
          Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩)
    show (Φ i (τ u, Int.fract t)).proj = (Φ i (τ u, t)).proj
    have := ((h.2 (τ u)).periodic i).int_mul ⌊t⌋ (Int.fract t)
    rw [mul_one, Int.fract_add_floor] at this
    exact congrArg TotalSpace.proj this.symm

end Canon.FramedLink

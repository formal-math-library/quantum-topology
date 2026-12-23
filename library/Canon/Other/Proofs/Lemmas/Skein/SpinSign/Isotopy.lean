import Canon.Other.Proofs.Lemmas.Skein.SpinSign.WindowFamily
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The spin signs are invariant under isotopy

Along a family of framed links the spin signs are locally constant: a small deformation is cut
by a partition of unity into deformations that are each supported in one window.
-/

noncomputable section

open Set Filter Function Module TopologicalSpace Metric
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The links of a smooth family near one of them have the same spin signs as it. -/
theorem eventually_spinSigns_eq [T2Space M] (hE : finrank ℝ E = 3) (L : FramedLink I M)
    (Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle I M)
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
    (hper : ∀ i s, Periodic (fun t => Φ i (s, t)) 1) (h0 : ∀ i t, Φ i (0, t) = L.band i t) :
    ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ K : FramedLink I M,
      K.support = ⋃ i, range (fun t => Φ i (θ, t)) → spinSigns K = spinSigns L := by
  classical
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hwin : ∀ x ∈ L.image, ∃ W ∈ 𝓝 x,
      ∀ G G' : Fin L.numComponents → ℝ × ℝ → TangentBundle I M,
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (G i)) →
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (G' i)) →
      (∀ i θ, Periodic (fun t => G i (θ, t)) 1) → (∀ i θ, Periodic (fun t => G' i (θ, t)) 1) →
      (∀ i t, G i (0, t) = L.band i t) → (∀ i t, G' i (0, t) = L.band i t) →
      (∀ i θ t, L.curve i t ∉ W → G i (θ, t) = G' i (θ, t)) →
      ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ K K' : FramedLink I M,
        K.support = ⋃ i, range (fun t => G i (θ, t)) →
        K'.support = ⋃ i, range (fun t => G' i (θ, t)) → spinSigns K = spinSigns K' := by
    intro x hx
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    exact exists_spinSigns_window hE L i t
  choose! W hW hwin using hwin
  choose! ψ hψ using fun x (hx : x ∈ L.image) =>
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 (hW x hx)
  have hpos : ∀ x ∈ L.image, {y | 0 < ψ x y} ∈ 𝓝 x := fun x _ =>
    (isOpen_lt continuous_const (ψ x).continuous).mem_nhds (by simp)
  obtain ⟨T, hT, hcov⟩ := L.isCompact_image.elim_nhds_subcover _ hpos
  set tot : M → ℝ := fun y => ∑ x ∈ T, ψ x y
  have htot : ∀ i t, 0 < tot (L.curve i t) := fun i t => by
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (hcov (L.proj_band_mem_image i t))
    exact lt_of_lt_of_le hy (Finset.single_le_sum (f := fun x => ψ x (L.curve i t))
      (fun _ _ => (ψ _).nonneg) hx)
  -- the deformations that move only part of the link
  let σ : Finset M → Fin L.numComponents → ℝ → ℝ := fun S i t =>
    (∑ x ∈ S, ψ x (L.curve i t)) / tot (L.curve i t)
  let G : Finset M → Fin L.numComponents → ℝ × ℝ → TangentBundle I M := fun S i p =>
    Φ i (σ S i p.2 * p.1, p.2)
  have hσ : ∀ S i, ContDiff ℝ ∞ (σ S i) := fun S i => by
    have h : ∀ S : Finset M, ContDiff ℝ ∞ fun t => ∑ x ∈ S, ψ x (L.curve i t) := fun S =>
      ContDiff.sum fun x _ =>
        contMDiff_iff_contDiff.1 ((ψ x).contMDiff.comp (L.contMDiff_curve i))
    exact (h S).div (h T) fun t => (htot i t).ne'
  have hG : ∀ S i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (G S i) := fun S i =>
    (hΦ i).comp (contMDiff_iff_contDiff.2
      ((((hσ S i).comp contDiff_snd).mul contDiff_fst).prodMk contDiff_snd))
  have hGper : ∀ S i θ, Periodic (fun t => G S i (θ, t)) 1 := fun S i θ t => by
    simp only [G, σ, L.periodic_curve i t]
    exact hper i _ t
  have hG0 : ∀ S i t, G S i (0, t) = L.band i t := fun S i t => by simp [G, h0]
  have hband : ∀ S, ∀ᶠ θ in 𝓝 (0 : ℝ), IsFramedLinkBand fun i t => G S i (θ, t) := fun S =>
    eventually_isFramedLinkBand isOpen_univ (fun i => (hG S i).contMDiffOn)
      (fun i θ _ => hGper S i θ) trivial (by simp only [hG0]; exact L.isFramedLinkBand)
  have main : ∀ S ⊆ T, ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ K : FramedLink I M,
      K.support = ⋃ i, range (fun t => G S i (θ, t)) → spinSigns K = spinSigns L := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine fun _ => Eventually.of_forall fun θ K hK => spinSigns_congr (hK.trans ?_)
      simp [G, σ, h0, FramedLink.support]
    | insert a S ha ih =>
      intro hS
      have haT := hT a (hS (Finset.mem_insert_self a S))
      filter_upwards [hwin a haT (G (insert a S)) (G S) (hG _) (hG _) (hGper _) (hGper _) (hG0 _)
        (hG0 _) (fun i θ t ht => by
          have : ψ a (L.curve i t) = 0 :=
            image_eq_zero_of_notMem_tsupport fun h => ht ((hψ a haT).2 h)
          simp only [G, σ, Finset.sum_insert ha, this, zero_add]),
        hband S, ih ((Finset.subset_insert a S).trans hS)] with θ hw hb hih K hK
      exact (hw K ⟨_, _, hb⟩ hK rfl).trans (hih ⟨_, _, hb⟩ rfl)
  filter_upwards [main T subset_rfl] with θ h K hK
  refine h K (hK.trans ?_)
  simp [G, σ, tot, fun i t => div_self (htot i t).ne']

/-- Isotopic framed links in a three-dimensional manifold have the same spin signs. -/
theorem spinSigns_eq_of_isIsotopic [T2Space M] (hE : finrank ℝ E = 3) {L L' : FramedLink I M}
    (h : L.IsIsotopic L') : spinSigns L = spinSigns L' := by
  induction h with
  | rel L L' hLL' =>
    obtain ⟨e, r, Φ, hΦ, hb, h0, h1⟩ := hLL'
    let K : ℝ → FramedLink I M := fun s => ⟨_, _, hb s⟩
    have hloc : IsLocallyConstant fun s => spinSigns (K s) := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_
      have := eventually_spinSigns_eq hE (K s) (fun i p => Φ i (s + p.1, p.2))
        (fun i => (hΦ i).comp (contMDiff_iff_contDiff.2 (by fun_prop)))
        (fun i θ => (hb (s + θ)).periodic i) (fun i t => by simp [K])
      have ht : Tendsto (fun u => u - s) (𝓝 s) (𝓝 0) :=
        (continuous_id.sub continuous_const).tendsto' s 0 (by simp)
      refine (ht.eventually this).mono fun u hu => hu (K u) ?_
      simp [K, FramedLink.support]
    have hs0 : (K 0).support = L.support := by simp [K, FramedLink.support, h0]
    have hs1 : (K 1).support = L'.support := by
      simp only [K, FramedLink.support, h1]
      rw [← e.surjective.iUnion_comp]
      refine iUnion_congr fun i => ?_
      cases r i
      · rfl
      · exact (neg_surjective (G := ℝ)).range_comp (L'.band (e i))
    calc spinSigns L = spinSigns (K 0) := (spinSigns_congr hs0).symm
      _ = spinSigns (K 1) := hloc.apply_eq_of_preconnectedSpace 0 1
      _ = spinSigns L' := spinSigns_congr hs1
  | refl L => rfl
  | symm L L' _ ih => exact ih.symm
  | trans L L' L'' _ _ ih ih' => exact ih.trans ih'

end Canon.Skein

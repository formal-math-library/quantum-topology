import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SameRange
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Invariance.Naturality
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.LocalConstancy
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.Reparam

/-!
# The value does not change under isotopy

When one of two families containing cut systems is moved by a map isotopic to the identity, and
both ends are transverse to the other family, the value stays the same.

## Main results

* `CodeValue.IsCurveValue.of_isotopy_upper`: the upper family moved;
* `CodeValue.IsCurveValue.of_isotopy_lower`: the lower family moved.
-/

noncomputable section

open Set Function Module Filter
open scoped Manifold ContDiff Topology

namespace Canon.CodeValue

universe u

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {o : ManifoldOrientation (𝓡 2) F} {m m' : ℕ}
  {k : Type u} [Field k] {E : CodeValue k}

/-- Disjoint curves are the cores of disjoint bands. -/
theorem exists_disjointBands (o : ManifoldOrientation (𝓡 2) F)
    (b : Fin m → SimpleClosedCurve (𝓡 2) F)
    (hb : Pairwise fun i j => Disjoint (b i).range (b j).range) :
    ∃ (f : Fin m → ℝ × ℝ → F) (hf : ∀ i, IsAnnularBand (𝓡 2) (f i)),
      (∀ i, (hf i).parallel 0 = b i) ∧
        Pairwise fun i j => Disjoint (range (f i)) (range (f j)) := by
  have hsep : ∀ i j, ∃ U V : Set F, IsOpen U ∧ IsOpen V ∧ (b i).range ⊆ U ∧
      (i ≠ j → (b j).range ⊆ V ∧ Disjoint U V) := fun i j => by
    by_cases h : i = j
    · exact ⟨univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, fun h' => absurd h h'⟩
    · obtain ⟨U, V, hU, hV, hbU, hbV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
        (b i).isCompact_range (b j).isCompact_range (hb h)
      exact ⟨U, V, hU, hV, hbU, fun _ => ⟨hbV, hUV⟩⟩
  choose U V hU hV hbU hbV using hsep
  let W : Fin m → Set F := fun i => (⋂ j, U i j) ∩ ⋂ j : {j // j ≠ i}, V j.1 i
  have hW : ∀ i, IsOpen (W i) := fun i => (isOpen_iInter_of_finite fun j => hU i j).inter
    (isOpen_iInter_of_finite fun j => hV _ _)
  have hbW : ∀ i, (b i).range ⊆ W i := fun i =>
    subset_inter (subset_iInter fun j => hbU i j) (subset_iInter fun j => (hbV j.1 i j.2).1)
  choose f hf hcore hrange using fun i => exists_annularBand_subset o (hW i) (hbW i)
  refine ⟨f, hf, hcore, fun i j hij => ((hbV i j hij).2.mono ?_ ?_)⟩
  · exact (hrange i).trans (inter_subset_left.trans (iInter_subset _ j))
  · exact (hrange j).trans (inter_subset_right.trans (iInter_subset_of_subset ⟨i, hij⟩ subset_rfl))

variable [CompactSpace F] [ConnectedSpace F] {a : Fin m → SimpleClosedCurve (𝓡 2) F}
    {b b' : Fin m' → SimpleClosedCurve (𝓡 2) F}

/-- An isotopy of the upper family keeps the value if both ends are transverse to the lower
one. -/
theorem IsCurveValue.of_isotopy_upper {z : k} (hz : IsCurveValue E o a b z)
    {h : F → F} (hh : IsCompactlyIsotopicToId (𝓡 2) h)
    (ha : Pairwise fun i j => Disjoint (a i).range (a j).range)
    (hb : Pairwise fun i j => Disjoint (b i).range (b j).range)
    (hA : ContainsCutSystem a) (hB₀ : ContainsCutSystem b)
    (hab : ∀ i j, (a j).IsTransverse (b i)) (hab' : ∀ i j, (a j).IsTransverse (b' i))
    (hrb : ∀ i, (b' i).range = h '' (b i).range) : IsCurveValue E o a b' z := by
  obtain ⟨Φ, hΦ, -, hΦ0, hΦ1, -⟩ := hh
  obtain ⟨f, hf, hfa, hfdisj⟩ := exists_disjointBands o a ha
  obtain ⟨e, he, heb, hedisj⟩ := exists_disjointBands o b hb
  obtain rfl : (fun j => (hf j).parallel 0) = a := funext hfa
  let B : ℝ × (Fin m' → ℝ) → Fin m' → SimpleClosedCurve (𝓡 2) F := fun p i =>
    ((he i).parallel (p.2 i)).mapDiffeomorph (Φ p.1)
  have hB : ∀ i, ContMDiff 𝓘(ℝ, (ℝ × (Fin m' → ℝ)) × ℝ) (𝓡 2) ∞
      fun w : (ℝ × (Fin m' → ℝ)) × ℝ => B w.1 i w.2 := fun i => by
    refine hΦ.comp (ContMDiff.prodMk ?_ ((he i).contMDiff.comp ?_))
    · exact (contDiff_fst.comp contDiff_fst).contMDiff
    · exact (contDiff_snd.prodMk
        ((contDiff_apply ℝ ℝ i).comp (contDiff_snd.comp contDiff_fst))).contMDiff
  have hBdisj : ∀ p, Pairwise fun i i' => Disjoint (B p i).range (B p i').range :=
    fun p i i' hne => by
    simp only [B, SimpleClosedCurve.range_mapDiffeomorph]
    refine (disjoint_image_iff (Φ p.1).injective).2 ((hedisj hne).mono ?_ ?_) <;>
      exact range_subset_iff.2 fun t => ⟨(t, _), rfl⟩
  have hBcut : ∀ p, ContainsCutSystem (B p) := fun p => by
    obtain rfl : (fun i => (he i).parallel 0) = b := funext heb
    exact (hB₀.parallel o he hedisj p.2).of_image (Φ p.1) fun i =>
      ⟨i, SimpleClosedCurve.range_mapDiffeomorph _ _⟩
  -- transverse members are dense
  let G : Set (ℝ × (Fin m' → ℝ)) := {p | ∀ i j, ((hf j).parallel 0).IsTransverse (B p i)}
  have hdense : ∀ (s : ℝ), ∀ U ∈ 𝓝 (s, (0 : Fin m' → ℝ)), ∃ p ∈ U, p ∈ G := by
    intro s U hU
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
    choose r hr _ htr using fun i => (he i).exists_isTransverse_parallel
      (fun j => ((hf j).parallel 0).mapDiffeomorph (Φ s).symm) hδ finite_empty
    refine ⟨(s, r), hball ?_, fun i j => ?_⟩
    · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_self, dist_pi_lt_iff hδ]
      exact ⟨hδ, fun i => by
        show dist (r i) (0 : ℝ) < δ
        rw [Real.dist_eq, sub_zero, abs_of_pos (hr i).1]
        exact (hr i).2⟩
    · refine (((htr i j).symm.mapDiffeomorph (Φ s)).of_range_eq ?_ rfl)
      simp [SimpleClosedCurve.range_mapDiffeomorph, image_image]
  -- the common value near a time
  choose U hU hval using fun s => exists_nhds_isCurveValue_eq (E := E) o hf hfdisj
    B hB (s, (0 : Fin m' → ℝ)) hBdisj hA hBcut
  have hV : ∀ s, ∃ v, ∀ p ∈ U s, p ∈ G →
      IsCurveValue E o (fun j => (hf j).parallel 0) (B p) v := fun s => by
    obtain ⟨p₀, hp₀, hG₀⟩ := hdense s _ (hU s)
    obtain ⟨v, hv⟩ := exists_isCurveValue (E := E) o ha (hBdisj p₀) hG₀
    refine ⟨v, fun p hp hG => ?_⟩
    obtain ⟨w, hw⟩ := exists_isCurveValue (E := E) o ha (hBdisj p) hG
    obtain rfl : w = v := hval s p hp p₀ hp₀ hG hG₀ w v hw hv
    exact hw
  choose v hv using hV
  have hloc : IsLocallyConstant v := (IsLocallyConstant.iff_eventually_eq v).2 fun s => by
    have hs : ∀ᶠ s' : ℝ in 𝓝 s, U s ∈ 𝓝 (s', (0 : Fin m' → ℝ)) :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually
        (eventually_mem_nhds_iff.2 (hU s))
    filter_upwards [hs] with s' hs'
    obtain ⟨p, hp, hG⟩ := hdense s' _ (inter_mem hs' (hU s'))
    exact (hv s' p hp.2 hG).unique (hv s p hp.1 hG)
  have h0 : B (0, 0) = b := funext fun i => by
    refine SimpleClosedCurve.ext_toFun (funext fun t => ?_)
    show Φ 0 ((he i).parallel 0 t) = b i t
    rw [hΦ0, heb]
  have h1 : ∀ i, (B (1, 0) i).range = (b' i).range := fun i => by
    show (((he i).parallel 0).mapDiffeomorph (Φ 1)).range = _
    rw [SimpleClosedCurve.range_mapDiffeomorph, hrb i, hΦ1, heb]
  have hz0 : z = v 0 := hz.unique (h0 ▸ hv 0 (0, 0) (mem_of_mem_nhds (hU 0))
    fun i j => by rw [h0]; exact hab i j)
  have hG1 : ((1 : ℝ), (0 : Fin m' → ℝ)) ∈ G := fun i j => (hab' i j).of_range_eq rfl (h1 i)
  have hz1 := hv 1 (1, 0) (mem_of_mem_nhds (hU 1)) hG1
  rw [hz0, hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ 0) (mem_univ 1)]
  exact hz1.congr_range hG1 (fun j => rfl) fun i => (h1 i).symm

/-- An isotopy of the lower family keeps the value if both ends are transverse to the upper
one. -/
theorem IsCurveValue.of_isotopy_lower {z : k} {a' : Fin m → SimpleClosedCurve (𝓡 2) F}
    (hz : IsCurveValue E o a b z) {h : F → F} (hh : IsCompactlyIsotopicToId (𝓡 2) h)
    (ha : Pairwise fun i j => Disjoint (a i).range (a j).range)
    (hb : Pairwise fun i j => Disjoint (b i).range (b j).range)
    (hA : ContainsCutSystem a) (hB : ContainsCutSystem b)
    (hab : ∀ i j, (a j).IsTransverse (b i)) (hab' : ∀ i j, (a' j).IsTransverse (b i))
    (hra : ∀ j, (a' j).range = h '' (a j).range) : IsCurveValue E o a' b z := by
  have ho := hh.isOrientationPreserving (o := o)
  obtain ⟨Φ, hΦ, hΦs, hΦ0, hΦ1, K, hK, hout⟩ := hh
  subst hΦ1
  set φ := Φ 1
  have hinv : IsCompactlyIsotopicToId (𝓡 2) φ.symm := by
    refine ⟨fun t => (Φ t).symm, hΦs, hΦ, fun x => ?_, rfl, K, hK, fun t x hx => ?_⟩
    · exact (Φ 0).injective (((Φ 0).apply_symm_apply x).trans (hΦ0 x).symm)
    · exact (Φ t).injective (((Φ t).apply_symm_apply x).trans (hout t x hx).symm)
  have hab'' : ∀ i j, (a j).IsTransverse ((b i).mapDiffeomorph φ.symm) := fun i j =>
    ((hab' i j).mapDiffeomorph φ.symm).of_range_eq (by
      rw [SimpleClosedCurve.range_mapDiffeomorph, hra, image_image]
      simp) rfl
  have hz' := (hz.of_isotopy_upper hinv ha hb hA hB hab hab'' fun i =>
    SimpleClosedCurve.range_mapDiffeomorph _ _).mapDiffeomorph φ ho
  refine hz'.congr_range (fun i j => (hab'' i j).mapDiffeomorph φ)
    (fun j => by rw [SimpleClosedCurve.range_mapDiffeomorph, hra]) fun i => ?_
  rw [SimpleClosedCurve.range_mapDiffeomorph, SimpleClosedCurve.range_mapDiffeomorph, image_image]
  simp

end Canon.CodeValue

end

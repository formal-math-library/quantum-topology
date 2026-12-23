/-
The double of a bordered surface as a smooth surface cut along smooth curves.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Surface.CurveSmoothing
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.TopManifold.Double
import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.Band
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSides
import Canon.Other.Proofs.Lemmas.Manifold.Surface.GroupIso.Domain
import Canon.Surface.Basic.Witnesses.TorusNotSphere
import Canon.Surface.ConjugacyProblem.Proofs.Double.Fold

/-!
# A smooth model of the double

The boundary circles of a surface become smooth simple closed curves in a suitable model of the
double, and the first copy is then a smooth surface with boundary.

* `NormalSurfaces.Conjugacy.exists_smoothCurves`: the smooth curves in the standard surface.
* `NormalSurfaces.Conjugacy.exists_band_above`: bands about the curves between two halves.
* `NormalSurfaces.Conjugacy.exists_smoothModel`: in addition the surface itself is smooth.
-/

open Set Function Topology TopManifold
open scoped Manifold ContDiff

namespace NormalSurfaces.Conjugacy

/-- Disjoint circles of a closed surface of genus `G` become smooth in the standard one. -/
theorem exists_smoothCurves {D : Type*} [TopologicalSpace D] [CompactSpace D] {G : ℕ}
    (hD : Surface.IsOfType D G 0 0) {k : ℕ} (d : Fin k → C(Circle, D))
    (hinj : ∀ i, Injective (d i))
    (hdisj : Pairwise fun i i' => Disjoint (range (d i)) (range (d i'))) :
    ∃ (e : D ≃ₜ Surface.standard G)
      (x : Fin k → Canon.SimpleClosedCurve (𝓡 2) (Surface.standard G)),
      ∀ i, (x i).range = e '' range (d i) := by
  obtain ⟨e₀⟩ := hD.nonempty_homeomorph_standard
  have : CompactSpace (Surface.standard G) := e₀.compactSpace
  suffices h : ∀ s : Finset (Fin k), ∃ e : D ≃ₜ Surface.standard G, ∀ i ∈ s,
      ∃ x : Canon.SimpleClosedCurve (𝓡 2) (Surface.standard G), x.range = e '' range (d i) by
    obtain ⟨e, he⟩ := h Finset.univ
    choose x hx using fun i => he i (Finset.mem_univ i)
    exact ⟨e, x, hx⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨e₀, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert a s ha ih =>
    obtain ⟨e, he⟩ := ih
    let P : Set (Surface.standard G) := ⋃ i ∈ s, e '' range (d i)
    have hP : IsClosed P := (s.finite_toSet.isCompact_biUnion fun i _ =>
      (isCompact_range (d i).continuous).image e.continuous).isClosed
    have hC : Surface.IsSimpleClosedCurve (e '' range (d a)) :=
      ⟨e ∘ d a, ((e.continuous.comp (d a).continuous).isClosedEmbedding
        (e.injective.comp (hinj a))).isEmbedding, range_comp e (d a)⟩
    have hCP : Disjoint (e '' range (d a)) P := disjoint_iUnion₂_right.2 fun i hi =>
      disjoint_image_of_injective e.injective (hdisj fun h => ha (h ▸ hi))
    obtain ⟨x, Ψ, -, -, hfix, hx⟩ := Surface.exists_isotopy_image_eq_smooth hP hC hCP
    refine ⟨e.trans (Ψ 1), fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ⟨x, by rw [← hx, image_image]; rfl⟩
    · obtain ⟨y, hy⟩ := he i hi
      refine ⟨y, hy.trans (image_congr fun p hp => ?_)⟩
      exact (hfix 1 (e p) (mem_biUnion hi (mem_image_of_mem e hp))).symm

variable {F D : Type*} [TopologicalSpace F] [TopologicalSpace D] {j₁ j₂ : F → D}

/-- The interior of the first copy lies off the second one and is dense in the first. -/
theorem range_subset_closure_compl (hF : IsTopologicalManifold 2 F)
    (hj : IsGluedDouble 2 j₁ j₂) : range j₁ ⊆ closure (range j₂)ᶜ := by
  rintro _ ⟨x, rfl⟩
  refine map_mem_closure hj.1.continuous
    (dense_compl_boundary_of_forall_exists_chart hF.exists_halfSpace_chart x) ?_
  rintro y hy ⟨z, hz⟩
  exact hy ((hj.2.2.2 y z).1 hz.symm).2

/-- About each curve of the common part of two closed halves there is a band which lies above
in the first half. -/
theorem exists_band_above {G k : ℕ}
    {x : Fin k → Canon.SimpleClosedCurve (𝓡 2) (Surface.standard G)}
    (hxd : Pairwise fun i i' => Disjoint (x i).range (x i').range)
    {L R : Set (Surface.standard G)} (hL : IsClosed L) (hR : IsClosed R) (hLR : L ∪ R = univ)
    (hcap : L ∩ R = ⋃ i, (x i).range) (hclL : L ⊆ closure Rᶜ) (hclR : R ⊆ closure Lᶜ) (i : Fin k) :
    ∃ b : ℝ × ℝ → Surface.standard G, Canon.IsAnnularBand (𝓡 2) b ∧
      (∀ t, b (t, 0) = x i t) ∧ b '' (univ ×ˢ Ioi 0) ⊆ Rᶜ ∧ b '' (univ ×ˢ Iio 0) ⊆ Lᶜ := by
  classical
  have hU : IsClosed (⋃ j ∈ {j | j ≠ i}, (x j).range) :=
    ((Set.toFinite _).isCompact_biUnion fun j _ => (x j).isCompact_range).isClosed
  obtain ⟨b, hb, hcore, hbU⟩ := (x i).exists_band_subset
    (Surface.standardOrientation G).toOther hU.isOpen_compl (fun q hq hq' => by
      obtain ⟨j, hji, hqj⟩ := mem_iUnion₂.1 hq'
      exact disjoint_left.1 (hxd (Ne.symm hji)) hq hqj)
  have hoff : ∀ {S : Set ℝ}, (0 : ℝ) ∉ S → b '' (univ ×ˢ S) ⊆ Lᶜ ∪ Rᶜ := fun h q hq => by
    rw [← compl_inter, hcap, mem_compl_iff, mem_iUnion]
    rintro ⟨j, hqj⟩
    obtain rfl : j = i := by_contra fun hji =>
      hbU (image_subset_range b _ hq) (mem_iUnion₂.2 ⟨j, hji, hqj⟩)
    exact hb.image_prod_subset_compl hcore h hq hqj
  have hdLR : Disjoint Lᶜ Rᶜ := disjoint_iff_inter_eq_empty.2 (by
    rw [← compl_union, hLR, compl_univ])
  have hor : ∀ {S : Set ℝ}, IsConnected S → (0 : ℝ) ∉ S →
      b '' (univ ×ˢ S) ⊆ Lᶜ ∨ b '' (univ ×ˢ S) ⊆ Rᶜ := fun hS h =>
    isPreconnected_iff_subset_of_disjoint.1 (hb.isConnected_image_prod hS).isPreconnected
      _ _ hL.isOpen_compl hR.isOpen_compl (hoff h)
      (by rw [hdLR.inter_eq, inter_empty])
  have hnot : ∀ (A : Set (Surface.standard G)), x i 0 ∈ closure A → A ⊆ (⋃ j, (x j).range)ᶜ →
      ∀ B, Disjoint A B → b '' (univ ×ˢ Ioi 0) ⊆ B → ¬ b '' (univ ×ˢ Iio 0) ⊆ B := by
    intro A hA hAc B hAB h₁ h₂
    obtain ⟨_, ⟨⟨t, s⟩, rfl⟩, hqA⟩ := mem_closure_iff.1 hA (range b)
      hb.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap.isOpen_range ⟨(0, 0), hcore 0⟩
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · exact disjoint_left.1 hAB hqA (h₂ ⟨(t, s), ⟨trivial, hs⟩, rfl⟩)
    · exact hAc hqA (mem_iUnion.2 ⟨i, t, (hcore t).symm⟩)
    · exact disjoint_left.1 hAB hqA (h₁ ⟨(t, s), ⟨trivial, hs⟩, rfl⟩)
  have h0 : x i 0 ∈ L ∩ R := hcap ▸ mem_iUnion.2 ⟨i, 0, rfl⟩
  have hL0 : ¬ (b '' (univ ×ˢ Ioi 0) ⊆ Lᶜ ∧ b '' (univ ×ˢ Iio 0) ⊆ Lᶜ) := fun h =>
    hnot Rᶜ (hclL h0.1) (compl_subset_compl.2 (hcap ▸ inter_subset_right)) Lᶜ hdLR.symm h.1 h.2
  have hR0 : ¬ (b '' (univ ×ˢ Ioi 0) ⊆ Rᶜ ∧ b '' (univ ×ˢ Iio 0) ⊆ Rᶜ) := fun h =>
    hnot Lᶜ (hclR h0.2) (compl_subset_compl.2 (hcap ▸ inter_subset_left)) Rᶜ hdLR h.1 h.2
  rcases hor isConnected_Ioi self_notMem_Ioi, hor isConnected_Iio self_notMem_Iio with
    ⟨h₁ | h₁, h₂ | h₂⟩
  · exact absurd ⟨h₁, h₂⟩ hL0
  · refine ⟨fun q => b (q.1, -q.2), hb.comp_height contDiff_neg neg_injective
      fun s => by simp, fun t => by simpa using hcore t, ?_, ?_⟩
    · rintro _ ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩
      exact h₂ ⟨(t, -s), ⟨trivial, neg_neg_of_pos (mem_Ioi.1 hs)⟩, rfl⟩
    · rintro _ ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩
      exact h₁ ⟨(t, -s), ⟨trivial, neg_pos_of_neg (mem_Iio.1 hs)⟩, rfl⟩
  · exact ⟨b, hb, hcore, h₁, h₂⟩
  · exact absurd ⟨h₁, h₂⟩ hR0

/-- The double has a smooth model in which the boundary circles are smooth curves and the
surface is a smooth oriented surface with boundary. -/
theorem exists_smoothModel [CompactSpace F] (hF : IsTopologicalManifold 2 F)
    (hj : IsGluedDouble 2 j₁ j₂) {G : ℕ} (hD : Surface.IsOfType D G 0 0) {k : ℕ}
    (c : Fin k → C(Circle, F)) (hinj : ∀ i, Injective (c i))
    (hdisj : Pairwise fun i i' => Disjoint (range (c i)) (range (c i')))
    (hcov : ⋃ i, range (c i) = boundary 2 F) :
    ∃ (e : D ≃ₜ Surface.standard G)
      (x : Fin k → Canon.SimpleClosedCurve (𝓡 2) (Surface.standard G)) (P : Canon.MarkedSurface)
      (Φ : P.carrier ≃ₜ F), (∀ i, (x i).range = e '' range (j₁ ∘ c i)) ∧ P.marked = ∅ ∧
        ∀ p, p ∈ P.boundary ↔ Φ p ∈ boundary 2 F := by
  classical
  have : CompactSpace D := isCompact_univ_iff.1 (hj.2.2.1 ▸
    (isCompact_range hj.1.continuous).union (isCompact_range hj.2.1.continuous))
  obtain ⟨e, x, hx⟩ := exists_smoothCurves hD (fun i => ⟨j₁ ∘ c i,
    hj.1.continuous.comp (c i).continuous⟩) (fun i => hj.1.injective.comp (hinj i))
    fun i i' h => by
      simp only [ContinuousMap.coe_mk, range_comp]
      exact disjoint_image_of_injective hj.1.injective (hdisj h)
  simp only [ContinuousMap.coe_mk] at hx
  set L := e '' range j₁
  set R := e '' range j₂
  have hL : IsCompact L := (isCompact_range hj.1.continuous).image e.continuous
  have hR : IsCompact R := (isCompact_range hj.2.1.continuous).image e.continuous
  have hLR : L ∪ R = univ := by
    rw [← image_union, hj.2.2.1, image_univ, e.surjective.range_eq]
  have hcap : L ∩ R = ⋃ i, (x i).range := by
    simp_rw [L, R, hx, ← image_iUnion, ← image_inter e.injective, range_comp, ← image_iUnion,
      hcov]
    refine congrArg _ (ext fun p => ⟨?_, ?_⟩)
    · rintro ⟨⟨y, rfl⟩, z, hz⟩
      exact mem_image_of_mem _ ((hj.2.2.2 y z).1 hz.symm).2
    · rintro ⟨y, hy, rfl⟩
      exact ⟨mem_range_self y, y, (eq_of_mem_boundary hj hy).symm⟩
  have hclL : L ⊆ closure Rᶜ := by
    rw [← e.image_compl, ← e.image_closure]
    exact image_mono (range_subset_closure_compl hF hj)
  have hclR : R ⊆ closure Lᶜ := by
    rw [← e.image_compl, ← e.image_closure]
    exact image_mono (range_subset_closure_compl hF (double_symm hj))
  have hin : ∀ i, (x i).range ⊆ L ∩ R := fun i => hcap ▸ subset_iUnion (fun j => (x j).range) i
  have hxd : Pairwise fun i i' => Disjoint (x i).range (x i').range := fun i i' h => by
    simp only [hx, range_comp]
    exact disjoint_image_of_injective e.injective
      (disjoint_image_of_injective hj.1.injective (hdisj h))
  have hband := exists_band_above hxd hL.isClosed hR.isClosed hLR hcap hclL hclR
  choose b hb hcore hup hdown using hband
  have hdom : Canon.BandDomain b L := by
    refine ⟨hb, fun i q => ?_, fun q hq => ?_⟩
    · obtain ⟨t, s⟩ := q
      rcases lt_trichotomy s 0 with hs | rfl | hs
      · exact iff_of_false (hdown i ⟨(t, s), ⟨trivial, hs⟩, rfl⟩) (not_le.2 hs)
      · exact iff_of_true ((hin i ⟨t, (hcore i t).symm⟩).1) le_rfl
      · exact iff_of_true ((eq_univ_iff_forall.1 hLR _).resolve_right
          (hup i ⟨(t, s), ⟨trivial, hs⟩, rfl⟩)) hs.le
    · by_cases hqR : q ∈ R
      · obtain ⟨i, t, ht⟩ := mem_iUnion.1 (hcap ▸ ⟨hq, hqR⟩ : q ∈ ⋃ i, (x i).range)
        exact .inr ⟨i, t, (hcore i t).trans ht⟩
      · exact .inl (mem_interior.2 ⟨Rᶜ, fun p hp => (eq_univ_iff_forall.1 hLR p).resolve_right hp,
          hR.isClosed.isOpen_compl, hqR⟩)
  obtain ⟨P, Φ₀, hΦ₀⟩ := hdom.exists_markedSurface (Surface.standardOrientation G).toOther hL
  have hemb : IsEmbedding (e ∘ j₁) := e.isEmbedding.comp hj.1.isEmbedding
  let Φ : P.carrier ≃ₜ F :=
    Φ₀.trans ((Homeomorph.setCongr (range_comp e j₁).symm).trans hemb.toHomeomorph.symm)
  have hΦ : ∀ p, e (j₁ (Φ p)) = Φ₀ p := fun p =>
    congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply _)
  refine ⟨e, x, ⟨P.carrier, P.orientation, ∅⟩, Φ, hx, rfl, fun p => (hΦ₀ p).trans ?_⟩
  rw [← hΦ p, ← hcov, mem_iUnion]
  refine exists_congr fun i => ?_
  rw [← (hj.1.injective.mem_set_image (f := j₁)), ← e.injective.mem_set_image, ← range_comp j₁,
    ← hx i]
  simp only [hcore]
  exact Iff.rfl

end NormalSurfaces.Conjugacy

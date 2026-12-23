import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.TubePairing
import Canon.Other.Proofs.Lemmas.Manifold.Loop.Avoidance
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.CompactPiece
import Canon.Other.Proofs.Lemmas.Skein.LensBasis.CoreShift
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPieceLift
import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# Gluing a skein module along the complement of two spines

Let two disjoint compact sets of a three-manifold be covered by countably many smooth curves. A
linear function on the skeins of their common complement that kills the skeins vanishing off
either set extends to the skein module of the manifold: a link is shifted off the first set by
an isotopy supported near it, and the value does not depend on the shift, as two shifts differ
by an isotopy off the second set.

## Main results

* `Canon.Skein.exists_isIsotopicToIdIn_disjoint_image`
* `Canon.Skein.surjective_map_codRestrict`
* `Canon.Skein.exists_extension_of_ker_le`
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

namespace Skein

/-- Finitely many links are carried off a closed set covered by countably many curves by an
isotopy supported in any neighbourhood of the set. -/
theorem exists_isIsotopicToIdIn_disjoint_image {K W : Set M} (hK : IsClosed K) {ι : Type*}
    [Countable ι] {k : ι → ℝ → M} (hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j))
    (hKk : K ⊆ ⋃ j, range (k j)) (hW : IsOpen W) (hKW : K ⊆ W) {κ : Type*} [Finite κ]
    (L : κ → FramedLink (𝓡 3) M) :
    ∃ g, IsIsotopicToIdIn (𝓡 3) W g ∧ ∀ a, Disjoint (g '' (L a).image) K := by
  obtain ⟨g, hg, hgd⟩ := exists_isIsotopicToIdIn_disjoint_periodic hK hk hKk hW hKW
    (c := fun p : Σ a, Fin (L a).numComponents => (L p.1).curve p.2)
    (fun p => (L p.1).isFramedLinkBand.contMDiff_proj p.2)
    fun p t => congrArg Bundle.TotalSpace.proj ((L p.1).isFramedLinkBand.periodic p.2 t)
  refine ⟨g, hg, fun a => disjoint_left.2 ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
  exact (hgd ⟨a, i⟩).notMem_of_mem_left ⟨_, mem_range_self t, rfl⟩

end Skein

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] [IsManifold J ∞ N]

omit [T2Space M] in
/-- An isotopy supported in the range of a map moves the links in its range to isotopic ones. -/
lemma FramedLink.isIsotopic_of_moved [Nonempty N] {j : N → M} (hj : ContMDiff J (𝓡 3) ∞ j)
    (hji : Injective j) (hd : ∀ p, Bijective (mfderiv J (𝓡 3) j p)) {U : Set M} {h : M → M}
    (hh : IsIsotopicToIdIn (𝓡 3) U h) (hU : U ⊆ range j) {P P' : FramedLink J N}
    (hP : tangentMap J (𝓡 3) j '' P'.support =
      tangentMap (𝓡 3) (𝓡 3) h '' (tangentMap J (𝓡 3) j '' P.support)) :
    P.IsIsotopic P' := by
  obtain ⟨Φ, h₁, h₂, h₃, h₄, h₅⟩ := hh.exists_family (P.map hj hji fun p => (hd p).injective) hU
    (by rw [FramedLink.image_map]; exact image_subset_range _ _)
  refine FramedLink.isIsotopic_of_family_in_range hj hji hd ⟨h₁, h₂⟩ h₃ ?_ ?_
  · rw [← FramedLink.support_map P hj hji fun p => (hd p).injective]
    exact iUnion_congr fun i => congrArg range (funext fun t => (h₄ i t).symm)
  · rw [hP, ← FramedLink.support_map P hj hji fun p => (hd p).injective, FramedLink.support,
      image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [← range_comp]
    exact congrArg range (funext fun t => (h₅ i t).symm)

namespace Skein

variable {R : Type*} [CommRing R] {A : Rˣ} {X : Type*} [AddCommGroup X] [Module R X]
  {V : TopologicalSpace.Opens M}

/-- The value of a linear function on the skeins of an open piece at a set of framed points of
the manifold, when these are those of a link of the piece. -/
def pieceValue (F : SkeinModule (o.restrict V) R A →ₗ[R] X) (S : Set (TangentBundle (𝓡 3) M)) :
    X :=
  open scoped Classical in
  if h : ∃ P : FramedLink (𝓡 3) V,
      tangentMap (𝓡 3) (𝓡 3) (Subtype.val : V → M) '' P.support = S
  then F (SkeinModule.mk _ R A h.choose) else 0

/-- The value at the framed points of a link of the piece. -/
lemma pieceValue_eq (F : SkeinModule (o.restrict V) R A →ₗ[R] X) {P : FramedLink (𝓡 3) V}
    {S : Set (TangentBundle (𝓡 3) M)}
    (hP : tangentMap (𝓡 3) (𝓡 3) (Subtype.val : V → M) '' P.support = S) :
    pieceValue F S = F (SkeinModule.mk _ R A P) := by
  have h : ∃ P : FramedLink (𝓡 3) V,
      tangentMap (𝓡 3) (𝓡 3) (Subtype.val : V → M) '' P.support = S := ⟨P, hP⟩
  rw [pieceValue, dif_pos h]
  exact congrArg F (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq
    ((injective_tangentMap Subtype.val_injective
      (o.isOrientationPreserving_restrict V).injective_mfderiv).image_injective
      (h.choose_spec.trans hP.symm))))

omit [T2Space M] in
/-- A link inside an open piece has the framed points of a link of the piece. -/
lemma exists_image_support_eq (o : ManifoldOrientation (𝓡 3) M) {L : FramedLink (𝓡 3) M}
    (hL : L.image ⊆ V) (hne : Nonempty V) :
    ∃ P : FramedLink (𝓡 3) V,
      tangentMap (𝓡 3) (𝓡 3) (Subtype.val : V → M) '' P.support = L.support := by
  obtain ⟨P, hP⟩ := L.exists_map_eq_of_image_subset contMDiff_subtype_val Subtype.val_injective
    (fun p => (o.isOrientationPreserving_restrict V p).bijective) (hL.trans_eq Subtype.range_coe.symm)
  exact ⟨P, by rw [← hP, FramedLink.support_map]⟩

/-- All shifts of a link supported in `W` into the piece have the same value. -/
def IsShiftInvariant (F : SkeinModule (o.restrict V) R A →ₗ[R] X) (W : Set M) : Prop :=
  ∀ (L : FramedLink (𝓡 3) M) (g g' : M → M), IsIsotopicToIdIn (𝓡 3) W g →
    IsIsotopicToIdIn (𝓡 3) W g' → g '' L.image ⊆ V → g' '' L.image ⊆ V →
      pieceValue F (tangentMap (𝓡 3) (𝓡 3) g '' L.support) =
        pieceValue F (tangentMap (𝓡 3) (𝓡 3) g' '' L.support)

/-- Along a family of links, the value of a shift is constant on a short interval. -/
lemma eventually_pieceValue_eq [Nonempty V] (F : SkeinModule (o.restrict V) R A →ₗ[R] X)
    {W : Set M} {n : ℕ} {Φ : Fin n → ℝ × ℝ → TangentBundle (𝓡 3) M}
    (hΦ : FramedLink.IsSmoothFamily Φ) {g : M → M} (hg : IsIsotopicToIdIn (𝓡 3) W g) {s₀ : ℝ}
    (h₀ : g '' (hΦ.member s₀).image ⊆ V) :
    ∀ᶠ s in 𝓝 s₀, g '' (hΦ.member s).image ⊆ V ∧
      pieceValue F (tangentMap (𝓡 3) (𝓡 3) g '' (hΦ.member s).support) =
        pieceValue F (tangentMap (𝓡 3) (𝓡 3) g '' (hΦ.member s₀).support) := by
  have hm := (hg.isOrientationPreserving o).injective_mfderiv
  have hproj : ∀ i, Continuous fun q : ℝ × ℝ => g (Φ i q).proj := fun i =>
    hg.contMDiff.continuous.comp
      ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 3))
        (TangentSpace (𝓡 3) : M → Type _)).comp (hΦ.1 i).continuous)
  have hev : ∀ i, ∀ᶠ s in 𝓝 s₀, ∀ t ∈ Icc (0 : ℝ) 1, g (Φ i (s, t)).proj ∈ V := fun i =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      (hproj i).continuousAt.eventually_mem
        (V.isOpen.mem_nhds (h₀ ⟨_, FramedLink.mem_image.2 ⟨i, t, rfl⟩, rfl⟩))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hev)
  filter_upwards [ball_mem_nhds s₀ hε] with s hs
  let σ : ℝ → ℝ := fun τ => s₀ + Real.smoothTransition τ * (s - s₀)
  have hσ : ContDiff ℝ ∞ σ :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hσball : ∀ τ, dist (σ τ) s₀ < ε := fun τ => by
    rw [mem_ball, Real.dist_eq] at hs
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul,
      abs_of_nonneg (Real.smoothTransition.nonneg τ)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one τ)).trans_lt hs
  have hmem : ∀ τ, g '' (hΦ.member (σ τ)).image ⊆ V := by
    rintro τ _ ⟨x, hx, rfl⟩
    obtain ⟨i, t, ht, rfl⟩ := hΦ.mem_image_member.1 hx
    exact hball (hσball τ) i t (Ico_subset_Icc_self ht)
  have hσ1 : σ 1 = s := by simp [σ, Real.smoothTransition.one]
  have hσ0 : σ 0 = s₀ := by simp [σ, Real.smoothTransition.zero]
  refine ⟨hσ1 ▸ hmem 1, ?_⟩
  have hΨ : FramedLink.IsSmoothFamily fun i q =>
      tangentMap (𝓡 3) (𝓡 3) g (Φ i (σ q.1, q.2)) :=
    ⟨fun i => (hg.contMDiff.contMDiff_tangentMap (by simp)).comp ((hΦ.comp_time hσ).1 i),
      fun τ => ((hΦ.comp_time hσ).2 τ).map hg.contMDiff hg.injective hm⟩
  have hsupp : ∀ τ, (hΨ.member τ).support =
      tangentMap (𝓡 3) (𝓡 3) g '' (hΦ.member (σ τ)).support := fun τ => by
    simp only [FramedLink.support, FramedLink.IsSmoothFamily.member, image_iUnion, ← range_comp,
      comp_def]
  have himg : ∀ τ, (hΨ.member τ).image ⊆ V := fun τ => by
    rw [FramedLink.image, hsupp, image_image]
    rintro _ ⟨v, hv, rfl⟩
    exact hmem τ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  obtain ⟨P, hP⟩ := exists_image_support_eq o (himg 1) inferInstance
  obtain ⟨P₀, hP₀⟩ := exists_image_support_eq o (himg 0) inferInstance
  rw [pieceValue_eq F (P := P) (by rw [hP, hsupp, hσ1]),
    pieceValue_eq F (P := P₀) (by rw [hP₀, hsupp, hσ0])]
  exact congrArg F (SkeinModule.mk_eq_mk_of_isIsotopic (.symm _ _
    (FramedLink.isIsotopic_of_family_in_range contMDiff_subtype_val Subtype.val_injective
      (fun p => (o.isOrientationPreserving_restrict V p).bijective) hΨ
      (fun i q => Subtype.range_coe.symm ▸ himg q.1 (FramedLink.mem_image.2 ⟨i, q.2, rfl⟩))
      hP₀ hP)))

/-- A local model and finitely many links are moved into the complement of a closed set covered
by curves, the links by an isotopy followed by a shift. -/
lemma exists_moved_models [Nonempty V] {K W : Set M} (hV : (V : Set M) = Kᶜ) (hK : IsClosed K)
    {ι : Type*} [Countable ι] {k : ι → ℝ → M} (hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j))
    (hKk : K ⊆ ⋃ j, range (k j)) (hW : IsOpen W) (hKW : K ⊆ W)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsPositiveEmbedding o φ) {n : ℕ}
    (L : Fin n → FramedLink (𝓡 3) M) :
    ∃ (χ : EuclideanSpace ℝ (Fin 3) → V) (h : M → M) (L₁ : Fin n → FramedLink (𝓡 3) M)
      (g : M → M) (P : Fin n → FramedLink (𝓡 3) V),
      IsPositiveEmbedding (o.restrict V) χ ∧ IsIsotopicToIdIn (𝓡 3) W g ∧
      (∀ a, (L₁ a).IsIsotopic (L a) ∧ g '' (L₁ a).image ⊆ V) ∧
      (∀ a, tangentMap (𝓡 3) (𝓡 3) g '' (L₁ a).support =
        tangentMap (𝓡 3) (𝓡 3) h '' (L a).support) ∧
      (∀ a, tangentMap (𝓡 3) (𝓡 3) (Subtype.val : V → M) '' (P a).support =
        tangentMap (𝓡 3) (𝓡 3) h '' (L a).support) ∧
      ∀ (C : Set (TangentBundle (𝓡 3) M)) (S : Set (EuclideanSpace ℝ (Fin 3))) a,
        AgreesWith φ C S (L a) → AgreesWith χ (tangentMap (𝓡 3) (𝓡 3) (Subtype.val : V → M) ⁻¹'
          (tangentMap (𝓡 3) (𝓡 3) h '' C)) S (P a) := by
  obtain ⟨ψ, hψ, hbox, hloc, hψball⟩ := hφ.exists_range_subset_closedBall
  obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_null MeasureTheory.volume isOpen_univ univ_nonempty
    (hφ.measure_preimage_range_eq_zero (f := fun j p => k j p.1)
      fun j => (hk j).comp contDiff_fst.contMDiff)
  obtain ⟨m, hms, hmi, hmo, hmw, -, hmiso⟩ := hφ.exists_move w 0
  have hwK : φ w ∉ K := fun h => by
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 (hKk h)
    exact hw (mem_iUnion.2 ⟨j, (t, 0), ht⟩)
  have : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨K₀, hK₀n, hK₀c, hK₀K⟩ :=
    exists_mem_nhds_isClosed_subset (hK.isOpen_compl.mem_nhds hwK)
  obtain ⟨q, hqs, hqi, hqo, hqball, hqiso⟩ := hφ.exists_squeeze
    (hms.continuous.continuousAt.preimage_mem_nhds (hmw ▸ hK₀n) : m ⁻¹' K₀ ∈ 𝓝 (φ 0))
  have hmq : IsOrientationPreserving o o (m ∘ q) :=
    fun x => PreservesOrientationAt.comp (hmo _) (hqo x) (hms.mdifferentiableAt (by simp))
      (hqs.mdifferentiableAt (by simp))
  let L₁ := fun a => (L a).map (hms.comp hqs) (hmi.comp hqi) hmq.injective_mfderiv
  obtain ⟨g, hg, hgd⟩ := exists_isIsotopicToIdIn_disjoint_image hK hk hKk
    (hW.inter hK₀c.isOpen_compl) (subset_inter hKW fun x hx h => hK₀K h hx) L₁
  have hgo := hg.isOrientationPreserving o
  have ho : IsOrientationPreserving o o (g ∘ m ∘ q) := fun x =>
    PreservesOrientationAt.comp (hgo _) (hmq x) (hg.contMDiff.mdifferentiableAt (by simp))
      ((hms.comp hqs).mdifferentiableAt (by simp))
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (g ∘ m ∘ q) := hg.contMDiff.comp (hms.comp hqs)
  have hi : Injective (g ∘ m ∘ q) := hg.injective.comp (hmi.comp hqi)
  have hgV : ∀ a, g '' (L₁ a).image ⊆ V := fun a =>
    hV.symm ▸ subset_compl_iff_disjoint_right.2 (hgd a)
  have hL₁ : ∀ a, tangentMap (𝓡 3) (𝓡 3) g '' (L₁ a).support =
      tangentMap (𝓡 3) (𝓡 3) (g ∘ m ∘ q) '' (L a).support := fun a => by
    rw [FramedLink.support_map, ← image_comp,
      ← tangentMap_comp (hg.contMDiff.mdifferentiable (by simp))
        ((hms.comp hqs).mdifferentiable (by simp))]
  have hr : range ((g ∘ m ∘ q) ∘ ψ) ⊆ range (Subtype.val : V → M) := by
    rintro _ ⟨p, rfl⟩
    have hp : m (q (ψ p)) ∈ K₀ := hqball ⟨_, hψball ⟨p, rfl⟩, rfl⟩
    rw [Subtype.range_coe, hV]
    show g (m (q (ψ p))) ∉ K
    rw [hg.apply_eq_self fun h => h.2 hp]
    exact fun h => hK₀K hp h
  have hVb := fun p => (o.isOrientationPreserving_restrict V p).bijective
  obtain ⟨χ, hχs, hχ⟩ := exists_lift_map contMDiff_subtype_val Subtype.val_injective hVb
    (hs.comp hψ.2.1) hr
  have hLr : ∀ a, ((L a).map hs hi ho.injective_mfderiv).image ⊆ range (Subtype.val : V → M) :=
    fun a => by
      rw [Subtype.range_coe, FramedLink.image_map, image_comp]
      have := hgV a
      rwa [FramedLink.image_map] at this
  choose P hP using fun a => FramedLink.exists_map_eq_of_image_subset contMDiff_subtype_val
    Subtype.val_injective hVb _ (hLr a)
  have hPs : ∀ a, tangentMap (𝓡 3) (𝓡 3) (Subtype.val : V → M) '' (P a).support =
      tangentMap (𝓡 3) (𝓡 3) (g ∘ m ∘ q) '' (L a).support := fun a => by
    rw [← FramedLink.support_map (L a) hs hi ho.injective_mfderiv, ← hP a, FramedLink.support_map]
  refine ⟨χ, g ∘ m ∘ q, L₁, g, P, IsPositiveEmbedding.of_comp (by rw [hχ]; exact hψ.comp hs hi ho)
    hχs contMDiff_subtype_val Subtype.val_injective (o.isOrientationPreserving_restrict V),
    hg.mono inter_subset_left, fun a => ⟨?_, hgV a⟩, hL₁, hPs, fun C S a h => ?_⟩
  · refine .trans _ (((L a).map hqs hqi hqo.injective_mfderiv).map hms hmi hmo.injective_mfderiv) _
      (FramedLink.isIsotopic_of_support_eq ?_) (.trans _ _ _ (hmiso _) (hqiso _))
    rw [FramedLink.support_map, FramedLink.support_map, FramedLink.support_map,
      tangentMap_comp (hms.mdifferentiable (by simp)) (hqs.mdifferentiable (by simp)), image_comp]
  · have := AgreesWith.map_union (f := g ∘ m ∘ q) (C := ∅)
      (show AgreesWith ψ C S (L a) from ⟨by rw [hbox]; exact h.1, by rw [hloc]; exact h.2⟩)
      hψ.2.1 hs hi (by simp) (L' := (L a).map hs hi ho.injective_mfderiv)
      (by rw [FramedLink.support_map, union_empty])
    rw [union_empty, ← hP a, ← hχ] at this
    exact AgreesWith.of_map this hχs contMDiff_subtype_val Subtype.val_injective
      (o.isOrientationPreserving_restrict V).injective_mfderiv (FramedLink.support_map _ _ _ _)

/-- A linear function on the skeins of the complement of a closed set covered by curves extends
to the manifold when its values at shifts of links do not depend on the shift. -/
theorem exists_extension_of_isShiftInvariant [Nonempty V] {K W : Set M}
    (hV : (V : Set M) = Kᶜ) (hK : IsClosed K) {ι : Type*} [Countable ι] {k : ι → ℝ → M}
    (hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j)) (hKk : K ⊆ ⋃ j, range (k j)) (hW : IsOpen W)
    (hKW : K ⊆ W) {F : SkeinModule (o.restrict V) R A →ₗ[R] X} (hF : IsShiftInvariant F W) :
    ∃ G : SkeinModule o R A →ₗ[R] X, G ∘ₗ SkeinModule.map R A contMDiff_subtype_val
      Subtype.val_injective (o.isOrientationPreserving_restrict V) = F := by
  have hex : ∀ L : FramedLink (𝓡 3) M, ∃ g, IsIsotopicToIdIn (𝓡 3) W g ∧ g '' L.image ⊆ V :=
    fun L => by
      obtain ⟨g, hg, hd⟩ := exists_isIsotopicToIdIn_disjoint_image hK hk hKk hW hKW
        fun _ : Unit => L
      exact ⟨g, hg, hV.symm ▸ subset_compl_iff_disjoint_right.2 (hd ())⟩
  choose sh hsh hshV using hex
  let r := fun L : FramedLink (𝓡 3) M =>
    pieceValue F (tangentMap (𝓡 3) (𝓡 3) (sh L) '' L.support)
  have hr : ∀ (L : FramedLink (𝓡 3) M) g, IsIsotopicToIdIn (𝓡 3) W g → g '' L.image ⊆ V →
      r L = pieceValue F (tangentMap (𝓡 3) (𝓡 3) g '' L.support) :=
    fun L g hg hgV => hF L _ g (hsh L) hg (hshV L) hgV
  have hcongr : ∀ L L' : FramedLink (𝓡 3) M, L.support = L'.support → r L = r L' := fun L L' e => by
    rw [hr L _ (hsh L') (by rw [FramedLink.image, e]; exact hshV L'), e]
  have hiso : ∀ L L' : FramedLink (𝓡 3) M, L.IsIsotopic L' → r L = r L' := by
    intro L L' h
    obtain ⟨e, b, Φ, hΦs, hb, h0, h1⟩ := FramedLink.isIsotopic_iff_isotopyStep.1 h
    have hΦ : FramedLink.IsSmoothFamily Φ := ⟨hΦs, hb⟩
    have hloc : IsLocallyConstant fun s : ℝ => r (hΦ.member s) := by
      refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun s₀ => ?_
      filter_upwards [eventually_pieceValue_eq F hΦ (hsh _) (hshV (hΦ.member s₀))] with s hs
      show r _ = r _
      rw [hr _ _ (hsh (hΦ.member s₀)) hs.1, hs.2]
    have e0 : (hΦ.member 0).support = L.support := iUnion_congr fun i =>
      congrArg range (funext fun t => h0 i t)
    have e1 : (hΦ.member 1).support = L'.support := by
      rw [FramedLink.support, FramedLink.support,
        ← e.surjective.iUnion_comp fun j => range (L'.band j)]
      refine iUnion_congr fun i => ?_
      show range (fun t => Φ i (1, t)) = range (L'.band (e i))
      rw [show (fun t => Φ i (1, t)) =
        L'.band (e i) ∘ fun t => if b i then -t else t from funext fun t => h1 i t]
      refine Surjective.range_comp (fun t => ⟨if b i then -t else t, ?_⟩) _
      split_ifs <;> simp
    rw [← hcongr _ _ e0, ← hcongr _ _ e1]
    exact hloc.apply_eq_of_preconnectedSpace 0 1
  have hmove : ∀ {φ : EuclideanSpace ℝ (Fin 3) → M}, IsPositiveEmbedding o φ → ∀ {n : ℕ}
      (L : Fin n → FramedLink (𝓡 3) M), ∃ (χ : EuclideanSpace ℝ (Fin 3) → V) (h : M → M)
        (P : Fin n → FramedLink (𝓡 3) V), IsPositiveEmbedding (o.restrict V) χ ∧
        (∀ a, r (L a) = F (SkeinModule.mk _ R A (P a))) ∧
        (∀ a, tangentMap (𝓡 3) (𝓡 3) (Subtype.val : V → M) '' (P a).support =
          tangentMap (𝓡 3) (𝓡 3) h '' (L a).support) ∧
        ∀ C S a, AgreesWith φ C S (L a) → AgreesWith χ
          (tangentMap (𝓡 3) (𝓡 3) (Subtype.val : V → M) ⁻¹'
            (tangentMap (𝓡 3) (𝓡 3) h '' C)) S (P a) := by
    intro φ hφ n L
    obtain ⟨χ, h, L₁, g, P, hχ, hg, hL₁, hgh, hP, hag⟩ :=
      exists_moved_models hV hK hk hKk hW hKW hφ L
    refine ⟨χ, h, P, hχ, fun a => ?_, hP, hag⟩
    rw [← hiso _ _ (hL₁ a).1, hr _ g hg (hL₁ a).2, hgh a, pieceValue_eq F (hP a)]
  refine ⟨SkeinModule.lift r (fun L L' h => hiso L L' (.rel _ _ h)) ?_ ?_,
    SkeinModule.hom_ext fun P => ?_⟩
  · rintro L LA LB ⟨φ, C, hφ, h₀, hA, hB⟩
    obtain ⟨χ, h, P, hχ, hres, -, hag⟩ := hmove hφ ![L, LA, LB]
    have ht := congrArg F (SkeinModule.mk_kauffmanTriple (R := R) (A := A)
      ⟨χ, _, hχ, hag C _ 0 h₀, hag C _ 1 hA, hag C _ 2 hB⟩)
    rwa [map_add, map_smul, map_smul, ← hres 0, ← hres 1, ← hres 2] at ht
  · rintro L L₁ ⟨φ, hφ, h₁⟩
    obtain ⟨χ, h, P, hχ, hres, hsupp, hag⟩ := hmove hφ ![L, L₁]
    have hU := hag L.support _ 1 h₁
    rw [show L.support = (![L, L₁] 0).support from rfl, ← hsupp 0, preimage_image_eq _
      (injective_tangentMap Subtype.val_injective
        (o.isOrientationPreserving_restrict V).injective_mfderiv)] at hU
    have ht := congrArg F (SkeinModule.mk_trivialCircleExtension (R := R) (A := A) ⟨χ, hχ, hU⟩)
    rwa [map_smul, ← hres 0, ← hres 1] at ht
  · rw [LinearMap.comp_apply, SkeinModule.map_mk, SkeinModule.lift_mk,
      hr _ id IsIsotopicToIdIn.id ?_, pieceValue_eq F (P := P) ?_]
    · rw [tangentMap_id, image_id, FramedLink.support_map]
    · rw [image_id, FramedLink.image_map]
      rintro _ ⟨x, -, rfl⟩
      exact x.2

variable {oN : ManifoldOrientation J N} {j : N → M}

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] [FiniteDimensional ℝ E'] [J.Boundaryless] [T2Space N]
  [IsManifold J ∞ N] in
/-- A smooth map into an open piece is smooth as a map to the piece. -/
lemma contMDiff_codRestrictOpens (hj : ContMDiff J (𝓡 3) ∞ j) (V : TopologicalSpace.Opens M)
    (hjV : ∀ x, j x ∈ V) : ContMDiff J (𝓡 3) ∞ fun x => (⟨j x, hjV x⟩ : V) :=
  (ContMDiff.subtypeVal_comp_iff V _).1 hj

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] in
/-- An injective map into an open piece is injective as a map to the piece. -/
lemma injective_codRestrictOpens (hji : Injective j) (hjV : ∀ x, j x ∈ V) :
    Injective fun x => (⟨j x, hjV x⟩ : V) :=
  fun _ _ h => hji (congrArg Subtype.val h)

omit [T2Space N] in
/-- When a map covers an open piece but a closed set covered by curves, every skein of the piece
comes from it. -/
theorem surjective_map_codRestrict [Nonempty N] [Nonempty V] (hj : ContMDiff J (𝓡 3) ∞ j)
    (hji : Injective j) (ho : IsOrientationPreserving oN o j) (hjV : ∀ x, j x ∈ V)
    {K : Set M} (hK : IsClosed K) (hKV : K ⊆ V) {ι : Type*} [Countable ι] {k : ι → ℝ → M}
    (hk : ∀ a, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k a)) (hKk : K ⊆ ⋃ a, range (k a))
    (hrange : (V : Set M) \ K ⊆ range j) :
    Surjective (SkeinModule.map R A (contMDiff_codRestrictOpens hj V hjV)
      (injective_codRestrictOpens hji hjV) (ho.codRestrict hj V hjV)) := by
  intro x
  induction x using SkeinModule.induction_on with
  | h0 => exact ⟨0, map_zero _⟩
  | hadd x y hx hy => exact hx.elim fun a ha => hy.elim fun b hb => ⟨a + b, by simp [ha, hb]⟩
  | hmk r L =>
    have hVo := o.isOrientationPreserving_restrict V
    set L' := L.map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective hVo.injective_mfderiv
    obtain ⟨g, hg, hd⟩ := exists_isIsotopicToIdIn_disjoint_image hK hk hKk V.isOpen hKV
      fun _ : Unit => L'
    have hgo := (hg.isOrientationPreserving o).injective_mfderiv
    obtain ⟨P, hP⟩ := (L'.map hg.contMDiff hg.injective hgo).exists_map_eq_of_image_subset hj hji
      (fun p => (ho p).bijective) (by
        rw [FramedLink.image_map]
        refine fun y hy => hrange ⟨?_, (hd ()).notMem_of_mem_left hy⟩
        obtain ⟨z, hz, rfl⟩ := hy
        obtain ⟨z, -, rfl⟩ := (FramedLink.image_map L _ _ _).subset hz
        exact hg.mapsTo z.2)
    refine ⟨r • SkeinModule.mk oN R A P, ?_⟩
    rw [map_smul, SkeinModule.map_mk]
    refine congrArg (r • ·) (SkeinModule.mk_eq_mk_of_isIsotopic (.symm _ _
      (FramedLink.isIsotopic_of_moved contMDiff_subtype_val Subtype.val_injective
        (fun p => (hVo p).bijective) hg Subtype.range_coe.symm.subset ?_)))
    rw [FramedLink.support_map, ← image_comp,
      ← tangentMap_comp (contMDiff_subtype_val.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0))
        ((contMDiff_codRestrictOpens hj V hjV).mdifferentiable (by simp)),
      show (Subtype.val : V → M) ∘ (fun x => (⟨j x, hjV x⟩ : V)) = j from rfl,
      ← FramedLink.support_map P hj hji fun p => (ho p).bijective.injective, hP,
      FramedLink.support_map, FramedLink.support_map]

omit [T2Space N] in
/-- A linear function on the skeins of the common complement of two disjoint compact sets covered
by curves extends to the manifold when it kills the skeins that vanish off either set. -/
theorem exists_extension_of_ker_le [Nonempty N] (hj : ContMDiff J (𝓡 3) ∞ j) (hji : Injective j)
    (ho : IsOrientationPreserving oN o j) {K K' : Set M} (hK : IsCompact K) (hK' : IsCompact K')
    (hd : Disjoint K K') {ι : Type*} [Countable ι] {k : ι → ℝ → M}
    (hk : ∀ a, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k a)) (hcov : K ∪ K' ⊆ ⋃ a, range (k a))
    (hrange : range j = (K ∪ K')ᶜ) {V V' : TopologicalSpace.Opens M} (hV : (V : Set M) = Kᶜ)
    (hV' : (V' : Set M) = K'ᶜ) (hjV : ∀ x, j x ∈ V) (hjV' : ∀ x, j x ∈ V')
    (φ : SkeinModule oN R A →ₗ[R] X)
    (hker : LinearMap.ker (SkeinModule.map R A (contMDiff_codRestrictOpens hj V hjV)
      (injective_codRestrictOpens hji hjV) (ho.codRestrict hj V hjV)) ≤ LinearMap.ker φ)
    (hker' : LinearMap.ker (SkeinModule.map R A (contMDiff_codRestrictOpens hj V' hjV')
      (injective_codRestrictOpens hji hjV') (ho.codRestrict hj V' hjV')) ≤ LinearMap.ker φ) :
    ∃ F : SkeinModule o R A →ₗ[R] X, F ∘ₗ SkeinModule.map R A hj hji ho = φ := by
  obtain ⟨x₀⟩ := ‹Nonempty N›
  have : Nonempty V := ⟨⟨_, hjV x₀⟩⟩
  have : Nonempty V' := ⟨⟨_, hjV' x₀⟩⟩
  obtain ⟨W, W', hW, hW', hKW, hK'W, hWW⟩ := SeparatedNhds.of_isCompact_isCompact hK hK' hd
  have hWV' : W ⊆ V' := hV'.symm ▸ fun x hx hx' => hWW.notMem_of_mem_left hx (hK'W hx')
  have hW'V : W' ⊆ V := hV.symm ▸ fun x hx hx' => hWW.notMem_of_mem_left (hKW hx') hx
  set f := SkeinModule.map R A (contMDiff_codRestrictOpens hj V hjV)
    (injective_codRestrictOpens hji hjV) (ho.codRestrict hj V hjV) with hf
  have hsurj : Surjective f := surjective_map_codRestrict hj hji ho hjV hK'.isClosed
    (hK'W.trans hW'V) hk (subset_union_right.trans hcov) fun x hx => by
      rw [hrange, mem_compl_iff, mem_union, not_or]
      exact ⟨hV.subset hx.1, hx.2⟩
  set F₁ : SkeinModule (o.restrict V) R A →ₗ[R] X :=
    ((LinearMap.ker f).liftQ φ hker) ∘ₗ (f.quotKerEquivOfSurjective hsurj).symm.toLinearMap
  have hF₁ : ∀ x, F₁ (f x) = φ x := fun x => by
    have : (f.quotKerEquivOfSurjective hsurj).symm (f x) = Submodule.Quotient.mk x :=
      (LinearEquiv.symm_apply_eq _).2 rfl
    simp [F₁, this]
  have hF : IsShiftInvariant F₁ W := by
    intro L g g' hg hg' hgV hgV'
    obtain ⟨h, hh, hhd⟩ := exists_isIsotopicToIdIn_disjoint_image hK'.isClosed hk
      (subset_union_right.trans hcov) hW' hK'W fun _ : Unit => L
    have hhm := (hh.isOrientationPreserving o).injective_mfderiv
    set Lh := L.map hh.contMDiff hh.injective hhm
    have hLhV' : Lh.image ⊆ V' := by
      rw [FramedLink.image_map, hV']
      exact subset_compl_iff_disjoint_right.2 (hhd ())
    obtain ⟨Q, hQ⟩ := exists_image_support_eq o hLhV' inferInstance
    have hVb := fun p => (o.isOrientationPreserving_restrict V p).bijective
    have hV'b := fun p => (o.isOrientationPreserving_restrict V' p).bijective
    -- a shift carries the same value as its further shift off the second set
    have key : ∀ u, IsIsotopicToIdIn (𝓡 3) W u → u '' L.image ⊆ V →
        ∃ P : FramedLink J N,
          pieceValue F₁ (tangentMap (𝓡 3) (𝓡 3) u '' L.support) = φ (SkeinModule.mk oN R A P) ∧
          Q.IsIsotopic (P.map (contMDiff_codRestrictOpens hj V' hjV') (injective_codRestrictOpens hji hjV')
            (ho.codRestrict hj V' hjV').injective_mfderiv) := by
      intro u hu huV
      have hum := (hu.isOrientationPreserving o).injective_mfderiv
      have hcomm : h ∘ u = u ∘ h := funext fun x => by
        show h (u x) = u (h x)
        by_cases hx : x ∈ W
        · rw [hh.apply_eq_self (hWW.notMem_of_mem_left (hu.mapsTo hx)),
            hh.apply_eq_self (hWW.notMem_of_mem_left hx)]
        · rw [hu.apply_eq_self hx]
          by_cases hx' : x ∈ W'
          · rw [hu.apply_eq_self (hWW.notMem_of_mem_right (hh.mapsTo hx'))]
          · rw [hh.apply_eq_self hx', hu.apply_eq_self hx]
      obtain ⟨P₀, hP₀⟩ := exists_image_support_eq o
        (L := L.map hu.contMDiff hu.injective hum) (V := V) (by rwa [FramedLink.image_map])
        inferInstance
      rw [FramedLink.support_map] at hP₀
      obtain ⟨P, hP⟩ := (Lh.map hu.contMDiff hu.injective hum).exists_map_eq_of_image_subset hj hji
        (fun p => (ho p).bijective) (by
          rw [hrange, compl_union, FramedLink.image_map, FramedLink.image_map, subset_inter_iff]
          refine ⟨?_, ?_⟩
          · rw [← image_comp, ← hcomm, image_comp]
            rintro _ ⟨y, hy, rfl⟩ hhy
            have hfix : h (h y) = h y :=
              hh.apply_eq_self (hWW.notMem_of_mem_left (hKW hhy))
            exact hV.subset (huV hy) (hh.injective hfix ▸ hhy)
          · rintro _ ⟨y, hy, rfl⟩ huy
            have hfix : u (u y) = u y :=
              hu.apply_eq_self (hWW.notMem_of_mem_right (hK'W huy))
            exact (hhd ()).notMem_of_mem_left hy (hu.injective hfix ▸ huy))
      have hPs : tangentMap J (𝓡 3) j '' P.support = tangentMap (𝓡 3) (𝓡 3) u ''
          (tangentMap (𝓡 3) (𝓡 3) h '' L.support) := by
        rw [← FramedLink.support_map L hh.contMDiff hh.injective hhm,
          ← FramedLink.support_map Lh hu.contMDiff hu.injective hum, ← hP, FramedLink.support_map]
      have hval : ∀ (U : TopologicalSpace.Opens M) (hjU : ∀ x, j x ∈ U),
          tangentMap (𝓡 3) (𝓡 3) (Subtype.val : U → M) '' (P.map
            (contMDiff_codRestrictOpens hj U hjU) (injective_codRestrictOpens hji hjU)
            (ho.codRestrict hj U hjU).injective_mfderiv).support =
            tangentMap J (𝓡 3) j '' P.support := fun U hjU => by
        rw [FramedLink.support_map, ← image_comp,
          ← tangentMap_comp (contMDiff_subtype_val.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0))
            ((contMDiff_codRestrictOpens hj U hjU).mdifferentiable (by simp))]
        rfl
      refine ⟨P, ?_, FramedLink.isIsotopic_of_moved contMDiff_subtype_val Subtype.val_injective
        hV'b hu (hWV'.trans Subtype.range_coe.symm.subset) ?_⟩
      · rw [pieceValue_eq F₁ hP₀, ← hF₁, hf, SkeinModule.map_mk]
        refine congrArg F₁ (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_moved
          contMDiff_subtype_val Subtype.val_injective hVb hh
          (hW'V.trans Subtype.range_coe.symm.subset) ?_))
        rw [hval, hPs, hP₀, ← image_comp, ← image_comp,
          ← tangentMap_comp (hu.contMDiff.mdifferentiable (by simp))
            (hh.contMDiff.mdifferentiable (by simp)),
          ← tangentMap_comp (hh.contMDiff.mdifferentiable (by simp))
            (hu.contMDiff.mdifferentiable (by simp)), hcomm]
      · rw [hval, hPs, hQ, FramedLink.support_map]
    obtain ⟨P, e, hi⟩ := key g hg hgV
    obtain ⟨P', e', hi'⟩ := key g' hg' hgV'
    rw [e, e', ← sub_eq_zero, ← map_sub]
    refine hker' ?_
    rw [LinearMap.mem_ker, map_sub, SkeinModule.map_mk, SkeinModule.map_mk,
      SkeinModule.mk_eq_mk_of_isIsotopic (.trans _ _ _ (.symm _ _ hi) hi'), sub_self]
  obtain ⟨G, hG⟩ := exists_extension_of_isShiftInvariant hV hK.isClosed hk
    (subset_union_left.trans hcov) hW hKW hF
  refine ⟨G, SkeinModule.hom_ext fun P => ?_⟩
  rw [← hF₁, ← hG, hf, LinearMap.comp_apply, LinearMap.comp_apply, SkeinModule.map_mk,
    SkeinModule.map_mk, SkeinModule.map_mk]
  refine congrArg G (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_))
  rw [FramedLink.support_map, FramedLink.support_map, FramedLink.support_map, ← image_comp,
    ← tangentMap_comp (contMDiff_subtype_val.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0))
      ((contMDiff_codRestrictOpens hj V hjV).mdifferentiable (by simp))]
  rfl

end Skein

end Canon

end

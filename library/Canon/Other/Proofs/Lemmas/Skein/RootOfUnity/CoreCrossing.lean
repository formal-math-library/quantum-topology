import Canon.Other.Proofs.Lemmas.Skein.Homotopy.CrossingSwitch
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CoreTips
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CrossingNormalForm
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy

/-!
# A link crossing the core

A linear functional on the skeins off the core that satisfies the relations of filling the core
back in takes one value on two links that differ by passing through the core in a ball.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.SolidTorus

open Skein (modelBox bend vertical)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {τ : Circle × ℂ → M}
  {R : Type*} [CommRing R] {A : Rˣ} {W : Type*} [AddCommGroup W] [Module R W]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A link beside another one that runs along the second axis of a ball crosses that axis by a
strand over or under the centre and meets the other nowhere in the ball. -/
lemma holdsArc_of_agreesWith {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : Topology.IsOpenEmbedding φ)
    {C : Set (TangentBundle I M)} {σ : ℝ} (hσ : |σ| = 1) {L K : FramedLink I M}
    {hd : Disjoint L.image K.image}
    (h : Skein.AgreesWith φ C ({p | p 1 = 0 ∧ p 2 = σ * bend (p 0 ^ 2)} ∪ {p | p 0 = 0 ∧ p 2 = 0})
      (L.union K hd))
    (hL : φ ((σ * bend 0) • vertical) ∈ L.image) (hK : φ 0 ∈ K.image) :
    HoldsArc (φ '' modelBox) (C \ K.support) 1
        (fun x => tangentMap (𝓡 3) I φ ⟨levelPoint (x, σ * bend (x ^ 2)), vertical⟩) L ∧
      (∀ y : ℝ, |y| < 1 → φ (EuclideanSpace.single 1 y) ∈ K.image) ∧
      (∀ x : ℝ, |x| ≤ 1 → φ (levelPoint (x, σ * bend (x ^ 2))) ∈ L.image) ∧
      ∀ q : ℝ × ℝ, |q.1| < 1 → |q.2| < 1 → φ (levelPoint q) ∈ K.image → q = 0 := by
  obtain ⟨hdisj, hsupp⟩ := h
  rw [FramedLink.support_union] at hsupp
  have hb : ∀ x, |σ * bend x| < 1 := fun x => by
    rw [abs_mul, hσ, one_mul, abs_of_nonneg (Skein.bend_nonneg _)]
    linarith [Skein.bend_le x]
  -- a connected piece of the model lies in one of the links
  have hconn : ∀ c : ℝ → EuclideanSpace ℝ (Fin 3), Continuous c →
      (∀ x ∈ Ioo (-1 : ℝ) 1, c x ∈ ({p | p 1 = 0 ∧ p 2 = σ * bend (p 0 ^ 2)} ∪
        {p | p 0 = 0 ∧ p 2 = 0} : Set (EuclideanSpace ℝ (Fin 3))) ∧ c x ∈ modelBox) →
      ∀ {P Q : FramedLink I M}, P.support ∪ Q.support = L.support ∪ K.support →
        Disjoint P.image Q.image → φ (c 0) ∈ P.image →
        ∀ x ∈ Ioo (-1 : ℝ) 1, φ (c x) ∈ P.image := by
    intro c hc hcm P Q he hPQ h0 x hx
    have hsub : φ ∘ c '' Ioo (-1) 1 ⊆ P.image ∪ Q.image := by
      rintro - ⟨y, hy, rfl⟩
      show φ (c y) ∈ TotalSpace.proj '' P.support ∪ TotalSpace.proj '' Q.support
      rw [← image_union, he, hsupp]
      exact ⟨_, Or.inr ⟨c y, hcm y hy, rfl⟩, rfl⟩
    refine (hsub ⟨x, hx, rfl⟩).resolve_right fun hQ => ?_
    obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1
      (isPreconnected_Ioo.image _ (hφ.continuous.comp hc).continuousOn) _ _
      (FramedLink.isCompact_image P).isClosed (FramedLink.isCompact_image Q).isClosed hsub
      ⟨_, ⟨0, by norm_num, rfl⟩, h0⟩ ⟨_, ⟨x, hx, rfl⟩, hQ⟩
    exact hPQ.notMem_of_mem_left hz hz'
  have haxis : ∀ y ∈ Ioo (-1 : ℝ) 1, φ (EuclideanSpace.single 1 y) ∈ K.image := fun y hy =>
    hconn (fun y => EuclideanSpace.single 1 y)
      (((continuous_id (X := ℝ)).smul (continuous_const (y := EuclideanSpace.single (1 : Fin 3)
        (1 : ℝ)))).congr fun y => by ext k; simp)
      (fun x hx => ⟨Or.inr (by simp), by simpa [modelBox, Fin.forall_fin_succ] using abs_lt.2 hx⟩)
      (P := K) (Q := L) (union_comm _ _) hd.symm
      (by rwa [show (EuclideanSpace.single 1 (0 : ℝ) : EuclideanSpace ℝ (Fin 3)) = 0 by simp]) y hy
  have harc : ∀ x ∈ Ioo (-1 : ℝ) 1, φ (levelPoint (x, σ * bend (x ^ 2))) ∈ L.image := fun x hx =>
    hconn (fun x => levelPoint (x, σ * bend (x ^ 2)))
      (contDiff_levelPoint.continuous.comp (by fun_prop))
      (fun x hx => ⟨Or.inl (by simp [levelPoint]),
        levelPoint_mem_modelBox.2 ⟨abs_lt.2 hx, hb _⟩⟩)
      (P := L) (Q := K) rfl hd (by
        rwa [show levelPoint ((0 : ℝ), σ * bend ((0 : ℝ) ^ 2)) = (σ * bend 0) • vertical by
          simp [levelPoint_eq]]) x hx
  -- every framed point of the model is on one of the two pieces
  have hpiece : ∀ p ∈ ({p | p 1 = 0 ∧ p 2 = σ * bend (p 0 ^ 2)} ∪ {p | p 0 = 0 ∧ p 2 = 0} :
      Set (EuclideanSpace ℝ (Fin 3))) ∩ modelBox,
      (∃ x ∈ Ioo (-1 : ℝ) 1, p = levelPoint (x, σ * bend (x ^ 2))) ∨
        ∃ y ∈ Ioo (-1 : ℝ) 1, p = EuclideanSpace.single 1 y := by
    rintro p ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hp⟩
    · refine Or.inl ⟨p 0, abs_lt.1 (hp 0), ?_⟩
      ext k
      fin_cases k <;> simp [levelPoint, h1, h2]
    · refine Or.inr ⟨p 1, abs_lt.1 (hp 1), ?_⟩
      ext k
      fin_cases k <;> simp [h1, h2]
  refine ⟨⟨hdisj.mono_left (image_mono sdiff_subset), ?_⟩, fun y hy => haxis y (abs_lt.1 hy),
    fun x hx => ?_, fun q hq1 hq2 hq => ?_⟩
  · ext z
    constructor
    · intro hz
      rcases hsupp.subset (Or.inl hz) with hC | ⟨p, hp, rfl⟩
      · exact Or.inl ⟨hC, fun hzK =>
          hd.notMem_of_mem_left (mem_image_of_mem _ hz) (mem_image_of_mem _ hzK)⟩
      · rcases hpiece p hp with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
        · exact Or.inr ⟨x, hx, rfl⟩
        · exact absurd (haxis y hy) (hd.notMem_of_mem_left (mem_image_of_mem _ hz))
    · rintro (⟨hC, hzK⟩ | ⟨x, hx, rfl⟩)
      · exact (hsupp.symm.subset (Or.inl hC)).resolve_right hzK
      · refine (hsupp.symm.subset (Or.inr ⟨levelPoint (x, σ * bend (x ^ 2)),
          ⟨Or.inl (by simp [levelPoint]), levelPoint_mem_modelBox.2 ⟨abs_lt.2 hx, hb _⟩⟩,
          rfl⟩)).resolve_right fun hzK => ?_
        exact hd.notMem_of_mem_left (harc x hx) (mem_image_of_mem _ hzK)
  · refine (((FramedLink.isCompact_image L).isClosed.preimage (hφ.continuous.comp
      (contDiff_levelPoint.continuous.comp (by fun_prop : Continuous
        fun x : ℝ => (x, σ * bend (x ^ 2)))))).closure_subset_iff.2 harc) ?_
    rw [closure_Ioo (by norm_num)]
    exact abs_le.1 hx
  · obtain ⟨z, hz, e⟩ := hq
    rcases hsupp.subset (Or.inr hz) with hC | ⟨p, hp, rfl⟩
    · exact absurd ⟨_, levelPoint_mem_modelBox.2 ⟨hq1, hq2⟩, e.symm⟩
        (hdisj.notMem_of_mem_left (mem_image_of_mem _ hC))
    · obtain rfl : p = levelPoint q := hφ.injective e
      rcases hpiece _ hp with ⟨x, hx, e'⟩ | ⟨y, -, e'⟩
      · exact absurd (mem_image_of_mem _ hz) (hd.notMem_of_mem_left (by
          show φ (levelPoint q) ∈ L.image
          rw [e']
          exact harc x hx))
      · exact Prod.ext (by simpa [levelPoint] using congrArg (fun v => v 0) e')
          (by simpa [levelPoint] using congrArg (fun v => v 2) e')

variable (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ) (hi : Injective τ)
  (ho : IsOrientationPreserving orientation o τ)
  (hA : IsUnit ((A : R) ^ 4 - 1))
  (G : SkeinModule (o.restrict (coreComplement τ)) R A →ₗ[R] W)
  (hdisc : ∀ x, G (coreUnion hτ hi ho R A (Skein.Torus.threaded A 0 1) x) =
    (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • G x)
  (hframed : ∀ x, G (coreUnion hτ hi ho R A (Skein.Torus.threaded A 1 1) x) =
    (-(A : R) ^ 3) • G (coreUnion hτ hi ho R A (Skein.Torus.threaded A 1 0) x))

include hτ hi ho hA hdisc hframed in
/-- Passing through the core in a ball does not change the value of the functional. -/
theorem apply_mk_eq_of_crossing {L L' : FramedLink I (coreComplement τ)} {K : FramedLink I M}
    (hK : K.image = range fun z : Circle => τ (z, 0))
    {φ : EuclideanSpace ℝ (Fin 3) → M} {C : Set (TangentBundle I M)}
    (hd : Disjoint (L.map contMDiff_subtype_val Subtype.val_injective
      (o.isOrientationPreserving_restrict (coreComplement τ)).injective_mfderiv).image K.image)
    (hd' : Disjoint (L'.map contMDiff_subtype_val Subtype.val_injective
      (o.isOrientationPreserving_restrict (coreComplement τ)).injective_mfderiv).image K.image)
    (hφ : Skein.IsPositiveEmbedding o φ)
    (h : Skein.AgreesWith φ C Skein.crossingModel ((L.map contMDiff_subtype_val
      Subtype.val_injective
      (o.isOrientationPreserving_restrict (coreComplement τ)).injective_mfderiv).union K hd))
    (h' : Skein.AgreesWith φ C Skein.loweredModel ((L'.map contMDiff_subtype_val
      Subtype.val_injective
      (o.isOrientationPreserving_restrict (coreComplement τ)).injective_mfderiv).union K hd'))
    (hφL : φ (bend 0 • vertical) ∈ Subtype.val '' L.image)
    (hφK : φ 0 ∈ K.image)
    (hφL' : φ (-bend 0 • vertical) ∈ Subtype.val '' L'.image) :
    G (SkeinModule.mk _ R A L) = G (SkeinModule.mk _ R A L') := by
  rw [show Skein.crossingModel =
      {p | p 1 = 0 ∧ p 2 = (1 : ℝ) * bend (p 0 ^ 2)} ∪ {p | p 0 = 0 ∧ p 2 = 0} by
    simp [Skein.crossingModel]] at h
  rw [show Skein.loweredModel =
      {p | p 1 = 0 ∧ p 2 = (-1 : ℝ) * bend (p 0 ^ 2)} ∪ {p | p 0 = 0 ∧ p 2 = 0} by
    simp [Skein.loweredModel]] at h'
  obtain ⟨hL, haxis, harc, hmeet⟩ := holdsArc_of_agreesWith hφ.1 (by norm_num) h
    (by rwa [FramedLink.image_map, one_mul]) hφK
  obtain ⟨hL', -, -, -⟩ := holdsArc_of_agreesWith hφ.1 (by norm_num) h'
    (by rwa [FramedLink.image_map, neg_one_mul]) hφK
  have hoffK : ∀ x, x ∉ K.image → x ∈ coreComplement τ := fun x hx =>
    (mem_coreComplement hτ.continuous).2 (hK ▸ hx)
  obtain ⟨κ, hκ, C', hnf⟩ := exists_crossing_normalForm (C := C \ K.support) hτ hi
    (fun p => (ho p).bijective) hφ.2.1 (fun p => hφ.bijective_mfderiv p) hφ.1
    (fun q hq1 hq2 hq => hoffK _ fun hqK => hq (hmeet q hq1 hq2 hqK)) o
    (fun y hy => hK ▸ haxis y hy)
    (fun x hx => hoffK x (hd.notMem_of_mem_left (closure_minimal
      (image_mono (subset_union_left.trans hL.2.superset))
      (FramedLink.isCompact_image _).isClosed hx)))
    (fun x hx => hoffK _ (hd.notMem_of_mem_left (by
      have hmem := harc x hx.le
      rwa [Skein.bend_eq_zero (by nlinarith [sq_abs x]), mul_zero] at hmem)))
  obtain ⟨L₁, hi₁, h₁⟩ := hnf 1 (by norm_num) L hL
  obtain ⟨L₂, hi₂, h₂⟩ := hnf (-1) (by norm_num) L' hL'
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hi₁, SkeinModule.mk_eq_mk_of_isIsotopic hi₂]
  rcases (abs_eq zero_le_one).1 hκ with rfl | rfl <;> norm_num at h₁ h₂
  · exact apply_mk_eq_of_tipBand hτ hi ho hA G hdisc hframed h₁ h₂
  · exact (apply_mk_eq_of_tipBand hτ hi ho hA G hdisc hframed h₂ h₁).symm

end Canon.SolidTorus

end

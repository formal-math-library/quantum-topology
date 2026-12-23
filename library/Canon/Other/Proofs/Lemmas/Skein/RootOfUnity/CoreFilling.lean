import Canon.Other.Proofs.Lemmas.Skein.Homotopy.UnionInvariance
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CoreCrossing
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CoreShift

/-!
# Filling the core back in

A linear functional on the skein module of the complement of a knot factors through the skein
module of the manifold as soon as it takes a meridian next to the knot for a trivial circle and a
longitude with one more twist for the framed longitude times `-A³`, if `A⁴ - 1` is a unit: links
pass through the knot without change of the value, so the value only depends on the isotopy
class in the manifold, and every relation happens away from the knot after an isotopy.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff Topology

namespace Canon.SolidTorus

open FramedLink (IsSmoothFamily)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {τ : Circle × ℂ → M}
  {R : Type*} [CommRing R] {A : Rˣ} {W : Type*} [AddCommGroup W] [Module R W]
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ) (hi : Injective τ)
  (ho : IsOrientationPreserving orientation o τ)
  (G : SkeinModule (o.restrict (coreComplement τ)) R A →ₗ[R] W)

variable (o) in
/-- A link off the core as a link in the manifold. -/
abbrev ofComplement (L : FramedLink I (coreComplement τ)) : FramedLink I M :=
  L.map contMDiff_subtype_val Subtype.val_injective
    (o.isOrientationPreserving_restrict (coreComplement τ)).injective_mfderiv

omit [I.Boundaryless] [T2Space M] in
include hτ hi ho in
/-- The core with its product framing as a framed link. -/
lemma exists_link_image_eq_core :
    ∃ K : FramedLink I M, K.image = range fun z : Circle => τ (z, 0) := by
  refine ⟨(framedParallelCores 0 1).map hτ hi ho.injective_mfderiv, ?_⟩
  rw [FramedLink.image_map]
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨j, t, rfl⟩ := FramedLink.mem_image.1 hp
    refine ⟨Circle.exp (2 * Real.pi * t), congrArg τ ?_⟩
    show _ = coreRibbon 0 j (t, 0)
    simp [coreRibbon, show (j : ℕ) = 0 from Nat.lt_one_iff.1 j.isLt]
  · rintro ⟨z, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    refine ⟨_, FramedLink.mem_image.2 ⟨⟨0, Nat.one_pos⟩, θ / (2 * Real.pi), rfl⟩, congrArg τ ?_⟩
    show coreRibbon 0 0 (θ / (2 * Real.pi), 0) = _
    simp [coreRibbon, mul_div_cancel₀ θ Real.two_pi_pos.ne']

open Classical in
/-- The value of the functional on a link off the core, and zero on the other links. -/
def coreValue (L : FramedLink I M) : W :=
  if h : ∃ L' : FramedLink I (coreComplement τ), ofComplement o L' = L then
    G (SkeinModule.mk _ R A h.choose) else 0

omit [I.Boundaryless] in
lemma coreValue_map (L : FramedLink I (coreComplement τ)) :
    coreValue G (ofComplement o L) = G (SkeinModule.mk _ R A L) := by
  have h : ∃ L' : FramedLink I (coreComplement τ), ofComplement o L' = ofComplement o L := ⟨L, rfl⟩
  rw [coreValue, dif_pos h]
  refine congrArg G (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_))
  have e := congrArg FramedLink.support h.choose_spec
  rw [FramedLink.support_map, FramedLink.support_map] at e
  exact (injective_tangentMap Subtype.val_injective
    (o.isOrientationPreserving_restrict (coreComplement τ)).injective_mfderiv).image_injective e

include hτ hi in
/-- A link that misses the core is the image of a link off it. -/
lemma exists_ofComplement_eq {L K : FramedLink I M}
    (hK : K.image = range fun z : Circle => τ (z, 0))
    (hd : Disjoint L.image K.image) : ∃ L' : FramedLink I (coreComplement τ), ofComplement o L' = L
        := by
  have : Nonempty (coreComplement τ) :=
    ⟨⟨τ (1, 1), apply_mem_coreComplement hτ.continuous hi one_ne_zero⟩⟩
  refine FramedLink.exists_map_eq_of_image_subset contMDiff_subtype_val Subtype.val_injective
    (fun p => ((o.isOrientationPreserving_restrict (coreComplement τ)) p).bijective) L ?_
  rw [Subtype.range_coe]
  exact fun x hx => (mem_coreComplement hτ.continuous).2 fun h =>
    hd.notMem_of_mem_left hx (hK ▸ h)

variable (hA : IsUnit ((A : R) ^ 4 - 1))
  (hdisc : ∀ x, G (coreUnion hτ hi ho R A (Skein.Torus.threaded A 0 1) x) =
    (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • G x)
  (hframed : ∀ x, G (coreUnion hτ hi ho R A (Skein.Torus.threaded A 1 1) x) =
    (-(A : R) ^ 3) • G (coreUnion hτ hi ho R A (Skein.Torus.threaded A 1 0) x))

open Classical in
include hτ hi ho hA hdisc hframed in
/-- Beside the core the functional is a pair invariant with trivial involution. -/
lemma isPairInvariant_coreValue : Skein.IsPairInvariant o fun (L K : FramedLink I M) _ =>
    if K.image = range (fun z : Circle => τ (z, 0)) then coreValue G L else 0 where
  involutive _ := rfl
  family n m Γ Δ hΓ hΔ hd hc := by
    show (if _ then _ else _) = if _ then _ else _
    rw [hc 1]
    split_ifs with hK
    · obtain ⟨L₀, h₀⟩ := exists_ofComplement_eq (o := o) hτ hi hK (hd 0)
      obtain ⟨L₁, h₁⟩ := exists_ofComplement_eq (o := o) hτ hi ((hc 1).trans hK) (hd 1)
      rw [← h₀, ← h₁, coreValue_map, coreValue_map]
      have : Nonempty (coreComplement τ) :=
        ⟨⟨τ (1, 1), apply_mem_coreComplement hτ.continuous hi one_ne_zero⟩⟩
      refine congrArg G (SkeinModule.mk_eq_mk_of_isIsotopic
        (FramedLink.isIsotopic_of_family_in_range contMDiff_subtype_val Subtype.val_injective
          (fun p => ((o.isOrientationPreserving_restrict (coreComplement τ)) p).bijective) hΓ
          (fun i q => ?_) ?_ ?_))
      · rw [Subtype.range_coe]
        refine (mem_coreComplement hτ.continuous).2 fun h => ?_
        exact (hd q.1).notMem_of_mem_left
          (FramedLink.mem_image.2 ⟨i, q.2, rfl⟩) ((hc q.1).trans hK ▸ h)
      · rw [← h₀, FramedLink.support_map]
      · rw [← h₁, FramedLink.support_map]
    · rfl
  support {L L' K} hd hd' h := by
    show (if _ then _ else _) = if _ then _ else _
    split_ifs with hK
    · obtain ⟨L₀, h₀⟩ := exists_ofComplement_eq (o := o) hτ hi hK hd
      obtain ⟨L₁, h₁⟩ := exists_ofComplement_eq (o := o) hτ hi hK hd'
      rw [← h₀, ← h₁, coreValue_map, coreValue_map]
      refine congrArg G (SkeinModule.mk_eq_mk_of_isIsotopic
        (FramedLink.isIsotopic_of_support_eq ?_))
      rw [← h₀, ← h₁, FramedLink.support_map, FramedLink.support_map] at h
      exact (injective_tangentMap Subtype.val_injective
        (o.isOrientationPreserving_restrict (coreComplement τ)).injective_mfderiv).image_injective h
    · rfl
  crossing {φ C L L' K} hd hd' hφ h h' a b c := by
    show (if _ then _ else _) = if _ then _ else _
    split_ifs with hK
    · obtain ⟨L₀, e₀⟩ := exists_ofComplement_eq (o := o) hτ hi hK hd
      obtain ⟨L₁, e₁⟩ := exists_ofComplement_eq (o := o) hτ hi hK hd'
      simp only [← e₀, ← e₁, coreValue_map] at a c hd hd' h h' ⊢
      rw [FramedLink.image_map] at a c
      exact apply_mk_eq_of_crossing hτ hi ho hA G hdisc hframed hK hd hd' hφ h h' a b c
    · rfl

include hτ hi ho hA hdisc hframed in
/-- The functional only depends on the isotopy class in the manifold. -/
theorem apply_mk_eq_of_isIsotopic {L L' : FramedLink I (coreComplement τ)}
    (h : (ofComplement o L).IsIsotopic (ofComplement o L')) :
    G (SkeinModule.mk _ R A L) = G (SkeinModule.mk _ R A L') := by
  obtain ⟨K, hK⟩ := exists_link_image_eq_core hτ hi ho
  have hd : ∀ P : FramedLink I (coreComplement τ), Disjoint (ofComplement o P).image K.image :=
    fun P => by
    rw [FramedLink.image_map, hK]
    exact disjoint_left.2 fun x ⟨p, _, e⟩ hx =>
      (mem_coreComplement hτ.continuous).1 p.2 (e ▸ hx)
  have := (isPairInvariant_coreValue hτ hi ho G hA hdisc hframed).eq_of_isIsotopic
    (finrank_eq_three_of_tube ho) h K (hd L) (hd L')
  simpa only [if_pos hK, coreValue_map] using this

include hτ hi ho hA hdisc hframed in
/-- A functional that satisfies the relations of filling the core back in extends to the skein
module of the manifold. -/
theorem exists_extension_of_filling :
    ∃ F : SkeinModule o R A →ₗ[R] W,
      F ∘ₗ SkeinModule.map R A (f := (Subtype.val : coreComplement τ → M)) contMDiff_subtype_val
        Subtype.val_injective (o.isOrientationPreserving_restrict _) = G := by
  choose c hc using exists_map_isIsotopic hτ hi ho
  have key : ∀ (L : FramedLink I M) (L' : FramedLink I (coreComplement τ)),
      (ofComplement o L').IsIsotopic L → G (SkeinModule.mk _ R A (c L)) = G
          (SkeinModule.mk _ R A L') :=
    fun L L' h => apply_mk_eq_of_isIsotopic hτ hi ho G hA hdisc hframed
      (.trans _ _ _ (hc L) (.symm _ _ h))
  refine ⟨SkeinModule.lift (fun L => G (SkeinModule.mk _ R A (c L)))
    (fun L L' h => key L (c L') (.trans _ _ _ (hc L') (.symm _ _ (.rel _ _ h))))
    (fun L LA LB h => ?_) (fun L L₁ h => ?_), SkeinModule.hom_ext fun L => ?_⟩
  · obtain ⟨φ, K, hφ, h₀, hA', hB⟩ := h
    obtain ⟨χ, g, hs, hgi, hgo, P, hχ, hP, hiso, hag⟩ :=
      exists_moved_model hτ hi ho hφ ![L, LA, LB]
    replace hP : ∀ i, ofComplement o (P i) = _ := hP
    rw [key L (P 0) (hP 0 ▸ hiso L), key LA (P 1) (hP 1 ▸ hiso LA),
      key LB (P 2) (hP 2 ▸ hiso LB), ← map_smul, ← map_smul, ← map_add]
    exact congrArg G (SkeinModule.mk_kauffmanTriple
      ⟨χ, _, hχ, hag K _ 0 h₀, hag K _ 1 hA', hag K _ 2 hB⟩)
  · obtain ⟨φ, hφ, h₁⟩ := h
    obtain ⟨χ, g, hs, hgi, hgo, P, hχ, hP, hiso, hag⟩ :=
      exists_moved_model hτ hi ho hφ ![L, L₁, L₁]
    replace hP : ∀ i, ofComplement o (P i) = _ := hP
    rw [key L (P 0) (hP 0 ▸ hiso L), key L₁ (P 1) (hP 1 ▸ hiso L₁), ← map_smul]
    refine congrArg G (SkeinModule.mk_trivialCircleExtension ⟨χ, hχ, ?_⟩)
    have hagree := hag L.support _ 1 h₁
    rwa [← FramedLink.support_map L hs hgi hgo.injective_mfderiv,
      show L.map hs hgi hgo.injective_mfderiv = ofComplement o (P 0) from (hP 0).symm,
      FramedLink.support_map, preimage_image_eq _ (injective_tangentMap Subtype.val_injective
        (o.isOrientationPreserving_restrict (coreComplement τ)).injective_mfderiv)] at hagree
  · rw [LinearMap.comp_apply, SkeinModule.map_mk, SkeinModule.lift_mk]
    exact key _ L (.refl _)

end Canon.SolidTorus

end

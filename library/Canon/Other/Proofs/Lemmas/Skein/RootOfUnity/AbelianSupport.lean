import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CoreLinkCharacter
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.ShadowTransport
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SpineResidue

/-!
# Abelian shadows off the cores of a surgery

A functional on the skeins of the complement of the link of surgery cores in space, with the
shadow of the abelian character given by a homomorphism of the group of the surgery, is carried
to one with that shadow on the manifold without the cores and the excepted points.

## Main results

* `Canon.Skein.SurgeryCores.exists_hasShadowAlong_abelian`
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon.Skein.SurgeryCores

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} (S : SurgeryCores o) {A : ℂˣ} {N : ℕ}

/-- The manifold without the cores and the excepted points. -/
def manifoldOpens : TopologicalSpace.Opens M :=
  ⟨S.excludedᶜ, ((isClosed_iUnion_of_finite fun i => (isCompact_range
    ((S.isLocalDiffeomorph_τ i).contMDiff.continuous.comp (by fun_prop))).isClosed).union
      S.P.finite_toSet.isClosed).isOpen_compl⟩

lemma range_spaceMap : range S.spaceMap = (S.manifoldOpens : Set M) := by
  show range (fun x : S.spaceOpens => S.e x) = S.excludedᶜ
  exact (Set.image_eq_range S.e (S.spaceOpens : Set (EuclideanSpace ℝ (Fin 3)))).symm.trans
    ((congrArg (S.e '' ·) S.coe_spaceOpens).trans S.image_e)

omit [T2Space M] in
lemma contMDiff_spaceMap : ContMDiff (𝓡 3) (𝓡 3) ∞ S.spaceMap := fun x =>
  ((S.isLocalDiffeomorphAt_e x (S.coe_spaceOpens ▸ x.2)).contMDiffAt).comp x
    (contMDiff_subtype_val x)

/-- Space without the cores and the excepted points mapped onto the manifold without them. -/
def spaceDiffeo (x : S.spaceOpens) : S.manifoldOpens :=
  ⟨S.spaceMap x, S.range_spaceMap.subset (mem_range_self x)⟩

lemma contMDiff_spaceDiffeo : ContMDiff (𝓡 3) (𝓡 3) ∞ S.spaceDiffeo :=
  contMDiff_codRestrictOpens S.contMDiff_spaceMap _ _

lemma injective_spaceDiffeo : Injective S.spaceDiffeo := fun x y h =>
  Subtype.ext (S.injOn_e (S.coe_spaceOpens ▸ x.2) (S.coe_spaceOpens ▸ y.2)
    (congrArg Subtype.val h))

lemma surjective_spaceDiffeo : Surjective S.spaceDiffeo := fun y => by
  obtain ⟨x, hx⟩ := S.range_spaceMap.ge y.2
  exact ⟨x, Subtype.ext hx⟩

lemma isOrientationPreserving_spaceDiffeo : IsOrientationPreserving
    ((standardOrientation 3).restrict S.spaceOpens) (o.restrict S.manifoldOpens) S.spaceDiffeo :=
  fun x => PreservesOrientationAt.of_comp_left (g := Subtype.val)
    (o.isOrientationPreserving_restrict S.manifoldOpens _)
    (PreservesOrientationAt.comp (f := Subtype.val) (g := S.e)
      (S.preservesOrientationAt_e x (S.coe_spaceOpens ▸ x.2))
      ((standardOrientation 3).isOrientationPreserving_restrict S.spaceOpens x)
      ((S.isLocalDiffeomorphAt_e x (S.coe_spaceOpens ▸ x.2)).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)))
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    (S.contMDiff_spaceDiffeo.mdifferentiableAt (by simp))

omit [T2Space M] in
lemma continuous_spaceToLink_comp {c : ℝ → S.spaceOpens} (hc : Continuous c) :
    Continuous (S.spaceToLink ∘ c) :=
  S.spaceToLink.continuous.comp hc

/-- With no cores every homomorphism to `ℂˣ` of the group of the manifold is trivial. -/
theorem eq_one_of_isEmpty [PathConnectedSpace M] {x₀ : M} (h : FundamentalGroup M x₀ →* ℂˣ)
    (hn : S.n = 0) : h = 1 := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hfin : (S.excluded : Set M).Finite := by
    have : IsEmpty (Fin S.n) := by rw [hn]; exact Fin.isEmpty
    simp [excluded]
  obtain ⟨t, -, ht⟩ := S.exists_meridian_values h fun i => absurd i.isLt (by omega)
  refine MonoidHom.ext fun g => ?_
  obtain ⟨K, hK, hg⟩ := exists_knot_loopRepresents (I := 𝓡 3) hE x₀ g
  obtain ⟨m, hm, hmi, hmd, hm0, -, hmP⟩ := exists_family_avoiding hE o hfin K
  set i₀ : Fin K.numComponents := ⟨0, by omega⟩
  have hmc : ∀ s, Continuous fun u => m s (K.curve i₀ u) := fun s =>
    (hm.continuous.comp (continuous_const.prodMk (K.contMDiff_curve i₀).continuous))
  have hin : ∀ u, m 1 (K.curve i₀ u) ∈ S.manifoldOpens := fun u hu =>
    disjoint_left.1 hmP hu (mem_image_of_mem (m 1) (FramedLink.mem_image.2 ⟨i₀, u, rfl⟩))
  obtain ⟨v₀, -⟩ := S.surjective_spaceDiffeo ⟨_, hin 0⟩
  have : Nonempty S.spaceOpens := ⟨v₀⟩
  have hinv : Continuous (invFun S.spaceDiffeo) := by
    have := (isOpen_range_and_contMDiffOn_invFun S.contMDiff_spaceDiffeo S.injective_spaceDiffeo
      fun p => (S.isOrientationPreserving_spaceDiffeo p).bijective).2
    rw [S.surjective_spaceDiffeo.range_eq, contMDiffOn_univ] at this
    exact this.continuous
  set c : ℝ → S.spaceOpens := fun u => invFun S.spaceDiffeo ⟨_, hin u⟩
  have hc : Continuous c := hinv.comp ((hmc 1).subtype_mk _)
  have hper : Periodic c 1 := fun u => congrArg (invFun S.spaceDiffeo)
    (Subtype.ext (congrArg (m 1) (K.periodic_curve i₀ u)))
  have hcK : S.spaceMap ∘ c = fun u => m 1 (K.curve i₀ u) := funext fun u =>
    congrArg Subtype.val (rightInverse_invFun S.surjective_spaceDiffeo
      (⟨_, hin u⟩ : S.manifoldOpens))
  let Hm : C(ℝ × ℝ, M) := ⟨fun p => m p.1 (K.curve i₀ p.2), hm.continuous.comp
    (continuous_fst.prodMk ((K.contMDiff_curve i₀).continuous.comp continuous_snd))⟩
  have hg₁ : LoopRepresents (S.spaceMap ∘ c) g := hcK ▸ LoopRepresents.of_homotopy (H := Hm)
    (fun s u => congrArg (m s) (K.periodic_curve i₀ u)) (by
      show LoopRepresents (fun u => m 0 (K.curve i₀ u)) g
      rw [hm0]
      exact hg i₀)
  have : PathConnectedSpace ↥S.coreLink.complement :=
    isPathConnected_iff_pathConnectedSpace.1 S.coreLink.isPathConnected_complement
  obtain ⟨g', hg'⟩ := exists_loopRepresents ⟨S.spaceToLink ∘ c, S.continuous_spaceToLink_comp hc⟩
    (fun u => congrArg S.spaceToLink (hper u)) (S.spaceToLink (c 0))
  have : IsEmpty (Fin S.coreLink.numComponents) :=
    show IsEmpty (Fin S.n) by rw [hn]; exact Fin.isEmpty
  simpa using (ht c hc hper g hg₁ _ g' hg').symm

/-- A functional on the complement of the link of the cores with an abelian shadow, for each
admissible choice of the meridian values, gives one on the manifold without the cores and the
excepted points with the shadow `h + h⁻¹`. -/
theorem exists_hasShadowAlong_abelian [PathConnectedSpace M] {x₀ : M}
    (h : FundamentalGroup M x₀ →* ℂˣ) (hh : S.IsNoncentral h) (x : S.linkOpens)
    (hD : ∀ t : Fin S.coreLink.numComponents → ℂˣ, (∀ i, t i ≠ 1 ∧ t i ≠ -1) →
      ∃ φ : SkeinModule ((standardOrientation 3).restrict S.linkOpens) ℂ A →ₗ[ℂ] ℂ, φ ≠ 0 ∧
        HasShadow N (fun g : FundamentalGroup S.linkOpens x =>
          S.coreLink.abelianCharacter t x g) φ) :
    ∃ φ : SkeinModule (o.restrict S.manifoldOpens) ℂ A →ₗ[ℂ] ℂ, φ ≠ 0 ∧
      HasShadowAlong (Subtype.val : S.manifoldOpens → M) N
        (fun g => (h g : ℂ) + (h g : ℂ)⁻¹) φ := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨t, ht, hval⟩ := S.exists_meridian_values h hh
  obtain ⟨φ, hne, hφ⟩ := hD t ht
  let j : S.spaceOpens → S.linkOpens := fun y => ⟨y.1, y.2.1⟩
  have hj : ContMDiff (𝓡 3) (𝓡 3) ∞ j :=
    contMDiff_codRestrictOpens contMDiff_subtype_val _ _
  have hji : Injective j := fun a b e => Subtype.ext (congrArg Subtype.val e :)
  have hjo : IsOrientationPreserving ((standardOrientation 3).restrict S.spaceOpens)
      ((standardOrientation 3).restrict S.linkOpens) j := fun y =>
    PreservesOrientationAt.of_comp_left (g := Subtype.val)
      ((standardOrientation 3).isOrientationPreserving_restrict S.linkOpens _)
      ((standardOrientation 3).isOrientationPreserving_restrict S.spaceOpens y)
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      (hj.mdifferentiableAt (by simp))
  have hbij : Bijective (SkeinModule.map ℂ A hj hji hjo) :=
    SkeinModule.bijective_map_of_range_eq_compl_finite hE hj hji hjo
      (P := Subtype.val ⁻¹' (S.Q : Set (EuclideanSpace ℝ (Fin 3))))
      (S.Q.finite_toSet.preimage Subtype.val_injective.injOn)
      (Set.ext fun y => ⟨fun ⟨z, e⟩ hy => z.2.2 (by rw [← e] at hy; exact hy),
        fun hy => ⟨⟨y.1, y.2, hy⟩, rfl⟩⟩)
  have hφ₁ := HasShadowAlong.comp_map hφ hj hji hjo
  set φ₁ := φ.comp (SkeinModule.map ℂ A hj hji hjo)
  let e := LinearEquiv.ofBijective _ (SkeinModule.bijective_map_of_surjective (R := ℂ) (A := A)
    S.contMDiff_spaceDiffeo S.injective_spaceDiffeo S.isOrientationPreserving_spaceDiffeo
    S.surjective_spaceDiffeo)
  refine ⟨φ₁.comp e.symm.toLinearMap, fun h0 => hne (LinearMap.ext fun u => ?_), ?_⟩
  · obtain ⟨v, rfl⟩ := hbij.2 u
    simpa [φ₁, e] using LinearMap.congr_fun h0 (e v)
  refine HasShadowAlong.of_comp_map continuous_subtype_val hE S.contMDiff_spaceDiffeo
    S.injective_spaceDiffeo S.isOrientationPreserving_spaceDiffeo finite_empty
    (by simpa using S.surjective_spaceDiffeo.range_eq) ?_
  rw [show (φ₁.comp e.symm.toLinearMap).comp (SkeinModule.map ℂ A S.contMDiff_spaceDiffeo
      S.injective_spaceDiffeo S.isOrientationPreserving_spaceDiffeo) = φ₁ from
    LinearMap.ext fun u => congrArg φ₁ (e.symm_apply_apply u)]
  intro L K hd hK g hg
  set c : ℝ → S.spaceOpens := K.curve ⟨0, by omega⟩
  have hc : Continuous c := (K.contMDiff_curve _).continuous
  have : PathConnectedSpace ↥S.coreLink.complement :=
    isPathConnected_iff_pathConnectedSpace.1 S.coreLink.isPathConnected_complement
  obtain ⟨g', hg'⟩ := exists_loopRepresents ⟨S.spaceToLink ∘ c, S.continuous_spaceToLink_comp hc⟩
    (fun u => congrArg S.spaceToLink (K.periodic_curve _ u)) x
  have key := hval c hc (K.periodic_curve _) g hg x g' hg'
  rw [hφ₁ L K hd hK g' hg']
  simp only [Link.abelianCharacter]
  erw [key]

end Canon.Skein.SurgeryCores

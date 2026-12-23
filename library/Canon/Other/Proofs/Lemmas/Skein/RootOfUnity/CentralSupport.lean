import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CentralFillings
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CentralShadow
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CharacterCases
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CoreExchange
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SurgeryCoresExist

/-!
# Central characters are shadows

Let a closed connected manifold be given by surgery cores and `h` be a homomorphism of its group
to `{1, -1}`. The bracket beside the cores in space, framed by their tubes and threaded with the
even Kirby colour, is beyond the surgery a functional with the shadow `2` which satisfies the
relations of every filling. Twisted by the sign of `h` it keeps them, as meridians of the cores
bound discs in the manifold and the other two curves are homotopic, and has the shadow `2 h`.

## Main results

* `Canon.Skein.mem_shadowSupport_central`
-/

noncomputable section

open Set Function
open Canon.SolidTorus (coreComplement coreUnion)
open scoped Manifold ContDiff

namespace Canon.Skein.SurgeryCores

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} (S : SurgeryCores o)

/-- The cores in space, framed by their tubes, as a framed link. -/
def coresFrame : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) where
  numComponents := S.n
  band i t := tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S.T i)
    ((SolidTorus.coreLink 0).band (0 : Fin 1) t)
  isFramedLinkBand := by
    let L := fun i => (SolidTorus.coreLink 0).map (S.isLocalDiffeomorph_T i).contMDiff
      (S.injective_T i) (S.isOrientationPreserving_T i).injective_mfderiv
    refine ⟨fun i => (L i).isFramedLinkBand.smooth (0 : Fin 1),
      fun i => (L i).isFramedLinkBand.periodic (0 : Fin 1), fun i j s t h => ?_,
      fun i t => (L i).isFramedLinkBand.independent (0 : Fin 1) t⟩
    obtain rfl : i = j := by_contra fun hij =>
      disjoint_left.1 (S.disjoint_T hij) ⟨_, rfl⟩ ⟨_, h.symm⟩
    exact ⟨rfl, ((L i).isFramedLinkBand.injective (0 : Fin 1) (0 : Fin 1) s t h).2⟩

omit [T2Space M] in
lemma coresFrame_curve (c : Fin S.n) (t : ℝ) :
    ∃ z : Circle, S.coresFrame.curve c t = S.T c (z, 0) := by
  refine ⟨((SolidTorus.coreLink 0).band (0 : Fin 1) t).proj.1, congrArg (S.T c) ?_⟩
  refine Prod.ext rfl ?_
  show ((0 : ℝ) : ℂ) * SolidTorus.turn 0 t = 0
  simp

omit [T2Space M] in
lemma disjoint_spaceOpens_coresFrame :
    Disjoint (S.spaceOpens : Set (EuclideanSpace ℝ (Fin 3))) S.coresFrame.image := by
  refine disjoint_right.2 fun p hp hps => ?_
  obtain ⟨c, t, rfl⟩ := FramedLink.mem_image.1 hp
  obtain ⟨z, hz⟩ := S.coresFrame_curve c t
  rw [S.coe_spaceOpens] at hps
  exact hps (.inl (mem_iUnion.2 ⟨c, z, hz.symm⟩))

omit [T2Space M] in
/-- The piece around a core misses the other cores. -/
lemma coresFrame_curve_notMem (i c : Fin S.n) (hne : c ≠ i) (t : ℝ) :
    S.coresFrame.curve c t ∉ S.spaceTubeOpens i := by
  obtain ⟨z, hz⟩ := S.coresFrame_curve c t
  rintro (h | ⟨p, hp⟩)
  · rw [S.coe_spaceOpens] at h
    exact h (.inl (mem_iUnion.2 ⟨c, z, hz.symm⟩))
  · exact disjoint_left.1 (S.disjoint_T hne) ⟨(z, 0), hz.symm⟩ ⟨p, hp⟩

omit [T2Space M] in
lemma coresFrame_band (i : Fin S.n) (t : ℝ) :
    S.coresFrame.band i t = tangentMap (𝓡 3) (𝓡 3)
      (Subtype.val : S.spaceTubeOpens i → EuclideanSpace ℝ (Fin 3))
      (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S.spaceTube i)
        ((SolidTorus.coreLink 0).band (0 : Fin 1) t)) :=
  tangentMap_comp_at _ (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    ((S.contMDiff_spaceTube i).mdifferentiableAt (by simp))

variable {A : ℂˣ} {m : ℕ}

omit [T2Space M] in
/-- The bracket beside the Kirby coloured cores is not zero. -/
theorem kirbyFunctional_coresFrame_ne_zero (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
    (hm : 1 ≤ m) : kirbyFunctional A m S.disjoint_spaceOpens_coresFrame ≠ 0 :=
  kirbyFunctional_ne_zero _ fun c P hP ⟨_, hv⟩ => exists_spectatorMap_evenKirbyColour_ne_zero
    (S.contMDiff_spaceTube c) (S.injective_spaceTube c) (S.isOrientationPreserving_spaceTube c)
    (S.coresFrame_band c) (fun i => S.coresFrame_curve_notMem c i) _ (S.spaceIncl c)
    (fun _ => rfl) (S.contMDiff_spaceIncl c) (S.injective_spaceIncl c)
    (S.isOrientationPreserving_spaceIncl c) hA hm (S.surjective_spaceIncl c) P hP hv

/-- Twisted by a sign, a functional off the cores with the relations of the fillings keeps them:
the meridians of the cores bound discs and the other two curves run along the cores. -/
theorem relations_comp_signTwist [PathConnectedSpace M] {x₀ : M}
    (σ : FundamentalGroup M x₀ →* ℤˣ) (i : Fin S.n) {d e : ℂ}
    (φ : SkeinModule (o.restrict S.manifoldOpens) ℂ A →ₗ[ℂ] ℂ)
    (hφ : ∀ x, φ (SkeinModule.map ℂ A (S.contMDiff_manifoldIncl i) (S.injective_manifoldIncl i)
          (S.isOrientationPreserving_manifoldIncl i)
          (coreUnion (S.contMDiff_manifoldTube i) (S.injective_manifoldTube i)
            (S.isOrientationPreserving_manifoldTube i) ℂ A (Torus.threaded A 0 1) x)) =
        d * φ (SkeinModule.map ℂ A (S.contMDiff_manifoldIncl i) (S.injective_manifoldIncl i)
          (S.isOrientationPreserving_manifoldIncl i) x) ∧
      φ (SkeinModule.map ℂ A (S.contMDiff_manifoldIncl i) (S.injective_manifoldIncl i)
          (S.isOrientationPreserving_manifoldIncl i)
          (coreUnion (S.contMDiff_manifoldTube i) (S.injective_manifoldTube i)
            (S.isOrientationPreserving_manifoldTube i) ℂ A (Torus.threaded A 1 1) x)) =
        e * φ (SkeinModule.map ℂ A (S.contMDiff_manifoldIncl i) (S.injective_manifoldIncl i)
          (S.isOrientationPreserving_manifoldIncl i)
          (coreUnion (S.contMDiff_manifoldTube i) (S.injective_manifoldTube i)
            (S.isOrientationPreserving_manifoldTube i) ℂ A (Torus.threaded A 1 0) x)))
    (x : SkeinModule ((o.restrict (S.manifoldTubeOpens i)).restrict
      (coreComplement (S.manifoldTube i))) ℂ A) :
    (φ ∘ₗ signTwist_o σ o S.manifoldOpens A) (SkeinModule.map ℂ A (S.contMDiff_manifoldIncl i)
        (S.injective_manifoldIncl i) (S.isOrientationPreserving_manifoldIncl i)
        (coreUnion (S.contMDiff_manifoldTube i) (S.injective_manifoldTube i)
          (S.isOrientationPreserving_manifoldTube i) ℂ A (Torus.threaded A 0 1) x)) =
      d * (φ ∘ₗ signTwist_o σ o S.manifoldOpens A) (SkeinModule.map ℂ A
        (S.contMDiff_manifoldIncl i) (S.injective_manifoldIncl i)
        (S.isOrientationPreserving_manifoldIncl i) x) ∧
    (φ ∘ₗ signTwist_o σ o S.manifoldOpens A) (SkeinModule.map ℂ A (S.contMDiff_manifoldIncl i)
        (S.injective_manifoldIncl i) (S.isOrientationPreserving_manifoldIncl i)
        (coreUnion (S.contMDiff_manifoldTube i) (S.injective_manifoldTube i)
          (S.isOrientationPreserving_manifoldTube i) ℂ A (Torus.threaded A 1 1) x)) =
      e * (φ ∘ₗ signTwist_o σ o S.manifoldOpens A) (SkeinModule.map ℂ A
        (S.contMDiff_manifoldIncl i) (S.injective_manifoldIncl i)
        (S.isOrientationPreserving_manifoldIncl i)
        (coreUnion (S.contMDiff_manifoldTube i) (S.injective_manifoldTube i)
          (S.isOrientationPreserving_manifoldTube i) ℂ A (Torus.threaded A 1 0) x)) := by
  set j := SkeinModule.map ℂ A (S.contMDiff_manifoldIncl i) (S.injective_manifoldIncl i)
    (S.isOrientationPreserving_manifoldIncl i)
  obtain ⟨x', hx'⟩ := (SkeinModule.bijective_map_of_surjective (R := ℂ) (A := A)
    (S.contMDiff_manifoldIncl i) (S.injective_manifoldIncl i)
    (S.isOrientationPreserving_manifoldIncl i) (S.surjective_manifoldIncl i)).2
      (signTwist_o σ o S.manifoldOpens A (j x))
  have key : ∀ (p q : ℤ) (h : IsCoprime p q) (c : C(ℝ, M)),
      (∀ t, c t = S.τ i (Circle.exp (2 * Real.pi * p * t), 0)) →
      φ (signTwist_o σ o S.manifoldOpens A (j (coreUnion (S.contMDiff_manifoldTube i)
        (S.injective_manifoldTube i) (S.isOrientationPreserving_manifoldTube i) ℂ A
        (Torus.threaded A p q) x))) =
      (((loopValue σ id c : ℤˣ) : ℤ) : ℂ) * φ (j (coreUnion (S.contMDiff_manifoldTube i)
        (S.injective_manifoldTube i) (S.isOrientationPreserving_manifoldTube i) ℂ A
        (Torus.threaded A p q) x')) := fun p q h c hc => by
    rw [Torus.threaded_of_isCoprime A p q h, signTwist_map_coreUnion σ o S.manifoldOpens A
      (S.contMDiff_manifoldTube i) (S.injective_manifoldTube i)
      (S.isOrientationPreserving_manifoldTube i) (S.manifoldIncl i) (fun _ => rfl)
      (S.contMDiff_manifoldIncl i) (S.injective_manifoldIncl i)
      (S.isOrientationPreserving_manifoldIncl i) (Torus.curve 1 p q h) x x'
      (S.surjective_manifoldIncl i) hx', ← Int.cast_smul_eq_zsmul ℂ, map_smul, smul_eq_mul]
    congr 3
    refine congrArg (loopValue σ id) (ContinuousMap.ext fun t => ?_)
    refine Eq.trans ?_ (hc t).symm
    show S.τ i (((1 : Circle) * _), 0) = _
    rw [one_mul]
  let ℓ : C(ℝ, M) := ⟨fun t => S.τ i (Circle.exp (2 * Real.pi * t), 0),
    (S.isLocalDiffeomorph_τ i).contMDiff.continuous.comp (by fun_prop)⟩
  let k : C(ℝ, M) := ⟨fun _ => S.τ i (1, 0), continuous_const⟩
  have hk : loopValue σ id k = 1 := by
    rw [loopValue, id_eq, show k = k.comp (ContinuousMap.const ℝ (0 : ℝ)) from
      ContinuousMap.ext fun _ => rfl, transport_comp]
    exact transport_self _ _
  simp only [LinearMap.comp_apply]
  refine ⟨?_, ?_⟩
  · rw [key 0 1 isCoprime_one_right k (fun t => by simp [k]), hk, show φ
      (signTwist_o σ o S.manifoldOpens A (j x)) = φ (j x') from congrArg φ hx'.symm, (hφ x').1]
    simp
  · rw [key 1 1 isCoprime_one_left ℓ (fun t => by simp [ℓ]),
      key 1 0 isCoprime_one_left ℓ (fun t => by simp [ℓ]), (hφ x').2]
    ring

end Canon.Skein.SurgeryCores

namespace Canon.Skein

/-- **Central characters are in the shadow support.** -/
theorem mem_shadowSupport_central {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
    [ConnectedSpace M] (o : ManifoldOrientation (𝓡 3) M) {x₀ : M} {N : ℕ} {A : ℂˣ}
    (hN : Odd N) (hN3 : 3 ≤ N) (hA : IsPrimitiveRoot (A : ℂ) (2 * N))
    (h : FundamentalGroup M x₀ →* ℂˣ) (hh : ∀ g, h g = 1 ∨ h g = -1) :
    (fun g => 2 * (h g : ℂ)) ∈ shadowSupport o A x₀ N := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := .of_locallyPathConnectedSpace
  classical
  have hne : (-1 : ℂˣ) ≠ 1 := fun e => by
    have := congrArg Units.val e
    norm_num at this
  let σ : FundamentalGroup M x₀ →* ℤˣ :=
    { toFun := fun g => if h g = 1 then 1 else -1
      map_one' := if_pos (map_one h)
      map_mul' := fun a b => by
        rw [map_mul]
        rcases hh a with ha | ha <;> rcases hh b with hb | hb <;> simp [ha, hb, hne] }
  have hσ : ∀ g, (h g : ℂ) = (((σ g : ℤˣ) : ℤ) : ℂ) := fun g => by
    rcases hh g with e | e <;> simp [σ, e, hne]
  have hχ : (fun g => 2 * (h g : ℂ)) ∈
      CharacterVariety.characterVariety (FundamentalGroup M x₀) := by
    convert CharacterVariety.add_inv_mem_characterVariety h using 2 with g
    rcases hh g with e | e <;> simp [e] <;> norm_num
  obtain ⟨S⟩ := exists_surgeryCores o
  obtain ⟨m, rfl⟩ := hN
  have hm : 1 ≤ m := by omega
  let e := LinearEquiv.ofBijective _ (SkeinModule.bijective_map_of_surjective (R := ℂ) (A := A)
    S.contMDiff_spaceDiffeo S.injective_spaceDiffeo S.isOrientationPreserving_spaceDiffeo
    S.surjective_spaceDiffeo)
  let G := kirbyFunctional A m S.disjoint_spaceOpens_coresFrame
  let G' := G ∘ₗ e.symm.toLinearMap
  have hG' : ∀ v, G' (SkeinModule.map ℂ A S.contMDiff_spaceDiffeo S.injective_spaceDiffeo
      S.isOrientationPreserving_spaceDiffeo v) = G v := fun v =>
    congrArg G (e.symm_apply_apply v)
  have hrel : ∀ i x, _ ∧ _ := fun i x => S.relations_comp_signTwist σ i G'
    (S.relations_transfer i G G' hG' fun x => kirbyFunctional_relations
      (S.contMDiff_spaceTube i) (S.injective_spaceTube i) (S.isOrientationPreserving_spaceTube i)
      (S.coresFrame_band i) (fun c => S.coresFrame_curve_notMem i c) _ (S.spaceIncl i)
      (fun _ => rfl) (S.contMDiff_spaceIncl i) (S.injective_spaceIncl i)
      (S.isOrientationPreserving_spaceIncl i) hA hm x) x
  have hshadow : HasShadowAlong (Subtype.val : S.manifoldOpens → M) (2 * m + 1)
      (fun g => 2 * (((σ g : ℤˣ) : ℤ) : ℂ)) (G' ∘ₗ signTwist_o σ o S.manifoldOpens A) := by
    refine hasShadowAlong_comp_signTwist σ _ ⟨m, rfl⟩ ?_
    refine HasShadowAlong.of_comp_map continuous_subtype_val finrank_euclideanSpace_fin
      S.contMDiff_spaceDiffeo S.injective_spaceDiffeo S.isOrientationPreserving_spaceDiffeo
      finite_empty (by simpa using S.surjective_spaceDiffeo.range_eq) ?_
    rw [show G'.comp (SkeinModule.map ℂ A S.contMDiff_spaceDiffeo S.injective_spaceDiffeo
        S.isOrientationPreserving_spaceDiffeo) = G from LinearMap.ext hG']
    exact hasShadowAlong_kirbyFunctional _ hA _
  refine mem_shadowSupport_of_filledFunctional finrank_euclideanSpace_fin
    (sub_ne_zero.2 (hA.pow_ne_one_of_pos_of_lt (by norm_num) (by omega))).isUnit
    (fun i => (S.isLocalDiffeomorph_τ i).contMDiff) S.injective_τ S.isOrientationPreserving_τ
    S.disjoint_τ S.notMem_P hχ (W := S.manifoldOpens) rfl
    (φ := G' ∘ₗ signTwist_o σ o S.manifoldOpens A) (fun h0 => ?_) (by simpa [hσ] using hshadow)
    (V := S.manifoldTubeOpens) (fun i => rfl) S.contMDiff_manifoldTube S.injective_manifoldTube
    S.isOrientationPreserving_manifoldTube (fun _ _ => rfl) (j := S.manifoldIncl)
    (fun _ _ => rfl) S.contMDiff_manifoldIncl S.injective_manifoldIncl
    S.isOrientationPreserving_manifoldIncl hrel
  refine S.kirbyFunctional_coresFrame_ne_zero hA hm (LinearMap.ext fun v => ?_)
  have h1 := LinearMap.congr_fun h0 (signTwist_o σ o S.manifoldOpens A (e v))
  rw [LinearMap.comp_apply, signTwist_signTwist] at h1
  exact (hG' v).symm.trans h1

end Canon.Skein

end

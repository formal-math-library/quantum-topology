import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CarriedMap
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Pullback
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Loop.HomologyClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SlabAvoidance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Basic
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.UnionIsotopy

/-!
# Motions of a graph seen through a surgery

A diffeomorphism isotopic to the identity off a link moves a graph beside the link by isotopy. An
isotopy of the graph that a surgery of the sphere produces, supported among the points coming from
the exterior, is pulled back to one off the link, and the class and its values on the meridians
move along.

## Main results

* `Canon.SpaceRibbonGraph.isIsotopic_withLoops_map`
* `Canon.SphereSurgery.exists_move`
-/

noncomputable section

open CategoryTheory Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

open UnrolledWeightModule

/-- The points of a framed link in space read as one in the manifold are those of the link. -/
lemma SpatialFramedLink.toFramedLink_image_eq (F : SpatialFramedLink) :
    F.toFramedLink.image = F.toLink.image := by
  ext x
  constructor
  · rintro ⟨_, hp, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    exact mem_iUnion.2 ⟨i, t, rfl⟩
  · intro hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, rfl⟩

section Meridian

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}

/-- An orientation-preserving diffeomorphism takes meridians to meridians. -/
lemma IsMeridianLoop.map (e : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (he : IsOrientationPreserving o o' e)
    {K : Set M} {a : ℝ → M} {D : Set ℝ} {γ : C(Circle, ↥Kᶜ)} (h : IsMeridianLoop o K a D γ)
    {K' : Set N} (hK : e '' K = K') {a' : ℝ → N} (ha : ∀ t ∈ D, e (a t) = a' t)
    {γ' : C(Circle, ↥K'ᶜ)} (hγ : ∀ w, (γ' w : N) = e (γ w)) :
    IsMeridianLoop o' K' a' D γ' := by
  obtain ⟨φ, hφ, hinj, ho, haxis, ⟨s, hs, hsc, hsa⟩, hw⟩ := h
  refine ⟨e ∘ φ, fun x => (hφ x).comp (K := 𝓡 3) (P := N) (e.isLocalDiffeomorph _),
    e.injective.comp hinj, IsOrientationPreserving.comp he ho (e.mdifferentiable (by simp))
      fun x => (hφ x).mdifferentiableAt (by simp), fun x => ?_, ⟨s, hs, hsc, fun z => ?_⟩,
    fun w => ?_⟩
  · rw [← hK]
    exact (e.injective.mem_set_image (s := K)).trans (haxis x)
  · exact ⟨(hsa z).1, (congrArg e (hsa z).2).trans (ha _ (hsa z).1)⟩
  · rw [hγ, hw]
    rfl

end Meridian

variable {r : ℕ} [r.AtLeastTwo]

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Beside a link, a diffeomorphism isotopic to the identity off the link moves a graph by
isotopy. -/
lemma SpaceRibbonGraph.isIsotopic_withLoops_map (G : SpaceRibbonGraph r)
    (L : FramedLink (𝓡 3) E3) {U : Set E3} (hLU : Disjoint L.image U) {h : E3 → E3}
    (hh : IsIsotopicToIdIn (𝓡 3) U h) (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ h) (hi : Injective h)
    (hm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) h x))
    (c : Fin L.numComponents → UnrolledWeightModule r) (hd : Disjoint L.image G.1.image)
    (hd' : Disjoint L.image (G.map hs hi hm).1.image) :
    (G.withLoops L c hd).IsIsotopic
      (SpaceRibbonGraph.withLoops (G.map hs hi hm) L c hd') := by
  obtain ⟨Φ, hΦ, -, h0, h1, K, hK, hKU, hfix⟩ := hh
  subst h1
  have hsm : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => Φ s x := fun s => (Φ s).contMDiff
  have himm : ∀ s x, Injective (mfderiv (𝓡 3) (𝓡 3) (fun x => Φ s x) x) := fun s x =>
    ((Φ s).mfderivToContinuousLinearEquiv (by simp) x).injective
  have hid : ∀ i t, tangentMap (𝓡 3) (𝓡 3) (fun x => Φ 1 x) (L.band i t) = L.band i t := by
    intro i t
    have e : (fun x => Φ 1 x) =ᶠ[𝓝 (L.band i t).proj] id :=
      eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds fun hk =>
        disjoint_left.1 hLU ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, rfl⟩ (hKU hk)) fun x hx => hfix 1 x hx
    refine Bundle.TotalSpace.ext e.self_of_nhds (heq_of_eq ?_)
    show mfderiv (𝓡 3) (𝓡 3) (fun x => Φ 1 x) (L.band i t).proj (L.band i t).2 = (L.band i t).2
    rw [e.mfderiv_eq, mfderiv_id]
    rfl
  have hstep := ClosedEmbeddedRibbonGraph.isIsotopic_map (g := fun s x => Φ s x)
    (G.withLoops L c hd) hΦ (fun s => (Φ s).injective) himm h0
  refine hstep.trans _ _ _ (.rel _ _ (.of_hasPieces ?_))
  refine ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun i t => ?_, fun i t _ => ?_, fun i p _ => ?_⟩
  · show Fin.append L.band (G.map hs hi hm).1.loop i t =
      tangentMap (𝓡 3) (𝓡 3) (fun x => Φ 1 x) (Fin.append L.band G.1.loop i t)
    revert i
    refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · erw [Fin.append_left, Fin.append_left]
      exact (hid j t).symm
    · erw [Fin.append_right, Fin.append_right]
      rfl
  · show Sum.elim (fun e : Fin 0 => e.elim0) (G.map hs hi hm).1.edge (finSumFinEquiv.symm i) t =
      tangentMap (𝓡 3) (𝓡 3) (fun x => Φ 1 x)
        (Sum.elim (fun e : Fin 0 => e.elim0) G.1.edge (finSumFinEquiv.symm i) t)
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective i
    · exact j.elim0
    · erw [Equiv.symm_apply_apply]
      rfl
  · show Sum.elim (fun e : Fin 0 => e.elim0) (G.map hs hi hm).1.coupon (finSumFinEquiv.symm i) p =
      Φ 1 (Sum.elim (fun e : Fin 0 => e.elim0) G.1.coupon (finSumFinEquiv.symm i) p)
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective i
    · exact j.elim0
    · erw [Equiv.symm_apply_apply]
      rfl

/-- An isotopy of the graph that a surgery produces, supported among the points coming from the
exterior, is pulled back to an isotopy beside the link, the class and its values moving along. -/
theorem SphereSurgery.exists_move (P : SphereSurgery) {G G' : SpaceRibbonGraph r}
    {θ : singularHomology 1 ↥G'.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {g : Fin P.link.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hθ : (G'.sphereTriple θ).IsCompatible) (hR : (G'.sphereTriple θ).IsReadBy P.link P.glue G g)
    {h : E3 → E3}
    (hh : IsIsotopicToIdIn (𝓡 3)
      (toSphereThree ⁻¹' ((P.glue ∘ toSphereThree) '' P.link.toLink.imageᶜ)) h) :
    ∃ (G₂ G₂' : SpaceRibbonGraph r)
      (θ₂ : singularHomology 1 ↥G₂'.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (hd : Disjoint P.link.toFramedLink.image G.1.image)
      (hd₂ : Disjoint P.link.toFramedLink.image G₂.1.image),
      G₂'.1.image = h '' G'.1.image ∧ G'.IsIsotopic G₂' ∧
      (G₂'.HasProjectiveStrand ↔ G'.HasProjectiveStrand) ∧
      (∀ c, (G.withLoops P.link.toFramedLink c hd).IsIsotopic
        (G₂.withLoops P.link.toFramedLink c hd₂)) ∧
      (G₂'.sphereTriple θ₂).IsCompatible ∧
      (G₂'.sphereTriple θ₂).IsReadBy P.link P.glue G₂ g := by
  set U := P.link.toLink.imageᶜ
  set f := P.glue ∘ toSphereThree
  have hU : IsOpen U := by
    refine (isCompact_iUnion fun i => ?_).isClosed.isOpen_compl
    rw [← (P.link.periodic i).image_Icc one_pos 0]
    exact isCompact_Icc.image (P.link.smooth i).continuous
  have hnm : ∀ {x}, x ∈ U → toSphereThree x ∉ P.link.toLink.sphereImage := fun {x} hx =>
    fun ⟨y, hy, e⟩ => hx (toSphereThree_injective e ▸ hy)
  have hf : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x := fun x hx =>
    (CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).comp (K := 𝓡 3) (P := SphereThree)
      (P.gluing.exterior_localDiffeomorph _ (hnm hx))
  have hinj : InjOn f U := fun x hx y hy e =>
    toSphereThree_injective (P.gluing.exterior_injective (hnm hx) (hnm hy) e)
  obtain ⟨hVo, hη⟩ := isOpen_image_and_contMDiffAt_invFunOn hU hf hinj
  set η := invFunOn f U
  set V := toSphereThree ⁻¹' (f '' U)
  have hV : IsOpen V := hVo.preimage continuous_toSphereThree
  set q := η ∘ toSphereThree
  have hfq : ∀ x ∈ V, f (q x) = toSphereThree x ∧ q x ∈ U := fun x hx =>
    ⟨invFunOn_eq hx, invFunOn_mem hx⟩
  have hqs : ∀ x ∈ V, ContMDiffAt (𝓡 3) (𝓡 3) ∞ q x := fun x hx =>
    (hη _ hx).comp x contMDiff_toSphereThree.contMDiffAt
  have hqinj : InjOn q V := fun x hx y hy e => toSphereThree_injective <| by
    rw [← (hfq x hx).1, e, (hfq y hy).1]
  have hq : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ q x := fun x hx =>
    isLocalDiffeomorphAt_of_injOn hV (fun y hy => (hqs y hy).contMDiffWithinAt) hqinj (fun y hy =>
      by
      have hd : Injective (mfderiv (𝓡 3) (𝓡 3) q y) := fun v w e => by
        have hc : f ∘ q =ᶠ[𝓝 y] toSphereThree :=
          eventually_of_mem (hV.mem_nhds hy) fun z hz => (hfq z hz).1
        have he := hc.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
        rw [mfderiv_comp y ((hf _ (hfq y hy).2).mdifferentiableAt (by simp))
          ((hqs y hy).mdifferentiableAt (by simp))] at he
        refine mfderiv_toSphereThree_injective y ?_
        rw [← he]
        exact congrArg (mfderiv (𝓡 3) (𝓡 3) f (q y)) e
      let D : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) q y
      exact ⟨hd, LinearMap.surjective_of_injective (f := D.toLinearMap) hd⟩) hx
  obtain ⟨H, hH, hHq⟩ := hh.exists_push hV hq hqinj
  obtain ⟨Hs, hHs, hHsf⟩ := hh.exists_push hV (f := toSphereThree)
    (fun x _ => CircleSurgery.isLocalDiffeomorphAt_toSphereThree x) toSphereThree_injective.injOn
  -- the three diffeomorphisms
  obtain ⟨H', hH', hHl, hHr⟩ := hH.exists_inverse
  obtain ⟨Hi, hHi, hHsl, hHsr⟩ := hHs.exists_inverse
  obtain ⟨Φ, rfl⟩ := hh.exists_diffeomorph
  obtain ⟨Ψ, rfl⟩ := hH.exists_diffeomorph
  obtain ⟨Ψ', rfl⟩ := hH'.exists_diffeomorph
  obtain ⟨Ξ, rfl⟩ := hHs.exists_diffeomorph
  obtain ⟨Ξ', rfl⟩ := hHi.exists_diffeomorph
  have hqU : q '' V ⊆ U := image_subset_iff.2 fun x hx => (hfq x hx).2
  -- the motion in the sphere covers the one in space, and is conjugate to the one beside the link
  have hΞ : ∀ x, Ξ (toSphereThree x) = toSphereThree (Φ x) := fun x => by
    by_cases hx : x ∈ V
    · exact hHsf x hx
    · rw [hh.apply_of_notMem hx]
      exact hHs.apply_of_notMem fun ⟨y, hy, e⟩ => hx (toSphereThree_injective e ▸ hy)
  have hΨU : ∀ y ∈ U, Ψ y ∈ U := (hH.mono hqU).mapsTo
  have hconj : ∀ y ∈ U, f (Ψ y) = Ξ (f y) := fun y hy => by
    by_cases hn : f y = SphereThree.northPole
    · have h1 : y ∉ q '' V := by
        rintro ⟨x, hx, rfl⟩
        exact toSphereThree_ne_northPole x ((hfq x hx).1.symm.trans hn)
      rw [hH.apply_of_notMem h1, hn]
      exact (hHs.apply_of_notMem fun ⟨x, _, e⟩ => toSphereThree_ne_northPole x e).symm
    · have hx : ofSphereThree (f y) ∈ V := by
        show toSphereThree _ ∈ f '' U
        rw [toSphereThree_ofSphereThree hn]
        exact mem_image_of_mem f hy
      have hy' : q (ofSphereThree (f y)) = y := by
        show η (toSphereThree _) = y
        rw [toSphereThree_ofSphereThree hn]
        exact hinj.leftInvOn_invFunOn hy
      calc f (Ψ y) = f (q (Φ (ofSphereThree (f y)))) := by rw [← hHq _ hx, hy']
        _ = toSphereThree (Φ (ofSphereThree (f y))) := (hfq _ (hh.mapsTo hx)).1
        _ = Ξ (f y) := by rw [← hΞ, toSphereThree_ofSphereThree hn]
  have hGU : G.1.image ⊆ U := fun y hy hyL => disjoint_left.1 hR.disjoint hyL hy
  have hinjD : ∀ (e : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) x, Injective (mfderiv (𝓡 3) (𝓡 3) e x) := fun e x =>
    (e.mfderivToContinuousLinearEquiv (by simp) x).injective
  let G₂ : SpaceRibbonGraph r := G.map Ψ.contMDiff Ψ.injective (hinjD Ψ)
  let G₂' : SpaceRibbonGraph r := G'.map Φ.contMDiff Φ.injective (hinjD Φ)
  have himg : G₂'.1.image = Φ '' G'.1.image :=
    G'.1.image_map Φ.contMDiff Φ.injective (hinjD Φ)
  have himg₂ : G₂.1.image = Ψ '' G.1.image := G.1.image_map Ψ.contMDiff Ψ.injective (hinjD Ψ)
  have hsph : G₂'.inSphere.image = Ξ '' G'.inSphere.image := by
    simp only [SpaceRibbonGraph.inSphere, EmbeddedRibbonGraph.image_map, himg, image_image, hΞ]
  have hd₂ : Disjoint P.link.toLink.image G₂.1.image := by
    rw [himg₂]
    exact disjoint_right.2 fun _ ⟨y, hy, e⟩ hL => hΨU y (hGU hy) (e ▸ hL)
  let u : C(↥G₂'.inSphere.imageᶜ, ↥G'.inSphere.imageᶜ) :=
    ⟨fun p => ⟨Ξ' p, fun hp => p.2 (hsph.ge ⟨Ξ' p, hp, hHsr p⟩)⟩,
      (Ξ'.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hoΞ : IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
      Ξ' := hHi.isCompactlyIsotopicToId.isOrientationPreserving
  have hoΨ : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) Ψ' :=
    hH'.isCompactlyIsotopicToId.isOrientationPreserving
  refine ⟨G₂, G₂', θ.comp (singularHomologyMap 1 u),
    P.link.toFramedLink_image_eq ▸ hR.disjoint, P.link.toFramedLink_image_eq ▸ hd₂, himg,
    ?_, Iff.rfl, fun c => ?_, ?_, ⟨hd₂, ?_, fun i γ γ' hγ hγ' => ?_⟩⟩
  · obtain ⟨Θ, hΘ, -, hΘ0, hΘ1, -⟩ := hh
    have h := ClosedEmbeddedRibbonGraph.isIsotopic_map (g := fun s x => Θ s x) G' hΘ
      (fun s => (Θ s).injective) (fun s x => hinjD (Θ s) x) hΘ0
    have key : ∀ (v : E3 → E3) (hv : ContMDiff (𝓡 3) (𝓡 3) ∞ v) (hvi : Injective v)
        (hvm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) v x)), v = Φ →
        G'.IsIsotopic (G'.map hv hvi hvm) → G'.IsIsotopic G₂' := by
      rintro v hv hvi hvm rfl h'
      exact h'
    exact key _ _ _ _ hΘ1 h
  · exact G.isIsotopic_withLoops_map P.link.toFramedLink
      (U := q '' V) (P.link.toFramedLink_image_eq ▸ disjoint_left.2 fun y hy hyV => hqU hyV hy)
      hH Ψ.contMDiff Ψ.injective (hinjD Ψ) c _ _
  · intro e γ hγ
    let γ₁ : C(Circle, ↥G₂'.inSphere.imageᶜ) := γ
    show weightDegree (θ (singularHomologyMap 1 u (loopHomologyClass γ₁))) _
    rw [singularHomologyMap_loopHomologyClass]
    refine hθ e (u.comp γ₁) (hγ.map Ξ' hoΞ ?_ (fun t _ => ?_) fun w => rfl)
    · show Ξ' '' G₂'.inSphere.image = G'.inSphere.image
      rw [hsph, image_image]
      simp only [hHsl _, image_id']
    · show Ξ' (G₂'.inSphere.curve e t) = G'.inSphere.curve e t
      have h1 : G₂'.inSphere.curve e t = toSphereThree (Φ (G'.1.curve e t)) := by
        rcases e with e | e <;> rfl
      have h2 : G'.inSphere.curve e t = toSphereThree (G'.1.curve e t) := by
        rcases e with e | e <;> rfl
      rw [h1, h2, ← hΞ, hHsl]
  · have h1 : EmbeddedRibbonGraph.IsCarriedBy (f ∘ Ψ) G.1
        (G'.inSphere.map Ξ.contMDiff Ξ.injective fun y =>
          (Ξ.mfderivToContinuousLinearEquiv (by simp) y).injective) :=
      (hR.carried.comp_map Ξ.contMDiff Ξ.injective _ fun x hx =>
        (hf x (hGU hx)).mdifferentiableAt (by simp)).congr fun x hx =>
          eventually_of_mem (hU.mem_nhds (hGU hx)) hconj
    have h2 := h1.map_source Ψ.contMDiff Ψ.injective (hinjD Ψ) fun x hx =>
      (hf _ (hΨU x (hGU hx))).mdifferentiableAt (by simp)
    refine cast (congrArg _ ?_) h2
    show _ = G₂'.inSphere
    have hloop : ∀ v : TangentBundle (𝓡 3) E3,
        tangentMap (𝓡 3) (𝓡 3) Ξ (tangentMap (𝓡 3) (𝓡 3) toSphereThree v) =
          tangentMap (𝓡 3) (𝓡 3) toSphereThree (tangentMap (𝓡 3) (𝓡 3) Φ v) := fun v => by
      have e₁ := tangentMap_comp_at v (Ξ.mdifferentiable (by simp) _)
        (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      have e₂ := tangentMap_comp_at v (contMDiff_toSphereThree.mdifferentiableAt (by simp))
        (Φ.mdifferentiable (by simp) v.proj)
      rw [← e₁, ← e₂, show Ξ ∘ toSphereThree = toSphereThree ∘ Φ from funext hΞ]
    simp only [SpaceRibbonGraph.inSphere, EmbeddedRibbonGraph.map, G₂',
      ClosedEmbeddedRibbonGraph.map, hloop]
    congr 1
    exact funext fun c => funext fun p => hΞ _
  · let γ₁ : C(Circle, ↥G₂'.inSphere.imageᶜ) := γ'
    show g i = θ (singularHomologyMap 1 u (loopHomologyClass γ₁))
    rw [singularHomologyMap_loopHomologyClass]
    let γ₀ : C(Circle, ↥(P.link.toLink.image ∪ G.1.image)ᶜ) :=
      ⟨fun w => ⟨Ψ' (γ w), fun hw => (γ w).2 <| by
        rcases hw with hw | hw
        · refine .inl ?_
          rwa [← hHr (γ w : E3), hH.apply_of_notMem fun hn => hqU hn hw]
        · exact .inr (himg₂.ge ⟨Ψ' (γ w), hw, hHr _⟩)⟩,
        (Ψ'.continuous.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk _⟩
    have hfixL : ∀ x ∈ P.link.toLink.image, Ψ' x = x := fun x hx =>
      hH'.apply_of_notMem fun hn => hqU hn hx
    refine hR.degree i γ₀ (u.comp γ₁) (hγ.map Ψ' hoΨ ?_ (fun t _ => ?_) fun w => rfl) fun w => ?_
    · rw [image_union, himg₂, image_image, image_congr hfixL, image_id']
      simp only [hHl _, image_id']
    · exact hfixL _ (mem_iUnion.2 ⟨i, t, rfl⟩)
    · show Ξ' (γ₁ w : SphereThree) = f (Ψ' (γ w))
      have hwU : Ψ' (γ w : E3) ∈ U := (hH'.mono hqU).mapsTo fun hL => (γ w).2 (.inl hL)
      rw [show (γ₁ w : SphereThree) = f (γ w) from hγ' w]
      conv_lhs => rw [← hHr (γ w : E3)]
      exact (congrArg Ξ' (hconj _ hwU)).trans (hHsl _)

end Canon

end

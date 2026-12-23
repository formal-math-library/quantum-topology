import Canon.Other.Proofs.Lemmas.Algebra.LagrangianExistence
import Canon.Other.Proofs.Lemmas.Manifold.RealFirstCohomologyFinite
import Canon.Other.Proofs.Lemmas.Skein.Threading.UnionMapThreading
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.RelativeSurgery
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SectorTrace.SpliceSkein
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.SurgeryAxiom

/-!
# Cutting the pair functional along a torus

At a primitive `4r`-th root of unity the pair functional of a manifold spliced from two along tubes
is the sum over the colours `0, …, r - 2` of the products of the functionals of the two pieces with
that colour on the cores, up to one non-zero constant.

## Main results

* `Canon.TubeSplice.exists_apply_spliceSkein_eq_sum`
* `Canon.TubeSplice.exists_apply_eq_sum`
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Polynomial
open scoped Manifold ContDiff

namespace Canon

namespace TubeExterior

/-- The exterior of a tube in a connected closed manifold is connected. -/
theorem connectedSpace_closedExterior {M : ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    {t : Circle × ℂ → M.carrier} (h : IsFramedLinkTubes M.orientation fun _ : Fin 1 => t) :
    ConnectedSpace (closedExterior h).carrier :=
  have : ConnectedSpace (closedBordism 2 M).carrier :=
    (closedBordismDiffeomorph 2 M).surjective.connectedSpace
      (closedBordismDiffeomorph 2 M).continuous
  connectedSpace_tubeBlowup _

end TubeExterior

namespace TubeSplice

open TubeExterior
open CircleSurgery (circleTimesSphereManifold)

variable {M₁ M₂ N : ClosedOrientedManifold 3} {r : ℕ} {a : ℂˣ}

/-- The far core of the product as a link in the outer part of its near solid torus. -/
theorem exists_farCore_outer :
    ∃ K : FramedLink (𝓡 3) (outer isFramedLinkTubes_nearTube),
      K.map contMDiff_subtype_val Subtype.val_injective
        (circleTimesSphereManifold.orientation.isOrientationPreserving_restrict
          (outer isFramedLinkTubes_nearTube)).injective_mfderiv =
        (CircleSurgery.farCore : FramedLink (𝓡 3) circleTimesSphereManifold.carrier) := by
  refine FramedLink.exists_map_eq contMDiff_subtype_val Subtype.val_injective
    (ManifoldOrientation.bijective_differential_val _) _ ?_
  rw [Subtype.range_coe]
  intro z hz
  obtain ⟨i, u, rfl⟩ := FramedLink.mem_image.1 hz
  rw [CircleSurgery.band_farCore u i]
  rintro ⟨q, -, e⟩
  exact (CircleSurgery.farTube_eq_nearTube_iff.1 e.symm).1 rfl

/-- The far core spliced onto a tube is the core of the tube. -/
theorem spliceSkein_farCore {M : ClosedOrientedManifold 3} {t : Circle × ℂ → M.carrier}
    (h : IsFramedLinkTubes M.orientation fun _ : Fin 1 => t) (K : FramedLink (𝓡 3) (outer h))
    (F : FramedLink (𝓡 3) (outer isFramedLinkTubes_nearTube))
    (hF : F.map contMDiff_subtype_val Subtype.val_injective
      (circleTimesSphereManifold.orientation.isOrientationPreserving_restrict
        (outer isFramedLinkTubes_nearTube)).injective_mfderiv =
      (CircleSurgery.farCore : FramedLink (𝓡 3) circleTimesSphereManifold.carrier)) (P : ℂ[X]) :
    (capOff h).symm.spliceSkein (SkeinModule.mk _ ℂ a K)
        (SkeinModule.threadEach _ a F fun _ => P) =
      tubeSkein h (SkeinModule.mk _ ℂ a K) (coreSkein P) := by
  let D₁ : TubeSplice M circleTimesSphereManifold M := (capOff h).symm
  let C := F.map D₁.symm.isLocalDiffeomorph_outerMap.contMDiff D₁.symm.outerMap_injective
    D₁.symm.isOrientationPreserving_outerMap.injective_mfderiv
  have hd : Disjoint (K.map D₁.isLocalDiffeomorph_outerMap.contMDiff D₁.outerMap_injective
      D₁.isOrientationPreserving_outerMap.injective_mfderiv).image C.image :=
    D₁.disjoint_outerMap.mono ((FramedLink.image_map ..).subset.trans (image_subset_range _ _))
      ((FramedLink.image_map ..).subset.trans (image_subset_range _ _))
  have hFn : F.numComponents = 1 := congrArg FramedLink.numComponents hF
  have hFb : ∀ i u, tangentMap (𝓡 3) (𝓡 3) Subtype.val (F.band i u) =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (capFar ∘ Link.tubeCover) ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩ := by
    have h := fun i u => CircleSurgery.band_farCore u i
    revert h
    generalize hG : CircleSurgery.farCore = G
    intro h i u
    have e : (F.map contMDiff_subtype_val Subtype.val_injective
        (circleTimesSphereManifold.orientation.isOrientationPreserving_restrict
          (outer isFramedLinkTubes_nearTube)).injective_mfderiv) = G := hF.trans hG
    subst e
    exact h i u
  have hband : ∀ u, C.band (Fin.cast hFn.symm 0) u =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (t ∘ Link.tubeCover) ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩ := by
    intro u
    have hoff : ∀ q : Circle, capFar (q, 0) ∉ coreCircle capNear := by
      rintro q ⟨z, hz⟩
      exact (CircleSurgery.farTube_eq_nearTube_iff.1 hz.symm).1 rfl
    have hd' := ((capOff h).isLocalDiffeomorphAt₁ _
      (hoff (Link.tubeCover (u, 0)).1)).mdifferentiableAt (by simp)
    have hFp : (F.band (Fin.cast hFn.symm 0) u).proj.1 = capFar (Link.tubeCover (u, 0)) :=
      congrArg Bundle.TotalSpace.proj (hFb (Fin.cast hFn.symm 0) u)
    refine (tangentMap_comp_at (F.band (Fin.cast hFn.symm 0) u)
      (f := Subtype.val) (g := (capOff h).map₁) (hFp.symm ▸ hd')
      (((outer isFramedLinkTubes_nearTube).isLocalDiffeomorph_val (n := ∞) _).mdifferentiableAt
        (by simp))).trans ?_
    rw [hFb]
    refine (tangentMap_comp_at ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩ (g := (capOff h).map₁)
      (f := capFar ∘ Link.tubeCover) hd'
      ((((CircleSurgery.isLocalDiffeomorph_farTube :
        IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ capFar).contMDiff.comp
          CircleSurgery.isLocalDiffeomorph_tubeCover.contMDiff).mdifferentiableAt
            (by simp)))).symm.trans ?_
    exact congrArg (fun g => tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) g ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩)
      (funext fun q => congrArg t
        (leftInverse_invFun CircleSurgery.farTube_injective (Link.tubeCover q)))
  have e := (SkeinModule.threadEach_X (o := M.orientation.restrict (outer h)) (A := a) K).symm
  refine (congrArg (fun u => D₁.spliceSkein u (SkeinModule.threadEach _ a F fun _ => P)) e).trans
    (Eq.trans ?_ (congrArg (fun u => tubeSkein h u (coreSkein P)) e.symm))
  exact (D₁.spliceSkein_threadEach K F (fun _ => X) (fun _ => P) hd).trans
    (tubeSkein_threadEach h K (fun _ => X) P C hFn hband hd).symm

/-- The far core beside the near one pairs to one if the colours agree and to zero otherwise. -/
theorem apply_tubeSkein_farCore (hr : 3 ≤ r) (ha : IsPrimitiveRoot (a : ℂ) (4 * r))
    [ConnectedSpace circleTimesSphereManifold.carrier]
    (Φ₀ : SkeinModule circleTimesSphereManifold.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦ₀ : ∀ (K : FramedLink (𝓡 3) circleTimesSphereManifold.carrier) v,
      circleTimesSphereManifold.IsPairValue (2 * r) a K v →
        v = Φ₀ (SkeinModule.mk circleTimesSphereManifold.orientation ℂ a K))
    (F : FramedLink (𝓡 3) (outer isFramedLinkTubes_nearTube))
    (hF : F.map contMDiff_subtype_val Subtype.val_injective
      (circleTimesSphereManifold.orientation.isOrientationPreserving_restrict
        (outer isFramedLinkTubes_nearTube)).injective_mfderiv =
      (CircleSurgery.farCore : FramedLink (𝓡 3) circleTimesSphereManifold.carrier))
    {m n : ℕ} (hm : m < r - 1) (hn : n < r - 1) :
    Φ₀ (tubeSkein isFramedLinkTubes_nearTube
      (SkeinModule.threadEach _ a F fun _ => Chebyshev.S ℂ (m : ℤ))
        (coreSkein (Chebyshev.S ℂ (n : ℤ)))) = if n = m then 1 else 0 := by
  have aux : ∀ (G : FramedLink (𝓡 3) circleTimesSphereManifold.carrier)
      (hd : Disjoint G.image
        (CircleSurgery.nearCore : FramedLink (𝓡 3) circleTimesSphereManifold.carrier).image),
      G = CircleSurgery.farCore →
      Φ₀ (SkeinModule.threadEach _ a (G.union CircleSurgery.nearCore hd)
        (Fin.append (fun _ => Chebyshev.S ℂ (m : ℤ)) fun _ => Chebyshev.S ℂ (n : ℤ))) =
        if n = m then 1 else 0 := by
    rintro _ hd rfl
    refine (congrArg Φ₀ (SkeinModule.threadEach_union_comm ..)).trans ?_
    refine (CircleSurgery.apply_threadEach_cores_chebyshev ha Φ₀ (by omega) (by omega)).trans ?_
    rw [CircleSurgery.apply_emptyLink_eq_one (by omega) ha Φ₀ hΦ₀]
  refine (congrArg Φ₀ (tubeSkein_threadEach isFramedLinkTubes_nearTube F _ _ CircleSurgery.nearCore
    rfl (fun u => CircleSurgery.band_nearCore u _)
    (hF ▸ CircleSurgery.disjoint_image_cores.symm))).trans (aux _ _ hF)

/-- A link of the outer part of the first piece determines one family of coefficients of the colours
on the core, both in the splice and in the capped first piece. -/
theorem exists_coefficients (D : TubeSplice M₁ M₂ N) (hr : 3 ≤ r)
    (ha : IsPrimitiveRoot (a : ℂ) (4 * r))
    [ConnectedSpace M₁.carrier] [ConnectedSpace M₂.carrier] [ConnectedSpace N.carrier]
    [ConnectedSpace circleTimesSphereManifold.carrier]
    (Φ₁ : SkeinModule M₁.orientation ℂ a →ₗ[ℂ] ℂ) (Φ₂ : SkeinModule M₂.orientation ℂ a →ₗ[ℂ] ℂ)
    (Φ : SkeinModule N.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦ₁ : ∀ (K : FramedLink (𝓡 3) M₁.carrier) v,
      M₁.IsPairValue (2 * r) a K v → v = Φ₁ (SkeinModule.mk M₁.orientation ℂ a K))
    (hΦ₂ : ∀ (K : FramedLink (𝓡 3) M₂.carrier) v,
      M₂.IsPairValue (2 * r) a K v → v = Φ₂ (SkeinModule.mk M₂.orientation ℂ a K))
    (hΦ : ∀ (K : FramedLink (𝓡 3) N.carrier) v,
      N.IsPairValue (2 * r) a K v → v = Φ (SkeinModule.mk N.orientation ℂ a K))
    (Φ₀ : SkeinModule circleTimesSphereManifold.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦ₀ : ∀ (K : FramedLink (𝓡 3) circleTimesSphereManifold.carrier) v,
      circleTimesSphereManifold.IsPairValue (2 * r) a K v →
        v = Φ₀ (SkeinModule.mk circleTimesSphereManifold.orientation ℂ a K)) :
    ∃ c c₁ : ℂ, c ≠ 0 ∧ c₁ ≠ 0 ∧ ∀ K₁ : FramedLink (𝓡 3) (outer D.isFramedLinkTubes₁),
      ∃ b : ℕ → ℂ, (∀ z₂, Φ (D.spliceSkein (SkeinModule.mk _ ℂ a K₁) z₂) =
        c * ∑ n ∈ Finset.range (r - 1), b n *
          Φ₂ (tubeSkein D.isFramedLinkTubes₂ z₂ (coreSkein (Chebyshev.S ℂ (n : ℤ))))) ∧
      ∀ z₀, Φ₁ ((capOff D.isFramedLinkTubes₁).symm.spliceSkein (SkeinModule.mk _ ℂ a K₁) z₀) =
        c₁ * ∑ n ∈ Finset.range (r - 1), b n *
          Φ₀ (tubeSkein isFramedLinkTubes_nearTube z₀ (coreSkein (Chebyshev.S ℂ (n : ℤ)))) := by
  have hp : 3 ≤ 2 * r := by omega
  have ha' : IsPrimitiveRoot (a : ℂ) (2 * (2 * r)) := by
    rwa [show 2 * (2 * r) = 4 * r by ring]
  have hord : orderOf (a ^ 4) = r := by
    rw [← orderOf_units, Units.val_pow_eq_pow_val]
    exact ((ha.pow (by omega) rfl : IsPrimitiveRoot ((a : ℂ) ^ 4) r)).eq_orderOf.symm
  have hκ := LinkDiagram.bhmvKappa_ne_zero ha' hp
  choose θ hθ using fun W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty =>
    W.exists_isThetaValue hp ha'
  have huniq : ∀ (W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty) (x y : ℂ),
      W.IsThetaValue (2 * r) a x → W.IsThetaValue (2 * r) a y → x = y := fun W x y =>
    LinkedBordism.IsThetaValue.unique fun A hA L s t hs ht => by
      obtain ⟨Ψ, hΨ, -⟩ := A.exists_pairFunctional hp ha'
      exact (hΨ L s hs).trans (hΨ L t ht).symm
  have hθe : ∀ {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty},
      W.IsEquivalent W' → θ W = θ W' := fun {W W'} h =>
    huniq W' _ _ ((hθ W).of_isEquivalent h) (hθ W')
  have hweight : ∀ k : ℤ, ∃ c : ℂ,
      ∀ W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty,
        θ { W with weight := W.weight + k } = c * θ W := fun k =>
    ⟨_, fun W => huniq _ _ _ (hθ _) ((hθ W).add_weight hκ k)⟩
  have := (tori 1).finiteDimensional_realFirstCohomology
  obtain ⟨l, hl⟩ := exists_isLagrangian (tori 1).cupForm_isAlt
  obtain ⟨w, hw⟩ := D.exists_evaluate_liftLink hθ l hl Φ hΦ
  obtain ⟨v, hv⟩ :=
    (capOff D.isFramedLinkTubes₁).symm.exists_evaluate_liftLink hθ l hl Φ₁ hΦ₁
  obtain ⟨w₂, hw₂⟩ := exists_evaluate_capOff hθ l hl D.isFramedLinkTubes₂ Φ₂ hΦ₂
  obtain ⟨w₀, hw₀⟩ := exists_evaluate_capOff hθ l hl isFramedLinkTubes_nearTube Φ₀ hΦ₀
  set κ := LinkDiagram.bhmvKappa (2 * r) a
  let T : ExtendedSurface := ⟨tori 1, l, hl⟩
  let x : WeightedBordism ExtendedSurface.empty T :=
    ⟨(closedExterior D.isFramedLinkTubes₁.reverse).reverse, 0⟩
  let H : WeightedBordism ExtendedSurface.empty T :=
    ⟨(closedExterior isFramedLinkTubes_nearTube.reverse).reverse, 0⟩
  let y₂ : WeightedBordism T ExtendedSurface.empty := ⟨closedExterior D.isFramedLinkTubes₂, 0⟩
  let y₀ : WeightedBordism T ExtendedSurface.empty := ⟨closedExterior isFramedLinkTubes_nearTube, 0⟩
  have : ConnectedSpace M₁.reverse.carrier := ‹ConnectedSpace M₁.carrier›
  have : ConnectedSpace circleTimesSphereManifold.reverse.carrier :=
    inferInstanceAs (ConnectedSpace circleTimesSphereManifold.carrier)
  have : ConnectedSpace x.bordism.carrier :=
    connectedSpace_closedExterior D.isFramedLinkTubes₁.reverse
  have : ConnectedSpace H.bordism.carrier :=
    connectedSpace_closedExterior isFramedLinkTubes_nearTube.reverse
  have : Nonempty T.surface.carrier := ⟨toriIncl 0 (FlatTorus.quot 0)⟩
  refine ⟨κ ^ w₂ / κ ^ w, κ ^ w₀ / κ ^ v, div_ne_zero (zpow_ne_zero _ hκ) (zpow_ne_zero _ hκ),
    div_ne_zero (zpow_ne_zero _ hκ) (zpow_ne_zero _ hκ), ?_⟩
  intro K₁
  let L₁ := liftLink (M := M₁.reverse) D.isFramedLinkTubes₁.reverse
    (fun _ => D.notMem_of_mem_outer) K₁
  have hL₁ : ∀ i u, (L₁.band i u).proj ∈ (collarModel 2).interior x.bordism.carrier :=
    liftLink_mem_interior (M := M₁.reverse) D.isFramedLinkTubes₁.reverse _ K₁
  -- the vector of the first filling is a combination of those of the links of the product's
  have : ConnectedSpace (x.withLink L₁ hL₁).bordism.carrier :=
    ‹ConnectedSpace x.bordism.carrier›
  have hmem : bhmvSpace.vector θ (x.withLink L₁ hL₁) ∈ bhmvSpace.linkSpan θ H :=
    bhmvSpace.vector_mem_linkSpan_of_reflTransGen
      (fun _ _ _ _ _ _ h hc L hL => have := hc
        WeightedBordism.vector_mem_linkSpan_of_isSurgeryAlong hp ha' hθ h L hL)
      H _ (Bordism.reflTransGen_isSurgeryAlong _ _) hθe hweight
  let ev₂ (K₂ : FramedLink (𝓡 3) (outer D.isFramedLinkTubes₂)) :=
    bhmvSpace.evaluate θ (y₂.withLink (liftLink D.isFramedLinkTubes₂ (fun _ hx => hx) K₂)
      (liftLink_mem_interior D.isFramedLinkTubes₂ _ K₂))
  let ev₀ (K₀ : FramedLink (𝓡 3) (outer isFramedLinkTubes_nearTube)) :=
    bhmvSpace.evaluate θ (y₀.withLink (liftLink isFramedLinkTubes_nearTube (fun _ hx => hx) K₀)
      (liftLink_mem_interior isFramedLinkTubes_nearTube _ K₀))
  obtain ⟨z, hz₂, hz₀⟩ : ∃ z : SkeinModule SolidTorus.orientation ℂ a,
      (∀ K₂, ev₂ K₂ (bhmvSpace.vector θ (x.withLink L₁ hL₁)) =
        κ ^ w₂ * Φ₂ (tubeSkein D.isFramedLinkTubes₂ (SkeinModule.mk _ ℂ a K₂) z)) ∧
      ∀ K₀, ev₀ K₀ (bhmvSpace.vector θ (x.withLink L₁ hL₁)) =
        κ ^ w₀ * Φ₀ (tubeSkein isFramedLinkTubes_nearTube (SkeinModule.mk _ ℂ a K₀) z) := by
    refine Submodule.span_induction (p := fun u _ => ∃ z : SkeinModule SolidTorus.orientation ℂ a,
      (∀ K₂, ev₂ K₂ u =
        κ ^ w₂ * Φ₂ (tubeSkein D.isFramedLinkTubes₂ (SkeinModule.mk _ ℂ a K₂) z)) ∧
      ∀ K₀, ev₀ K₀ u =
        κ ^ w₀ * Φ₀ (tubeSkein isFramedLinkTubes_nearTube (SkeinModule.mk _ ℂ a K₀) z))
      ?_ ⟨0, by simp, by simp⟩ ?_ ?_ hmem
    · rintro _ ⟨⟨L, hL⟩, rfl⟩
      obtain ⟨L', hL'⟩ := exists_solidTorusLink L hL
      exact ⟨SkeinModule.mk _ ℂ a L',
        fun K₂ => (bhmvSpace.evaluate_vector _ _).trans
          (hw₂ L hL L' (hL' D.isFramedLinkTubes₂) K₂ _),
        fun K₀ => (bhmvSpace.evaluate_vector _ _).trans
          (hw₀ L hL L' (hL' isFramedLinkTubes_nearTube) K₀ _)⟩
    · rintro u u' - - ⟨z, hz₂, hz₀⟩ ⟨z', hz₂', hz₀'⟩
      exact ⟨z + z', fun K => by simp [hz₂ K, hz₂' K, mul_add],
        fun K => by simp [hz₀ K, hz₀' K, mul_add]⟩
    · rintro c u - ⟨z, hz₂, hz₀⟩
      exact ⟨c • z, fun K => by simp [hz₂ K]; ring, fun K => by simp [hz₀ K]; ring⟩
  obtain ⟨P, rfl⟩ := SolidTorus.exists_threadEach_coreLink z
  obtain ⟨b, hb⟩ := exists_apply_tubeSkein_eq_sum hp ha' hord (by omega) P
  refine ⟨b, fun z₂ => ?_, fun z₀ => ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff (zpow_ne_zero w hκ), mul_comm _ (κ ^ w)]
    refine (LinearMap.congr_fun (f := κ ^ w • Φ.comp (D.spliceSkein (SkeinModule.mk _ ℂ a K₁)))
      (g := κ ^ w₂ • Φ₂.comp ((tubeSkein D.isFramedLinkTubes₂).flip (coreSkein P)))
      (SkeinModule.hom_ext fun K₂ => ?_) z₂).trans (congrArg (κ ^ w₂ * ·)
        (hb M₂ _ D.isFramedLinkTubes₂ Φ₂ hΦ₂ z₂))
    exact ((hw K₁ K₂ hL₁ _).symm.trans (bhmvSpace.evaluate_vector _ _).symm).trans (hz₂ K₂)
  · rw [div_mul_eq_mul_div, eq_div_iff (zpow_ne_zero v hκ), mul_comm _ (κ ^ v)]
    refine (LinearMap.congr_fun
      (f := κ ^ v • Φ₁.comp
        ((capOff D.isFramedLinkTubes₁).symm.spliceSkein (SkeinModule.mk _ ℂ a K₁)))
      (g := κ ^ w₀ • Φ₀.comp ((tubeSkein isFramedLinkTubes_nearTube).flip (coreSkein P)))
      (SkeinModule.hom_ext fun K₀ => ?_) z₀).trans (congrArg (κ ^ w₀ * ·)
        (hb _ _ isFramedLinkTubes_nearTube Φ₀ hΦ₀ z₀))
    exact ((hv K₁ K₀ hL₁ _).symm.trans (bhmvSpace.evaluate_vector _ _).symm).trans (hz₀ K₀)

/-- The pair functional of a splice on skeins of the two outer parts. -/
theorem exists_apply_spliceSkein_eq_sum (D : TubeSplice M₁ M₂ N) (hr : 3 ≤ r)
    (ha : IsPrimitiveRoot (a : ℂ) (4 * r))
    [ConnectedSpace M₁.carrier] [ConnectedSpace M₂.carrier] [ConnectedSpace N.carrier]
    (Φ₁ : SkeinModule M₁.orientation ℂ a →ₗ[ℂ] ℂ) (Φ₂ : SkeinModule M₂.orientation ℂ a →ₗ[ℂ] ℂ)
    (Φ : SkeinModule N.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦ₁ : ∀ (K : FramedLink (𝓡 3) M₁.carrier) v,
      M₁.IsPairValue (2 * r) a K v → v = Φ₁ (SkeinModule.mk M₁.orientation ℂ a K))
    (hΦ₂ : ∀ (K : FramedLink (𝓡 3) M₂.carrier) v,
      M₂.IsPairValue (2 * r) a K v → v = Φ₂ (SkeinModule.mk M₂.orientation ℂ a K))
    (hΦ : ∀ (K : FramedLink (𝓡 3) N.carrier) v,
      N.IsPairValue (2 * r) a K v → v = Φ (SkeinModule.mk N.orientation ℂ a K)) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ z₁ z₂, Φ (D.spliceSkein z₁ z₂) =
      C * ∑ n ∈ Finset.range (r - 1),
        Φ₁ (tubeSkein D.isFramedLinkTubes₁ z₁ (coreSkein (Chebyshev.S ℂ (n : ℤ)))) *
          Φ₂ (tubeSkein D.isFramedLinkTubes₂ z₂ (coreSkein (Chebyshev.S ℂ (n : ℤ)))) := by
  have : ConnectedSpace circleTimesSphereManifold.carrier :=
    inferInstanceAs (ConnectedSpace CircleSurgery.CircleTimesSphere)
  obtain ⟨Φ₀, hΦ₀, -⟩ := circleTimesSphereManifold.exists_pairFunctional
    (p := 2 * r) (a := a) (by omega) (by rwa [show 2 * (2 * r) = 4 * r by ring])
  obtain ⟨c, c₁, hc, hc₁, hb⟩ := D.exists_coefficients hr ha Φ₁ Φ₂ Φ hΦ₁ hΦ₂ hΦ Φ₀ hΦ₀
  obtain ⟨F, hF⟩ := exists_farCore_outer
  refine ⟨c / c₁, div_ne_zero hc hc₁, fun z₁ z₂ => ?_⟩
  refine (LinearMap.congr_fun (f := Φ.comp (D.spliceSkein.flip z₂))
    (g := ∑ n ∈ Finset.range (r - 1), (c / c₁ *
      Φ₂ (tubeSkein D.isFramedLinkTubes₂ z₂ (coreSkein (Chebyshev.S ℂ (n : ℤ))))) •
        Φ₁.comp ((tubeSkein D.isFramedLinkTubes₁).flip (coreSkein (Chebyshev.S ℂ (n : ℤ)))))
    (SkeinModule.hom_ext fun K₁ => ?_) z₁).trans ?_
  · obtain ⟨b, hb₂, hb₀⟩ := hb K₁
    refine (hb₂ z₂).trans (Eq.trans ?_ (LinearMap.sum_apply _ _ _).symm)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    -- the far core coloured `m` in place of the second piece reads off the coefficient
    have hval := fun n (hn : n ∈ Finset.range (r - 1)) => apply_tubeSkein_farCore hr ha Φ₀ hΦ₀ F
      hF (Finset.mem_range.1 hm) (Finset.mem_range.1 hn)
    have h : Φ₁ (tubeSkein D.isFramedLinkTubes₁ (SkeinModule.mk _ ℂ a K₁)
        (coreSkein (Chebyshev.S ℂ (m : ℤ)))) = c₁ * b m :=
      ((congrArg Φ₁ (spliceSkein_farCore D.isFramedLinkTubes₁ K₁ F hF _).symm).trans
        (hb₀ _)).trans (congrArg (c₁ * ·) ((Finset.sum_eq_single_of_mem m hm
          fun n hn hnm => mul_eq_zero_of_right (b n) ((hval n hn).trans (if_neg hnm))).trans
            ((congrArg (b m * ·) ((hval m hm).trans (if_pos rfl))).trans (mul_one _))))
    show _ = c / c₁ * _ * Φ₁ _
    rw [LinearMap.flip_apply, h]
    field_simp
  · rw [LinearMap.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    show c / c₁ * _ * Φ₁ _ = _
    rw [LinearMap.flip_apply]
    ring

/-- **Cutting along a torus.** The pair functional of a splice reads coloured links off the tubes
as the sum over the colours of the cores of the products of the pair functionals of the pieces. -/
theorem exists_apply_eq_sum (D : TubeSplice M₁ M₂ N) (hr : 3 ≤ r)
    (ha : IsPrimitiveRoot (a : ℂ) (4 * r))
    [ConnectedSpace M₁.carrier] [ConnectedSpace M₂.carrier] [ConnectedSpace N.carrier]
    (Φ₁ : SkeinModule M₁.orientation ℂ a →ₗ[ℂ] ℂ) (Φ₂ : SkeinModule M₂.orientation ℂ a →ₗ[ℂ] ℂ)
    (Φ : SkeinModule N.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦ₁ : ∀ (K : FramedLink (𝓡 3) M₁.carrier) v,
      M₁.IsPairValue (2 * r) a K v → v = Φ₁ (SkeinModule.mk M₁.orientation ℂ a K))
    (hΦ₂ : ∀ (K : FramedLink (𝓡 3) M₂.carrier) v,
      M₂.IsPairValue (2 * r) a K v → v = Φ₂ (SkeinModule.mk M₂.orientation ℂ a K))
    (hΦ : ∀ (K : FramedLink (𝓡 3) N.carrier) v,
      N.IsPairValue (2 * r) a K v → v = Φ (SkeinModule.mk N.orientation ℂ a K))
    (C₁ : FramedLink (𝓡 3) M₁.carrier) (hC₁ : C₁.numComponents = 1)
    (hb₁ : ∀ t, C₁.band (Fin.cast hC₁.symm 0) t = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
      (D.tube₁ ∘ Link.tubeCover) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩)
    (C₂ : FramedLink (𝓡 3) M₂.carrier) (hC₂ : C₂.numComponents = 1)
    (hb₂ : ∀ t, C₂.band (Fin.cast hC₂.symm 0) t = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
      (D.tube₂ ∘ Link.tubeCover) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ (K₁ : FramedLink (𝓡 3) M₁.carrier) (K₂ : FramedLink (𝓡 3) M₂.carrier)
      (_ : Disjoint K₁.image (D.tube₁ '' {p | ‖p.2‖ ≤ 2}))
      (_ : Disjoint K₂.image (D.tube₂ '' {p | ‖p.2‖ ≤ 2}))
      (h₁ : Disjoint K₁.image C₁.image) (h₂ : Disjoint K₂.image C₂.image)
      (K : FramedLink (𝓡 3) N.carrier)
      (e : Fin (K₁.numComponents + K₂.numComponents) ≃ Fin K.numComponents)
      (_ : ∀ i t, K.band (e (Fin.castAdd _ i)) t = tangentMap (𝓡 3) (𝓡 3) D.map₁ (K₁.band i t))
      (_ : ∀ i t, K.band (e (Fin.natAdd _ i)) t = tangentMap (𝓡 3) (𝓡 3) D.map₂ (K₂.band i t))
      (P : Fin K₁.numComponents → ℂ[X]) (Q : Fin K₂.numComponents → ℂ[X]),
      Φ (SkeinModule.threadEach N.orientation a K (Fin.append P Q ∘ e.symm)) =
        C * ∑ n ∈ Finset.range (r - 1),
          Φ₁ (SkeinModule.threadEach M₁.orientation a (K₁.union C₁ h₁)
            (Fin.append P fun _ => Chebyshev.S ℂ (n : ℤ))) *
          Φ₂ (SkeinModule.threadEach M₂.orientation a (K₂.union C₂ h₂)
            (Fin.append Q fun _ => Chebyshev.S ℂ (n : ℤ))) := by
  obtain ⟨C, hC, hsum⟩ := D.exists_apply_spliceSkein_eq_sum hr ha Φ₁ Φ₂ Φ hΦ₁ hΦ₂ hΦ
  refine ⟨C, hC, fun K₁ K₂ hd₁ hd₂ h₁ h₂ K e he₁ he₂ P Q => ?_⟩
  obtain ⟨K₁, rfl⟩ := FramedLink.exists_map_eq contMDiff_subtype_val Subtype.val_injective
    (ManifoldOrientation.bijective_differential_val (outer D.isFramedLinkTubes₁)) K₁
    (fun z hz => ⟨⟨z, disjoint_left.1 hd₁ hz⟩, rfl⟩)
  obtain ⟨K₂, rfl⟩ := FramedLink.exists_map_eq contMDiff_subtype_val Subtype.val_injective
    (ManifoldOrientation.bijective_differential_val (outer D.symm.isFramedLinkTubes₁)) K₂
    (fun z hz => ⟨⟨z, disjoint_left.1 hd₂ hz⟩, rfl⟩)
  let A := K₁.map D.isLocalDiffeomorph_outerMap.contMDiff D.outerMap_injective
    D.isOrientationPreserving_outerMap.injective_mfderiv
  let B := K₂.map D.symm.isLocalDiffeomorph_outerMap.contMDiff D.symm.outerMap_injective
    D.symm.isOrientationPreserving_outerMap.injective_mfderiv
  have hd : Disjoint A.image B.image :=
    D.disjoint_outerMap.mono ((FramedLink.image_map ..).subset.trans (image_subset_range _ _))
      ((FramedLink.image_map ..).subset.trans (image_subset_range _ _))
  have h := hsum (SkeinModule.threadEach _ a K₁ P) (SkeinModule.threadEach _ a K₂ Q)
  rw [D.spliceSkein_threadEach K₁ K₂ P Q hd] at h
  refine Eq.trans (Eq.trans ?_ h) (congrArg (C * ·) (Finset.sum_congr rfl fun n _ => ?_))
  · refine congrArg Φ ?_
    refine SkeinModule.threadEach_of_band_eq (K := A.union B hd) (K' := K)
      e (fun _ => false) (fun i t => ?_) (Fin.append P Q)
    induction i using Fin.addCases with
    | left i =>
      refine (he₁ i t).trans (Eq.trans ?_ (congrFun (Fin.append_left A.band B.band i) t).symm)
      exact (tangentMap_comp_at (K₁.band i t) (((D.isLocalDiffeomorphAt₁ _
        (D.notMem_core_of_mem_outer (K₁.band i t).proj.2))).mdifferentiableAt (by simp))
        (((outer D.isFramedLinkTubes₁).isLocalDiffeomorph_val (n := ∞) _).mdifferentiableAt
          (by simp))).symm
    | right i =>
      refine (he₂ i t).trans (Eq.trans ?_ (congrFun (Fin.append_right A.band B.band i) t).symm)
      exact (tangentMap_comp_at (K₂.band i t) (((D.isLocalDiffeomorphAt₂ _
        (D.symm.notMem_core_of_mem_outer (K₂.band i t).proj.2))).mdifferentiableAt (by simp))
        (((outer D.symm.isFramedLinkTubes₁).isLocalDiffeomorph_val (n := ∞) _).mdifferentiableAt
          (by simp))).symm
  · exact congrArg₂ (fun u v => Φ₁ u * Φ₂ v)
      (tubeSkein_threadEach D.isFramedLinkTubes₁ K₁ P _ C₁ hC₁ hb₁ h₁)
      (tubeSkein_threadEach D.isFramedLinkTubes₂ K₂ Q _ C₂ hC₂ hb₂ h₂)

end TubeSplice

end Canon

end
